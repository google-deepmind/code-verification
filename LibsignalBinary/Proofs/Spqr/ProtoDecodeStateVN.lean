/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.ABI.V2
public import ProofLib.VDec.V2
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateEpilogue -- proof-setup: allow-public-import
public import GeneratedLean.VDec.SpqrDecodeStateDecomp -- proof-setup: allow-public-import
import ProofLib.IPM
import LibsignalBinary.Proofs.Spqr.ProtoMergeStep
import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame
import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop
import LibsignalBinary.Proofs.Spqr.ProtoMergeReloc
import LibsignalBinary.Proofs.Spqr.ProtoMergeLeaf
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec
import LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit
meta import Lean

/-!
# SPQR v1.6.0 `spqr::decode_state` V2 Tag 3 (`V1State`) & Tag 1 (`VersionNegotiation`) (`ProtoDecodeStateVN`)

ProofLib V2 (`wpBlock` + `IPM` + `ABI.V2`) proofs for:
- Tag 3 (`wp_ds_21`): `B21..B24, B27..B28, B121` (`PqRatchetState.mergeField curM 3#32 wt rest 100`)
- Tag 1 (`wp_ds_9`): `B9..B14, B91..B120, B125..B126, B137..B141, B147, B169..B176, B208`
  (`PqRatchetState.mergeField curM 1#32 wt rest 100`, inlined `VersionNegotiationPB::merge`).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVN

private meta def isArithProp (ty : Lean.Expr) : Bool :=
  let h := ty.cleanupAnnotations.getAppFn
  h.isConstOf ``LE.le || h.isConstOf ``LT.lt || h.isConstOf ``GE.ge ||
  h.isConstOf ``GT.gt || h.isConstOf ``Eq || h.isConstOf ``Ne ||
  h.isConstOf ``Not || h.isConstOf ``And || h.isConstOf ``Or

private meta def fvarsOverlap (a b : Lean.FVarIdSet) : Bool :=
  a.any fun fv => b.contains fv


private meta partial def pmNatVal? (e : Lean.Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  if let some n := e.rawNatLit? then some n
  else if e.isAppOfArity ``OfNat.ofNat 3 then (e.getArg! 1).rawNatLit?
  else if e.isAppOfArity ``HAdd.hAdd 6 then
    match pmNatVal? (e.getArg! 4), pmNatVal? (e.getArg! 5) with
    | some a, some b => some (a + b) | _, _ => none
  else if e.isAppOfArity ``HSub.hSub 6 then
    match pmNatVal? (e.getArg! 4), pmNatVal? (e.getArg! 5) with
    | some a, some b => some (a - b) | _, _ => none
  else if e.isAppOfArity ``HMul.hMul 6 then
    match pmNatVal? (e.getArg! 4), pmNatVal? (e.getArg! 5) with
    | some a, some b => some (a * b) | _, _ => none
  else if e.isAppOfArity ``Min.min 4 then
    match pmNatVal? (e.getArg! 2), pmNatVal? (e.getArg! 3) with
    | some a, some b => some (min a b) | _, _ => none
  else if e.isAppOfArity ``Max.max 4 then
    match pmNatVal? (e.getArg! 2), pmNatVal? (e.getArg! 3) with
    | some a, some b => some (max a b) | _, _ => none
  else none

private meta def tryClosedNat (g : Lean.MVarId) : Lean.MetaM Bool := g.withContext do
  let ty := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations
  let tryClose (prf : Lean.Expr) : Lean.MetaM Bool := do
    let saved ← Lean.saveState
    try
      if ← Lean.Meta.isDefEq (← Lean.Meta.inferType prf) ty then
        g.assign prf; return true
      else Lean.restoreState saved; return false
    catch _ => Lean.restoreState saved; return false
  let rflTrue ← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true)
  if ty.isAppOfArity ``LE.le 4 then
    if let (some a, some b) := (pmNatVal? (ty.getArg! 2), pmNatVal? (ty.getArg! 3)) then
      if a ≤ b then
        let prf := Lean.mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) (ty.getArg! 2) (ty.getArg! 3) rflTrue
        if (← tryClose prf) then return true
  else if ty.isAppOfArity ``LT.lt 4 then
    if let (some a, some b) := (pmNatVal? (ty.getArg! 2), pmNatVal? (ty.getArg! 3)) then
      if a < b then
        let prf := Lean.mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) (Lean.mkApp (Lean.mkConst ``Nat.succ) (ty.getArg! 2)) (ty.getArg! 3) rflTrue
        if (← tryClose prf) then return true
  else if let some (_, l, r) := ty.eq? then
    if let (some a, some b) := (pmNatVal? l, pmNatVal? r) then
      if a == b then
        if (← tryClose (← Lean.Meta.mkEqRefl l)) then return true
  return false

private meta def tryRewriteEqAndClose (g : Lean.MVarId) : Lean.MetaM Bool := g.withContext do
  if (← tryClosedNat g) then return true
  let ty := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations
  let seed := (Lean.collectFVars {} ty).fvarSet
  if seed.isEmpty then return false
  let lctx ← Lean.getLCtx
  let mut eqs : Array Lean.Expr := #[]
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let dty := (← Lean.instantiateMVars decl.type).cleanupAnnotations
    if let some (_, dl, dr) := dty.eq? then
      if (pmNatVal? dr).isSome then
        let dfvs := (Lean.collectFVars {} dl).fvarSet
        if fvarsOverlap dfvs seed then
          eqs := eqs.push decl.toExpr
  if eqs.isEmpty then return false
  let saved ← Lean.saveState
  try
    let mut curG := g
    for heq in eqs do
      let res? ← curG.withContext do
        try
          let res ← curG.rewrite (← curG.getType) heq false
          let g' ← curG.replaceTargetEq res.eNew res.eqProof
          return some g'
        catch _ => return none
      if let some g' := res? then
        curG := g'
        if (← tryClosedNat curG) then return true
    Lean.restoreState saved
    return false
  catch _ =>
    Lean.restoreState saved
    return false

private meta def pmOmegaCore (g : Lean.MVarId) : Lean.MetaM Unit := do
  if (← tryRewriteEqAndClose g) then return
  if (← Lean.Meta.withReducibleAndInstances do
      let saved ← Lean.saveState
      try g.assumption; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  let some g ← g.falseOrByContra | return
  g.withContext do
    let type ← g.getType
    let lctx ← Lean.getLCtx
    let mut negFVar? : Option Lean.FVarId := none
    let mut cands : Array (Lean.Expr × Lean.Expr × Lean.FVarIdSet × Bool) := #[]
    for decl in lctx do
      if decl.isImplementationDetail then continue
      negFVar? := some decl.fvarId
    let some negFVar := negFVar? | throwError "pm_omega: empty context"
    let negExpr := Lean.mkFVar negFVar
    let negTy ← Lean.instantiateMVars (← Lean.Meta.inferType negExpr)
    let seed0 := (Lean.collectFVars {} negTy).fvarSet
    let mut ignoreSet : Lean.FVarIdSet := {}
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let s := decl.userName.toString
      if s == "bs" || s == "deps" || s == "pl" || s == "ctx" || s == "mode" || s == "heap" || s == "block" || s == "onExit" || s == "dq" || s == "vecHdrPtr" || s == "sretPtr" || s == "dataPtr" || s == "VecShell" || s == "ab" || s == "tailPost" || s == "physAvail" || s == "slotsAvail" || s == "curM" || s == "cur" || s == "rest" || s == "rest0" || s == "curIn" || s == "restIn" || s == "vnCur" || s == "fuel" || s == "vnFuel" then
        ignoreSet := ignoreSet.insert decl.fvarId
    let seedTight := seed0.foldl (init := ({} : Lean.FVarIdSet)) fun acc fv =>
      if ignoreSet.contains fv then acc else acc.insert fv
    for decl in lctx do
      if decl.isImplementationDetail || decl.fvarId == negFVar then continue
      let nmStr := decl.userName.toString
      if nmStr.startsWith "hcb_sc" then continue
      let ty ← Lean.instantiateMVars decl.type
      if !(← Lean.Meta.isProp ty) then continue
      if !isArithProp ty then continue
      let fvs := (Lean.collectFVars {} ty).fvarSet
      let isAnd := ty.cleanupAnnotations.getAppFn.isConstOf ``And
      cands := cands.push (decl.toExpr, ty, fvs, !isAnd)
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
    if (← tryFacts [negExpr]) then return
    let mut t1aRaw : Array (Lean.Expr × Lean.FVarIdSet × Nat) := #[]
    let mut t1b : Array Lean.Expr := #[negExpr]
    let mut fvs1 := seedTight
    for (e, ty, fvs, nonAnd) in cands do
      if fvarsOverlap fvs seedTight then
        t1b := t1b.push e
        if nonAnd then t1aRaw := t1aRaw.push (e, fvs, ty.approxDepth.toNat)
        fvs1 := fvs.foldl (init := fvs1) fun acc fv => if ignoreSet.contains fv then acc else acc.insert fv
    let t1aSorted := t1aRaw.qsort (fun a b => a.2.2 < b.2.2)
    -- Tier 0.5: single-fact omega (minimal kernel certificate!)
    for (e, _, _) in t1aSorted do
      if (← tryFacts [negExpr, e]) then return
    -- Tier 0.6: facts whose non-ignored fvars are a subset of seedTight
    let mut tSub : Array Lean.Expr := #[negExpr]
    for (e, fvs, _) in t1aSorted do
      let allIn := fvs.all fun fv => ignoreSet.contains fv || seedTight.contains fv
      if allIn then tSub := tSub.push e
    if tSub.size > 2 && tSub.size ≤ t1aSorted.size && (← tryFacts tSub.toList) then return
    -- Tier 0.75: 2-fact omega (bounded to first 10 simplest facts -> at most 45 pairs)
    let lim := min t1aSorted.size 10
    for i in [:lim] do
      for j in [i+1:lim] do
        if (← tryFacts [negExpr, t1aSorted[i]!.1, t1aSorted[j]!.1]) then return
    let t1a := #[negExpr] ++ t1aSorted.map (·.1)
    if t1a.size > 1 && (← tryFacts t1a.toList) then return
    if t1b.size > t1a.size && (← tryFacts t1b.toList) then return
    let mut t2 : Array Lean.Expr := #[negExpr]
    for (e, _, fvs, _) in cands do
      if fvarsOverlap fvs fvs1 then
        t2 := t2.push e
    if t2.size > t1b.size && (← tryFacts t2.toList) then return
    let mut t3 : Array Lean.Expr := #[negExpr]
    for (e, _, fvs, _) in cands do
      if fvarsOverlap fvs seed0 || fvarsOverlap fvs fvs1 then
        t3 := t3.push e
    if t3.size > 1 && (← tryFacts t3.toList) then return
    let allFacts := #[negExpr] ++ cands.map (·.1)
    if (← tryFacts allFacts.toList) then return
    let allHyps := (← Lean.getLocalHyps).toList
    let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
    Lean.Elab.Tactic.Omega.omega allHyps g'.mvarId! {}
    g.assign (← Lean.instantiateMVars g')

local syntax (name := pmOmegaTac) "pm_omega" : tactic

@[local tactic pmOmegaTac]
private meta def elabPmOmega : Lean.Elab.Tactic.Tactic
  | `(tactic| pm_omega) => Lean.Elab.Tactic.liftMetaFinishingTactic pmOmegaCore
  | _ => Lean.Elab.throwUnsupportedSyntax


private theorem bv_add_assoc_eq (x a b c : BitVec 64) (h : a + b = c) : (x + a) + b = x + c := by
  rw [BitVec.add_assoc, h]

private theorem bv_add3_eq (x a b d c : BitVec 64) (h : a + b + d = c) :
    ((x + a) + b) + d = x + c := by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc a b d, h]

private theorem bv_add2_eq_add2 (x a b c d e : BitVec 64) (h1 : a + b = e) (h2 : c + d = e) :
    (x + a) + b = (x + c) + d := by
  rw [BitVec.add_assoc, h1, BitVec.add_assoc, h2]

private theorem bv_add_sub_eq (x a b c : BitVec 64) (h : a - b = c) : (x + a) - b = x + c := by
  subst h; bv_omega

private theorem bv_sub_eq_sub_add (x a b c : BitVec 64) (h : b - c = a) : x - a = (x - b) + c := by
  subst h; bv_omega

private theorem nat_add_le_of_assoc {a b c d : Nat} (h : a + (b + c) ≤ d) : a + b + c ≤ d := by
  rw [Nat.add_assoc]; exact h

private theorem ab_bnd0 {x : BitVec 64} {bound sz : Nat}
    (hx : x.toNat + bound ≤ 2 ^ 64) (hle : Nat.ble sz bound = true) :
    x.toNat + sz ≤ 2 ^ 64 := by
  have h := Nat.le_of_ble_eq_true hle; omega

private theorem ab_bnd {x : BitVec 64} {bound off sz : Nat}
    (hx : x.toNat + bound ≤ 2 ^ 64) (hle : Nat.ble (off + sz) bound = true) :
    (x + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have h := Nat.le_of_ble_eq_true hle
  have hxlt := x.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  by_cases h1 : off < 2 ^ 64
  · rw [Nat.mod_eq_of_lt h1]
    by_cases h2 : x.toNat + off < 2 ^ 64
    · rw [Nat.mod_eq_of_lt h2]; omega
    · have : sz = 0 := by omega
      subst this; exact Nat.le_of_lt (Nat.mod_lt _ (by decide))
  · have : sz = 0 := by omega
    subst this; exact Nat.le_of_lt (Nat.mod_lt _ (by decide))

private theorem ab_bnd2 {x : BitVec 64} {bound a b sz : Nat}
    (hx : x.toNat + bound ≤ 2 ^ 64) (hle : Nat.ble (a + b + sz) bound = true) :
    (x + BitVec.ofNat 64 a + BitVec.ofNat 64 b).toNat + sz ≤ 2 ^ 64 := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ab_bnd hx hle

private theorem ab_bnd3 {x : BitVec 64} {bound a b c sz : Nat}
    (hx : x.toNat + bound ≤ 2 ^ 64) (hle : Nat.ble (a + b + c + sz) bound = true) :
    (x + BitVec.ofNat 64 a + BitVec.ofNat 64 b + BitVec.ofNat 64 c).toNat + sz ≤ 2 ^ 64 := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  have h := Nat.le_of_ble_eq_true hle
  exact ab_bnd hx (Nat.ble_eq.mpr (by omega))

private theorem ab_bnd_sub {x : BitVec 64} {bound d sz : Nat}
    (hle : bound ≤ x.toNat) (h1 : Nat.ble d bound = true) (h2 : Nat.ble sz d = true)
    (h3 : Nat.ble d (2 ^ 64 - 1) = true) :
    (x - BitVec.ofNat 64 d).toNat + sz ≤ 2 ^ 64 := by
  have hd_le := Nat.le_of_ble_eq_true h1
  have hsz := Nat.le_of_ble_eq_true h2
  have hd64 : d < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true h3) (by decide)
  have hxlt := x.isLt
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64]
  omega

private theorem ab_bnd_sub_add {x : BitVec 64} {bound d k sz : Nat}
    (hle : bound ≤ x.toNat) (h1 : Nat.ble d bound = true) (h2 : Nat.ble (k + sz) d = true)
    (h3 : Nat.ble d (2 ^ 64 - 1) = true) :
    ((x - BitVec.ofNat 64 d) + BitVec.ofNat 64 k).toNat + sz ≤ 2 ^ 64 := by
  have hsub := ab_bnd_sub hle h1 (Nat.ble_eq.mpr (Nat.le_refl d)) h3
  exact ab_bnd hsub h2

private theorem ab_bnd_sub_add2 {x : BitVec 64} {bound d k1 k2 sz : Nat}
    (hle : bound ≤ x.toNat) (h1 : Nat.ble d bound = true) (h2 : Nat.ble (k1 + k2 + sz) d = true)
    (h3 : Nat.ble d (2 ^ 64 - 1) = true) :
    (((x - BitVec.ofNat 64 d) + BitVec.ofNat 64 k1) + BitVec.ofNat 64 k2).toNat + sz ≤ 2 ^ 64 := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ab_bnd_sub_add hle h1 h2 h3

private theorem ab_al {x : BitVec 64} {m k bound off : Nat}
    (hal : x.toNat % m = 0) (hx : x.toNat + bound ≤ 2 ^ 64)
    (hkm : Nat.beq (m % k) 0 = true) (hkoff : Nat.beq (off % k) 0 = true)
    (hlt : Nat.ble (off + 1) bound = true) :
    (x + BitVec.ofNat 64 off).toNat % k = 0 := by
  have h1 := Nat.eq_of_beq_eq_true hkm
  have h2 := Nat.eq_of_beq_eq_true hkoff
  have h3 := Nat.le_of_ble_eq_true hlt
  have hxlt := x.isLt
  have hoff64 : off < 2 ^ 64 := by omega
  have hsum : x.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt hsum]
  have hxk : x.toNat % k = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_of_mod_eq_zero hal))
  rw [Nat.add_mod, hxk, h2, Nat.zero_mod]

private theorem ab_al2 {x : BitVec 64} {m k bound a b : Nat}
    (hal : x.toNat % m = 0) (hx : x.toNat + bound ≤ 2 ^ 64)
    (hkm : Nat.beq (m % k) 0 = true) (hkoff : Nat.beq ((a + b) % k) 0 = true)
    (hlt : Nat.ble (a + b + 1) bound = true) :
    (x + BitVec.ofNat 64 a + BitVec.ofNat 64 b).toNat % k = 0 := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ab_al hal hx hkm hkoff hlt

private theorem ab_al_sub {x : BitVec 64} {m k bound d : Nat}
    (hal : x.toNat % m = 0) (hle : bound ≤ x.toNat)
    (hkm : Nat.beq (m % k) 0 = true) (hkd : Nat.beq (d % k) 0 = true)
    (h1 : Nat.ble d bound = true) (h3 : Nat.ble d (2 ^ 64 - 1) = true) :
    (x - BitVec.ofNat 64 d).toNat % k = 0 := by
  have h1' := Nat.le_of_ble_eq_true h1
  have hd64 : d < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true h3) (by decide)
  have hm := Nat.eq_of_beq_eq_true hkm
  have hd := Nat.eq_of_beq_eq_true hkd
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64]
  have hxk : k ∣ x.toNat := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hm) (Nat.dvd_of_mod_eq_zero hal)
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hxk (Nat.dvd_of_mod_eq_zero hd))

private theorem ab_al_sub_add {x : BitVec 64} {m k bound d off : Nat}
    (hal : x.toNat % m = 0) (hle : bound ≤ x.toNat)
    (hkm : Nat.beq (m % k) 0 = true) (hkd : Nat.beq (d % k) 0 = true)
    (hkoff : Nat.beq (off % k) 0 = true)
    (h1 : Nat.ble d bound = true) (h2 : Nat.ble (off + 1) d = true)
    (h3 : Nat.ble d (2 ^ 64 - 1) = true) :
    ((x - BitVec.ofNat 64 d) + BitVec.ofNat 64 off).toNat % k = 0 := by
  have hsub_al := ab_al_sub hal hle hkm hkd h1 h3
  have hsub_bnd := ab_bnd_sub hle h1 (Nat.ble_eq.mpr (Nat.le_refl d)) h3
  exact ab_al hsub_al hsub_bnd (Nat.beq_eq.mpr (Nat.mod_self k)) hkoff h2

private theorem ab_ne0 {x : BitVec 64} {bound off : Nat}
    (hx : x.toNat + bound ≤ 2 ^ 64) (hpos : Nat.ble 1 off = true) (hlt : Nat.ble (off + 1) bound = true) :
    x + BitVec.ofNat 64 off ≠ 0#64 := by
  have h1 := Nat.le_of_ble_eq_true hpos
  have h2 := Nat.le_of_ble_eq_true hlt
  intro heq; have h0 := congrArg BitVec.toNat heq
  have hxlt := x.isLt
  have hoff64 : off < 2 ^ 64 := by omega
  have hsum : x.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt hsum] at h0
  change _ = 0 at h0; omega

private theorem ab_ne0_2 {x : BitVec 64} {bound a b : Nat}
    (hx : x.toNat + bound ≤ 2 ^ 64) (hpos : Nat.ble 1 (a + b) = true) (hlt : Nat.ble (a + b + 1) bound = true) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b ≠ 0#64 := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ab_ne0 hx hpos hlt

private theorem ab_ne0_sub_add {x : BitVec 64} {bound d off : Nat}
    (hle : bound ≤ x.toNat) (hpos : Nat.ble 1 off = true) (hoff : Nat.ble (off + 1) d = true)
    (h1 : Nat.ble d bound = true) (h3 : Nat.ble d (2 ^ 64 - 1) = true) :
    (x - BitVec.ofNat 64 d) + BitVec.ofNat 64 off ≠ 0#64 := by
  have hsub_bnd := ab_bnd_sub hle h1 (Nat.ble_eq.mpr (Nat.le_refl d)) h3
  exact ab_ne0 hsub_bnd hpos hoff

private meta partial def natLit? (e : Lean.Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  if let some n := e.rawNatLit? then some n
  else if e.isAppOfArity ``OfNat.ofNat 3 then
    (e.getArg! 1).rawNatLit?
  else if e.isAppOfArity ``BitVec.ofNat 2 then
    natLit? (e.getArg! 1)
  else if e.isAppOfArity ``HAdd.hAdd 6 then
    match natLit? (e.getArg! 4), natLit? (e.getArg! 5) with
    | some a, some b => some (a + b)
    | _, _ => none
  else if e.isAppOfArity ``HSub.hSub 6 then
    match natLit? (e.getArg! 4), natLit? (e.getArg! 5) with
    | some a, some b => some (a - b)
    | _, _ => none
  else if e.isAppOfArity ``HMul.hMul 6 then
    match natLit? (e.getArg! 4), natLit? (e.getArg! 5) with
    | some a, some b => some (a * b)
    | _, _ => none
  else if e.isAppOfArity ``HPow.hPow 6 then
    match natLit? (e.getArg! 4), natLit? (e.getArg! 5) with
    | some a, some b => if b ≤ 64 then some (a ^ b) else none
    | _, _ => none
  else none

private meta partial def peelBvAdd (e : Lean.Expr) : Lean.Expr × List Nat :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``HAdd.hAdd 6 then
    match natLit? (e.getArg! 5) with
    | some k =>
      let (base, offs) := peelBvAdd (e.getArg! 4)
      (base, offs ++ [k])
    | none => (e, [])
  else (e, [])

private meta def peelBvSub (e : Lean.Expr) : Option (Lean.Expr × Nat) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``HSub.hSub 6 then
    match natLit? (e.getArg! 5) with
    | some d => some (e.getArg! 4, d)
    | none => none
  else none

private meta def tryFastBv (g : Lean.MVarId) : Lean.MetaM Bool := g.withContext do
  let ty ← Lean.instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  let tryClose (prf : Lean.Expr) : Lean.MetaM Bool := do
    let saved ← Lean.saveState
    try
      let pty ← Lean.Meta.inferType prf
      if ← Lean.Meta.isDefEq pty ty then
        g.assign prf
        return true
      else
        Lean.restoreState saved; return false
    catch _ =>
      Lean.restoreState saved; return false
  let rflTrue ← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true)
  let mkBv (n : Nat) := Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkRawNatLit 64) (Lean.mkRawNatLit n)
  -- 1. Equality
  if let some (eqTy, lhs, rhs) := ty.eq? then
    let eqTy := eqTy.cleanupAnnotations
    if eqTy.isAppOfArity ``BitVec 1 then
      -- 1a. x + a + ... = x + c + ...
      let (lb, loffs) := peelBvAdd lhs
      let (rb, roffs) := peelBvAdd rhs
      if lb == rb then
        let lsum := loffs.foldl (· + ·) 0
        let rsum := roffs.foldl (· + ·) 0
        if lsum % (2 ^ 64) == rsum % (2 ^ 64) then
          if loffs.length == 2 && roffs.length == 1 then
            let prf := Lean.mkApp5 (Lean.mkConst ``bv_add_assoc_eq) lb (mkBv loffs[0]!) (mkBv loffs[1]!) (mkBv roffs[0]!)
              (← Lean.Meta.mkEqRefl (mkBv roffs[0]!))
            if (← tryClose prf) then return true
          else if loffs.length == 1 && roffs.length == 2 then
            let prf0 := Lean.mkApp5 (Lean.mkConst ``bv_add_assoc_eq) rb (mkBv roffs[0]!) (mkBv roffs[1]!) (mkBv loffs[0]!)
              (← Lean.Meta.mkEqRefl (mkBv loffs[0]!))
            let prf ← Lean.Meta.mkEqSymm prf0
            if (← tryClose prf) then return true
          else if loffs.length == 3 && roffs.length == 1 then
            let prf := Lean.mkApp6 (Lean.mkConst ``bv_add3_eq) lb (mkBv loffs[0]!) (mkBv loffs[1]!) (mkBv loffs[2]!) (mkBv roffs[0]!)
              (← Lean.Meta.mkEqRefl (mkBv roffs[0]!))
            if (← tryClose prf) then return true
          else if loffs.length == 2 && roffs.length == 2 then
            let e := lsum % (2 ^ 64)
            let prf := Lean.mkAppN (Lean.mkConst ``bv_add2_eq_add2)
              #[lb, mkBv loffs[0]!, mkBv loffs[1]!, mkBv roffs[0]!, mkBv roffs[1]!, mkBv e,
                ← Lean.Meta.mkEqRefl (mkBv e), ← Lean.Meta.mkEqRefl (mkBv e)]
            if (← tryClose prf) then return true
      -- 1b. (x + a) - b = x + c
      if let some (lsubL, b) := peelBvSub lhs then
        let (xL, xOffs) := peelBvAdd lsubL
        if xOffs.length == 1 && xL == rb && roffs.length == 1 then
          let a := xOffs[0]!; let c := roffs[0]!
          if a ≥ b && (a - b) % (2 ^ 64) == c % (2 ^ 64) then
            let prf := Lean.mkApp5 (Lean.mkConst ``bv_add_sub_eq) xL (mkBv a) (mkBv b) (mkBv c)
              (← Lean.Meta.mkEqRefl (mkBv c))
            if (← tryClose prf) then return true
      -- 1c. x - a = (x - b) + c
      if let some (xL, a) := peelBvSub lhs then
        if roffs.length == 1 then
          if let some (xR, b) := peelBvSub rb then
            let c := roffs[0]!
            if xL == xR && b ≥ c && (b - c) % (2 ^ 64) == a % (2 ^ 64) then
              let prf := Lean.mkApp5 (Lean.mkConst ``bv_sub_eq_sub_add) xL (mkBv a) (mkBv b) (mkBv c)
                (← Lean.Meta.mkEqRefl (mkBv a))
              if (← tryClose prf) then return true
    -- 2. Alignment: p.toNat % k = 0
    if lhs.isAppOfArity ``HMod.hMod 6 && natLit? rhs == some 0 then
      if let some k := natLit? (lhs.getArg! 5) then
        if k > 0 then
          let arg := (lhs.getArg! 4).cleanupAnnotations
          if arg.isAppOfArity ``BitVec.toNat 2 then
            let (base, offs) := peelBvAdd (arg.getArg! 1)
            let offSum := offs.foldl (· + ·) 0
            if offSum % k == 0 then
              let lctx ← Lean.getLCtx
              -- 2a. base + offs
              if offs.length == 1 || offs.length == 2 then
                let mut alHyps : Array (Lean.Expr × Nat) := #[]
                let mut bndHyps : Array (Lean.Expr × Nat) := #[]
                for decl in lctx do
                  if decl.isImplementationDetail then continue
                  let dty := (← Lean.instantiateMVars decl.type).cleanupAnnotations
                  if let some (_, dl, dr) := dty.eq? then
                    if dl.isAppOfArity ``HMod.hMod 6 && natLit? dr == some 0 then
                      if let some m := natLit? (dl.getArg! 5) then
                        if m % k == 0 then
                          let da := (dl.getArg! 4).cleanupAnnotations
                          if da.isAppOfArity ``BitVec.toNat 2 && da.getArg! 1 == base then
                            alHyps := alHyps.push (decl.toExpr, m)
                  else if dty.isAppOfArity ``LE.le 4 && natLit? (dty.getArg! 3) == some (2 ^ 64) then
                    let dl := (dty.getArg! 2).cleanupAnnotations
                    if dl.isAppOfArity ``HAdd.hAdd 6 then
                      let da := (dl.getArg! 4).cleanupAnnotations
                      if da.isAppOfArity ``BitVec.toNat 2 && da.getArg! 1 == base then
                        if let some b := natLit? (dl.getArg! 5) then
                          if offSum < b then bndHyps := bndHyps.push (decl.toExpr, b)
                for (hal, m) in alHyps do
                  for (hb, b) in bndHyps do
                    let prf := match offs with
                      | [o0] => Lean.mkAppN (Lean.mkConst ``ab_al)
                          #[base, Lean.mkRawNatLit m, Lean.mkRawNatLit k, Lean.mkRawNatLit b,
                            Lean.mkRawNatLit o0, hal, hb, rflTrue, rflTrue, rflTrue]
                      | [o0, o1] => Lean.mkAppN (Lean.mkConst ``ab_al2)
                          #[base, Lean.mkRawNatLit m, Lean.mkRawNatLit k, Lean.mkRawNatLit b,
                            Lean.mkRawNatLit o0, Lean.mkRawNatLit o1, hal, hb, rflTrue, rflTrue, rflTrue]
                      | _ => hb
                    if (← tryClose prf) then return true
              -- 2b. (x - d) or (x - d) + off
              if let some (xBase, d) := peelBvSub base then
                if d % k == 0 && d < 2 ^ 64 && offs.length ≤ 1 then
                  let mut alHyps : Array (Lean.Expr × Nat) := #[]
                  let mut leHyps : Array (Lean.Expr × Nat) := #[]
                  for decl in lctx do
                    if decl.isImplementationDetail then continue
                    let dty := (← Lean.instantiateMVars decl.type).cleanupAnnotations
                    if let some (_, dl, dr) := dty.eq? then
                      if dl.isAppOfArity ``HMod.hMod 6 && natLit? dr == some 0 then
                        if let some m := natLit? (dl.getArg! 5) then
                          if m % k == 0 then
                            let da := (dl.getArg! 4).cleanupAnnotations
                            if da.isAppOfArity ``BitVec.toNat 2 && da.getArg! 1 == xBase then
                              alHyps := alHyps.push (decl.toExpr, m)
                    else if dty.isAppOfArity ``LE.le 4 then
                      let dr := (dty.getArg! 3).cleanupAnnotations
                      if dr.isAppOfArity ``BitVec.toNat 2 && dr.getArg! 1 == xBase then
                        if let some b := natLit? (dty.getArg! 2) then
                          if d ≤ b then leHyps := leHyps.push (decl.toExpr, b)
                  for (hal, m) in alHyps do
                    for (hle, b) in leHyps do
                      if offs.isEmpty then
                        let prf := Lean.mkAppN (Lean.mkConst ``ab_al_sub)
                          #[xBase, Lean.mkRawNatLit m, Lean.mkRawNatLit k, Lean.mkRawNatLit b,
                            Lean.mkRawNatLit d, hal, hle, rflTrue, rflTrue, rflTrue, rflTrue]
                        if (← tryClose prf) then return true
                      else if offs.length == 1 && offs[0]! < d then
                        let prf := Lean.mkAppN (Lean.mkConst ``ab_al_sub_add)
                          #[xBase, Lean.mkRawNatLit m, Lean.mkRawNatLit k, Lean.mkRawNatLit b,
                            Lean.mkRawNatLit d, Lean.mkRawNatLit offs[0]!, hal, hle,
                            rflTrue, rflTrue, rflTrue, rflTrue, rflTrue, rflTrue]
                        if (← tryClose prf) then return true
  -- 3. Upper bound: p.toNat + sz ≤ 2 ^ 64 or p.toNat + sz1 + sz2 ≤ 2 ^ 64
  if ty.isAppOfArity ``LE.le 4 && natLit? (ty.getArg! 3) == some (2 ^ 64) then
    let lhs := (ty.getArg! 2).cleanupAnnotations
    if lhs.isAppOfArity ``HAdd.hAdd 6 then
      let (pExpr?, sz?, wrapAssoc) :=
        let a := (lhs.getArg! 4).cleanupAnnotations
        match natLit? (lhs.getArg! 5) with
        | some s2 =>
          if a.isAppOfArity ``BitVec.toNat 2 then (some (a.getArg! 1), some s2, none)
          else if a.isAppOfArity ``HAdd.hAdd 6 then
            let aa := (a.getArg! 4).cleanupAnnotations
            match natLit? (a.getArg! 5) with
            | some s1 =>
              if aa.isAppOfArity ``BitVec.toNat 2 then
                (some (aa.getArg! 1), some (s1 + s2), some (aa, a.getArg! 5, lhs.getArg! 5))
              else (none, none, none)
            | none => (none, none, none)
          else (none, none, none)
        | none => (none, none, none)
      if let (some pExpr, some sz) := (pExpr?, sz?) then
        let finish (prf : Lean.Expr) : Lean.MetaM Bool := do
          let prf' := match wrapAssoc with
            | none => prf
            | some (aa, s1e, s2e) =>
              Lean.mkAppN (Lean.mkConst ``nat_add_le_of_assoc) #[aa, s1e, s2e, ty.getArg! 3, prf]
          tryClose prf'
        let (base, offs) := peelBvAdd pExpr
        let totalOff := offs.foldl (· + ·) 0
        let lctx ← Lean.getLCtx
        -- 3a. base has bound hyp: base.toNat + b ≤ 2 ^ 64
        for decl in lctx do
          if decl.isImplementationDetail then continue
          let dty := (← Lean.instantiateMVars decl.type).cleanupAnnotations
          if dty.isAppOfArity ``LE.le 4 && natLit? (dty.getArg! 3) == some (2 ^ 64) then
            let dl := (dty.getArg! 2).cleanupAnnotations
            if dl.isAppOfArity ``HAdd.hAdd 6 then
              let da := (dl.getArg! 4).cleanupAnnotations
              if da.isAppOfArity ``BitVec.toNat 2 && da.getArg! 1 == base then
                if let some b := natLit? (dl.getArg! 5) then
                  if totalOff + sz ≤ b then
                    let prf? := match offs with
                      | [] => some <| Lean.mkAppN (Lean.mkConst ``ab_bnd0)
                          #[base, Lean.mkRawNatLit b, Lean.mkRawNatLit sz, decl.toExpr, rflTrue]
                      | [o0] => some <| Lean.mkAppN (Lean.mkConst ``ab_bnd)
                          #[base, Lean.mkRawNatLit b, Lean.mkRawNatLit o0, Lean.mkRawNatLit sz, decl.toExpr, rflTrue]
                      | [o0, o1] => some <| Lean.mkAppN (Lean.mkConst ``ab_bnd2)
                          #[base, Lean.mkRawNatLit b, Lean.mkRawNatLit o0, Lean.mkRawNatLit o1, Lean.mkRawNatLit sz, decl.toExpr, rflTrue]
                      | [o0, o1, o2] => some <| Lean.mkAppN (Lean.mkConst ``ab_bnd3)
                          #[base, Lean.mkRawNatLit b, Lean.mkRawNatLit o0, Lean.mkRawNatLit o1, Lean.mkRawNatLit o2, Lean.mkRawNatLit sz, decl.toExpr, rflTrue]
                      | _ => none
                    if let some prf := prf? then
                      if (← finish prf) then return true
        -- 3b. base = xBase - d, with hyp b ≤ xBase.toNat
        if let some (xBase, d) := peelBvSub base then
          if totalOff + sz ≤ d && d < 2 ^ 64 then
            for decl in lctx do
              if decl.isImplementationDetail then continue
              let dty := (← Lean.instantiateMVars decl.type).cleanupAnnotations
              if dty.isAppOfArity ``LE.le 4 then
                let dr := (dty.getArg! 3).cleanupAnnotations
                if dr.isAppOfArity ``BitVec.toNat 2 && dr.getArg! 1 == xBase then
                  if let some b := natLit? (dty.getArg! 2) then
                    if d ≤ b then
                      let prf? := match offs with
                        | [] => some <| Lean.mkAppN (Lean.mkConst ``ab_bnd_sub)
                            #[xBase, Lean.mkRawNatLit b, Lean.mkRawNatLit d, Lean.mkRawNatLit sz, decl.toExpr, rflTrue, rflTrue, rflTrue]
                        | [o0] => some <| Lean.mkAppN (Lean.mkConst ``ab_bnd_sub_add)
                            #[xBase, Lean.mkRawNatLit b, Lean.mkRawNatLit d, Lean.mkRawNatLit o0, Lean.mkRawNatLit sz, decl.toExpr, rflTrue, rflTrue, rflTrue]
                        | [o0, o1] => some <| Lean.mkAppN (Lean.mkConst ``ab_bnd_sub_add2)
                            #[xBase, Lean.mkRawNatLit b, Lean.mkRawNatLit d, Lean.mkRawNatLit o0, Lean.mkRawNatLit o1, Lean.mkRawNatLit sz, decl.toExpr, rflTrue, rflTrue, rflTrue]
                        | _ => none
                      if let some prf := prf? then
                        if (← finish prf) then return true
  -- 4. Non-zero: p ≠ 0#64
  if ty.isAppOfArity ``Ne 3 && natLit? (ty.getArg! 2) == some 0 then
    let (base, offs) := peelBvAdd (ty.getArg! 1)
    let offSum := offs.foldl (· + ·) 0
    if offSum > 0 then
      let lctx ← Lean.getLCtx
      if offs.length == 1 || offs.length == 2 then
        for decl in lctx do
          if decl.isImplementationDetail then continue
          let dty := (← Lean.instantiateMVars decl.type).cleanupAnnotations
          if dty.isAppOfArity ``LE.le 4 && natLit? (dty.getArg! 3) == some (2 ^ 64) then
            let dl := (dty.getArg! 2).cleanupAnnotations
            if dl.isAppOfArity ``HAdd.hAdd 6 then
              let da := (dl.getArg! 4).cleanupAnnotations
              if da.isAppOfArity ``BitVec.toNat 2 && da.getArg! 1 == base then
                if let some b := natLit? (dl.getArg! 5) then
                  if offSum < b then
                    let prf := match offs with
                      | [o0] => Lean.mkAppN (Lean.mkConst ``ab_ne0)
                          #[base, Lean.mkRawNatLit b, Lean.mkRawNatLit o0, decl.toExpr, rflTrue, rflTrue]
                      | [o0, o1] => Lean.mkAppN (Lean.mkConst ``ab_ne0_2)
                          #[base, Lean.mkRawNatLit b, Lean.mkRawNatLit o0, Lean.mkRawNatLit o1, decl.toExpr, rflTrue, rflTrue]
                      | _ => decl.toExpr
                    if (← tryClose prf) then return true
      if let some (xBase, d) := peelBvSub base then
        if offs.length == 1 && offSum < d && d < 2 ^ 64 then
          for decl in lctx do
            if decl.isImplementationDetail then continue
            let dty := (← Lean.instantiateMVars decl.type).cleanupAnnotations
            if dty.isAppOfArity ``LE.le 4 then
              let dr := (dty.getArg! 3).cleanupAnnotations
              if dr.isAppOfArity ``BitVec.toNat 2 && dr.getArg! 1 == xBase then
                if let some b := natLit? (dty.getArg! 2) then
                  if d ≤ b then
                    let prf := Lean.mkAppN (Lean.mkConst ``ab_ne0_sub_add)
                      #[xBase, Lean.mkRawNatLit b, Lean.mkRawNatLit d, Lean.mkRawNatLit offs[0]!,
                        decl.toExpr, rflTrue, rflTrue, rflTrue, rflTrue]
                    if (← tryClose prf) then return true
  return false

local elab "fast_bv" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  if (← tryFastBv g) then
    Lean.Elab.Tactic.replaceMainGoal []
  else
    Lean.Elab.Tactic.evalTactic (← `(tactic| bv_omega))


open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails emp
  ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepConj_mono_left sepConj_mono_right sepConj_assoc sepConj_emp
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
  ptsTo_append ptsTo_uninit_of_full length_leBytes32 length_leBytes64 length_leBytes128
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (CallSpec)
open VDec.IR (AllocaId Val AllocaBaseBoundsOk)
open VDec.V2 (wpBlock)
open CryptoVerification.LibsignalSpqrV1 (
  ChainParamsPB VersionNegotiationPB V1State PqRatchetState
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType DecodeErr RECURSION_LIMIT spqrDecodeState
  checkWireType decodeVarint decodeKey skipField mergeBytes mergeMessage mergeOptMessage
)
open CryptoVerification.SpqrV1.Prost.MessageMerge (
  decodeVarint_length_lt mergeLoopBin protoPrefixStep_versionNegotiationPB_mergeField
)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn OptChainParamsPBOwn VersionNegotiationPBOwn
  OptVersionNegotiationPBOwn OptChainPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word nicheMinus3Word UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
  ChunkedCt1SampledPBOwn V1StatePBOwn OptPqRatchetInnerPBOwn PqRatchetStatePBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  ChainParamsPBOwn ProstSubCursorOwn prostSubCursorOwn_split prostSubCursorOwn_advance
  prostSubCursorOwn_rejoin_ptsTo prostErrStepPhys prostErrStepSlots prostDecodeErrOwn_mono
  mergePhysNeed mergeSlotsNeed mergePhysNeed_le_linear
  mergeBytes_suffix skipField_suffix mergeMessage_suffix
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6 decodeKey_err_of_zero_tag decodeKey_ok_of_checks
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (LoopBudget)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (
  ofNat_le_iff ofNat_lt_iff ofNat_eq_iff wt_not_lt6 wt_lt6 w_lsr3_eq
  err_ptr_ne_zero cap_add_one_ne_zero
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (
  mergeInt32_ne mergeInt32_err mergeInt32_ok mergeOptMessage_err mergeOptMessage_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeReloc (relocatable_v1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLeaf (merge_chain_params_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy (qChunk ptsToQ ptsTo_eq_ptsToQ)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs (
  fnSpecAt_atom_add_zero
  subDecodeVarintV2Spec fnSpecAt_subDecodeVarint
  subSkipFieldV2Spec fnSpecAt_subSkipField
  subBytesMergeV2Spec fnSpecAt_subBytesMerge
  subMessageMergeV2Spec fnSpecAt_subMessageMerge
  prostErrFromUninitV2Spec fnSpecAt_errFromUninit
  prostErrPushWrapV2Spec fnSpecAt_errPushWrap
  dropGlueV2Spec fnSpecAt_dropGlue
  prostMessageMergeV2Spec fnSpecAt_prostMessageMerge
  ptsToUninit_split_len ptsTo_u64_to_uninit ptsTo_u128_to_uninit add_bnd_v2 v8_after_call
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (
  BudgetMode mergeLoopCanon mergeMsgCanon msgPhysNeedU msgSlotsNeedU LoopBudgetU
  msgCanon_entry_props loopBudgetU_init loopBudgetU_has_step_lin
  loopBudgetU_decode_varint_ok_or_lin loopU_exit_ok loopU_err_of_eof
  loopU_err_of_dk loopU_err_of_field loopU_step_not_canon loopU_step_canon_info
  loopU_ok_of_field MaybeZeroCapByteVecOwn maybeZeroCapByteVec_of_words
  maybeZeroCapByteVec_to_spqrByteVecOwn bytesCostP bytesCostS
  err_from_uninit_u_ok err_push_wrap_u_ok sub_decode_varint_u_ok
  sub_bytes_merge_u_ok sub_skip_field_u_ok sub_message_merge_u_ok
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (
  loopBudgetU_varint_le entry_dv_ok_or_lin entry_err_dv_is_linear entry_err_len_is_linear
  chainParamsStepCanon vnStepCanon v1StateStepCanon pqRatchetStepCanon
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit (
  sub_msg_need_le_u sub_msg_ok_loopU bytes_step_budget_u bytes_step_ok_loopU
)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (
  SpqrDecodeStateDepsU TopLoopBudgetU topLoopBudgetU_step_peel
  v1MaxVecLen pqMaxVecLen pqChainLinksLen
  spqrDecodeState_err_of_loopBin topLoopBin_step_ok topLoopBin_err_of_field
)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateEpilogue (
  dsCfg dsPost dsLoopArgs ds_alloca_bounds
  ds_chk_errPush ds_chk_errFrom ds_chk_dropInner ds_chk_skipField
  ds_chk_bytesMerge ds_chk_decodeVarint ds_chk_mergeCp ds_chk_mergeV1
  ds_symAddr_1 ds_symAddr_3 ds_symAddr_5 ds_symAddr_7 ds_symAddr_8
  ds_symAddr_9 ds_symAddr_10 ds_symAddr_11
  forget_sub_cursor_v2 DsB2Cont wp_ds_122 wp_ds_123 wp_ds_146 wp_ds_177
)
open GeneratedLean.VDec.SpqrDecodeStateDecomp (
  spqrDecodeStateIR
  spqrDecodeState_ir_10 spqrDecodeState_ir_14 spqrDecodeState_ir_22 spqrDecodeState_ir_24 spqrDecodeState_ir_28
  spqrDecodeState_ir_92 spqrDecodeState_ir_94 spqrDecodeState_ir_107 spqrDecodeState_ir_111
  spqrDecodeState_ir_112 spqrDecodeState_ir_114 spqrDecodeState_ir_118 spqrDecodeState_ir_119
  spqrDecodeState_ir_120 spqrDecodeState_ir_126 spqrDecodeState_ir_137 spqrDecodeState_ir_138
  spqrDecodeState_ir_139 spqrDecodeState_ir_140 spqrDecodeState_ir_141 spqrDecodeState_ir_147
  spqrDecodeState_ir_169 spqrDecodeState_ir_170 spqrDecodeState_ir_171 spqrDecodeState_ir_172
  spqrDecodeState_ir_173 spqrDecodeState_ir_174 spqrDecodeState_ir_175 spqrDecodeState_ir_176
  spqrDecodeState_ir_208
)

/-! ## 1. Pure Ownership, Q128 Copy, & Budget Helpers -/

private theorem peek_u64_ne3 {ptr w0 : BitVec 64} {R P : SepProp}
    (hneq : w0 + 3#64 ≠ 0#64) (hre : (ptsToU64 ptr .full w0 ∗ R) ⊢ P) :
    (ptsToU64 ptr .full w0 ∗ R) ⊢
      ∃ₛ w : BitVec 64, ∃ₛ Rest : SepProp,
        ⌜w + 3#64 ≠ 0#64 ∧ ((ptsToU64 ptr .full w ∗ Rest) ⊢ P)⌝ ∗
        ptsToU64 ptr .full w ∗ Rest := by
  refine Entails.trans ?_ (sepExists_intro _ w0)
  refine Entails.trans ?_ (sepExists_intro _ R)
  exact pure_sepConj_intro_left ⟨hneq, hre⟩ Entails.rfl

private theorem cap_lt63_add3_ne0 {cap : Nat} (hcap : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap + 3#64 ≠ 0#64 := fun heq => by
  have h := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (3#64 : BitVec 64).toNat = 3 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl,
      Nat.mod_eq_of_lt (by pm_omega), Nat.mod_eq_of_lt (by pm_omega)] at h
  pm_omega

private theorem byteVec_peek_word0 (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (bs : List (BitVec 8)) {Tail P : SepProp}
    (hre : (SpqrByteVecOwn block ptr .full bs ∗ Tail) ⊢ P) :
    (SpqrByteVecOwn block ptr .full bs ∗ Tail) ⊢
      ∃ₛ w : BitVec 64, ∃ₛ Rest : SepProp,
        ⌜w + 3#64 ≠ 0#64 ∧ ((ptsToU64 ptr .full w ∗ Rest) ⊢ P)⌝ ∗
        ptsToU64 ptr .full w ∗ Rest := by
  conv_lhs => unfold SpqrByteVecOwn
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hp
  rw [sepConj_assoc]
  refine peek_u64_ne3 (cap_lt63_add3_ne0 hp.2.2.1) (Entails.trans ?_ hre)
  rw [← sepConj_assoc]; apply sepConj_mono_left
  unfold SpqrByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left hp Entails.rfl

private theorem v1StatePBOwn_peek_word0 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (v : V1State) :
    V1StatePBOwn block ptr .full v ⊢
      ∃ₛ w : BitVec 64, ∃ₛ Rest : SepProp,
        ⌜w + 3#64 ≠ 0#64 ∧ ((ptsToU64 ptr .full w ∗ Rest) ⊢ V1StatePBOwn block ptr .full v)⌝ ∗
        ptsToU64 ptr .full w ∗ Rest := by
  rcases hin : v.innerState with _ | st
  · dsimp only [V1StatePBOwn]; rw [hin]; dsimp only
    apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
    refine peek_u64_ne3 (by decide) ?_
    iStart as [ha hb]; iExists tail; iSplit
    · exact hp
    · iFrame!
  · rcases st with ku | ks | hs | cr | escr | nhr | hr | cs | ercs | ca | c2s
    all_goals dsimp only [V1StatePBOwn]; rw [hin]; dsimp only
    · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64_ne3 (by decide) ?_; iStart as [ha hb]; iExists tail; iSplit
      · exact hp
      · iFrame!
    · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64_ne3 (by decide) ?_; iStart as [ha hb]; iExists tail; iSplit
      · exact hp
      · iFrame!
    · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64_ne3 (by decide) ?_; iStart as [ha hb]; iExists tail; iSplit
      · exact hp
      · iFrame!
    · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64_ne3 (by decide) ?_; iStart as [ha hb]; iExists tail; iSplit
      · exact hp
      · iFrame!
    · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64_ne3 (by decide) ?_; iStart as [ha hb]; iExists tail; iSplit
      · exact hp
      · iFrame!
    · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64_ne3 (by decide) ?_; iStart as [ha hb]; iExists tail; iSplit
      · exact hp
      · iFrame!
    · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64_ne3 (by decide) ?_; iStart as [ha hb]; iExists tail; iSplit
      · exact hp
      · iFrame!
    · dsimp only [ChunkedCt1SampledPBOwn]; apply pure_sepConj_elim_left; intro hb_e0
      rcases huc : cs.uc with _ | u
      · dsimp only [OptUnchunkedCt1SentPBOwn]
        rw [sepExists_sepConj_left]; apply sepExists_elim; intro tail
        simp only [sepConj_assoc]; apply pure_sepConj_elim_left; intro hp
        refine peek_u64_ne3 (by decide) ?_
        iStart as [ha [hb hc]]
        iSplit
        · exact hb_e0
        · iExists tail; iSplit
          · exact hp
          · iFrame!
      · dsimp only [OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn]
        rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hb_80; rw [sepConj_assoc]
        refine byteVec_peek_word0 block ptr u.hdr ?_
        iStart as [ha [hb hc]]
        iSplit
        · exact hb_e0
        · iSplit
          · exact hb_80
          · iFrame!
    · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64_ne3 (by decide) ?_; iStart as [ha hb]; iExists tail; iSplit
      · exact hp
      · iFrame!
    · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64_ne3 (by decide) ?_; iStart as [ha hb]; iExists tail; iSplit
      · exact hp
      · iFrame!
    · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64_ne3 (by decide) ?_; iStart as [ha hb]; iExists tail; iSplit
      · exact hp
      · iFrame!

private abbrev q128Pts14 (base : BitVec 64) (off : Nat) (qs : Fin 14 → BitVec 128) : SepProp :=
  ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 (qs 0)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 16)) .full (leBytes128 (qs 1)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 32)) .full (leBytes128 (qs 2)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 48)) .full (leBytes128 (qs 3)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 64)) .full (leBytes128 (qs 4)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 80)) .full (leBytes128 (qs 5)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 96)) .full (leBytes128 (qs 6)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 112)) .full (leBytes128 (qs 7)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 128)) .full (leBytes128 (qs 8)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 144)) .full (leBytes128 (qs 9)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 160)) .full (leBytes128 (qs 10)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 176)) .full (leBytes128 (qs 11)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 192)) .full (leBytes128 (qs 12)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 208)) .full (leBytes128 (qs 13))

private theorem uninit_224_32_off (base : BitVec 64) (off : Nat) :
    ptsToUninit (base + BitVec.ofNat 64 off) 224 =
      (ptsToUninit (base + BitVec.ofNat 64 off) 32 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 32)) 32 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 64)) 32 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 96)) 32 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 128)) 32 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 160)) 32 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 192)) 32) := by
  rw [show (224 : Nat) = 32 + (32 + (32 + (32 + (32 + (32 + 32))))) from rfl]
  repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsTo_224_q128_off (base : BitVec 64) (off : Nat) (bs : List (BitVec 8))
    (hbs : bs.length = 224) :
    ptsTo (base + BitVec.ofNat 64 off) .full bs =
      q128Pts14 base off (fun i => qChunk bs i.val) := by
  have h := ptsTo_eq_ptsToQ (base + BitVec.ofNat 64 off) bs 14 (by decide) hbs
  dsimp only [ptsToQ, q128Pts14] at h ⊢
  simp only [sepConj_emp, BitVec.add_assoc, ← BitVec.ofNat_add] at h
  exact h

private theorem ptsTo_224_exists_q128 (base : BitVec 64) (off : Nat) (bs : List (BitVec 8))
    (hbs : bs.length = 224) :
    ptsTo (base + BitVec.ofNat 64 off) .full bs ⊢
      ∃ₛ qs : Fin 14 → BitVec 128,
        ⌜∀ (b : BitVec 64) (o : Nat), q128Pts14 b o qs = ptsTo (b + BitVec.ofNat 64 o) .full bs⌝ ∗
        q128Pts14 base off qs := by
  refine Entails.trans (Entails.of_eq (ptsTo_224_q128_off base off bs hbs)) ?_
  refine Entails.trans (pure_sepConj_intro_left (fun b o => (ptsTo_224_q128_off b o bs hbs).symm) Entails.rfl) ?_
  exact sepExists_intro
    (fun qs : Fin 14 → BitVec 128 =>
      ⌜∀ (b : BitVec 64) (o : Nat), q128Pts14 b o qs = ptsTo (b + BitVec.ofNat 64 o) .full bs⌝ ∗
      q128Pts14 base off qs)
    (fun i : Fin 14 => qChunk bs i.val)

private theorem q128Pts14_to_uninit (base : BitVec 64) (off : Nat) (qs : Fin 14 → BitVec 128)
    (raw : List (BitVec 8)) (hrawLen : raw.length = 224)
    (hqs : q128Pts14 base off qs = ptsTo (base + BitVec.ofNat 64 off) .full raw) :
    q128Pts14 base off qs ⊢ |==> ptsToUninit (base + BitVec.ofNat 64 off) 224 := by
  rw [hqs, ← hrawLen]
  exact ptsTo_uninit_of_full (base + BitVec.ofNat 64 off) raw

private theorem top_v1_canon_peel {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx .canon heap block}
    {bs cur rest : List (BitVec 8)} {physAvail slotsAvail curPhys curSlots : Nat}
    {curM : PqRatchetState} {wt : WireType}
    (hne : cur ≠ []) (hdk : decodeKey cur = .ok ((3#32, wt), rest))
    (hb : TopLoopBudgetU d bs physAvail slotsAvail curM cur curPhys curSlots) :
    curM.inner = none ∧
    ∃ totP totS subP subS rp rs v' rest',
      mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon bs.length () default bs 0 100 =
        some ((), totP, totS) ∧
      mergeMsgCanon V1State.mergeField v1StateStepCanon wt () default rest 100 =
        some ((), subP, subS) ∧
      mergeMessage V1State.mergeField wt default rest 100 = .ok (v', rest') ∧
      mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon rest'.length ()
          { curM with inner := some (.v1 v') } rest' 0 100 = some ((), rp, rs) ∧
      totP ≤ physAvail ∧ totS ≤ slotsAvail ∧
      physAvail - totP + (subP + rp) ≤ curPhys ∧ slotsAvail - totS + (subS + rs) ≤ curSlots := by
  obtain ⟨totP, totS, cp, cs, rp, rs, nextM, rest', htot, hsc, hmf, hnext, htP, htS, hcp, hcs⟩ :=
    topLoopBudgetU_step_peel hne hdk hb
  unfold pqRatchetStepCanon at hsc
  simp only [show (3#32 == 1#32) = false from rfl, show (3#32 == 2#32) = false from rfl,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and] at hsc
  rcases hin : curM.inner with _ | inn
  · simp only [hin, Option.isNone_none, ↓reduceIte] at hsc
    rcases hmc : mergeMsgCanon V1State.mergeField v1StateStepCanon wt () default rest 100 with
      _ | ⟨u, sp, ss⟩
    · simp [hmc] at hsc
    · cases u; simp only [hmc, Option.some.injEq, Prod.mk.injEq] at hsc
      rcases hsc with ⟨_, rfl, rfl⟩
      simp only [PqRatchetState.mergeField, show (3#32 == 1#32) = false from rfl,
        show (3#32 == 2#32) = false from rfl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        PqRatchetState.Inner.merge, hin, Bind.bind, Except.bind] at hmf
      rcases hmv : mergeMessage V1State.mergeField wt default rest 100 with _ | ⟨v', r'⟩
      · simp [hmv] at hmf
      · simp only [hmv, Except.ok.injEq, Prod.mk.injEq] at hmf
        rcases hmf with ⟨rfl, rfl⟩
        exact ⟨rfl, totP, totS, sp, ss, rp, rs, v', r', htot, rfl, rfl, hnext, htP, htS, hcp, hcs⟩
  · simp [hin] at hsc

private def VersionNegotiationFlexOwn (fr : Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (vn : VersionNegotiationPB) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜p.toNat + 0x30 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
    MaybeZeroCapByteVecOwn fr block p vn.authKey ∗
    OptChainParamsPBOwn (p + 0x18#64) .full vn.chainParams ∗
    ptsToU32 (p + 0x24#64) .full vn.direction ∗
    ptsToU32 (p + 0x28#64) .full vn.minVersion ∗
    ptsTo (p + 0x2c#64) .full pad

private theorem vnFlexOwn_false (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (vn : VersionNegotiationPB) :
    VersionNegotiationFlexOwn false block p vn = VersionNegotiationPBOwn block p .full vn := rfl

private theorem vnFlexOwn_to_vnOwn (fr : Bool) (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (vn : VersionNegotiationPB) :
    VersionNegotiationFlexOwn fr block p vn ⊢ VersionNegotiationPBOwn block p .full vn := by
  unfold VersionNegotiationFlexOwn VersionNegotiationPBOwn
  refine sepExists_elim fun pad => Entails.trans ?_ (sepExists_intro _ pad)
  exact pure_sepConj_elim_left fun hp => pure_sepConj_intro_left hp
    (sepConj_mono_left _ (maybeZeroCapByteVec_to_spqrByteVecOwn fr block p vn.authKey))

private theorem top_step_budget_bounds {topC subC E bsLen curLen restLen avail curB : Nat}
    (hsub_le : subC ≤ topC) (hr_lt : restLen < curLen) (hc_le : curLen ≤ bsLen)
    (htop : topC * bsLen + 6 * E ≤ avail) (hcur : avail - topC * (bsLen - curLen) ≤ curB) :
    (subC * restLen + 4 * E ≤ curB) ∧
    (∀ pa', curB - (subC * restLen + 4 * E) ≤ pa' → avail - (topC * bsLen + 6 * E) ≤ pa') ∧
    (∀ restLen' pa', restLen' ≤ restLen → curB - subC * (restLen - restLen') ≤ pa' →
      avail - topC * (bsLen - restLen') ≤ pa') := by
  have hsplit_bs : topC * bsLen = topC * (bsLen - curLen) + topC * curLen := by
    conv_lhs => rw [show bsLen = (bsLen - curLen) + curLen by pm_omega, Nat.mul_add]
  have hsub_rest : subC * restLen ≤ topC * curLen :=
    Nat.le_trans (Nat.mul_le_mul_left subC (by pm_omega)) (Nat.mul_le_mul_right curLen hsub_le)
  refine ⟨by pm_omega, fun _ _ => by pm_omega, fun restLen' _ hle' _ => ?_⟩
  have hsplit' : topC * (bsLen - restLen') = topC * (bsLen - curLen) + topC * (curLen - restLen') := by
    conv_lhs => rw [show bsLen - restLen' = (bsLen - curLen) + (curLen - restLen') by pm_omega, Nat.mul_add]
  have hsub' : subC * (restLen - restLen') ≤ topC * (curLen - restLen') :=
    Nat.le_trans (Nat.mul_le_mul_left subC (by pm_omega)) (Nat.mul_le_mul_right (curLen - restLen') hsub_le)
  pm_omega

private theorem loopBudget_err4 {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {C E pa : Nat} {m0 curM : M} {bs0 cur : List (BitVec 8)} {limit depth depth' curPhys : Nat}
    (hnone : mergeLoopBin mf (cur.length - limit) curM cur limit depth' = none)
    (hb : LoopBudget mf C E 3 pa m0 bs0 depth curM cur limit depth' curPhys) :
    4 * E ≤ curPhys ∧ pa - mergePhysNeed mf C E 3 .lengthDelimited m0 bs0 depth ≤ curPhys - 4 * E := by
  unfold LoopBudget at hb; rw [hnone] at hb; dsimp only at hb; exact ⟨by pm_omega, by pm_omega⟩

private theorem top_vn_canon_peel {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx .canon heap block}
    {bs cur rest : List (BitVec 8)} {physAvail slotsAvail curPhys curSlots : Nat}
    {curM : PqRatchetState} {wt : WireType}
    (hne : cur ≠ []) (hdk : decodeKey cur = .ok ((1#32, wt), rest))
    (hb : TopLoopBudgetU d bs physAvail slotsAvail curM cur curPhys curSlots) :
    curM.versionNegotiation = none ∧
    ∃ totP totS subP subS rp rs finF vn' rest',
      mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon bs.length () default bs 0 100 =
        some ((), totP, totS) ∧
      mergeMsgCanon VersionNegotiationPB.mergeField vnStepCanon wt true default rest 100 =
        some (finF, subP, subS) ∧
      mergeMessage VersionNegotiationPB.mergeField wt default rest 100 = .ok (vn', rest') ∧
      mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon rest'.length ()
          { curM with versionNegotiation := some vn' } rest' 0 100 = some ((), rp, rs) ∧
      totP ≤ physAvail ∧ totS ≤ slotsAvail ∧
      physAvail - totP + (subP + rp) ≤ curPhys ∧ slotsAvail - totS + (subS + rs) ≤ curSlots := by
  obtain ⟨totP, totS, cp, cs, rp, rs, nextM, rest', htot, hsc, hmf, hnext, htP, htS, hcp, hcs⟩ :=
    topLoopBudgetU_step_peel hne hdk hb
  unfold pqRatchetStepCanon at hsc; simp only [beq_self_eq_true, Bool.true_and] at hsc
  rcases hvn : curM.versionNegotiation with _ | vn
  · simp only [hvn, Option.isNone_none, ↓reduceIte] at hsc
    rcases hmc : mergeMsgCanon VersionNegotiationPB.mergeField vnStepCanon wt true default rest 100 with
      _ | ⟨finF, sp, ss⟩
    · simp [hmc] at hsc
    · simp only [hmc, Option.some.injEq, Prod.mk.injEq] at hsc; rcases hsc with ⟨_, rfl, rfl⟩
      simp only [PqRatchetState.mergeField, beq_self_eq_true, ↓reduceIte, hvn,
        mergeOptMessage, Option.getD_none, Bind.bind, Except.bind] at hmf
      rcases hmm : mergeMessage VersionNegotiationPB.mergeField wt default rest 100 with _ | ⟨vn', r'⟩
      · simp [hmm] at hmf
      · simp only [hmm, Except.ok.injEq, Prod.mk.injEq] at hmf; rcases hmf with ⟨rfl, rfl⟩
        exact ⟨rfl, totP, totS, sp, ss, rp, rs, finF, vn', r', htot, rfl, rfl, hnext, htP, htS, hcp, hcs⟩
  · simp [hvn] at hsc

private theorem top_vn_exit_u {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs cur rest rest' : List (BitVec 8)} {physAvail slotsAvail curPhys curSlots pa' sa' : Nat}
    {curM : PqRatchetState} {vn' : VersionNegotiationPB}
    (hne : cur ≠ []) (hdk : decodeKey cur = .ok ((1#32, .lengthDelimited), rest))
    (hrest_lt : rest.length < cur.length) (hcur_le : cur.length ≤ bs.length) (hle' : rest'.length ≤ rest.length)
    (hmm : mergeMessage VersionNegotiationPB.mergeField .lengthDelimited
      (curM.versionNegotiation.getD default) rest 100 = .ok (vn', rest'))
    (hb : TopLoopBudgetU d bs physAvail slotsAvail curM cur curPhys curSlots)
    (hpa_sub : curPhys - msgPhysNeedU mode VersionNegotiationPB.mergeField vnStepCanon
      d.codec.stepPhys d.codec.errPhys 3 .lengthDelimited (mode == .canon)
      (curM.versionNegotiation.getD default) rest 100 ≤ pa')
    (hsa_sub : curSlots - msgSlotsNeedU mode VersionNegotiationPB.mergeField vnStepCanon
      d.codec.stepSlots d.codec.errSlots 3 .lengthDelimited (mode == .canon)
      (curM.versionNegotiation.getD default) rest 100 ≤ sa') :
    TopLoopBudgetU d bs physAvail slotsAvail { curM with versionNegotiation := some vn' } rest' pa' sa' := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
    dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed] at hpa_sub hsa_sub
    rw [hmm] at hpa_sub hsa_sub; dsimp only at hpa_sub hsa_sub
    have ⟨_, _, hp_ok_b⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
    have ⟨_, _, hs_ok_b⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
    exact ⟨hp_need, hs_need, hp_ok_b rest'.length pa' hle' hpa_sub, hs_ok_b rest'.length sa' hle' hsa_sub⟩
  | canon =>
    obtain ⟨hvn0, totP, totS, subP, subS, rp, rs, _, _, _, htot, hmc, hmm1, hnext, htP, htS, hcp, hcs⟩ :=
      top_vn_canon_peel hne hdk hb
    rw [hvn0, Option.getD_none] at hmm hpa_sub hsa_sub
    rw [hmm] at hmm1; simp only [Except.ok.injEq, Prod.mk.injEq] at hmm1; rcases hmm1 with ⟨rfl, rfl⟩
    dsimp only [msgPhysNeedU, msgSlotsNeedU] at hpa_sub hsa_sub
    rw [show (BudgetMode.canon == BudgetMode.canon) = true from rfl, hmc] at hpa_sub hsa_sub
    dsimp only at hpa_sub hsa_sub
    exact ⟨totP, totS, rp, rs, htot, hnext, htP, htS, by pm_omega, by pm_omega⟩

private theorem takeExact_err_of_lt :
    ∀ (n : Nat) (bs : List (BitVec 8)), bs.length < n →
      CryptoVerification.LibsignalSpqrV1.Proto.takeExact n bs = .error .bufferUnderflow
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, [], _ => rfl
  | n + 1, _ :: tl, h => by
    rw [CryptoVerification.LibsignalSpqrV1.Proto.takeExact,
      takeExact_err_of_lt n tl (Nat.lt_of_succ_lt_succ h)]; rfl

/-! ## 2. Tag 3 (`V1State::merge`, `B21..B24, B27..B28, B121`) -/

private abbrev DsWp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    {tailPost : List Val → SepProp} (bid : Nat) (args : List Val) : SepProp :=
  wpBlock onExit (dsCfg pl deps.calleeStackU) spqrDecodeStateIR ab
    (dsPost heap block vecHdrPtr sretPtr dq bs physAvail slotsAvail
      (deps.physNeedU bs) (deps.slotsNeedU bs) ab)
    bid args tailPost

private abbrev VnLivePre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (_deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (ab : AllocaId → BitVec 64) (VecShell : SepProp)
    (curM : PqRatchetState) (fr : Bool) (vnCur : VersionNegotiationPB)
    (curIn : List (BitVec 8)) (paIn saIn : Nat) : SepProp :=
  ctx ∗ ptsToUninit (ab 0) 0x150 ∗
    ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs curIn ∗
    ptsTo dataPtr dq bs ∗ VecShell ∗
    VersionNegotiationFlexOwn fr block (ab 0 + 0x160#64) vnCur ∗
    OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
    OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
    ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗ ptsToUninit sretPtr 0x160 ∗ heap paIn saIn

section Tag3AndVN

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
  (vecHdrPtr sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
  (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) (VecShell : SepProp)
  {tailPost : List Val → SepProp}

private theorem bud_v1_err1 {avail S bsLen curLen C restLen E e1 cur pa1 pa2 : Nat}
    (he : e1 ≤ E)
    (hsum : S * (bsLen - curLen) + C * restLen ≤ S * bsLen)
    (hneed : S * bsLen + 6 * E ≤ avail)
    (hcur : avail - S * (bsLen - curLen) ≤ cur)
    (hpa1 : cur - (C * restLen + (4 + 1) * E) ≤ pa1)
    (hpa2 : pa1 ≤ pa2) :
    e1 ≤ pa2 ∧ avail - (S * bsLen + 6 * E) ≤ pa2 - e1 := by omega

private theorem wp_ds_27 (fuel : Nat)
    (hB2 : DsB2Cont deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      dataPtr VecShell fuel)
    (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
    (hbs_ne : bs ≠ []) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (curM : PqRatchetState) (v0 : V1State) (cur rest : List (BitVec 8)) (wt : WireType)
    (curPhys curSlots : Nat) (v8 : BitVec 128)
    (hlin : mode = .linear) (hinner : curM.inner = some (.v1 v0))
    (hrest_fuel : rest.length ≤ fuel) (hrest_lt : rest.length < cur.length)
    (hcur_le : cur.length ≤ bs.length)
    (hrest_bs : rest.length ≤ bs.length) (hdata_b : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hrest_drop : rest = bs.drop (bs.length - rest.length))
    (hvec_cur : pqMaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hlinks_cur : pqChainLinksLen curM + cur.length ≤ deps.maxEpochCap)
    (hv8 : v8.truncate 64 = 1#64)
    (hdk_top : decodeKey cur = .ok ((3#32, wt), rest))
    (hbud_top : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
    (hloop_top : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT) :
    let curDataPtr := dataPtr + BitVec.ofNat 64 (bs.length - rest.length)
    (ctx ∗
     ptsToUninit (ab 0) 0x150 ∗
     ProstBufCursorOwn (ab 1) (ab 0 + 0x150#64) curDataPtr rest ∗
     ptsTo curDataPtr dq rest ∗
     ptsTo dataPtr dq (bs.take (bs.length - rest.length)) ∗
     VecShell ∗
     OptVersionNegotiationPBOwn block (ab 0 + 0x160#64) .full curM.versionNegotiation ∗
     OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
     V1StatePBOwn block (ab 0 + 0x1e0#64) .full v0 ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
     ptsToUninit sretPtr 0x160 ∗
     heap curPhys curSlots) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      27 [.i64 (wt.toU32.setWidth 64), .i64 0x8000000000000006#64, .i64 sretPtr,
          .i64 nicheMinus2Word, .i64 8#64, .i64 1#64, .v128 v8, .i64 vecNoneNicheWord] := by
  subst hlin
  intro curDataPtr
  have ⟨hab0, _, hab1, _⟩ := ds_alloca_bounds hab
  have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by pm_omega)
  have hrest_max : rest.length ≤ deps.codec.maxWireLen := by pm_omega
  have hmax_lt := deps.codec.h_maxWireLen_lt
  have hbs_lt : bs.length < 2 ^ 64 := Nat.lt_trans (Nat.lt_of_le_of_lt hbs_max hmax_lt) (by decide)
  have hrest_lt62 : rest.length < 2 ^ 62 := Nat.lt_of_le_of_lt hrest_max hmax_lt
  have hstk := deps.calleeStackU_bounds
  have hchk_v1 := ds_chk_mergeV1 pl deps.calleeStackU deps.v1MergeStack hstk.2.2.2.2.2.1
  have hsym_v1 := ds_symAddr_11 pl deps.calleeStackU
  have hstep_p : deps.codec.stepPhys ≤ deps.topStepPhys := Nat.le_add_right _ _
  have hstep_s : deps.codec.stepSlots ≤ deps.topStepSlots := Nat.le_add_right _ _
  have hwt_tr : (wt.toU32.setWidth 64).truncate 8 = wt.toU32.truncate 8 := by cases wt <;> rfl
  have hpqb : (ab 0 + 0x160#64).toNat + 0x160 ≤ 2 ^ 64 := add_bnd_v2 (p := ab 0) (off := 0x160) (sz := 0x160) (by pm_omega)
  have h190_addr : (ab 0 + 0x160#64) + 0x30#64 = ab 0 + 0x190#64 := by fast_bv
  have h1e0_addr : (ab 0 + 0x160#64) + 0x80#64 = ab 0 + 0x1e0#64 := by fast_bv
  have hv0_vec : v1MaxVecLen v0 + rest.length ≤ deps.codec.maxVecCap := by
    dsimp only [pqMaxVecLen] at hvec_cur; rw [hinner] at hvec_cur; dsimp only at hvec_cur; pm_omega
  rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
  dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU] at hp_need hs_need
  have hsum_p : deps.topStepPhys * (bs.length - cur.length) + deps.codec.stepPhys * rest.length ≤ deps.topStepPhys * bs.length := by
    have := Nat.mul_le_mul_right rest.length hstep_p
    have h2 : deps.topStepPhys * (bs.length - cur.length) + deps.topStepPhys * rest.length ≤ deps.topStepPhys * bs.length := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by pm_omega)
    pm_omega
  have hsum_s : deps.topStepSlots * (bs.length - cur.length) + deps.codec.stepSlots * rest.length ≤ deps.topStepSlots * bs.length := by
    have := Nat.mul_le_mul_right rest.length hstep_s
    have h2 : deps.topStepSlots * (bs.length - cur.length) + deps.topStepSlots * rest.length ≤ deps.topStepSlots * bs.length := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by pm_omega)
    pm_omega
  have ⟨_, _, hp_b⟩ := top_step_budget_bounds hstep_p hrest_lt hcur_le hp_need hp_cur
  have ⟨_, _, hs_b⟩ := top_step_budget_bounds hstep_s hrest_lt hcur_le hs_need hs_cur
  have hp_v1 : msgPhysNeedU .linear V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4
      wt () v0 rest 100 ≤ curPhys := by
    dsimp only [msgPhysNeedU]
    exact Nat.le_trans (mergePhysNeed_le_linear _ _ _ _ _ _ _ _) (by pm_omega)
  have hs_v1 : msgSlotsNeedU .linear V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4
      wt () v0 rest 100 ≤ curSlots := by
    dsimp only [msgSlotsNeedU, mergeSlotsNeed]
    exact Nat.le_trans (mergePhysNeed_le_linear _ _ _ _ _ _ _ _) (by pm_omega)
  have hv1_spec := fnSpecAt_atom_add_zero (fnSpecAt_prostMessageMerge
    (deps.merge_v1_ok wt (ab 0 + 0x1e0#64) (ab 1) (ab 0 + 0x150#64)
      curDataPtr dq v0 rest curPhys curSlots hrest_max hv0_vec (fun h => nomatch h)))
  rw [← hsym_v1] at hv1_spec
  iStart as [#hctx hu150 hbuf hrest_p htake hvs hvn hch hv0_own hu2c0 hsret hh]
  iDestruct (hv1_spec) with [#hctx] as #hv1c
  wp_steps
  wp_call (prostMessageMergeV2Spec V1StatePBOwn V1StatePBOwn V1State.mergeField heap block
    wt 100 4 (ab 0 + 0x1e0#64) (ab 1) (ab 0 + 0x150#64) curDataPtr dq v0 rest
    curPhys curSlots
    (msgPhysNeedU .linear V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4 wt () v0 rest 100)
    (msgSlotsNeedU .linear V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4 wt () v0 rest 100)
    deps.v1MergeStack)
  dsimp only [prostMessageMergeV2Spec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hv0_own hbuf hrest_p hh]
  · iSplit
    · exact ⟨hwt_tr, rfl, rfl, by decide, hrest_lt62, hp_v1, hs_v1⟩
    · iFrame!
  · iIntros %retB hpostB
    rcases hmv : mergeMessage V1State.mergeField wt v0 rest 100 with e | ⟨v', rest'⟩
    · -- Case B `.error e` -> `B28 -> B146`
      dsimp only
      iDestruct hpostB as ⟨%vErr, %pa1, %sa1, %hpErr, hvErr, h1_p, hu150_16, hrest_p', hErrObj, hh1⟩
      rcases hpErr with ⟨hpa1, hsa1⟩
      have herr_b := deps.codec.errPhys_bounds.1; have herr_s := deps.codec.errSlots_bounds.1
      iDestruct (err_ptr_ne_zero (block := block) (errPtr := retB) (k := 4)) with [hErrObj] as [%hretB_ne hErrObj]
      wp_steps
      wp_branch hcbz
      · exfalso; exact hretB_ne (by simpa using hcbz)
      · wp_block; dsimp only [spqrDecodeState_ir_28]; wp_jump
        iMod (ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)) with [h1_p] as ha1
        iDestruct (prostSubCursorOwn_rejoin_ptsTo dataPtr dq bs rest hrest_bs hdata_b hrest_drop)
          with [hrest_p' htake] as hdata'
        iDestruct (hreclose_vec) with [hdata' hvs] as hvec
        have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) = ptsToUninit (ab 0) 0x160 :=
          (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
        have hmf_err : PqRatchetState.mergeField curM 3#32 wt rest RECURSION_LIMIT = .error e := by
          simp only [PqRatchetState.mergeField, RECURSION_LIMIT,
            show (3#32 == 1#32) = false from rfl, show (3#32 == 2#32) = false from rfl,
            Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, PqRatchetState.Inner.merge, hinner, hmv, Bind.bind, Except.bind]
        have hdec := spqrDecodeState_err_of_loopBin hbs_ne
          (hloop_top.trans (topLoopBin_err_of_field hcur_ne hdk_top hmf_err))
        dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed] at hpa1 hsa1
        rw [hmv] at hpa1 hsa1; dsimp only at hpa1 hsa1
        have ⟨hp1, hpa_rem⟩ := bud_v1_err1 herr_b hsum_p hp_need hp_cur hpa1 (Nat.le_refl _)
        have ⟨hs1, hsa_rem⟩ := bud_v1_err1 herr_s hsum_s hs_need hs_cur hsa1 (Nat.le_refl _)
        iApply (wp_ds_146 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
          { curM with inner := some (.v1 vErr) } retB 4 pa1 sa1 rfl (by decide)
          hdec hab hsret_b hp1 hs1 hpa_rem hsa_rem)
        rw [← hu160_m]
        iFrame!
        dsimp only [PqRatchetStatePBOwn, OptPqRatchetInnerPBOwn]
        iSplit
        · exact hpqb
        · rw [h190_addr, h1e0_addr]; iFrame!
    · -- Case B `.ok (v', rest')` -> `B122`
      dsimp only
      iDestruct hpostB as ⟨%pa1, %sa1, %hpOk, hv', hbuf', hrest_p', hh1⟩
      rcases hpOk with ⟨hretB_0, hpa1, hsa1⟩
      obtain ⟨hrest'_lt, hrest'_drop⟩ := mergeMessage_suffix hmv
      have hmf_ok : PqRatchetState.mergeField curM 3#32 wt rest RECURSION_LIMIT =
          .ok ({ curM with inner := some (.v1 v') }, rest') := by
        simp only [PqRatchetState.mergeField, RECURSION_LIMIT,
          show (3#32 == 1#32) = false from rfl, show (3#32 == 2#32) = false from rfl,
          Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, PqRatchetState.Inner.merge, hinner, hmv, Bind.bind, Except.bind]
      wp_steps
      wp_branch hcbz
      · iDestruct (prostSubCursorOwn_advance (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest rest'
          hrest_bs hdata_b hrest_drop (Nat.le_of_lt hrest'_lt) hrest'_drop)
          with [hbuf' hrest_p' htake] as [hcur' hdata']
        dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed] at hpa1 hsa1
        rw [hmv] at hpa1 hsa1; dsimp only at hpa1 hsa1
        have hbud_next : TopLoopBudgetU deps bs physAvail slotsAvail
            { curM with inner := some (.v1 v') } rest' pa1 sa1 :=
          ⟨hp_need, hs_need, hp_b rest'.length pa1 (Nat.le_of_lt hrest'_lt) hpa1,
           hs_b rest'.length sa1 (Nat.le_of_lt hrest'_lt) hsa1⟩
        have hvec_next : pqMaxVecLen { curM with inner := some (.v1 v') } + rest'.length ≤ deps.codec.maxVecCap := by
          have hmv_b := LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec.merge_v1_vec_le hmv
          dsimp only [pqMaxVecLen] at hvec_cur ⊢
          rw [hinner] at hvec_cur; dsimp only at hvec_cur; pm_omega
        have hlinks_next : pqChainLinksLen { curM with inner := some (.v1 v') } + rest'.length ≤ deps.maxEpochCap := by
          dsimp only [pqChainLinksLen] at hlinks_cur ⊢; pm_omega
        have hrest'_bs_drop : rest' = bs.drop (bs.length - rest'.length) := by
          have h1 := congrArg (fun l => l.drop (rest.length - rest'.length)) hrest_drop
          rw [List.drop_drop] at h1
          conv_lhs => rw [hrest'_drop, h1]
          congr 1; pm_omega
        iApply (wp_ds_122 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab dataPtr VecShell fuel
          hB2 hreclose_vec hab hbs_ne hbs_lt hsret_b { curM with inner := some (.v1 v') } rest' pa1 sa1 _
          (by pm_omega) (by pm_omega) hrest'_bs_drop hvec_next hlinks_next (v8_after_call hv8) hbud_next
          (hloop_top.trans (topLoopBin_step_ok hcur_ne hdk_top hmf_ok)))
        iFrame!
        dsimp only [PqRatchetStatePBOwn, OptPqRatchetInnerPBOwn]
        iSplit
        · exact hpqb
        · rw [h190_addr, h1e0_addr]; iFrame!
      · exfalso; simp [hretB_0] at hcbz

private theorem wp_ds_121 (fuel : Nat)
    (hB2 : DsB2Cont deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      dataPtr VecShell fuel)
    (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
    (hbs_ne : bs ≠ []) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (curM : PqRatchetState) (cur rest rest' : List (BitVec 8)) (wt : WireType)
    (v' : V1State) (curPhys curSlots pa1 sa1 : Nat) (v8' : BitVec 128)
    (raw' : List (BitVec 8)) (Hv' : SepProp) (qs : Fin 14 → BitVec 128) (inTail : List (BitVec 8))
    (hinner : curM.inner = none) (hmv : mergeMessage V1State.mergeField wt default rest 100 = .ok (v', rest'))
    (hrest_fuel : rest.length ≤ fuel) (hrest_lt : rest.length < cur.length)
    (hcur_le : cur.length ≤ bs.length)
    (hrest_bs : rest.length ≤ bs.length) (hdata_b : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hrest_drop : rest = bs.drop (bs.length - rest.length))
    (hvec_cur : pqMaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hlinks_cur : pqChainLinksLen curM + cur.length ≤ deps.maxEpochCap)
    (hv8' : v8'.truncate 64 = 1#64)
    (hdk_top : decodeKey cur = .ok ((3#32, wt), rest))
    (hbud_top : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
    (hloop_top : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT)
    (hpa1 : curPhys - msgPhysNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4 wt () default rest 100 ≤ pa1)
    (hsa1 : curSlots - msgSlotsNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4 wt () default rest 100 ≤ sa1)
    (hrawLen : raw'.length = 224)
    (hrawRb : ∀ p : BitVec 64, p.toNat + 224 ≤ 2 ^ 64 → (ptsTo p .full raw' ∗ Hv') ⊢ V1StatePBOwn block p .full v')
    (hqs_eq : ∀ (b : BitVec 64) (o : Nat), q128Pts14 b o qs = ptsTo (b + BitVec.ofNat 64 o) .full raw')
    (hinTail_len : inTail.length = 216) :
    let curDataPtr := dataPtr + BitVec.ofNat 64 (bs.length - rest.length)
    (ctx ∗
     ptsToUninit (ab 0) 0x150 ∗
     ProstBufCursorOwn (ab 1) (ab 0 + 0x150#64) (curDataPtr + BitVec.ofNat 64 (rest.length - rest'.length)) rest' ∗
     ptsTo curDataPtr dq rest ∗
     ptsTo dataPtr dq (bs.take (bs.length - rest.length)) ∗
     VecShell ∗
     OptVersionNegotiationPBOwn block (ab 0 + 0x160#64) .full curM.versionNegotiation ∗
     OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
     ptsTo (ab 0 + 0x1e0#64) .full (leBytes64 nicheMinus3Word) ∗
     ptsTo ((ab 0 + 0x1e0#64) + 8#64) .full inTail ∗
     ptsToUninit (ab 0 + 0x2c0#64) 224 ∗
     ptsTo (ab 0 + 0x3a0#64) .full (leBytes64 (ab 0 + 480#64)) ∗
     ptsToUninit (ab 0 + 0x3a8#64) 0x80 ∗
     q128Pts14 (ab 0) 1064 qs ∗
     ptsToUninit (ab 0 + 0x508#64) 8 ∗
     Hv' ∗
     ptsToUninit sretPtr 0x160 ∗
     heap pa1 sa1) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      121 [.i64 0#64, .i64 0x8000000000000006#64, .i64 sretPtr, .i64 nicheMinus2Word,
           .i64 8#64, .i64 1#64, .v128 v8', .i64 vecNoneNicheWord] := by
  intro curDataPtr
  have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
  have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by pm_omega)
  have hbs_lt : bs.length < 2 ^ 64 := Nat.lt_trans (Nat.lt_of_le_of_lt hbs_max deps.codec.h_maxWireLen_lt) (by decide)
  have hstep_p : deps.codec.stepPhys ≤ deps.topStepPhys := by dsimp only [SpqrDecodeStateDepsU.topStepPhys]; pm_omega
  have hstep_s : deps.codec.stepSlots ≤ deps.topStepSlots := by dsimp only [SpqrDecodeStateDepsU.topStepSlots]; pm_omega
  have hpqb : (ab 0 + 0x160#64).toNat + 0x160 ≤ 2 ^ 64 := add_bnd_v2 (p := ab 0) (off := 0x160) (sz := 0x160) (by pm_omega)
  have h190_addr : (ab 0 + 0x160#64) + 0x30#64 = ab 0 + 0x190#64 := by fast_bv
  have h1e0_addr : (ab 0 + 0x160#64) + 0x80#64 = ab 0 + 0x1e0#64 := by fast_bv
  obtain ⟨hrest'_lt, hrest'_drop⟩ := mergeMessage_suffix hmv
  have hmf_ok : PqRatchetState.mergeField curM 3#32 wt rest RECURSION_LIMIT =
      .ok ({ curM with inner := some (.v1 v') }, rest') := by
    simp only [PqRatchetState.mergeField, RECURSION_LIMIT,
      show (3#32 == 1#32) = false from rfl, show (3#32 == 2#32) = false from rfl,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, PqRatchetState.Inner.merge, hinner, hmv, Bind.bind, Except.bind]
  iStart as [#hctx hu150 hbuf' hrest_p' htake hvs hvn hch hin0 hin8 hu_2c0' hu_3a0 hu_3a8 hq_all hu_508 hHv' hsret hh1]
  dsimp only [q128Pts14]
  iDestruct hq_all as [hq0 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq8 hq9 hq10 hq11 hq12 hq13]
  iMod (ptsTo_u64_to_uninit (ab 0 + 0x1e0#64) nicheMinus3Word) with [hin0] as hu_1e0
  iMod (ptsTo_uninit_of_full ((ab 0 + 0x1e0#64) + 8#64) inTail) with [hin8] as hu_1e8
  rw [hinTail_len]
  have hu1e0_m : (ptsToUninit (ab 0 + 0x1e0#64) 8 ∗ ptsToUninit ((ab 0 + 0x1e0#64) + 8#64) 216) =
      ptsToUninit (ab 0 + 0x1e0#64) 224 := (ptsToUninit_split_len (ab 0 + 0x1e0#64) 8 216 (by decide)).symm
  iDestruct (Entails.of_eq hu1e0_m) with [hu_1e0 hu_1e8] as hu_1e0_all
  iDestruct (Entails.of_eq (uninit_224_32_off (ab 0) 0x1e0))
    with [hu_1e0_all] as [he0 he1 he2 he3 he4 he5 he6]
  wp_steps
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  wp_branch hnz
  · exfalso; simp at hnz
  · iDestruct (Entails.of_eq (hqs_eq (ab 0) 1064))
      with [hq0 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq8 hq9 hq10 hq11 hq12 hq13] as h428_raw
    iMod (ptsTo_u64_to_uninit (ab 0 + 0x3a0#64) (ab 0 + 480#64)) with [hu_3a0] as hu_3a0'
    iMod (ptsTo_uninit_of_full (ab 0 + 1064#64) raw') with [h428_raw] as hu_428'
    rw [hrawLen]
    have hu250_m :
        (ptsToUninit (ab 0 + 0x2c0#64) 224 ∗ ptsToUninit (ab 0 + 0x3a0#64) 8 ∗
         ptsToUninit (ab 0 + 0x3a8#64) 0x80 ∗ ptsToUninit (ab 0 + 1064#64) 224 ∗
         ptsToUninit (ab 0 + 0x508#64) 8) = ptsToUninit (ab 0 + 0x2c0#64) 0x250 := by
      rw [show (0x250 : Nat) = 224 + (8 + (0x80 + (224 + 8))) from rfl]
      repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
      simp only [BitVec.add_assoc]; rfl
    iDestruct (prostSubCursorOwn_advance (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest rest'
      hrest_bs hdata_b hrest_drop (Nat.le_of_lt hrest'_lt) hrest'_drop)
      with [hbuf' hrest_p' htake] as [hcur' hdata']
    have hbud_next : TopLoopBudgetU deps bs physAvail slotsAvail
        { curM with inner := some (.v1 v') } rest' pa1 sa1 := by
      cases mode with
      | linear =>
        rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
        dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed] at hpa1 hsa1
        rw [hmv] at hpa1 hsa1; dsimp only at hpa1 hsa1
        have ⟨_, _, hp_b⟩ := top_step_budget_bounds hstep_p hrest_lt hcur_le hp_need hp_cur
        have ⟨_, _, hs_b⟩ := top_step_budget_bounds hstep_s hrest_lt hcur_le hs_need hs_cur
        exact ⟨hp_need, hs_need, hp_b rest'.length pa1 (Nat.le_of_lt hrest'_lt) hpa1,
          hs_b rest'.length sa1 (Nat.le_of_lt hrest'_lt) hsa1⟩
      | canon =>
        obtain ⟨_, totP, totS, subP, subS, rp, rs, v1', r1', htot, hmc, hmv1, hnext, htP, htS, hcp, hcs⟩ :=
          top_v1_canon_peel hcur_ne hdk_top hbud_top
        rw [hmv] at hmv1; simp only [Except.ok.injEq, Prod.mk.injEq] at hmv1; rcases hmv1 with ⟨rfl, rfl⟩
        dsimp only [msgPhysNeedU, msgSlotsNeedU] at hpa1 hsa1
        rw [hmc] at hpa1 hsa1; dsimp only at hpa1 hsa1
        exact ⟨totP, totS, rp, rs, htot, hnext, htP, htS, by pm_omega, by pm_omega⟩
    have hvec_next : pqMaxVecLen { curM with inner := some (.v1 v') } + rest'.length ≤ deps.codec.maxVecCap := by
      have hmv_b := LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec.merge_v1_vec_le hmv
      have hdef0 : v1MaxVecLen default = 0 := rfl
      rw [hdef0, Nat.zero_add] at hmv_b
      dsimp only [pqMaxVecLen] at hvec_cur ⊢
      rw [hinner] at hvec_cur; dsimp only at hvec_cur ⊢; pm_omega
    have hlinks_next : pqChainLinksLen { curM with inner := some (.v1 v') } + rest'.length ≤ deps.maxEpochCap := by
      dsimp only [pqChainLinksLen] at hlinks_cur ⊢; pm_omega
    have hrest'_bs_drop : rest' = bs.drop (bs.length - rest'.length) := by
      have h1 := congrArg (fun l => l.drop (rest.length - rest'.length)) hrest_drop
      rw [List.drop_drop] at h1
      conv_lhs => rw [hrest'_drop, h1]
      congr 1; pm_omega
    iApply (wp_ds_122 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab dataPtr VecShell fuel
      hB2 hreclose_vec hab hbs_ne hbs_lt hsret_b { curM with inner := some (.v1 v') } rest' pa1 sa1 _
      (by pm_omega) (by pm_omega) hrest'_bs_drop hvec_next hlinks_next hv8' hbud_next
      (hloop_top.trans (topLoopBin_step_ok hcur_ne hdk_top hmf_ok)))
    rw [← hu250_m]
    iFrame!
    dsimp only [PqRatchetStatePBOwn, OptPqRatchetInnerPBOwn]
    iSplit
    · exact hpqb
    · rw [h190_addr, h1e0_addr]; iFrame!
      iApply (hrawRb (ab 0 + 0x1e0#64) (add_bnd_v2 (p := ab 0) (off := 0x1e0) (sz := 224) (by pm_omega)))
      iFrame [hHv']
      rw [← hqs_eq (ab 0) 0x1e0]
      dsimp only [q128Pts14]
      iFrame!

omit [SepPersistent ctx] in
private theorem wp_ds_22_tail
    (qs : Fin 14 → BitVec 128) (Frame : SepProp)
    (retA x26 x0 x21 x19 x25 x28 x23 : BitVec 64) (v8 : BitVec 128)
    (hv8 : v8.truncate 64 = 1#64)
    (h121 : ∀ v8' : BitVec 128, v8'.truncate 64 = 1#64 → retA = 0#64 →
      (Frame ∗ q128Pts14 (ab 0) 1064 qs ∗ q128Pts14 (ab 0) 0x2c0 qs ∗
       ptsTo (ab 0 + 0x3a0#64) .full (leBytes64 (ab 0 + 480#64))) ⊢
      DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
        121 [.i64 retA, .i64 x21, .i64 x19, .i64 x26, .i64 x25, .i64 x28, .v128 v8', .i64 x23])
    (h23 : ∀ v8' : BitVec 128, v8'.truncate 64 = 1#64 → retA ≠ 0#64 →
      (Frame ∗ q128Pts14 (ab 0) 1064 qs ∗ q128Pts14 (ab 0) 0x2c0 qs ∗
       ptsTo (ab 0 + 0x3a0#64) .full (leBytes64 (ab 0 + 480#64))) ⊢
      DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
        23 [.i64 retA, .i64 x21, .i64 x19, .i64 x26, .i64 x25, .i64 x28, .v128 v8', .i64 x23]) :
    (Frame ∗ q128Pts14 (ab 0) 1064 qs ∗ ptsToUninit (ab 0 + 0x2c0#64) 224 ∗
     ptsToUninit (ab 0 + 0x3a0#64) 8) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit (dsCfg pl deps.calleeStackU) ab
      (spqrDecodeState_ir_22.ops.drop 5)
      [.i64 retA, .i64 (ab 1), .i64 (ab 0 + 1064#64), .i64 (ab 0 + 1064#64),
       .i64 x23, .v128 v8, .i64 x28, .i64 x25, .i64 x19, .i64 x21, .i64 x0, .i64 x26]
      (fun env' =>
        VDec.V2.wpTermG VDec.V2.arm64V2Arch onExit (dsCfg pl deps.calleeStackU)
          (fun nextBid nextArgs =>
            wpBlock onExit (dsCfg pl deps.calleeStackU) spqrDecodeStateIR ab
              (dsPost heap block vecHdrPtr sretPtr dq bs physAvail slotsAvail
                (deps.physNeedU bs) (deps.slotsNeedU bs) ab)
              nextBid nextArgs tailPost)
          (dsPost heap block vecHdrPtr sretPtr dq bs physAvail slotsAvail
            (deps.physNeedU bs) (deps.slotsNeedU bs) ab)
          spqrDecodeState_ir_22.term env' spqrDecodeStateIR.allocas ab tailPost) := by
  iStart as [hFrame hq_all hu_2c0 hu_3a0]
  dsimp only [q128Pts14]
  iDestruct hq_all as [hq0 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq8 hq9 hq10 hq11 hq12 hq13]
  iDestruct (Entails.of_eq (uninit_224_32_off (ab 0) 0x2c0))
    with [hu_2c0] as [hc0 hc1 hc2 hc3 hc4 hc5 hc6]
  dsimp only [spqrDecodeState_ir_22, List.drop]
  wp_steps
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  wp_branch hcbz
  · iApply (h121 _ (v8_after_call hv8) (by simpa using hcbz))
    dsimp only [q128Pts14]; iFrame!
  · iApply (h23 _ (v8_after_call hv8) (by simpa using hcbz))
    dsimp only [q128Pts14]; iFrame!

/-- Verified V2 proof of Tag 3 (`B21..B24, B27..B28, B121`, `PqRatchetState.mergeField curM 3#32 wt rest 100`). -/
public theorem wp_ds_21 (fuel : Nat)
    (hB2 : DsB2Cont deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      dataPtr VecShell fuel)
    (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
    (hbs_ne : bs ≠ []) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (curM : PqRatchetState) (cur rest : List (BitVec 8)) (wt : WireType)
    (curPhys curSlots : Nat) (v8 : BitVec 128)
    (hrest_fuel : rest.length ≤ fuel) (hrest_lt : rest.length < cur.length)
    (hcur_le : cur.length ≤ bs.length)
    (hvec_cur : pqMaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hlinks_cur : pqChainLinksLen curM + cur.length ≤ deps.maxEpochCap)
    (hv8 : v8.truncate 64 = 1#64)
    (hdk_top : decodeKey cur = .ok ((3#32, wt), rest))
    (hbud_top : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
    (hloop_top : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT) :
    (ctx ∗
     ptsToUninit (ab 0) 0x150 ∗
     ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs rest ∗
     ptsTo dataPtr dq bs ∗ VecShell ∗
     PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full curM ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
     ptsToUninit sretPtr 0x160 ∗
     heap curPhys curSlots) ⊢
    wpBlock onExit (dsCfg pl deps.calleeStackU) spqrDecodeStateIR ab
      (dsPost heap block vecHdrPtr sretPtr dq bs physAvail slotsAvail
        (deps.physNeedU bs) (deps.slotsNeedU bs) ab)
      21 [.i64 (wt.toU32.setWidth 64), .i64 nicheMinus2Word, .i64 0x8000000000000006#64,
          .i64 sretPtr, .i64 8#64, .i64 1#64, .v128 v8, .i64 vecNoneNicheWord] tailPost := by
  have ⟨hab0, _, hab1, _⟩ := ds_alloca_bounds hab
  have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by pm_omega)
  have hrest_max : rest.length ≤ deps.codec.maxWireLen := by pm_omega
  have hbs_lt : bs.length < 2 ^ 64 := Nat.lt_trans (Nat.lt_of_le_of_lt hbs_max deps.codec.h_maxWireLen_lt) (by decide)
  have hrest_lt62 : rest.length < 2 ^ 62 := Nat.lt_of_le_of_lt hrest_max deps.codec.h_maxWireLen_lt
  have hstk := deps.calleeStackU_bounds
  have hchk_v1 := ds_chk_mergeV1 pl deps.calleeStackU deps.v1MergeStack hstk.2.2.2.2.2.1
  have hsym_v1 := ds_symAddr_11 pl deps.calleeStackU
  have hstep_p : deps.codec.stepPhys ≤ deps.topStepPhys := by dsimp only [SpqrDecodeStateDepsU.topStepPhys]; pm_omega
  have hstep_s : deps.codec.stepSlots ≤ deps.topStepSlots := by dsimp only [SpqrDecodeStateDepsU.topStepSlots]; pm_omega
  have hlin_slack : mode = .linear →
      deps.codec.stepPhys * rest.length + 6 * deps.codec.errPhys ≤ curPhys ∧
      deps.codec.stepSlots * rest.length + 6 * deps.codec.errSlots ≤ curSlots ∧
      deps.topStepPhys * (bs.length - cur.length) + deps.codec.stepPhys * rest.length ≤ deps.topStepPhys * bs.length ∧
      deps.topStepSlots * (bs.length - cur.length) + deps.codec.stepSlots * rest.length ≤ deps.topStepSlots * bs.length := by
    intro hm; subst hm
    rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
    dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU] at hp_need hs_need
    have hsp : deps.topStepPhys * (bs.length - cur.length) + deps.codec.stepPhys * rest.length ≤ deps.topStepPhys * bs.length := by
      have := Nat.mul_le_mul_right rest.length hstep_p
      have h2 : deps.topStepPhys * (bs.length - cur.length) + deps.topStepPhys * rest.length ≤ deps.topStepPhys * bs.length := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by pm_omega)
      pm_omega
    have hss : deps.topStepSlots * (bs.length - cur.length) + deps.codec.stepSlots * rest.length ≤ deps.topStepSlots * bs.length := by
      have := Nat.mul_le_mul_right rest.length hstep_s
      have h2 : deps.topStepSlots * (bs.length - cur.length) + deps.topStepSlots * rest.length ≤ deps.topStepSlots * bs.length := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by pm_omega)
      pm_omega
    exact ⟨by pm_omega, by pm_omega, hsp, hss⟩
  have hwt_tr : (wt.toU32.setWidth 64).truncate 8 = wt.toU32.truncate 8 := by cases wt <;> rfl
  iStart as [#hctx hu150 hcur hdata hvs hpq hu2c0 hsret hh]
  have hcur_sp := prostSubCursorOwn_split (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest
  dsimp only at hcur_sp
  iDestruct (hcur_sp) with [hcur hdata] as [%hsplitp hbuf hrest_p htake]
  rcases hsplitp with ⟨hrest_bs, hdata_b, hrest_drop⟩
  let curDataPtr := dataPtr + BitVec.ofNat 64 (bs.length - rest.length)
  dsimp only [PqRatchetStatePBOwn]
  iDestruct hpq as [%hpqb hvn hch hin]
  have h1e0_addr : (ab 0 + 0x160#64) + 0x80#64 = ab 0 + 0x1e0#64 := by fast_bv
  iDestruct (Entails.of_eq (congrArg (fun a => OptPqRatchetInnerPBOwn block a .full curM.inner) h1e0_addr))
    with [hin] as hin
  rcases hinner : curM.inner with _ | ⟨⟨v0⟩⟩
  · -- Case A: `curM.inner = none`
    dsimp only [OptPqRatchetInnerPBOwn, ptsToU64]
    iDestruct hin as ⟨%inTail, %hinp, hin0, hin8⟩
    rcases hinp with ⟨_, hinTail_len⟩
    wp_steps
    wp_branch hne3
    · exfalso; simp only [nicheMinus3Word] at hne3; revert hne3; decide
    · -- B22: initialize default V1State at `ab 0 + 0x428` (`ab 0 + 1064`) and call `merge_v1_ok`
      have hv1_vec : v1MaxVecLen (default : V1State) + rest.length ≤ deps.codec.maxVecCap := by
        change 0 + rest.length ≤ deps.codec.maxVecCap; rw [Nat.zero_add]
        exact Nat.le_trans hrest_max deps.h_maxWire_le_vec
      have ⟨hp_v1, hs_v1, hcan_v1⟩ :
          msgPhysNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4
            wt () default rest 100 ≤ curPhys ∧
          msgSlotsNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4
            wt () default rest 100 ≤ curSlots ∧
          (mode = .canon → (mergeMsgCanon V1State.mergeField v1StateStepCanon wt () default rest 100).isSome = true) := by
        cases mode with
        | linear =>
          have ⟨hp_lin, hs_lin, _, _⟩ := hlin_slack rfl
          dsimp only [msgPhysNeedU, msgSlotsNeedU]
          exact ⟨Nat.le_trans (mergePhysNeed_le_linear _ _ _ _ _ _ _ _) (by pm_omega),
            Nat.le_trans (mergePhysNeed_le_linear _ _ _ _ _ _ _ _) (by pm_omega), fun h => nomatch h⟩
        | canon =>
          obtain ⟨_, _, _, subP, subS, rp, rs, _, _, _, hmc, _, _, _, _, hcp, hcs⟩ :=
            top_v1_canon_peel hcur_ne hdk_top hbud_top
          dsimp only [msgPhysNeedU, msgSlotsNeedU]; rw [hmc]; dsimp only
          exact ⟨by pm_omega, by pm_omega, fun _ => rfl⟩
      have hu2c0_sp : ptsToUninit (ab 0 + 0x2c0#64) 0x250 =
          (ptsToUninit (ab 0 + 0x2c0#64) 224 ∗ ptsToUninit (ab 0 + 0x3a0#64) 8 ∗
           ptsToUninit (ab 0 + 0x3a8#64) 0x80 ∗ ptsToUninit (ab 0 + 0x428#64) 8 ∗
           ptsToUninit (ab 0 + 0x430#64) 216 ∗ ptsToUninit (ab 0 + 0x508#64) 8) := by
        rw [show (0x250 : Nat) = 224 + (8 + (0x80 + (8 + (216 + 8)))) from rfl]
        repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
        simp only [BitVec.add_assoc]; rfl
      iDestruct (Entails.of_eq hu2c0_sp) with [hu2c0] as [hu_2c0 hu_3a0 hu_3a8 hu_428 hu_430 hu_508]
      wp_steps
      iMaterialize hu_430 as ⟨%v1Tail0, %hv1Tail0, hv1_t0⟩
      have hv1_def : (ptsTo (ab 0 + 1064#64) .full (leBytes64 nicheMinus2Word) ∗
          ptsTo (ab 0 + 0x430#64) .full v1Tail0) ⊢ V1StatePBOwn block (ab 0 + 1064#64) .full default := by
        dsimp only [V1StatePBOwn]
        have hdef : (default : V1State).innerState = none := rfl
        rw [hdef]; dsimp only [ptsToU64]
        iStart as [ha hb]; iExists v1Tail0; iSplit
        · exact ⟨add_bnd_v2 (p := ab 0) (off := 1064) (sz := 224) (by pm_omega), hv1Tail0⟩
        · rw [show (ab 0 + 1064#64) + 8#64 = ab 0 + 0x430#64 by fast_bv]; iFrame!
      iDestruct (hv1_def) with [hu_428 hv1_t0] as hv1_slot
      have hv1_spec := fnSpecAt_atom_add_zero (fnSpecAt_prostMessageMerge
        (deps.merge_v1_ok wt (ab 0 + 1064#64) (ab 1) (ab 0 + 0x150#64)
          curDataPtr dq default rest curPhys curSlots hrest_max hv1_vec hcan_v1))
      rw [← hsym_v1] at hv1_spec
      iDestruct (hv1_spec) with [#hctx] as #hv1c
      wp_call (prostMessageMergeV2Spec V1StatePBOwn V1StatePBOwn V1State.mergeField heap block
        wt 100 4 (ab 0 + 1064#64) (ab 1) (ab 0 + 0x150#64) curDataPtr dq default rest
        curPhys curSlots
        (msgPhysNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4 wt () default rest 100)
        (msgSlotsNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4 wt () default rest 100)
        deps.v1MergeStack)
      dsimp only [prostMessageMergeV2Spec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
      iSplitL [hv1_slot hbuf hrest_p hh]
      · iSplit
        · exact ⟨hwt_tr, rfl, rfl, by decide, hrest_lt62, hp_v1, hs_v1⟩
        · iFrame!
      · iIntros %retA hpostA
        iClear hv1c
        rcases hmv : mergeMessage V1State.mergeField wt default rest 100 with e | ⟨v', rest'⟩
        · -- Case A `.error e`
          dsimp only
          iDestruct hpostA as ⟨%vErr, %pa1, %sa1, %hpErr, hvErr, h1_p, hu150_16, hrest_p', hErrObj, hh1⟩
          rcases hpErr with ⟨hpa1, hsa1⟩
          have hlin : mode = .linear := by
            cases mode with
            | linear => rfl
            | canon =>
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmv1, _⟩ := top_v1_canon_peel hcur_ne hdk_top hbud_top
              rw [hmv] at hmv1; cases hmv1
          subst hlin
          have ⟨_, _, hsum_p, hsum_s⟩ := hlin_slack rfl
          rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
          have herr_b := deps.codec.errPhys_bounds.1; have herr_s := deps.codec.errSlots_bounds.1
          iDestruct (err_ptr_ne_zero (block := block) (errPtr := retA) (k := 4)) with [hErrObj] as [%hretA_ne hErrObj]
          iDestruct (relocatable_v1StatePBOwn block vErr (ab 0 + 1064#64)
            (add_bnd_v2 (p := ab 0) (off := 1064) (sz := 224) (by pm_omega)))
            with [hvErr] as ⟨%rawErr, %HvErr, %hrawp, hraw_p, hHvErr⟩
          rcases hrawp with ⟨hrawLen, hrawRb⟩
          iDestruct (ptsTo_224_exists_q128 (ab 0) 1064 rawErr hrawLen)
            with [hraw_p] as ⟨%qs, %hqs_eq, hq_all⟩
          iApply (wp_ds_22_tail deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab qs
            (ctx ∗ ptsToUninit (ab 0) 0x150 ∗ ptsToU64 (ab 1) .full (ab 0 + 0x150#64) ∗
             ptsToUninit (ab 0 + 0x150#64) 16 ∗ ptsTo curDataPtr dq rest ∗
             ptsTo dataPtr dq (bs.take (bs.length - rest.length)) ∗ VecShell ∗
             OptVersionNegotiationPBOwn block (ab 0 + 0x160#64) .full curM.versionNegotiation ∗
             OptChainPBOwn block (ab 0 + BitVec.ofNat 64 (352 + 48)) .full curM.chain ∗
             ptsTo (ab 0 + 0x1e0#64) .full (leBytes64 nicheMinus3Word) ∗
             ptsTo ((ab 0 + 0x1e0#64) + 8#64) .full inTail ∗
             ptsToUninit (ab 0 + 0x3a8#64) 0x80 ∗ ptsToUninit (ab 0 + 0x508#64) 8 ∗
             ProstDecodeErrOwn block retA 4 ∗ HvErr ∗ ptsToUninit sretPtr 0x160 ∗ heap pa1 sa1)
            retA nicheMinus2Word (wt.toU32.setWidth 64) 0x8000000000000006#64 sretPtr 8#64 1#64 vecNoneNicheWord v8 hv8
            (fun _ _ h0 => False.elim (hretA_ne h0))
            (fun _ _ _ => by
              have hdrop_stk : deps.dropInnerStack ≤ deps.calleeStackU := hstk.2.2.2.2.2.2.2.2 rfl
              have hchk_di := ds_chk_dropInner pl deps.calleeStackU deps.dropInnerStack hdrop_stk
              have hsym_di := ds_symAddr_5 pl deps.calleeStackU
              have hdi_spec := fnSpecAt_atom_add_zero (fnSpecAt_dropGlue
                (deps.drop_opt_inner_ok rfl (ab 0 + 0x2c0#64) vErr pa1 sa1))
              rw [← hsym_di] at hdi_spec
              iStart as [[#hctx hu150 h1_p hu150_16 hrest_p' htake hvs hvn hch hin0 hin8 hu_3a8 hu_508 hErrObj hHvErr hsret hh1]
                hq_all h2c0_all hu_3a0]
              iDestruct (hdi_spec) with [#hctx] as #hdi
              iDestruct (Entails.of_eq (hqs_eq (ab 0) 0x2c0)) with [h2c0_all] as h2c0_raw
              iDestruct (hrawRb (ab 0 + 0x2c0#64) (add_bnd_v2 (p := ab 0) (off := 0x2c0) (sz := 224) (by pm_omega)))
                with [h2c0_raw hHvErr] as hvErr_2c0
              wp_steps
              wp_call (dropGlueV2Spec heap (ab 0 + 0x2c0#64) 224
                (V1StatePBOwn block (ab 0 + 0x2c0#64) .full vErr) pa1 sa1 deps.dropInnerStack)
              dsimp only [dropGlueV2Spec, CallSpec.fn1_void, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
              iSplitL [hvErr_2c0 hh1]
              · iSplit
                · exact ⟨rfl, add_bnd_v2 (p := ab 0) (off := 0x2c0) (sz := 224) (by pm_omega)⟩
                · iFrame!
              · iIntros ⟨%pa2, %hpa2, hu_2c0', hh2⟩
                iClear hdi
                wp_steps
                wp_branch hcbz2
                · exfalso; exact hretA_ne (by simpa using hcbz2)
                · wp_block; dsimp only [spqrDecodeState_ir_24]; wp_jump
                  iMod (ptsTo_u64_to_uninit (ab 0 + 0x3a0#64) (ab 0 + 480#64)) with [hu_3a0] as hu_3a0'
                  iMod (ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)) with [h1_p] as ha1
                  iDestruct (Entails.of_eq (hqs_eq (ab 0) 1064)) with [hq_all] as hraw_full
                  iMod (ptsTo_uninit_of_full (ab 0 + 1064#64) rawErr) with [hraw_full] as hu_428'
                  rw [hrawLen]
                  iDestruct (prostSubCursorOwn_rejoin_ptsTo dataPtr dq bs rest hrest_bs hdata_b hrest_drop)
                    with [hrest_p' htake] as hdata'
                  iDestruct (hreclose_vec) with [hdata' hvs] as hvec
                  have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) = ptsToUninit (ab 0) 0x160 :=
                    (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
                  have hu250_m :
                      (ptsToUninit (ab 0 + 0x2c0#64) 224 ∗ ptsToUninit (ab 0 + 0x3a0#64) 8 ∗
                       ptsToUninit (ab 0 + 0x3a8#64) 0x80 ∗ ptsToUninit (ab 0 + 1064#64) 224 ∗
                       ptsToUninit (ab 0 + 0x508#64) 8) = ptsToUninit (ab 0 + 0x2c0#64) 0x250 := by
                    rw [show (0x250 : Nat) = 224 + (8 + (0x80 + (224 + 8))) from rfl]
                    repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
                    simp only [BitVec.add_assoc]; rfl
                  have hmf_err : PqRatchetState.mergeField curM 3#32 wt rest RECURSION_LIMIT = .error e := by
                    simp only [PqRatchetState.mergeField, RECURSION_LIMIT,
                      show (3#32 == 1#32) = false from rfl, show (3#32 == 2#32) = false from rfl,
                      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, PqRatchetState.Inner.merge, hinner, hmv, Bind.bind, Except.bind]
                  have hdec := spqrDecodeState_err_of_loopBin hbs_ne
                    (hloop_top.trans (topLoopBin_err_of_field hcur_ne hdk_top hmf_err))
                  dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed] at hpa1 hsa1
                  rw [hmv] at hpa1 hsa1; dsimp only at hpa1 hsa1
                  dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU] at hp_need hs_need
                  have ⟨hp1, hpa_rem⟩ := bud_v1_err1 herr_b hsum_p hp_need hp_cur hpa1 hpa2
                  have ⟨hs1, hsa_rem⟩ := bud_v1_err1 herr_s hsum_s hs_need hs_cur hsa1 (Nat.le_refl _)
                  iApply (wp_ds_146 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab curM retA 4
                    pa2 sa1 rfl (by decide) hdec hab hsret_b hp1 hs1 hpa_rem hsa_rem)
                  rw [← hu160_m, ← hu250_m]
                  iFrame!
                  dsimp only [PqRatchetStatePBOwn, OptPqRatchetInnerPBOwn, ptsToU64]
                  iSplit
                  · exact hpqb
                  · rw [show (ab 0 + 0x160#64) + 0x30#64 = ab 0 + BitVec.ofNat 64 (352 + 48) by rw [BitVec.add_assoc]; rfl,
                        h1e0_addr, hinner]
                    iFrame!
                    dsimp only
                    iExists inTail; iSplit
                    · exact ⟨add_bnd_v2 (p := ab 0) (off := 0x1e0) (sz := 224) (by pm_omega), hinTail_len⟩
                    · rw [show (ab 0 + 480#64) + 8#64 = ab 0 + BitVec.ofNat 64 (480 + 8) by rw [BitVec.add_assoc]; rfl]
                      iFrame!))
          rw [show (ab 0 + 0x1e0#64) + 8#64 = ab 0 + BitVec.ofNat 64 (480 + 8) by rw [BitVec.add_assoc]; rfl]
          iFrame!
        · -- Case A `.ok (v', rest')`
          dsimp only
          iDestruct hpostA as ⟨%pa1, %sa1, %hpOk, hv', hbuf', hrest_p', hh1⟩
          rcases hpOk with ⟨hretA_0, hpa1, hsa1⟩
          subst hretA_0
          iDestruct (relocatable_v1StatePBOwn block v' (ab 0 + 1064#64)
            (add_bnd_v2 (p := ab 0) (off := 1064) (sz := 224) (by pm_omega)))
            with [hv'] as ⟨%raw', %Hv', %hrawp, hraw_p, hHv'⟩
          rcases hrawp with ⟨hrawLen, hrawRb⟩
          iDestruct (ptsTo_224_exists_q128 (ab 0) 1064 raw' hrawLen)
            with [hraw_p] as ⟨%qs, %hqs_eq, hq_all⟩
          iApply (wp_ds_22_tail deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab qs
            (ctx ∗ ptsToUninit (ab 0) 0x150 ∗
             ProstBufCursorOwn (ab 1) (ab 0 + 0x150#64) (curDataPtr + BitVec.ofNat 64 (rest.length - rest'.length)) rest' ∗
             ptsTo curDataPtr dq rest ∗ ptsTo dataPtr dq (bs.take (bs.length - rest.length)) ∗ VecShell ∗
             OptVersionNegotiationPBOwn block (ab 0 + 0x160#64) .full curM.versionNegotiation ∗
             OptChainPBOwn block (ab 0 + BitVec.ofNat 64 (352 + 48)) .full curM.chain ∗
             ptsTo (ab 0 + 0x1e0#64) .full (leBytes64 nicheMinus3Word) ∗
             ptsTo ((ab 0 + 0x1e0#64) + 8#64) .full inTail ∗
             ptsToUninit (ab 0 + 0x3a8#64) 0x80 ∗ ptsToUninit (ab 0 + 0x508#64) 8 ∗
             Hv' ∗ ptsToUninit sretPtr 0x160 ∗ heap pa1 sa1)
            0#64 nicheMinus2Word (wt.toU32.setWidth 64) 0x8000000000000006#64 sretPtr 8#64 1#64 vecNoneNicheWord v8 hv8
            (fun v8' hv8'_eq _ => by
              iStart as [[#hctx hu150 hbuf' hrest_p' htake hvs hvn hch hin0 hin8 hu_3a8 hu_508 hHv' hsret hh1]
                hq_all h2c0_all hu_3a0]
              iMod (q128Pts14_to_uninit (ab 0) 0x2c0 qs raw' hrawLen (hqs_eq (ab 0) 0x2c0)) with [h2c0_all] as hu_2c0'
              iApply (wp_ds_121 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell fuel
                hB2 hreclose_vec hab hbs_ne hbs_max hsret_b curM cur rest rest' wt v' curPhys curSlots pa1 sa1 v8'
                raw' Hv' qs inTail hinner hmv hrest_fuel hrest_lt hcur_le hrest_bs hdata_b hrest_drop
                hvec_cur hlinks_cur hv8'_eq hdk_top hbud_top hloop_top hpa1 hsa1
                hrawLen hrawRb hqs_eq hinTail_len)
              rw [show ab 0 + 0x190#64 = ab 0 + BitVec.ofNat 64 (352 + 48) by rfl]
              iFrame!)
            (fun _ _ hne => False.elim (hne rfl)))
          rw [show (ab 0 + 0x1e0#64) + 8#64 = ab 0 + BitVec.ofNat 64 (480 + 8) by rw [BitVec.add_assoc]; rfl]
          iFrame!
  · -- Case B: `curM.inner = some (.v1 v0)` -> `B27`
    have hlin : mode = .linear := by
      cases mode with
      | linear => rfl
      | canon =>
        have hnone := (top_v1_canon_peel hcur_ne hdk_top hbud_top).1
        rw [hinner] at hnone; cases hnone
    subst hlin
    dsimp only [OptPqRatchetInnerPBOwn]
    iDestruct (v1StatePBOwn_peek_word0 block (ab 0 + 0x1e0#64) v0) with [hin] as ⟨%w0, %Rest0, %hpeek, hw0, hRest0⟩
    rcases hpeek with ⟨hw0_ne3, hRest0_rb⟩
    dsimp only [ptsToU64]
    wp_steps
    wp_branch hne3
    · -- B27: merge directly into `ab 0 + 0x1e0`
      iDestruct (hRest0_rb) with [hw0 hRest0] as hv0_own
      iApply (wp_ds_27 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell fuel
        hB2 hreclose_vec hab hbs_ne hbs_max hsret_b curM v0 cur rest wt curPhys curSlots v8
        rfl hinner hrest_fuel hrest_lt hcur_le hrest_bs hdata_b hrest_drop hvec_cur hlinks_cur hv8
        hdk_top hbud_top hloop_top)
      iFrame!
    · exfalso; exact hw0_ne3 (by simpa using hne3)

/-! ## 3. Tag 1 (`VersionNegotiation`) Error-Funnel Helpers (`B137..B141, B147, B169..B176, B208`) -/

private theorem uninit_2c0_split8_v2 (p : BitVec 64) :
    ptsToUninit (p + 0x2c0#64) 0x250 = (ptsToUninit (p + 0x2c0#64) 8 ∗ ptsToUninit (p + 0x2c8#64) 0x248) := by
  have h := ptsToUninit_split_len (p + 0x2c0#64) 8 0x248 (by decide)
  rwa [show (p + 0x2c0#64) + BitVec.ofNat 64 8 = p + 0x2c8#64 by fast_bv] at h

private theorem uninit_2c0_split16_v2 (p w : BitVec 64) :
    ptsToUninit (p + 0x2c0#64) 0x250 =
      (ptsToUninit (p + 0x2c0#64) 8 ∗ ptsToUninit (p + 0x2c8#64) 8 ∗
       ptsToUninit (p + BitVec.ofNat 64 (0x2c8 + (leBytes64 w).length)) (40 - (leBytes64 w).length) ∗
       ptsToUninit (p + 0x2f0#64) 0x220) := by
  rw [length_leBytes64, show (40 - 8 : Nat) = 32 from rfl, show (0x250 : Nat) = 8 + (8 + (32 + 0x220)) from rfl]
  repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
  simp only [BitVec.add_assoc]; rfl

private theorem uninit_2c0_split10_v2 (p : BitVec 64) :
    ptsToUninit (p + 0x2c0#64) 0x250 =
      (ptsToUninit (p + 0x2c0#64) 8 ∗ ptsToUninit (p + 0x2c8#64) 1 ∗
       ptsToUninit (p + 0x2c9#64) 1 ∗ ptsToUninit (p + 0x2ca#64) 38 ∗
       ptsToUninit (p + 0x2f0#64) 0x220) := by
  rw [show (0x250 : Nat) = 8 + (1 + (1 + (38 + 0x220))) from rfl]
  repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
  simp only [BitVec.add_assoc]; rfl

private theorem vn_mf_err_to_dec {curM : PqRatchetState} {cur rest : List (BitVec 8)}
    {wt : WireType} {e : DecodeErr} (hbs_ne : bs ≠ []) (hcur_ne : cur ≠ [])
    (hdk_top : decodeKey cur = .ok ((1#32, wt), rest))
    (hloop_top : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT)
    (hmm : mergeMessage VersionNegotiationPB.mergeField wt (curM.versionNegotiation.getD default) rest 100 = .error e) :
    spqrDecodeState bs = .error .stateDecode := by
  have hmf : PqRatchetState.mergeField curM 1#32 wt rest RECURSION_LIMIT = .error e := by
    simp only [PqRatchetState.mergeField, RECURSION_LIMIT, show (1#32 == 1#32) = true from rfl,
      ↓reduceIte, mergeOptMessage_err hmm, Bind.bind, Except.bind]
  exact spqrDecodeState_err_of_loopBin hbs_ne (hloop_top.trans (topLoopBin_err_of_field hcur_ne hdk_top hmf))

private theorem bud_err4_2 {a e1 e2 pa : Nat} (he : e1 ≤ e2) (h4 : 4 * e2 ≤ pa)
    (hrem : a ≤ pa - 4 * e2) : 2 * e1 ≤ pa ∧ a ≤ pa - 2 * e1 := by omega

private theorem bud_err4_varint_1 {a e1 e2 v pa pa' : Nat} (he : e1 ≤ e2) (hv : v ≤ e2)
    (h4 : 4 * e2 ≤ pa) (hrem : a ≤ pa - 4 * e2) (hpa' : pa - v ≤ pa') :
    e1 ≤ pa' ∧ a ≤ pa' - e1 := by omega

private theorem bud_field_err3 {rem Cp n Ep e1 pa : Nat} (he : e1 ≤ Ep)
    (hbp : rem + Cp * n + Cp + (3 + 1) * Ep ≤ pa) :
    3 * e1 ≤ pa ∧ rem ≤ pa - 3 * e1 := by omega

private theorem bud_field_varint_err2 {rem Cp n Ep e1 v pa pa' : Nat} (he : e1 ≤ Ep) (hv : v ≤ Ep)
    (hbp : rem + Cp * n + Cp + (3 + 1) * Ep ≤ pa) (hpa' : pa - v ≤ pa') :
    2 * e1 ≤ pa' ∧ rem ≤ pa' - 2 * e1 := by omega

private theorem bud_field_varint_err1 {rem Cp n Ep e1 v pa pa' : Nat} (he : e1 ≤ Ep) (hv : v ≤ Ep)
    (hbp : rem + Cp * n + Cp + (3 + 1) * Ep ≤ pa) (hpa' : pa - v ≤ pa') :
    e1 ≤ pa' ∧ rem ≤ pa' - e1 := by omega

private theorem bud_field_msg1_err2 {rem Cp n Ep e1 pa pa' : Nat} (he : e1 ≤ Ep)
    (hbp : rem + Cp * n + Cp + (3 + 1) * Ep ≤ pa) (hpa' : pa - (Cp * n + (1 + 1) * Ep) ≤ pa') :
    2 * e1 ≤ pa' ∧ rem ≤ pa' - 2 * e1 := by omega

private theorem bud_field_bytes_err2 {rem Cp n Ep e1 c pa pa' : Nat} (he : e1 ≤ Ep) (hc : c ≤ Cp)
    (hbp : rem + Cp * n + Cp + (3 + 1) * Ep ≤ pa) (hpa' : pa - c ≤ pa') :
    2 * e1 ≤ pa' ∧ rem ≤ pa' - 2 * e1 := by omega

private theorem bud_top_err2 {cur Cp n Ep e1 : Nat} (he : e1 ≤ Ep)
    (hsub : Cp * n + 4 * Ep ≤ cur) :
    2 * e1 ≤ cur ∧ cur - (Cp * n + 4 * Ep) ≤ cur - 2 * e1 := by omega

private theorem bud_top_varint_err1 {cur Cp n Ep e1 v pa' : Nat} (he : e1 ≤ Ep) (hv : v ≤ Ep)
    (hsub : Cp * n + 4 * Ep ≤ cur) (hpa' : cur - v ≤ pa') :
    e1 ≤ pa' ∧ cur - (Cp * n + 4 * Ep) ≤ pa' - e1 := by omega

private theorem ab0_bnd {p : BitVec 64} (hp : p.toNat + 1296 ≤ 2 ^ 64) {off sz : Nat}
    (hle : Nat.ble (off + sz) 1296 = true := by rfl) :
    (p + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 :=
  add_bnd_v2 (p := p) (off := off) (sz := sz) (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_ble_eq_true hle) _) hp)

omit [SepPersistent ctx] in
private theorem vn_dk_budget {curM : PqRatchetState} {rest rest0 curIn : List (BitVec 8)}
    {len : BitVec 64} {curPhys curSlots paIn saIn : Nat} {fr : Bool} {vnCur : VersionNegotiationPB}
    (hdv0 : decodeVarint rest = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hgt : rest0.length - len.toNat < curIn.length)
    (hloop_eq : mergeLoopBin VersionNegotiationPB.mergeField
        (rest0.length - (rest0.length - len.toNat)) (curM.versionNegotiation.getD default)
        rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin VersionNegotiationPB.mergeField
        (curIn.length - (rest0.length - len.toNat)) vnCur curIn (rest0.length - len.toNat) 99)
    (hbud : LoopBudgetU mode VersionNegotiationPB.mergeField vnStepCanon
      deps.codec.stepPhys deps.codec.errPhys deps.codec.stepSlots deps.codec.errSlots 3
      curPhys curSlots (mode == .canon) (curM.versionNegotiation.getD default) rest 100
      fr vnCur curIn (rest0.length - len.toNat) 99 paIn saIn)
    (hdk_err : (decodeKey curIn).toOption = none) :
    mode = .linear ∧
    ∃ e, mergeMessage VersionNegotiationPB.mergeField .lengthDelimited
        (curM.versionNegotiation.getD default) rest 100 = .error e ∧
      4 * deps.codec.errPhys ≤ paIn ∧
      curPhys - (deps.codec.stepPhys * rest.length + 4 * deps.codec.errPhys) ≤ paIn - 4 * deps.codec.errPhys ∧
      4 * deps.codec.errSlots ≤ saIn ∧
      curSlots - (deps.codec.stepSlots * rest.length + 4 * deps.codec.errSlots) ≤ saIn - 4 * deps.codec.errSlots := by
  obtain ⟨hlin, e, hmm, _, _, _, _⟩ :=
    loopU_err_of_dk protoPrefixStep_versionNegotiationPB_mergeField hdv0 hlen_le hgt hdk_err hloop_eq hbud
  subst hlin
  have hnone : mergeLoopBin VersionNegotiationPB.mergeField
      (curIn.length - (rest0.length - len.toNat)) vnCur curIn (rest0.length - len.toNat) 99 = none := by
    obtain ⟨f', hf'⟩ : ∃ f', curIn.length - (rest0.length - len.toNat) = f' + 1 :=
      ⟨curIn.length - (rest0.length - len.toNat) - 1, by pm_omega⟩
    rw [hf', mergeLoopBin.eq_def]; simp [show ¬ (curIn.length ≤ rest0.length - len.toNat) by pm_omega, hdk_err]
  have ⟨hp4, hpa_rem⟩ := loopBudget_err4 hnone hbud.1
  have ⟨hs4, hsa_rem⟩ := loopBudget_err4 hnone hbud.2
  unfold mergePhysNeed at hpa_rem hsa_rem; rw [hmm] at hpa_rem hsa_rem; dsimp only at hpa_rem hsa_rem
  exact ⟨rfl, e, hmm, hp4, hpa_rem, hs4, hsa_rem⟩

private theorem wp_ds_176 (curM : PqRatchetState) (vnErr : VersionNegotiationPB)
    (boxPtr msgPtr msgLen fieldPtr fieldLen : BitVec 64) (k pa sa : Nat)
    (hlin : mode = .linear) (hk : k ≤ 4)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp_2 : 2 * prostErrStepPhys ≤ pa) (hs_2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    (ctx ∗ VersionNegotiationPBOwn block (ab 0 + 0x160#64) .full vnErr ∗
     OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
     OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
     ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 boxPtr) ∗ ProstDecodeErrOwn block boxPtr k ∗
     ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 0 + 0x2c8#64) 0x248 ∗ ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗ SpqrByteVecOwn block vecHdrPtr dq bs ∗ heap pa sa) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      176 [.i64 msgPtr, .i64 msgLen, .i64 fieldPtr, .i64 fieldLen, .i64 sretPtr] := by
  have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
  have hpush_stk : 176 + Nat.max deps.codec.allocStack deps.codec.reallocStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 hlin
    have h2 := deps.codec.baseCalleeStack_bounds.2.2.2.2.2.2.2
    pm_omega
  have hchk_ep := ds_chk_errPush pl deps.calleeStackU _ hpush_stk
  have hsym_ep := ds_symAddr_1 pl deps.calleeStackU
  let entry : ProstStackEntry := ⟨msgPtr, msgLen, fieldPtr, fieldLen⟩
  have hep_spec := fnSpecAt_errPushWrap
    (err_push_wrap_u_ok deps.codec hlin (ab 0 + 0x2c0#64) boxPtr entry k pa sa)
  rw [← hsym_ep] at hep_spec
  iStart as [#hctx hvn hch hin h2c0 herr hu160 hu2c8 ha1 hsret hvec hh]
  iDestruct (hep_spec) with [#hctx] as #hep
  wp_steps
  wp_call (prostErrPushWrapV2Spec heap block (ab 0 + 0x2c0#64) boxPtr entry k pa sa
    deps.codec.allocStack deps.codec.reallocStack)
  dsimp only [prostErrPushWrapV2Spec, CallSpec.fn5_void, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [h2c0 herr hh]
  · iSplit
    · exact ⟨rfl, rfl, rfl, rfl, rfl, by pm_omega, by pm_omega, by pm_omega⟩
    · iFrame!
  · iIntros ⟨%pa', %sa', %hbud, h2c0', herr', hh'⟩
    dsimp only [ptsToU64]
    wp_steps; dsimp only [spqrDecodeState_ir_176]; wp_jump
    iMod (ptsTo_u64_to_uninit (ab 0 + 0x2c0#64) boxPtr) with [h2c0'] as hu_2c0
    iApply (wp_ds_177 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      { curM with versionNegotiation := some vnErr } boxPtr (k + 1) pa' sa' hlin (by pm_omega)
      hdec hab hsret_b (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega))
    rw [uninit_2c0_split8_v2 (ab 0)]; iFrame!
    dsimp only [PqRatchetStatePBOwn, OptVersionNegotiationPBOwn]
    iSplit
    · exact add_bnd_v2 (p := ab 0) (off := 0x160) (sz := 0x160) (by pm_omega)
    · rw [show (ab 0 + 0x160#64) + 0x30#64 = ab 0 + 0x190#64 by fast_bv,
          show (ab 0 + 0x160#64) + 0x80#64 = ab 0 + 0x1e0#64 by fast_bv]
      iFrame!

private theorem wp_ds_141 (curM : PqRatchetState) (vnErr : VersionNegotiationPB)
    (initBs : List (BitVec 8)) (pa sa : Nat) (hlin : mode = .linear)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hlen_le : initBs.length ≤ 48) (hlen_ge : 8 ≤ initBs.length)
    (hkind : ∃ k : Nat, k < 11 ∧ initBs.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k))
    (hp_2 : 2 * prostErrStepPhys ≤ pa) (hs_2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    (ctx ∗ VersionNegotiationPBOwn block (ab 0 + 0x160#64) .full vnErr ∗
     OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
     OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
     ptsTo (ab 0 + 0x2c0#64) .full initBs ∗
     ptsToUninit (ab 0 + BitVec.ofNat 64 (0x2c0 + initBs.length)) (48 - initBs.length) ∗
     ptsToUninit (ab 0 + 0x2f0#64) 0x220 ∗ ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗ SpqrByteVecOwn block vecHdrPtr dq bs ∗ heap pa sa) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      141 [.i64 sretPtr] := by
  have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
  have hef_stk : 32 + deps.codec.allocStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 hlin
    have h2 := deps.codec.baseCalleeStack_bounds.2.2.2.2.1
    pm_omega
  have hchk_ef := ds_chk_errFrom pl deps.calleeStackU _ hef_stk
  have hsym_ef := ds_symAddr_3 pl deps.calleeStackU
  have hef_spec := fnSpecAt_errFromUninit
    (err_from_uninit_u_ok deps.codec hlin (ab 0 + 0x2c0#64) initBs 0 pa sa)
  rw [← hsym_ef] at hef_spec
  iStart as [#hctx hvn hch hin hinit hu_tail hu2f0 hu160 ha1 hsret hvec hh]
  iDestruct (hef_spec) with [#hctx] as #hef
  have hu_addr : (ab 0 + 0x2c0#64) + BitVec.ofNat 64 initBs.length =
      ab 0 + BitVec.ofNat 64 (0x2c0 + initBs.length) := by fast_bv
  wp_steps
  wp_call (prostErrFromUninitV2Spec heap block (ab 0 + 0x2c0#64) initBs 0 pa sa deps.codec.allocStack)
  dsimp only [prostErrFromUninitV2Spec, CallSpec.fn1, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hinit hu_tail hh]
  · iSplit
    · exact ⟨rfl, add_bnd_v2 (p := ab 0) (off := 0x2c0) (sz := 48) (by pm_omega), hlen_le, hlen_ge, hkind, by pm_omega, by pm_omega⟩
    · rw [hu_addr]; iFrame!
  · iIntros %boxPtr [hu48 herr hh']
    wp_steps; dsimp only [spqrDecodeState_ir_141]; wp_jump
    have hmerge : (ptsToUninit (ab 0 + 0x2c0#64) 48 ∗ ptsToUninit (ab 0 + 0x2f0#64) 0x220) =
        ptsToUninit (ab 0 + 0x2c0#64) 0x250 := by
      have h := (ptsToUninit_split_len (ab 0 + 0x2c0#64) 48 0x220 (by decide)).symm
      rwa [show (ab 0 + 0x2c0#64) + BitVec.ofNat 64 48 = ab 0 + 0x2f0#64 by fast_bv] at h
    iApply (wp_ds_177 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      { curM with versionNegotiation := some vnErr } boxPtr 0
      (pa - prostErrStepPhys) (sa - prostErrStepSlots) hlin (by decide)
      hdec hab hsret_b (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega))
    rw [← hmerge]; iFrame!
    dsimp only [PqRatchetStatePBOwn, OptVersionNegotiationPBOwn]
    iSplit
    · exact add_bnd_v2 (p := ab 0) (off := 0x160) (sz := 0x160) (by pm_omega)
    · rw [show (ab 0 + 0x160#64) + 0x30#64 = ab 0 + 0x190#64 by fast_bv,
          show (ab 0 + 0x160#64) + 0x80#64 = ab 0 + 0x1e0#64 by fast_bv]
      iFrame!

private theorem wp_ds_140 (curM : PqRatchetState) (vnErr : VersionNegotiationPB)
    (kindTag : BitVec 64) (tailBytes : List (BitVec 8)) (pa sa : Nat)
    (hlin : mode = .linear) (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (htail : tailBytes.length ≤ 40)
    (hkind : ∃ k : Nat, k < 11 ∧ kindTag = 0x8000000000000000#64 + BitVec.ofNat 64 k)
    (hp_2 : 2 * prostErrStepPhys ≤ pa) (hs_2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    (ctx ∗ VersionNegotiationPBOwn block (ab 0 + 0x160#64) .full vnErr ∗
     OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
     OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
     ptsToUninit (ab 0 + 0x2c0#64) 8 ∗ ptsTo (ab 0 + 0x2c8#64) .full tailBytes ∗
     ptsToUninit (ab 0 + BitVec.ofNat 64 (0x2c8 + tailBytes.length)) (40 - tailBytes.length) ∗
     ptsToUninit (ab 0 + 0x2f0#64) 0x220 ∗ ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗ SpqrByteVecOwn block vecHdrPtr dq bs ∗ heap pa sa) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      140 [.i64 kindTag, .i64 sretPtr] := by
  iStart as [#hctx hvn hch hin hu2c0 htail_p hu_tail hu2f0 hu160 ha1 hsret hvec hh]
  wp_steps; dsimp only [spqrDecodeState_ir_140]; wp_jump
  let initBs := leBytes64 kindTag ++ tailBytes
  have hjoin : (ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 kindTag) ∗ ptsTo (ab 0 + 0x2c8#64) .full tailBytes) =
      ptsTo (ab 0 + 0x2c0#64) .full initBs := by
    have h := (ptsTo_append (addr := ab 0 + 0x2c0#64) (dq := .full)
      (bs1 := leBytes64 kindTag) (bs2 := tailBytes) (by simp; pm_omega)).symm
    rwa [length_leBytes64, show (ab 0 + 0x2c0#64) + BitVec.ofNat 64 8 = ab 0 + 0x2c8#64 by fast_bv] at h
  have hlen : initBs.length = 8 + tailBytes.length := by simp [initBs]
  iApply (wp_ds_141 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab curM vnErr initBs
    pa sa hlin hdec hab hsret_b (by pm_omega) (by pm_omega) ?_ hp_2 hs_2 hpa_rem hsa_rem)
  · rw [← hjoin, hlen, show 48 - (8 + tailBytes.length) = 40 - tailBytes.length by pm_omega,
        show 0x2c0 + (8 + tailBytes.length) = 0x2c8 + tailBytes.length by pm_omega]
    iFrame!
  · rcases hkind with ⟨k, hk11, rfl⟩
    refine ⟨k, hk11, ?_⟩; dsimp only [initBs]
    rw [List.take_append_of_le_length (by rw [length_leBytes64]),
        List.take_of_length_le (by rw [length_leBytes64])]

private theorem wp_ds_140_empty (curM : PqRatchetState) (vnErr : VersionNegotiationPB)
    (kindTag : BitVec 64) (pa sa : Nat)
    (hlin : mode = .linear) (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hkind : ∃ k : Nat, k < 11 ∧ kindTag = 0x8000000000000000#64 + BitVec.ofNat 64 k)
    (hp_2 : 2 * prostErrStepPhys ≤ pa) (hs_2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    (ctx ∗ VersionNegotiationPBOwn block (ab 0 + 0x160#64) .full vnErr ∗
     OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
     OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗ ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗ SpqrByteVecOwn block vecHdrPtr dq bs ∗ heap pa sa) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      140 [.i64 kindTag, .i64 sretPtr] := by
  have hsp : ptsToUninit (ab 0 + 0x2c0#64) 0x250 =
      (ptsToUninit (ab 0 + 0x2c0#64) 8 ∗
       ptsToUninit (ab 0 + BitVec.ofNat 64 (0x2c8 + ([] : List (BitVec 8)).length)) 40 ∗
       ptsToUninit (ab 0 + 0x2f0#64) 0x220) := by
    rw [show (0x250 : Nat) = 8 + (40 + 0x220) from rfl]
    repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
    simp only [List.length_nil, BitVec.add_assoc]; rfl
  rw [hsp]
  iStart as [#hctx hvn hch hin [hu0 hu8 hu2f0] hu160 ha1 hsret hvec hh]
  iApply (wp_ds_140 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab curM vnErr kindTag []
    pa sa hlin hdec hab hsret_b (by decide) hkind hp_2 hs_2 hpa_rem hsa_rem)
  rw [AtomSep.ptsTo_nil]; iFrame!

private theorem wp_ds_vn_push (bid : Nat) (hbid : bid = 170 ∨ bid = 172 ∨ bid = 174 ∨ bid = 175)
    (curM : PqRatchetState) (vnErr : VersionNegotiationPB)
    (boxPtr : BitVec 64) (k pa sa : Nat) (hlin : mode = .linear) (hk : k ≤ 4)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp_2 : 2 * prostErrStepPhys ≤ pa) (hs_2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    (ctx ∗ VersionNegotiationPBOwn block (ab 0 + 0x160#64) .full vnErr ∗
     OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
     OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
     ProstDecodeErrOwn block boxPtr k ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
     ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8 ∗ ptsToUninit sretPtr 0x160 ∗
     SpqrByteVecOwn block vecHdrPtr dq bs ∗ heap pa sa) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      bid [.i64 boxPtr, .i64 sretPtr] := by
  rw [uninit_2c0_split8_v2 (ab 0)]
  rcases hbid with rfl | rfl | rfl | rfl <;> (
    iStart as [#hctx hvn hch hin herr [hu0 hu8] hu160 ha1 hsret hvec hh]
    wp_steps
    first | dsimp only [spqrDecodeState_ir_170] | dsimp only [spqrDecodeState_ir_172]
          | dsimp only [spqrDecodeState_ir_174] | dsimp only [spqrDecodeState_ir_175]
    wp_jump
    iApply (wp_ds_176 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab curM vnErr boxPtr _ _ _ _
      k pa sa hlin hk hdec hab hsret_b hp_2 hs_2 hpa_rem hsa_rem)
    iFrame!)

private theorem wp_ds_171_or_173 (isMin : Bool) (curM : PqRatchetState) (vnErr : VersionNegotiationPB)
    (wtVal : BitVec 64) (pa sa : Nat) (hlin : mode = .linear)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp_3 : 3 * prostErrStepPhys ≤ pa) (hs_3 : 3 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 3 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 3 * prostErrStepSlots) :
    (ctx ∗ VersionNegotiationPBOwn block (ab 0 + 0x160#64) .full vnErr ∗
     OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
     OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗ ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗ SpqrByteVecOwn block vecHdrPtr dq bs ∗ heap pa sa) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      (if isMin then 173 else 171) [.i64 wtVal, .i64 0x8000000000000006#64, .i64 sretPtr] := by
  have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
  have hef_stk : 32 + deps.codec.allocStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 hlin
    have h2 := deps.codec.baseCalleeStack_bounds.2.2.2.2.1
    pm_omega
  have hchk_ef := ds_chk_errFrom pl deps.calleeStackU _ hef_stk
  have hsym_ef := ds_symAddr_3 pl deps.calleeStackU
  let b0 : BitVec 8 := wtVal.truncate 8
  let initBs := leBytes64 0x8000000000000006#64 ++ [b0, 0#8]
  have hinit_len : initBs.length = 10 := by simp [initBs]
  have hef_spec := fnSpecAt_errFromUninit
    (err_from_uninit_u_ok deps.codec hlin (ab 0 + 0x2c0#64) initBs 0 pa sa)
  rw [← hsym_ef] at hef_spec
  have hjoin : (ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 0x8000000000000006#64) ∗
      ptsTo (ab 0 + 0x2c8#64) .full [b0] ∗ ptsTo (ab 0 + 0x2c9#64) .full [0#8]) =
      ptsTo (ab 0 + 0x2c0#64) .full initBs := by
    have h1 := (ptsTo_append (addr := ab 0 + 0x2c8#64) (dq := .full) (bs1 := [b0]) (bs2 := [0#8]) (by simp)).symm
    rw [show (ab 0 + 0x2c8#64) + BitVec.ofNat 64 [b0].length = ab 0 + 0x2c9#64 by
        simp only [List.length_cons, List.length_nil]; fast_bv] at h1
    have h2 := (ptsTo_append (addr := ab 0 + 0x2c0#64) (dq := .full)
      (bs1 := leBytes64 0x8000000000000006#64) (bs2 := [b0, 0#8]) (by simp)).symm
    rw [length_leBytes64, show (ab 0 + 0x2c0#64) + BitVec.ofNat 64 8 = ab 0 + 0x2c8#64 by fast_bv] at h2
    rw [h1, show [b0] ++ [0#8] = [b0, 0#8] from rfl, h2]
  rw [uninit_2c0_split10_v2 (ab 0)]
  cases isMin <;> (
    iStart as [#hctx hvn hch hin [hu0 hu8 hu9 hua hu2f0] hu160 ha1 hsret hvec hh]
    iDestruct (hef_spec) with [#hctx] as #hef
    wp_steps
    wp_call (prostErrFromUninitV2Spec heap block (ab 0 + 0x2c0#64) initBs 0 pa sa deps.codec.allocStack)
    dsimp only [prostErrFromUninitV2Spec, CallSpec.fn1, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hu0 hu8 hu9 hua hh]
    · iSplit
      · refine ⟨rfl, add_bnd_v2 (p := ab 0) (off := 0x2c0) (sz := 48) (by pm_omega), by pm_omega, by pm_omega, ?_, by pm_omega, by pm_omega⟩
        refine ⟨6, by decide, ?_⟩; dsimp only [initBs]
        rw [List.take_append_of_le_length (by rw [length_leBytes64]),
            List.take_of_length_le (by rw [length_leBytes64])]; rfl
      · rw [← hjoin, hinit_len, show (ab 0 + 0x2c0#64) + BitVec.ofNat 64 10 = ab 0 + 0x2ca#64 by fast_bv,
            show (48 - 10 : Nat) = 38 from rfl]
        change _ ⊢ (ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 0x8000000000000006#64) ∗
            ptsTo (ab 0 + 0x2c8#64) .full [wtVal.truncate 8] ∗ ptsTo (ab 0 + 0x2c9#64) .full [BitVec.truncate 8 0#32]) ∗ _
        iFrame!
    · iIntros %boxPtr [hu48 herr hh']
      wp_steps
      first | dsimp only [spqrDecodeState_ir_171] | dsimp only [spqrDecodeState_ir_173]
      wp_jump
      have hmerge : (ptsToUninit (ab 0 + 0x2c0#64) 48 ∗ ptsToUninit (ab 0 + 0x2f0#64) 0x220) =
          ptsToUninit (ab 0 + 0x2c0#64) 0x250 := by
        have h := (ptsToUninit_split_len (ab 0 + 0x2c0#64) 48 0x220 (by decide)).symm
        rwa [show (ab 0 + 0x2c0#64) + BitVec.ofNat 64 48 = ab 0 + 0x2f0#64 by fast_bv] at h
      iApply (wp_ds_vn_push deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab _ ?_ curM vnErr boxPtr
        0 (pa - prostErrStepPhys) (sa - prostErrStepSlots) hlin (by decide) hdec hab hsret_b
        (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega))
      · rw [← hmerge]; iFrame!
      · decide)

/-! ## 4. Tag 1 (`VersionNegotiation`) Inner Loop (`B96`) & Entry (`B9`) -/

private abbrev vnB96Args (endLen sretPtr : BitVec 64) (v8 : BitVec 128) : List Val :=
  [.i64 endLen, .i64 0x8000000000000006#64, .i64 sretPtr, .i64 nicheMinus2Word,
   .v128 v8, .i64 8#64, .i64 1#64, .i64 vecNoneNicheWord]

private abbrev VnB96Cont (curM : PqRatchetState) (rest rest0 : List (BitVec 8)) (len : BitVec 64)
    (curPhys curSlots vnFuel : Nat) : Prop :=
  ∀ (vnFuel' : Nat), vnFuel' < vnFuel →
    ∀ (fr : Bool) (vnCur : VersionNegotiationPB) (curIn : List (BitVec 8))
      (paIn saIn : Nat) (v8 : BitVec 128),
      curIn.length - (rest0.length - len.toNat) ≤ vnFuel' →
      curIn.length ≤ rest0.length →
      v8.truncate 64 = 1#64 →
      mergeLoopBin VersionNegotiationPB.mergeField
          (rest0.length - (rest0.length - len.toNat)) (curM.versionNegotiation.getD default)
          rest0 (rest0.length - len.toNat) 99 =
        mergeLoopBin VersionNegotiationPB.mergeField
          (curIn.length - (rest0.length - len.toNat)) vnCur curIn (rest0.length - len.toNat) 99 →
      LoopBudgetU mode VersionNegotiationPB.mergeField vnStepCanon
        deps.codec.stepPhys deps.codec.errPhys deps.codec.stepSlots deps.codec.errSlots 3
        curPhys curSlots (mode == .canon) (curM.versionNegotiation.getD default) rest 100
        fr vnCur curIn (rest0.length - len.toNat) 99 paIn saIn →
      VnLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr vnCur curIn paIn saIn ⊢
      DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
        96 (vnB96Args (BitVec.ofNat 64 (rest0.length - len.toNat)) sretPtr v8)

private theorem wp_ds_vn_94
    (curM : PqRatchetState) (rest rest0 : List (BitVec 8)) (len : BitVec 64)
    (curPhys curSlots vnFuel : Nat)
    (ih : VnB96Cont deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
      (tailPost := tailPost) curM rest rest0 len curPhys curSlots vnFuel)
    (fr' : Bool) (vn' : VersionNegotiationPB) (rest' : List (BitVec 8))
    (pa' sa' : Nat) (v8' : BitVec 128)
    (hlt_fuel : rest'.length - (rest0.length - len.toNat) < vnFuel)
    (hle_r0 : rest'.length ≤ rest0.length) (hv8' : v8'.truncate 64 = 1#64)
    (hlp' : mergeLoopBin VersionNegotiationPB.mergeField
        (rest0.length - (rest0.length - len.toNat)) (curM.versionNegotiation.getD default)
        rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin VersionNegotiationPB.mergeField
        (rest'.length - (rest0.length - len.toNat)) vn' rest' (rest0.length - len.toNat) 99)
    (hbd' : LoopBudgetU mode VersionNegotiationPB.mergeField vnStepCanon
      deps.codec.stepPhys deps.codec.errPhys deps.codec.stepSlots deps.codec.errSlots 3
      curPhys curSlots (mode == .canon) (curM.versionNegotiation.getD default) rest 100
      fr' vn' rest' (rest0.length - len.toNat) 99 pa' sa') :
    VnLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr' vn' rest' pa' sa' ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      94 (vnB96Args (BitVec.ofNat 64 (rest0.length - len.toNat)) sretPtr v8') := by
  dsimp only [VnLivePre]
  iStart as [#hc' ha' hcu' hd' hvs' hvn' hch' hin' hu2' hsr' hh'']
  wp_steps; dsimp only [spqrDecodeState_ir_94]; wp_jump
  wp_block; wp_branch hnz95
  · exfalso; simp at hnz95
  · iApply (ih (rest'.length - (rest0.length - len.toNat)) hlt_fuel
      fr' vn' rest' pa' sa' v8' (Nat.le_refl _) hle_r0 hv8' hlp' hbd')
    dsimp only [VnLivePre]; iFrame!

/-- Unified V2 generator for `VersionNegotiationPB` `int32` handlers (`B104` direction, `B115` minVersion). -/
local macro "def_ds_vn_int32" name:ident isMinNum:num : command => do
  let isMin := isMinNum.getNat != 0
  let tagVal ← if isMin then `(term| 3#32) else `(term| 2#32)
  let bidLit := Lean.Syntax.mkNumLit (if isMin then "115" else "104")
  let errBidLit := Lean.Syntax.mkNumLit (if isMin then "174" else "172")
  let isMinTerm ← if isMin then `(term| true) else `(term| false)
  let irErr ← if isMin then `(ident| spqrDecodeState_ir_118) else `(ident| spqrDecodeState_ir_107)
  let irOk ← if isMin then `(ident| spqrDecodeState_ir_120) else `(ident| spqrDecodeState_ir_119)
  let updFn ← if isMin then `(term| fun (m : VersionNegotiationPB) (v : BitVec 64) => { m with minVersion := v.truncate 32 })
              else `(term| fun (m : VersionNegotiationPB) (v : BitVec 64) => { m with direction := v.truncate 32 })
  let depsId := Lean.mkIdent `deps
  `(
    private theorem $name
        (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
        (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
        (hbs_ne : bs ≠ []) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
        (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
        (curM : PqRatchetState) (cur rest rest0 : List (BitVec 8)) (len : BitVec 64)
        (curPhys curSlots vnFuel : Nat)
        (ih : VnB96Cont deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
          (tailPost := tailPost) curM rest rest0 len curPhys curSlots vnFuel)
        (hrest_lt : rest.length < cur.length) (hcur_le : cur.length ≤ bs.length)
        (hdk_top : decodeKey cur = .ok ((1#32, .lengthDelimited), rest))
        (hbud_top : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
        (hloop_top : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
          mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT)
        (hdv0 : decodeVarint rest = .ok (len, rest0)) (hr0_le : rest0.length ≤ rest.length)
        (hlen_le : len.toNat ≤ rest0.length)
        (fr : Bool) (vnCur : VersionNegotiationPB) (curIn restIn : List (BitVec 8))
        (keyVal : BitVec 64) (wt_f : WireType) (paIn saIn : Nat) (v8' : BitVec 128)
        (hfuel : curIn.length - (rest0.length - len.toNat) ≤ vnFuel)
        (hcurIn_le : curIn.length ≤ rest0.length) (hgt : rest0.length - len.toNat < curIn.length)
        (hlt_dv : restIn.length < curIn.length) (hv8' : v8'.truncate 64 = 1#64)
        (hwt0 : ((keyVal &&& 7#64) == 0#64) = true ↔ wt_f = .varint)
        (hdk_t : decodeKey curIn = .ok (($tagVal, wt_f), restIn))
        (hloop_eq : mergeLoopBin VersionNegotiationPB.mergeField
            (rest0.length - (rest0.length - len.toNat)) (curM.versionNegotiation.getD default)
            rest0 (rest0.length - len.toNat) 99 =
          mergeLoopBin VersionNegotiationPB.mergeField
            (curIn.length - (rest0.length - len.toNat)) vnCur curIn (rest0.length - len.toNat) 99)
        (hbud : LoopBudgetU mode VersionNegotiationPB.mergeField vnStepCanon
          deps.codec.stepPhys deps.codec.errPhys deps.codec.stepSlots deps.codec.errSlots 3
          curPhys curSlots (mode == .canon) (curM.versionNegotiation.getD default) rest 100
          fr vnCur curIn (rest0.length - len.toNat) 99 paIn saIn) :
        VnLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr vnCur restIn paIn saIn ⊢
        DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
          $bidLit [.i64 (keyVal &&& 7#64), .i64 0x8000000000000006#64,
               .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)),
               .i64 sretPtr, .i64 nicheMinus2Word, .v128 v8',
               .i64 8#64, .i64 1#64, .i64 vecNoneNicheWord] := by
      have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
      have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by pm_omega)
      have hrestIn_max : restIn.length ≤ deps.codec.maxWireLen := by pm_omega
      have hstk := deps.calleeStackU_bounds
      have hchk_dv := ds_chk_decodeVarint pl deps.calleeStackU deps.codec.varintStack hstk.2.2.1
      have hsym_dv := ds_symAddr_9 pl deps.calleeStackU
      have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps.codec hgt hbud
      have hmf_ne : wt_f ≠ .varint →
          VersionNegotiationPB.mergeField vnCur $tagVal wt_f restIn 99 =
            .error (.unexpectedWireType .varint wt_f) := fun hne => by
        simp [VersionNegotiationPB.mergeField, mergeInt32_ne restIn hne, Bind.bind, Except.bind]
      have hmf_dv_err : ∀ edv, wt_f = .varint → decodeVarint restIn = .error edv →
          VersionNegotiationPB.mergeField vnCur $tagVal .varint restIn 99 = .error edv := fun edv _ hdv => by
        simp [VersionNegotiationPB.mergeField, mergeInt32_err hdv, Bind.bind, Except.bind]
      have hmf_dv_ok : ∀ v rest', wt_f = .varint → decodeVarint restIn = .ok (v, rest') →
          VersionNegotiationPB.mergeField vnCur $tagVal .varint restIn 99 = .ok ($updFn vnCur v, rest') := fun v rest' _ hdv => by
        simp [VersionNegotiationPB.mergeField, mergeInt32_ok hdv, Bind.bind, Except.bind]
      dsimp only [VnLivePre]
      iStart as [#hc' ha' hcu' hd' hvs' hvn' hch' hin' hu2' hsr' hh'']
      wp_block; wp_branch hwt_nz
      · have hwt_ne : wt_f ≠ .varint := fun heq =>
          (by simpa using hwt_nz : keyVal &&& 7#64 ≠ 0#64) (beq_iff_eq.mp (hwt0.mpr heq))
        obtain ⟨hlin, e, hmm, hbp, hbs⟩ :=
          loopU_err_of_field protoPrefixStep_versionNegotiationPB_mergeField
            hdv0 hlen_le hgt hdk_t (hmf_ne hwt_ne) hloop_eq hbud
        subst hlin
        have hep_b := ($depsId).codec.errPhys_bounds; have hes_b := ($depsId).codec.errSlots_bounds
        rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
        have ⟨_, hp_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
        have ⟨_, hs_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
        dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed] at hbp hbs
        rw [hmm] at hbp hbs; dsimp only at hbp hbs
        iMod (forget_sub_cursor_v2 ab dataPtr bs restIn) with [ha' hcu'] as [hu160 ha1]
        iDestruct (hreclose_vec) with [hd' hvs'] as hvec
        iDestruct (vnFlexOwn_to_vnOwn fr block (ab 0 + 0x160#64) vnCur) with [hvn'] as hvn_own
        iApply (wp_ds_171_or_173 ($depsId) vecHdrPtr sretPtr dq bs physAvail slotsAvail ab $isMinTerm curM vnCur
          (keyVal &&& 7#64) paIn saIn rfl (vn_mf_err_to_dec bs hbs_ne hcur_ne hdk_top hloop_top hmm) hab hsret_b
          (bud_field_err3 hep_b.1 hbp).1 (bud_field_err3 hes_b.1 hbs).1
          (hp_eb _ (bud_field_err3 hep_b.1 hbp).2) (hs_eb _ (bud_field_err3 hes_b.1 hbs).2))
        iFrame!
      · have hwt_eq : wt_f = .varint := hwt0.mp (beq_iff_eq.mpr (by simpa using hwt_nz))
        subst hwt_eq
        have hdv_ok : mode = .linear ∨ ∃ v r, decodeVarint restIn = .ok (v, r) := by
          cases mode with
          | linear => exact Or.inl rfl
          | canon =>
            right; obtain ⟨_, _, _, _, _, _, hmf_ok, _, _⟩ := loopU_step_canon_info hgt hdk_t hbud
            rcases hdv_c : decodeVarint restIn with _ | ⟨v, r⟩
            · simp [hmf_dv_err _ rfl hdv_c] at hmf_ok
            · exact ⟨v, r, rfl⟩
        have hdv2_spec := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
          (sub_decode_varint_u_ok deps.codec (ab 1) (ab 0 + 0x150#64) dataPtr dq bs
            restIn paIn saIn hrestIn_max hdv_ok))
        rw [← hsym_dv] at hdv2_spec
        iDestruct (hdv2_spec) with [#hc'] as #hdv2
        wp_steps
        wp_call (subDecodeVarintV2Spec heap block (ab 1) (ab 0 + 0x150#64) dataPtr dq bs restIn
          paIn saIn deps.codec.varintPhys deps.codec.varintSlots deps.codec.varintStack)
        dsimp only [subDecodeVarintV2Spec, CallSpec.fn1_pair, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
        iSplitL [hcu' hd' hh'']
        · iSplit; · exact ⟨rfl, hdv_p, hdv_s⟩
          · iFrame!
        · iIntros %rf2 %rv2 hpost2
          iClear hdv2
          rcases hdv_f : decodeVarint restIn with edv | ⟨v, rest'⟩
          · dsimp only
            iDestruct hpost2 as ⟨%pa', %sa', %hp2, h1_p, hu150_16, hdata'', herr, hh2⟩
            rcases hp2 with ⟨hrf2, hpa', hsa'⟩
            iDestruct (err_ptr_ne_zero (block := block) (errPtr := rv2) (k := 0)) with [herr] as [%hrv2_ne herr]
            obtain ⟨hlin, e, hmm, hbp, hbs⟩ :=
              loopU_err_of_field protoPrefixStep_versionNegotiationPB_mergeField
                hdv0 hlen_le hgt hdk_t (hmf_dv_err edv rfl hdv_f) hloop_eq hbud
            subst hlin
            have hep_b := ($depsId).codec.errPhys_bounds; have hes_b := ($depsId).codec.errSlots_bounds
            rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
            have ⟨_, hp_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
            have ⟨_, hs_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
            dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed] at hbp hbs
            rw [hmm] at hbp hbs; dsimp only at hbp hbs
            wp_steps; wp_branch hbz
            · exfalso; simp [hrf2] at hbz
            · wp_block; wp_branch hcbz
              · exfalso; exact hrv2_ne (by simpa using hcbz)
              · wp_block; dsimp only [$irErr:ident]; wp_jump
                iMod (ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)) with [h1_p] as ha1
                have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) = ptsToUninit (ab 0) 0x160 :=
                  (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
                iDestruct (hreclose_vec) with [hdata'' hvs'] as hvec
                iDestruct (vnFlexOwn_to_vnOwn fr block (ab 0 + 0x160#64) vnCur) with [hvn'] as hvn_own
                iApply (wp_ds_vn_push ($depsId) vecHdrPtr sretPtr dq bs physAvail slotsAvail ab $errBidLit (by decide) curM vnCur
                  rv2 0 pa' sa' rfl (by decide) (vn_mf_err_to_dec bs hbs_ne hcur_ne hdk_top hloop_top hmm) hab hsret_b
                  (bud_field_varint_err2 hep_b.1 hep_b.2.1 hbp hpa').1 (bud_field_varint_err2 hes_b.1 hes_b.2.1 hbs hsa').1
                  (hp_eb _ (bud_field_varint_err2 hep_b.1 hep_b.2.1 hbp hpa').2) (hs_eb _ (bud_field_varint_err2 hes_b.1 hes_b.2.1 hbs hsa').2))
                rw [← hu160_m]; iFrame!
          · dsimp only
            iDestruct hpost2 as [%hp2 hcu'' hdata'' hh2]
            rcases hp2 with ⟨hrf2, hrv2⟩; subst rv2
            have hlt_v := decodeVarint_length_lt hdv_f
            have ⟨hloop', hbud'⟩ :=
              loopU_ok_of_field protoPrefixStep_versionNegotiationPB_mergeField hgt hdk_t
                (hmf_dv_ok v rest' rfl hdv_f)
                (costP := 0) (costS := 0) (nextF := fr) (nextPhys := paIn) (nextSlots := saIn)
                (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun _ => rfl)
                (Nat.sub_le _ _) (Nat.sub_le _ _) hloop_eq hbud
            wp_steps; wp_branch hbz
            · dsimp only [VersionNegotiationFlexOwn, ptsToU32]
              iDestruct hvn' as ⟨%pad, %hpadp, hauth, hcp, hdir, hmin, hpadpt⟩
              have h184_a : (ab 0 + 0x160#64) + 0x24#64 = ab 0 + 0x184#64 := by fast_bv
              have h188_a : (ab 0 + 0x160#64) + 0x28#64 = ab 0 + 0x188#64 := by fast_bv
              iDestruct (Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes32 vnCur.direction)) h184_a)) with [hdir] as hdir
              iDestruct (Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes32 vnCur.minVersion)) h188_a)) with [hmin] as hmin
              wp_steps; dsimp only [$irOk:ident]; wp_jump
              wp_block; wp_branch hnz95
              · exfalso; simp at hnz95
              · iApply (ih (rest'.length - (rest0.length - len.toNat)) (by pm_omega)
                  fr ($updFn vnCur v) rest' paIn saIn _ (Nat.le_refl _) (by pm_omega)
                  (v8_after_call hv8') hloop' hbud')
                dsimp only [VnLivePre]; iFrame!
                dsimp only [VersionNegotiationFlexOwn, ptsToU32]
                iExists pad; iSplit; · exact hpadp
                · rw [show (ab 0 + 0x160#64) + 0x18#64 = ab 0 + BitVec.ofNat 64 (352 + 24) by fast_bv,
                      h184_a, h188_a,
                      show (ab 0 + 0x160#64) + 0x2c#64 = ab 0 + BitVec.ofNat 64 (352 + 44) by fast_bv]
                  iFrame!
            · exfalso; simp [hrf2] at hbz
  )

def_ds_vn_int32 wp_ds_vn_104 0
def_ds_vn_int32 wp_ds_vn_115 1

section VnInner

variable
  (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
  (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
  (hbs_ne : bs ≠ []) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
  (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
  (curM : PqRatchetState) (cur rest rest0 : List (BitVec 8)) (len : BitVec 64)
  (curPhys curSlots vnFuel : Nat)
  (ih : VnB96Cont deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
    (tailPost := tailPost) curM rest rest0 len curPhys curSlots vnFuel)
  (hrest_lt : rest.length < cur.length) (hcur_le : cur.length ≤ bs.length)
  (hdk_top : decodeKey cur = .ok ((1#32, .lengthDelimited), rest))
  (hbud_top : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
  (hloop_top : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
    mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT)
  (hdv0 : decodeVarint rest = .ok (len, rest0)) (hr0_le : rest0.length ≤ rest.length)
  (hlen_le : len.toNat ≤ rest0.length)

include hreclose_vec hab hbs_ne hbs_max hsret_b curM cur rest rest0 len curPhys curSlots vnFuel
  ih hrest_lt hcur_le hdk_top hbud_top hloop_top hdv0 hr0_le hlen_le

private theorem wp_ds_vn_112
    (fr : Bool) (vnCur : VersionNegotiationPB) (curIn restIn : List (BitVec 8))
    (keyVal : BitVec 64) (wt_f : WireType) (paIn saIn : Nat) (v8' : BitVec 128)
    (hfuel : curIn.length - (rest0.length - len.toNat) ≤ vnFuel)
    (hcurIn_le : curIn.length ≤ rest0.length) (hgt : rest0.length - len.toNat < curIn.length)
    (hlt_dv : restIn.length < curIn.length) (hv8' : v8'.truncate 64 = 1#64)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey curIn = .ok (((keyVal.truncate 32) >>> 3, wt_f), restIn))
    (hloop_eq : mergeLoopBin VersionNegotiationPB.mergeField
        (rest0.length - (rest0.length - len.toNat)) (curM.versionNegotiation.getD default)
        rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin VersionNegotiationPB.mergeField
        (curIn.length - (rest0.length - len.toNat)) vnCur curIn (rest0.length - len.toNat) 99)
    (hbud : LoopBudgetU mode VersionNegotiationPB.mergeField vnStepCanon
      deps.codec.stepPhys deps.codec.errPhys deps.codec.stepSlots deps.codec.errSlots 3
      curPhys curSlots (mode == .canon) (curM.versionNegotiation.getD default) rest 100
      fr vnCur curIn (rest0.length - len.toNat) 99 paIn saIn)
    (ht1 : (keyVal.truncate 32) >>> 3 ≠ 1#32) (ht2 : (keyVal.truncate 32) >>> 3 ≠ 2#32)
    (ht3 : (keyVal.truncate 32) >>> 3 ≠ 3#32) (ht4 : (keyVal.truncate 32) >>> 3 ≠ 4#32) :
    VnLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr vnCur restIn paIn saIn ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      112 [.i64 (keyVal &&& 7#64), .i64 (BitVec.zeroExtend 64 ((keyVal.truncate 32) >>> 3)),
           .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)),
           .i64 0x8000000000000006#64, .i64 sretPtr, .i64 nicheMinus2Word,
           .v128 v8', .i64 8#64, .i64 1#64, .i64 vecNoneNicheWord] := by
  let tag := (keyVal.truncate 32) >>> 3
  have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
  have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by pm_omega)
  have hrestIn_max : restIn.length ≤ deps.codec.maxWireLen := by pm_omega
  have h190_addr : (ab 0 + 0x160#64) + 0x30#64 = ab 0 + 0x190#64 := by fast_bv
  have h1e0_addr : (ab 0 + 0x160#64) + 0x80#64 = ab 0 + 0x1e0#64 := by fast_bv
  have hlin : mode = .linear :=
    loopU_step_not_canon hgt hdk (by
      unfold vnStepCanon
      simp only [beq_false_of_ne ht1, beq_false_of_ne ht2, beq_false_of_ne ht3,
        beq_false_of_ne ht4, Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte]) hbud
  subst hlin
  have hstk := deps.calleeStackU_bounds
  have hchk_sk := ds_chk_skipField pl deps.calleeStackU deps.codec.skipStack
    (Nat.le_trans deps.codec.baseCalleeStack_bounds.2.1 (hstk.2.2.2.2.2.2.1 rfl))
  have hsym_sk := ds_symAddr_7 pl deps.calleeStackU
  have ⟨hp_sk, hs_sk⟩ := loopBudgetU_has_step_lin hgt rfl hbud
  have hsk_spec := fnSpecAt_atom_add_zero (fnSpecAt_subSkipField
    (sub_skip_field_u_ok deps.codec rfl wt_f tag 99 (ab 1) (ab 0 + 0x150#64) dataPtr dq bs
      restIn paIn saIn hrestIn_max))
  rw [← hsym_sk] at hsk_spec
  dsimp only [VnLivePre]
  iStart as [#hc' ha' hcu' hd' hvs' hvn' hch' hin' hu2' hsr' hh'']
  iDestruct (hsk_spec) with [#hc'] as #hsk
  wp_steps
  wp_call (subSkipFieldV2Spec heap block wt_f tag 99 (ab 1) (ab 0 + 0x150#64) dataPtr dq bs
    restIn paIn saIn deps.codec.skipPhys deps.codec.skipSlots deps.codec.skipStack)
  dsimp only [subSkipFieldV2Spec, CallSpec.fn4, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hcu' hd' hh'']
  · iSplit
    · have := deps.codec.errPhys_bounds; have := deps.codec.errSlots_bounds
      have := deps.codec.stepPhys_bounds; have := deps.codec.stepSlots_bounds
      exact ⟨hwt_tr8.symm, by dsimp only [tag]; fast_bv, rfl, by decide, by decide, by pm_omega, by pm_omega⟩
    · iFrame!
  · iIntros %retSk hpostSk
    iClear hsk
    wp_steps; dsimp only [spqrDecodeState_ir_112]; wp_jump
    rcases hsk_r : skipField wt_f tag restIn 99 with e | rest'
    · dsimp only
      iDestruct hpostSk as ⟨%pa', %sa', %hpsk, h1_p, hu150_16, hdata'', herr, hh2⟩
      rcases hpsk with ⟨hpa', hsa'⟩
      iDestruct (err_ptr_ne_zero (block := block) (errPtr := retSk) (k := 0)) with [herr] as [%hret_ne herr]
      have hmf_e : VersionNegotiationPB.mergeField vnCur tag wt_f restIn 99 = .error e := by
        dsimp only [tag] at hsk_r ⊢
        simp only [VersionNegotiationPB.mergeField, beq_false_of_ne ht1, beq_false_of_ne ht2,
          beq_false_of_ne ht3, beq_false_of_ne ht4, Bool.false_eq_true, ↓reduceIte, hsk_r, Bind.bind, Except.bind]
      obtain ⟨_, eTop, hmm, hbp, hbs⟩ :=
        loopU_err_of_field protoPrefixStep_versionNegotiationPB_mergeField
          hdv0 hlen_le hgt hdk hmf_e hloop_eq hbud
      have hdec := vn_mf_err_to_dec bs hbs_ne hcur_ne hdk_top hloop_top hmm
      have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
      rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
      have ⟨_, hp_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
      have ⟨_, hs_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
      dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed] at hbp hbs
      rw [hmm] at hbp hbs; dsimp only at hbp hbs
      wp_block; wp_branch hnz95
      · iMod (ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)) with [h1_p] as ha1
        have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) = ptsToUninit (ab 0) 0x160 :=
          (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
        iDestruct (hreclose_vec) with [hdata'' hvs'] as hvec
        iDestruct (vnFlexOwn_to_vnOwn fr block (ab 0 + 0x160#64) vnCur) with [hvn'] as hvn_own
        iApply (wp_ds_177 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
          { curM with versionNegotiation := some vnCur } retSk 0 pa' sa' rfl (by decide)
          hdec hab hsret_b
          (bud_field_varint_err1 hep_b.1 hep_b.2.2 hbp hpa').1 (bud_field_varint_err1 hes_b.1 hes_b.2.2 hbs hsa').1
          (hp_eb _ (bud_field_varint_err1 hep_b.1 hep_b.2.2 hbp hpa').2) (hs_eb _ (bud_field_varint_err1 hes_b.1 hes_b.2.2 hbs hsa').2))
        rw [← hu160_m]; iFrame!
        dsimp only [PqRatchetStatePBOwn, OptVersionNegotiationPBOwn]
        iSplit
        · exact ab0_bnd hab0
        · rw [h190_addr, h1e0_addr]; iFrame!
      · exfalso; exact hret_ne (by simpa using hnz95)
    · dsimp only
      iDestruct hpostSk as [%hret0 hcu'' hdata'' hh2]
      have ⟨hlt_sk, _⟩ := skipField_suffix hsk_r
      have hmf_ok : VersionNegotiationPB.mergeField vnCur tag wt_f restIn 99 = .ok (vnCur, rest') := by
        dsimp only [tag] at hsk_r ⊢
        simp only [VersionNegotiationPB.mergeField, beq_false_of_ne ht1, beq_false_of_ne ht2,
          beq_false_of_ne ht3, beq_false_of_ne ht4, Bool.false_eq_true, ↓reduceIte, hsk_r, Bind.bind, Except.bind]
      have ⟨hloop', hbud'⟩ :=
        loopU_ok_of_field (mode := .linear) protoPrefixStep_versionNegotiationPB_mergeField hgt hdk hmf_ok
          (costP := 0) (costS := 0) (nextF := fr) (nextPhys := paIn) (nextSlots := saIn)
          (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun h => nomatch h)
          (Nat.sub_le _ _) (Nat.sub_le _ _) hloop_eq hbud
      wp_block; wp_branch hnz95
      · exfalso; simp [hret0] at hnz95
      · iApply (ih (rest'.length - (rest0.length - len.toNat)) (by pm_omega)
          fr vnCur rest' paIn saIn _ (Nat.le_refl _) (by pm_omega)
          (v8_after_call hv8') hloop' hbud')
        dsimp only [VnLivePre]; iFrame!

private theorem wp_ds_vn_93
    (fr : Bool) (vnCur : VersionNegotiationPB) (curIn restIn : List (BitVec 8))
    (keyVal : BitVec 64) (wt_f : WireType) (paIn saIn : Nat) (v8' : BitVec 128)
    (hfuel : curIn.length - (rest0.length - len.toNat) ≤ vnFuel)
    (hcurIn_le : curIn.length ≤ rest0.length) (hgt : rest0.length - len.toNat < curIn.length)
    (hlt_dv : restIn.length < curIn.length) (hv8' : v8'.truncate 64 = 1#64)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk4 : decodeKey curIn = .ok ((4#32, wt_f), restIn))
    (hloop_eq : mergeLoopBin VersionNegotiationPB.mergeField
        (rest0.length - (rest0.length - len.toNat)) (curM.versionNegotiation.getD default)
        rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin VersionNegotiationPB.mergeField
        (curIn.length - (rest0.length - len.toNat)) vnCur curIn (rest0.length - len.toNat) 99)
    (hbud : LoopBudgetU mode VersionNegotiationPB.mergeField vnStepCanon
      deps.codec.stepPhys deps.codec.errPhys deps.codec.stepSlots deps.codec.errSlots 3
      curPhys curSlots (mode == .canon) (curM.versionNegotiation.getD default) rest 100
      fr vnCur curIn (rest0.length - len.toNat) 99 paIn saIn)
    (cpInit : ChainParamsPB) (pad : List (BitVec 8))
    (hpad4 : pad.length = 4) (hcp_init : cpInit = vnCur.chainParams.getD default)
    (hcp_none : mode = .canon → vnCur.chainParams = none) :
    (ctx ∗ ptsToUninit (ab 0) 0x150 ∗
     ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs restIn ∗
     ptsTo dataPtr dq bs ∗ VecShell ∗
     MaybeZeroCapByteVecOwn fr block (ab 0 + 0x160#64) vnCur.authKey ∗
     ptsTo (ab 0 + 0x178#64) .full (leBytes32 1#32) ∗
     ChainParamsPBOwn block (ab 0 + 0x17c#64) .full cpInit ∗
     ptsToU32 ((ab 0 + 0x160#64) + 0x24#64) .full vnCur.direction ∗
     ptsToU32 ((ab 0 + 0x160#64) + 0x28#64) .full vnCur.minVersion ∗
     ptsTo ((ab 0 + 0x160#64) + 0x2c#64) .full pad ∗
     OptChainPBOwn block (ab 0 + 0x190#64) .full curM.chain ∗
     OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗ ptsToUninit sretPtr 0x160 ∗ heap paIn saIn) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      93 [.i64 (keyVal &&& 7#64), .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)),
          .i64 0x8000000000000006#64, .i64 sretPtr, .i64 nicheMinus2Word,
          .v128 v8', .i64 8#64, .i64 1#64, .i64 vecNoneNicheWord] := by
  have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
  have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by pm_omega)
  have hmax_lt := deps.codec.h_maxWireLen_lt
  have hrestIn_max : restIn.length ≤ deps.codec.maxWireLen := by pm_omega
  have hstk := deps.calleeStackU_bounds
  have hchk_cp := ds_chk_mergeCp pl deps.calleeStackU (deps.codec.stackNeedU 0 5136) hstk.1
  have hsym_cp := ds_symAddr_10 pl deps.calleeStackU
  have herr_imp : ∀ e, mergeMessage ChainParamsPB.mergeField wt_f cpInit restIn 99 = .error e →
      VersionNegotiationPB.mergeField vnCur 4#32 wt_f restIn 99 = .error e := fun e hsub => by
    subst hcp_init
    simp only [VersionNegotiationPB.mergeField,
      show (4#32 == 1#32) = false from rfl, show (4#32 == 2#32) = false from rfl,
      show (4#32 == 3#32) = false from rfl, beq_self_eq_true, ↓reduceIte,
      mergeOptMessage_err hsub, Bind.bind, Except.bind]; rfl
  have hok_imp : ∀ s' rest', mergeMessage ChainParamsPB.mergeField wt_f cpInit restIn 99 = .ok (s', rest') →
      ∃ nextM, VersionNegotiationPB.mergeField vnCur 4#32 wt_f restIn 99 = .ok (nextM, rest') :=
    fun s' rest' hsub => ⟨{ vnCur with chainParams := some s' }, by
      subst hcp_init
      simp only [VersionNegotiationPB.mergeField,
        show (4#32 == 1#32) = false from rfl, show (4#32 == 2#32) = false from rfl,
        show (4#32 == 3#32) = false from rfl, beq_self_eq_true, ↓reduceIte,
        mergeOptMessage_ok hsub, Bind.bind, Except.bind]; rfl⟩
  obtain ⟨hsub_p, hsub_s, hcan_cp, hsc_cp⟩ :=
    sub_msg_need_le_u (subMf := ChainParamsPB.mergeField) (subSc := chainParamsStepCanon)
      (subF0 := ()) (nextF := fr) (by decide : 1 ≤ 3) hgt hlt_dv hdk4
      herr_imp hok_imp (fun hc f' p s hsc => by
        have hnone := hcp_none hc
        have hdef : cpInit = default := by rw [hcp_init, hnone]; rfl
        subst hdef; unfold vnStepCanon at hsc
        simp only [show (4#32 == 1#32) = false from rfl, show (4#32 == 2#32) = false from rfl,
          show (4#32 == 3#32) = false from rfl, beq_self_eq_true, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte, hnone, Option.isNone_none, Bool.and_self] at hsc
        rcases hmc : mergeMsgCanon ChainParamsPB.mergeField chainParamsStepCanon wt_f () default restIn 99 with
          _ | ⟨u, cp, cs⟩
        · simp [hmc] at hsc
        · simp only [hmc, Option.some.injEq, Prod.mk.injEq] at hsc
          rcases hsc with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, u, rfl⟩)
      hbud
  iStart as [#hc' ha' hcu' hd' hvs' hauth hcp1 hcpv hdir hmin hpadpt hch' hin' hu2' hsr' hh'']
  have hcp_spec := fnSpecAt_atom_add_zero (fnSpecAt_subMessageMerge
    (sub_message_merge_u_ok
      (merge_chain_params_unified_atom_ok deps.codec (ab 0 + 380#64)
        (ab 1) (ab 0 + 0x150#64)
        (dataPtr + BitVec.ofNat 64 (bs.length - restIn.length)) dq cpInit restIn
        paIn saIn wt_f hrestIn_max hcan_cp deps.h_code_cp deps.h_ven_cp)))
  rw [← hsym_cp] at hcp_spec
  iDestruct (hcp_spec) with [#hc'] as #hcp_call
  wp_steps
  wp_call (subMessageMergeV2Spec ChainParamsPBOwn ChainParamsPBOwn ChainParamsPB.mergeField
    heap block wt_f 99 1 (ab 0 + 380#64) (ab 1) (ab 0 + 0x150#64) dataPtr dq cpInit bs restIn
    paIn saIn
    (msgPhysNeedU mode ChainParamsPB.mergeField chainParamsStepCanon deps.codec.stepPhys deps.codec.errPhys 1 wt_f () cpInit restIn 99)
    (msgSlotsNeedU mode ChainParamsPB.mergeField chainParamsStepCanon deps.codec.stepSlots deps.codec.errSlots 1 wt_f () cpInit restIn 99)
    (deps.codec.stackNeedU 0 5136))
  dsimp only [subMessageMergeV2Spec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hcpv hcu' hd' hh'']
  · iSplit
    · exact ⟨hwt_tr8.symm, rfl, rfl, by decide, Nat.lt_of_le_of_lt hrestIn_max hmax_lt, hsub_p, hsub_s⟩
    · iFrame!
  · iIntros %retCp hpostCp
    iClear hcp_call
    rcases hmc : mergeMessage ChainParamsPB.mergeField wt_f cpInit restIn 99 with e | ⟨cp', rest'⟩
    · dsimp only
      iDestruct hpostCp as ⟨%cpErr, %pa', %sa', %hpe, hcpErr, h1_p, hu150_16, hdata'', herr, hh2⟩
      rcases hpe with ⟨hpa', hsa'⟩
      iDestruct (err_ptr_ne_zero (block := block) (errPtr := retCp) (k := 1)) with [herr] as [%hret_ne herr]
      obtain ⟨hlin, eTop, hmm, hbp, hbs⟩ :=
        loopU_err_of_field protoPrefixStep_versionNegotiationPB_mergeField
          hdv0 hlen_le hgt hdk4 (herr_imp e hmc) hloop_eq hbud
      clear hcan_cp hsc_cp hcp_none; subst hlin
      have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
      rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
      have ⟨_, hp_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
      have ⟨_, hs_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
      dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed] at hbp hbs hpa' hsa'
      rw [hmm] at hbp hbs; rw [hmc] at hpa' hsa'; dsimp only at hbp hbs hpa' hsa'
      wp_steps; wp_branch hnz
      · iMod (ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)) with [h1_p] as ha1
        have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) = ptsToUninit (ab 0) 0x160 :=
          (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
        iDestruct (hreclose_vec) with [hdata'' hvs'] as hvec
        iDestruct (maybeZeroCapByteVec_to_spqrByteVecOwn fr block (ab 0 + 0x160#64) vnCur.authKey)
          with [hauth] as hauth_own
        iApply (wp_ds_vn_push deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 175 (by decide) curM
          { vnCur with chainParams := some cpErr } retCp 1 pa' sa' rfl (by decide)
          (vn_mf_err_to_dec bs hbs_ne hcur_ne hdk_top hloop_top hmm) hab hsret_b
          (bud_field_msg1_err2 hep_b.1 hbp hpa').1 (bud_field_msg1_err2 hes_b.1 hbs hsa').1
          (hp_eb _ (bud_field_msg1_err2 hep_b.1 hbp hpa').2) (hs_eb _ (bud_field_msg1_err2 hes_b.1 hbs hsa').2))
        rw [← hu160_m]; iFrame!
        dsimp only [VersionNegotiationPBOwn, OptChainParamsPBOwn, ChainParamsPBOwn, ptsToU32]
        iDestruct hcpErr as [%hcpb' hcp1 hcp2]
        iExists pad; iSplit
        · exact ⟨ab0_bnd hab0, hpad4⟩
        · rw [show (ab 0 + 0x160#64) + 0x18#64 = ab 0 + 0x178#64 by rw [BitVec.add_assoc]; rfl,
              show (ab 0 + 0x178#64) + 4#64 = ab 0 + 380#64 by rw [BitVec.add_assoc]; rfl,
              show (ab 0 + 376#64) + 8#64 = (ab 0 + 380#64) + 4#64 by simp only [BitVec.add_assoc]; rfl,
              show (ab 0 + 0x160#64) + 0x24#64 = ab 0 + BitVec.ofNat 64 (352 + 36) by rw [BitVec.add_assoc]; rfl,
              show (ab 0 + 0x160#64) + 0x28#64 = ab 0 + BitVec.ofNat 64 (352 + 40) by rw [BitVec.add_assoc]; rfl,
              show (ab 0 + 0x160#64) + 0x2c#64 = ab 0 + BitVec.ofNat 64 (352 + 44) by rw [BitVec.add_assoc]; rfl]
          iFrame
      · exfalso; exact hret_ne (by simpa using hnz)
    · dsimp only
      iDestruct hpostCp as ⟨%pa', %sa', %hpok, hcp', hcu'', hdata'', hh2⟩
      rcases hpok with ⟨hret0, hpa', hsa'⟩
      have ⟨hlt_cp, _⟩ := mergeMessage_suffix hmc
      have hmf_ok : VersionNegotiationPB.mergeField vnCur 4#32 wt_f restIn 99 =
          .ok ({ vnCur with chainParams := some cp' }, rest') := by
        subst hcp_init
        simp only [VersionNegotiationPB.mergeField,
          show (4#32 == 1#32) = false from rfl, show (4#32 == 2#32) = false from rfl,
          show (4#32 == 3#32) = false from rfl, beq_self_eq_true, ↓reduceIte,
          mergeOptMessage_ok hmc, Bind.bind, Except.bind]; rfl
      have ⟨hloop', hbud'⟩ :=
        sub_msg_ok_loopU protoPrefixStep_versionNegotiationPB_mergeField
          hgt hlt_dv hdk4 hmc hmf_ok hsc_cp hpa' hsa' hloop_eq hbud
      wp_steps; wp_branch hnz
      · exfalso; simp [hret0] at hnz
      · iApply (wp_ds_vn_94 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
          curM rest rest0 len curPhys curSlots vnFuel ih
          fr { vnCur with chainParams := some cp' } rest' pa' sa' _
          (by pm_omega) (by pm_omega) (v8_after_call hv8') hloop' hbud')
        dsimp only [VnLivePre]; iFrame!
        dsimp only [VersionNegotiationFlexOwn, OptChainParamsPBOwn, ChainParamsPBOwn, ptsToU32]
        iDestruct hcp' as [%hcpb' hcp1 hcp2]
        iExists pad; iSplit
        · exact ⟨add_bnd_v2 (p := ab 0) (off := 0x160) (sz := 0x30) (by pm_omega), hpad4⟩
        · rw [show (ab 0 + 0x160#64) + 0x18#64 = ab 0 + 0x178#64 by rw [BitVec.add_assoc]; rfl,
              show (ab 0 + 0x178#64) + 4#64 = ab 0 + 380#64 by rw [BitVec.add_assoc]; rfl,
              show (ab 0 + 376#64) + 8#64 = (ab 0 + 380#64) + 4#64 by simp only [BitVec.add_assoc]; rfl,
              show (ab 0 + 0x160#64) + 0x24#64 = ab 0 + BitVec.ofNat 64 (352 + 36) by rw [BitVec.add_assoc]; rfl,
              show (ab 0 + 0x160#64) + 0x28#64 = ab 0 + BitVec.ofNat 64 (352 + 40) by rw [BitVec.add_assoc]; rfl,
              show (ab 0 + 0x160#64) + 0x2c#64 = ab 0 + BitVec.ofNat 64 (352 + 44) by rw [BitVec.add_assoc]; rfl]
          iFrame

private theorem wp_ds_vn_110
    (fr : Bool) (vnCur : VersionNegotiationPB) (curIn restIn : List (BitVec 8))
    (keyVal : BitVec 64) (wt_f : WireType) (paIn saIn : Nat) (v8' : BitVec 128)
    (hfuel : curIn.length - (rest0.length - len.toNat) ≤ vnFuel)
    (hcurIn_le : curIn.length ≤ rest0.length) (hgt : rest0.length - len.toNat < curIn.length)
    (hlt_dv : restIn.length < curIn.length) (hv8' : v8'.truncate 64 = 1#64)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk4 : decodeKey curIn = .ok ((4#32, wt_f), restIn))
    (hloop_eq : mergeLoopBin VersionNegotiationPB.mergeField
        (rest0.length - (rest0.length - len.toNat)) (curM.versionNegotiation.getD default)
        rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin VersionNegotiationPB.mergeField
        (curIn.length - (rest0.length - len.toNat)) vnCur curIn (rest0.length - len.toNat) 99)
    (hbud : LoopBudgetU mode VersionNegotiationPB.mergeField vnStepCanon
      deps.codec.stepPhys deps.codec.errPhys deps.codec.stepSlots deps.codec.errSlots 3
      curPhys curSlots (mode == .canon) (curM.versionNegotiation.getD default) rest 100
      fr vnCur curIn (rest0.length - len.toNat) 99 paIn saIn) :
    VnLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr vnCur restIn paIn saIn ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      110 [.i64 (keyVal &&& 7#64), .v128 v8', .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)),
           .i64 0x8000000000000006#64, .i64 sretPtr, .i64 nicheMinus2Word,
           .i64 8#64, .i64 1#64, .i64 vecNoneNicheWord] := by
  have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
  dsimp only [VnLivePre]
  iStart as [#hctx hu150 hcurIn' hdata' hvs hvn hch hin hu2c0 hsret hh']
  dsimp only [VersionNegotiationFlexOwn]
  iDestruct hvn as ⟨%pad, %hpadp, hauth, hcp, hdir, hmin, hpadpt⟩
  rcases hpadp with ⟨_, hpad4⟩
  have h178_a : (ab 0 + 0x160#64) + 0x18#64 = ab 0 + 0x178#64 := by fast_bv
  iDestruct (Entails.of_eq (congrArg (fun a => OptChainParamsPBOwn a .full vnCur.chainParams) h178_a))
    with [hcp] as hcp
  rcases hcpv : vnCur.chainParams with _ | cp0
  · dsimp only [OptChainParamsPBOwn, ptsToU32]
    iDestruct hcp as ⟨%cpTail, %hcpp, htag, htail8⟩
    rcases hcpp with ⟨_, hcpTail8⟩
    wp_steps; wp_branch hbit
    · exfalso; revert hbit; decide
    · iMod (ptsTo_uninit_of_full (ab 0 + 0x178#64) (leBytes32 0#32)) with [htag] as hu_178
      iMod (ptsTo_uninit_of_full (ab 0 + BitVec.ofNat 64 (376 + 4)) cpTail) with [htail8] as hu_17c
      rw [length_leBytes32, hcpTail8]
      have hu12 : (ptsToUninit (ab 0 + 0x178#64) 4 ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (376 + 4)) 8) =
          (ptsToUninit (ab 0 + 0x178#64) 8 ∗ ptsToUninit (ab 0 + 0x180#64) 4) := by
        have h1 := (ptsToUninit_split_len (ab 0 + 0x178#64) 4 8 (by decide)).symm
        rw [show (ab 0 + 0x178#64) + BitVec.ofNat 64 4 = ab 0 + BitVec.ofNat 64 (376 + 4) by fast_bv] at h1
        have h2 := ptsToUninit_split_len (ab 0 + 0x178#64) 8 4 (by decide)
        rw [show (ab 0 + 0x178#64) + BitVec.ofNat 64 8 = ab 0 + 0x180#64 by fast_bv] at h2
        exact h1.trans h2
      iDestruct (Entails.of_eq hu12) with [hu_178 hu_17c] as [hu_178_8 hu_180_4]
      wp_steps; dsimp only [spqrDecodeState_ir_111]; wp_jump
      have h178_sp : ptsTo (ab 0 + 0x178#64) .full (leBytes64 1#64) =
          (ptsTo (ab 0 + 0x178#64) .full (leBytes32 1#32) ∗
           ptsTo (ab 0 + 0x17c#64) .full (leBytes32 0#32)) := by
        have h := ptsTo_append (addr := ab 0 + 0x178#64) (dq := .full)
          (bs1 := leBytes32 1#32) (bs2 := leBytes32 0#32) (by decide)
        rw [length_leBytes32, show (ab 0 + 0x178#64) + BitVec.ofNat 64 4 = ab 0 + 0x17c#64 by fast_bv] at h
        exact h
      iApply (wp_ds_vn_93 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
        hreclose_vec hab hbs_ne hbs_max hsret_b curM cur rest rest0 len curPhys curSlots vnFuel ih
        hrest_lt hcur_le hdk_top hbud_top hloop_top hdv0 hr0_le hlen_le
        fr vnCur curIn restIn keyVal wt_f paIn saIn v8' hfuel hcurIn_le hgt hlt_dv hv8' hwt_tr8 hdk4
        hloop_eq hbud default pad hpad4 (by rw [hcpv]; rfl) (fun _ => hcpv))
      rw [hv8', h178_sp,
          show (ab 0 + 0x160#64) + 0x24#64 = ab 0 + BitVec.ofNat 64 (352 + 36) by rw [BitVec.add_assoc]; rfl,
          show (ab 0 + 0x160#64) + 0x28#64 = ab 0 + BitVec.ofNat 64 (352 + 40) by rw [BitVec.add_assoc]; rfl,
          show (ab 0 + 0x160#64) + 0x2c#64 = ab 0 + BitVec.ofNat 64 (352 + 44) by rw [BitVec.add_assoc]; rfl]
      dsimp only [ChainParamsPBOwn, ptsToU32]
      rw [show (ab 0 + 0x17c#64) + 4#64 = ab 0 + 0x180#64 by rw [BitVec.add_assoc]; rfl]
      iFrame
  · have hlin : mode = .linear :=
      loopU_step_not_canon hgt hdk4 (by
        unfold vnStepCanon
        simp only [show (4#32 == 1#32) = false from rfl, show (4#32 == 2#32) = false from rfl,
          show (4#32 == 3#32) = false from rfl, beq_self_eq_true, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte, hcpv, Option.isNone_some, Bool.and_false]) hbud
    dsimp only [OptChainParamsPBOwn, ptsToU32]
    iDestruct hcp as [%hcpb htag hcp0]
    wp_steps; wp_branch hbit
    · iApply (wp_ds_vn_93 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
        hreclose_vec hab hbs_ne hbs_max hsret_b curM cur rest rest0 len curPhys curSlots vnFuel ih
        hrest_lt hcur_le hdk_top hbud_top hloop_top hdv0 hr0_le hlen_le
        fr vnCur curIn restIn keyVal wt_f paIn saIn v8' hfuel hcurIn_le hgt hlt_dv hv8' hwt_tr8 hdk4
        hloop_eq hbud cp0 pad hpad4 (by rw [hcpv]; rfl) (fun hc => by rw [hlin] at hc; cases hc))
      dsimp only [ChainParamsPBOwn, ptsToU32]
      rw [show ab 0 + 0x17c#64 = ab 0 + BitVec.ofNat 64 (376 + 4) by rfl,
          show (ab 0 + BitVec.ofNat 64 (376 + 4)) + 4#64 = ab 0 + BitVec.ofNat 64 (376 + 8) by rw [BitVec.add_assoc]; rfl,
          show (ab 0 + 0x160#64) + 0x24#64 = ab 0 + BitVec.ofNat 64 (352 + 36) by rw [BitVec.add_assoc]; rfl,
          show (ab 0 + 0x160#64) + 0x28#64 = ab 0 + BitVec.ofNat 64 (352 + 40) by rw [BitVec.add_assoc]; rfl,
          show (ab 0 + 0x160#64) + 0x2c#64 = ab 0 + BitVec.ofNat 64 (352 + 44) by rw [BitVec.add_assoc]; rfl]
      iFrame
    · exfalso; revert hbit; decide

private theorem wp_ds_vn_113
    (fr : Bool) (vnCur : VersionNegotiationPB) (curIn restIn : List (BitVec 8))
    (keyVal : BitVec 64) (wt_f : WireType) (paIn saIn : Nat) (v8' : BitVec 128)
    (hfuel : curIn.length - (rest0.length - len.toNat) ≤ vnFuel)
    (hcurIn_le : curIn.length ≤ rest0.length) (hgt : rest0.length - len.toNat < curIn.length)
    (hlt_dv : restIn.length < curIn.length) (hv8' : v8'.truncate 64 = 1#64)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk1 : decodeKey curIn = .ok ((1#32, wt_f), restIn))
    (hloop_eq : mergeLoopBin VersionNegotiationPB.mergeField
        (rest0.length - (rest0.length - len.toNat)) (curM.versionNegotiation.getD default)
        rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin VersionNegotiationPB.mergeField
        (curIn.length - (rest0.length - len.toNat)) vnCur curIn (rest0.length - len.toNat) 99)
    (hbud : LoopBudgetU mode VersionNegotiationPB.mergeField vnStepCanon
      deps.codec.stepPhys deps.codec.errPhys deps.codec.stepSlots deps.codec.errSlots 3
      curPhys curSlots (mode == .canon) (curM.versionNegotiation.getD default) rest 100
      fr vnCur curIn (rest0.length - len.toNat) 99 paIn saIn) :
    VnLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr vnCur restIn paIn saIn ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      113 [.i64 (keyVal &&& 7#64), .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)),
           .i64 0x8000000000000006#64, .i64 sretPtr, .i64 nicheMinus2Word,
           .v128 v8', .i64 8#64, .i64 1#64, .i64 vecNoneNicheWord] := by
  have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
  have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by pm_omega)
  have hmax_lt := deps.codec.h_maxWireLen_lt
  have hrestIn_max : restIn.length ≤ deps.codec.maxWireLen := by pm_omega
  have hstk := deps.calleeStackU_bounds
  have hchk_bm := ds_chk_bytesMerge pl deps.calleeStackU deps.codec.bytesStack hstk.2.2.2.1
  have hsym_bm := ds_symAddr_8 pl deps.calleeStackU
  have hbm_err_imp : ∀ e, mergeBytes wt_f restIn = .error e →
      VersionNegotiationPB.mergeField vnCur 1#32 wt_f restIn 99 = .error e := fun e hm => by
    simp only [VersionNegotiationPB.mergeField, beq_self_eq_true, ↓reduceIte, hm, Bind.bind, Except.bind]
  obtain ⟨hbm_p, hbm_s, hbm_can, hsc_bm⟩ :=
    bytes_step_budget_u deps.codec fr (nextF := false) hgt hdk1
      (by unfold vnStepCanon; simp only [beq_self_eq_true, ↓reduceIte]) hbud
  dsimp only [VnLivePre]
  iStart as [#hctx hu150 hcurIn' hdata' hvs hvn hch hin hu2c0 hsret hh']
  dsimp only [VersionNegotiationFlexOwn]
  iDestruct hvn as ⟨%pad, %hpadp, hauth, hcp, hdir, hmin, hpadpt⟩
  rcases hpadp with ⟨_, hpad4⟩
  have hbm_spec := fnSpecAt_atom_add_zero (fnSpecAt_subBytesMerge
    (sub_bytes_merge_u_ok deps.codec fr wt_f (ab 0 + 0x160#64) (ab 1) (ab 0 + 0x150#64)
      dataPtr dq vnCur.authKey bs restIn paIn saIn hrestIn_max hbm_can))
  rw [← hsym_bm] at hbm_spec
  iDestruct (hbm_spec) with [#hctx] as #hbm
  wp_steps
  wp_call (subBytesMergeV2Spec fr heap block wt_f (ab 0 + 0x160#64) (ab 1) (ab 0 + 0x150#64)
    dataPtr dq vnCur.authKey bs restIn paIn saIn
    (bytesCostP mode deps.codec.bytesPhys wt_f restIn)
    (bytesCostS mode deps.codec.bytesSlots wt_f restIn) deps.codec.bytesStack)
  dsimp only [subBytesMergeV2Spec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hauth hcurIn' hdata' hh']
  · iSplit; · exact ⟨hwt_tr8.symm, rfl, rfl, Nat.lt_of_le_of_lt hrestIn_max hmax_lt, hbm_p, hbm_s⟩
    · iFrame!
  · iIntros %retBm hpostBm
    iClear hbm
    rcases hmb : mergeBytes wt_f restIn with e | ⟨newBs, rest'⟩
    · dsimp only
      iDestruct hpostBm as ⟨%pa', %sa', %hpe, hauth_own, h1_p, hu150_16, hdata'', herr, hh2⟩
      rcases hpe with ⟨hpa', hsa'⟩
      iDestruct (err_ptr_ne_zero (block := block) (errPtr := retBm) (k := 0)) with [herr] as [%hret_ne herr]
      obtain ⟨hlin, eTop, hmm, hbp, hbs⟩ :=
        loopU_err_of_field protoPrefixStep_versionNegotiationPB_mergeField
          hdv0 hlen_le hgt hdk1 (hbm_err_imp e hmb) hloop_eq hbud
      clear hbm_can hsc_bm; subst hlin
      have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
      have hsp_b := deps.codec.stepPhys_bounds; have hss_b := deps.codec.stepSlots_bounds
      dsimp only [bytesCostP, bytesCostS, msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed] at hpa' hsa' hbp hbs
      rw [hmm] at hbp hbs; dsimp only at hbp hbs
      have ⟨hpa'_err, hpa'_rem⟩ := bud_field_bytes_err2 hep_b.1 hsp_b.2.1 hbp hpa'
      have ⟨hsa'_err, hsa'_rem⟩ := bud_field_bytes_err2 hes_b.1 hss_b.2.1 hbs hsa'
      rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
      have ⟨_, hp_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
      have ⟨_, hs_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
      wp_steps; wp_branch hcbz
      · exfalso; exact hret_ne (by simpa using hcbz)
      · wp_block; dsimp only [spqrDecodeState_ir_114]; wp_jump
        iMod (ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)) with [h1_p] as ha1
        have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) = ptsToUninit (ab 0) 0x160 :=
          (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
        iDestruct (hreclose_vec) with [hdata'' hvs] as hvec
        iApply (wp_ds_vn_push deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 170 (by decide) curM vnCur
          retBm 0 pa' sa' rfl (by decide) (vn_mf_err_to_dec bs hbs_ne hcur_ne hdk_top hloop_top hmm) hab hsret_b
          hpa'_err hsa'_err
          (hp_eb (pa' - 2 * prostErrStepPhys) hpa'_rem)
          (hs_eb (sa' - 2 * prostErrStepSlots) hsa'_rem))
        rw [← hu160_m]; iFrame!
        dsimp only [VersionNegotiationPBOwn]
        iExists pad; iSplit
        · exact ⟨add_bnd_v2 (p := ab 0) (off := 0x160) (sz := 0x30) (by pm_omega), hpad4⟩
        · rw [show (ab 0 + 0x160#64) + 0x18#64 = ab 0 + BitVec.ofNat 64 (352 + 24) by rw [BitVec.add_assoc]; rfl,
              show (ab 0 + 0x160#64) + 0x24#64 = ab 0 + BitVec.ofNat 64 (352 + 36) by rw [BitVec.add_assoc]; rfl,
              show (ab 0 + 0x160#64) + 0x28#64 = ab 0 + BitVec.ofNat 64 (352 + 40) by rw [BitVec.add_assoc]; rfl,
              show (ab 0 + 0x160#64) + 0x2c#64 = ab 0 + BitVec.ofNat 64 (352 + 44) by rw [BitVec.add_assoc]; rfl]
          iFrame!
    · dsimp only
      iDestruct hpostBm as ⟨%pa', %sa', %hpok, hauth', hcur'', hdata'', hh2⟩
      rcases hpok with ⟨hret0, hpa', hsa'⟩
      have ⟨hlt_mb, _⟩ := mergeBytes_suffix hmb
      have hmf_ok : VersionNegotiationPB.mergeField vnCur 1#32 wt_f restIn 99 =
          .ok ({ vnCur with authKey := newBs }, rest') := by
        simp only [VersionNegotiationPB.mergeField, beq_self_eq_true, ↓reduceIte, hmb, Bind.bind, Except.bind]
      have ⟨hloop', hbud'⟩ :=
        bytes_step_ok_loopU deps.codec protoPrefixStep_versionNegotiationPB_mergeField
          hgt hlt_dv (Nat.le_of_lt hlt_mb) hdk1 hmf_ok hsc_bm hpa' hsa' hloop_eq hbud
      wp_steps; wp_branch hcbz
      · iApply (wp_ds_vn_94 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
          curM rest rest0 len curPhys curSlots vnFuel ih
          false { vnCur with authKey := newBs } rest' pa' sa' _
          (by pm_omega) (by pm_omega) (v8_after_call hv8') hloop' hbud')
        dsimp only [VnLivePre]; iFrame!
        dsimp only [VersionNegotiationFlexOwn, MaybeZeroCapByteVecOwn]
        iExists pad; iSplit
        · exact ⟨add_bnd_v2 (p := ab 0) (off := 0x160) (sz := 0x30) (by pm_omega), hpad4⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show (ab 0 + 0x160#64) + 0x18#64 = ab 0 + BitVec.ofNat 64 (352 + 24) by rw [BitVec.add_assoc]; rfl,
              show (ab 0 + 0x160#64) + 0x24#64 = ab 0 + BitVec.ofNat 64 (352 + 36) by rw [BitVec.add_assoc]; rfl,
              show (ab 0 + 0x160#64) + 0x28#64 = ab 0 + BitVec.ofNat 64 (352 + 40) by rw [BitVec.add_assoc]; rfl,
              show (ab 0 + 0x160#64) + 0x2c#64 = ab 0 + BitVec.ofNat 64 (352 + 44) by rw [BitVec.add_assoc]; rfl]
          iFrame!
      · exfalso; simp [hret0] at hcbz

set_option hygiene false in
local macro "vn_dk_err_close" hdk:term:max ir:ident kNum:num tagW:term:max "[" payOpt:term:max* "]" : tactic => do
  if payOpt.size == 0 then
    `(tactic| (
      obtain ⟨hlin, e, hmm, hp4, hpa_rem, hs4, hsa_rem⟩ := vn_dk_budget deps hdv0 hlen_le hgt hloop_eq hbud $hdk
      subst hlin
      have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
      rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
      have ⟨_, hp_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
      have ⟨_, hs_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
      wp_steps; dsimp only [$ir:ident]; wp_jump
      iMod (forget_sub_cursor_v2 ab dataPtr bs restIn) with [hu150 hcurIn'] as [hu160 ha1]
      iDestruct (hreclose_vec) with [hdata' hvs] as hvec
      iDestruct (vnFlexOwn_to_vnOwn fr block (ab 0 + 0x160#64) vnCur) with [hvn] as hvn_own
      iApply (wp_ds_140_empty deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab curM vnCur
        $tagW paIn saIn rfl (vn_mf_err_to_dec bs hbs_ne hcur_ne hdk_top hloop_top hmm) hab hsret_b
        ⟨$kNum, by decide, by decide⟩
        (bud_err4_2 hep_b.1 hp4 hpa_rem).1 (bud_err4_2 hes_b.1 hs4 hsa_rem).1
        (hp_eb _ (bud_err4_2 hep_b.1 hp4 hpa_rem).2) (hs_eb _ (bud_err4_2 hes_b.1 hs4 hsa_rem).2))
      iFrame!))
  else
    let p := payOpt[0]!
    `(tactic| (
      obtain ⟨hlin, e, hmm, hp4, hpa_rem, hs4, hsa_rem⟩ := vn_dk_budget deps hdv0 hlen_le hgt hloop_eq hbud $hdk
      subst hlin
      have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
      rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
      have ⟨_, hp_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
      have ⟨_, hs_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
      iDestruct (Entails.of_eq (uninit_2c0_split16_v2 (ab 0) $p)) with [hu2c0] as [hu0 hu8 hud0 hu2f0]
      wp_steps; dsimp only [$ir:ident]; wp_jump
      iMod (forget_sub_cursor_v2 ab dataPtr bs restIn) with [hu150 hcurIn'] as [hu160 ha1]
      iDestruct (hreclose_vec) with [hdata' hvs] as hvec
      iDestruct (vnFlexOwn_to_vnOwn fr block (ab 0 + 0x160#64) vnCur) with [hvn] as hvn_own
      iApply (wp_ds_140 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab curM vnCur
        $tagW (leBytes64 $p) paIn saIn rfl (vn_mf_err_to_dec bs hbs_ne hcur_ne hdk_top hloop_top hmm)
        hab hsret_b (by simp) ⟨$kNum, by decide, by decide⟩
        (bud_err4_2 hep_b.1 hp4 hpa_rem).1 (bud_err4_2 hes_b.1 hs4 hsa_rem).1
        (hp_eb _ (bud_err4_2 hep_b.1 hp4 hpa_rem).2) (hs_eb _ (bud_err4_2 hes_b.1 hs4 hsa_rem).2))
      iFrame!))

set_option hygiene false in
local macro "vn_dispatch" fn:ident "[" extra:term:max* "]" : tactic =>
  `(tactic| (
    iApply ($fn deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
      hreclose_vec hab hbs_ne hbs_max hsret_b curM cur rest rest0 len curPhys curSlots vnFuel ih
      hrest_lt hcur_le hdk_top hbud_top hloop_top hdv0 hr0_le hlen_le
      fr vnCur curIn restIn keyVal wt_f paIn saIn _ hfuel hcurIn_le hgt hlt_dv hv8' $extra*)
    dsimp only [VnLivePre]; iFrame!))

private theorem wp_ds_vn_98
    (fr : Bool) (vnCur : VersionNegotiationPB) (curIn restIn : List (BitVec 8))
    (keyVal : BitVec 64) (paIn saIn : Nat) (v8' : BitVec 128)
    (hfuel : curIn.length - (rest0.length - len.toNat) ≤ vnFuel)
    (hcurIn_le : curIn.length ≤ rest0.length) (hgt : rest0.length - len.toNat < curIn.length)
    (hdv_k : decodeVarint curIn = .ok (keyVal, restIn))
    (hv8' : v8'.truncate 64 = 1#64)
    (hloop_eq : mergeLoopBin VersionNegotiationPB.mergeField
        (rest0.length - (rest0.length - len.toNat)) (curM.versionNegotiation.getD default)
        rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin VersionNegotiationPB.mergeField
        (curIn.length - (rest0.length - len.toNat)) vnCur curIn (rest0.length - len.toNat) 99)
    (hbud : LoopBudgetU mode VersionNegotiationPB.mergeField vnStepCanon
      deps.codec.stepPhys deps.codec.errPhys deps.codec.stepSlots deps.codec.errSlots 3
      curPhys curSlots (mode == .canon) (curM.versionNegotiation.getD default) rest 100
      fr vnCur curIn (rest0.length - len.toNat) 99 paIn saIn) :
    VnLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr vnCur restIn paIn saIn ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      98 [.i64 keyVal, .i64 0x8000000000000006#64, .v128 v8',
          .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 sretPtr, .i64 nicheMinus2Word,
          .i64 8#64, .i64 1#64, .i64 vecNoneNicheWord] := by
  have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by pm_omega)
  have hlt_dv := decodeVarint_length_lt hdv_k
  dsimp only [VnLivePre]
  iStart as [#hctx hu150 hcurIn' hdata' hvs hvn hch hin hu2c0 hsret hh']
  wp_steps
  wp_branch hhi32
  · vn_dk_err_close (decodeKey_err_of_hi32 hdv_k (by simpa using hhi32)) spqrDecodeState_ir_137 4 (0x8000000000000006#64 - 2#64) [keyVal]
  · have hhi_eq : keyVal >>> 32 = 0#64 := by simpa using hhi32
    wp_steps
    wp_branch hwt6
    · vn_dk_err_close (decodeKey_err_of_wt_ge6 hdv_k hhi_eq (wt_not_lt6 (by simpa using hwt6))) spqrDecodeState_ir_138 3 0x8000000000000003#64 [(keyVal &&& 7#64)]
    · have hwt_lt : (keyVal &&& 7#64).toNat < 6 := wt_lt6 (by simpa using hwt6)
      wp_steps
      wp_branch htag0
      · vn_dk_err_close (decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt (by simpa using htag0)) spqrDecodeState_ir_139 5 (0x8000000000000006#64 - 1#64) []
      · have htag_ne0 : (keyVal.truncate 32) >>> 3 ≠ 0#32 := by simpa using htag0
        obtain ⟨wt_f, hwt_tr8, hwt0, _, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
        let tag : BitVec 32 := (keyVal.truncate 32) >>> 3
        have htag_norm : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 keyVal) >>> 3) = tag := by
          dsimp only [tag]; fast_bv
        wp_steps
        wp_branch hgt2
        · wp_steps
          wp_branch ht3
          · have ht3_eq : tag = 3#32 := by rw [← htag_norm]; simpa using ht3
            have hdk3 : decodeKey curIn = .ok ((3#32, wt_f), restIn) := by rw [← ht3_eq]; exact hdk
            vn_dispatch wp_ds_vn_115 [hwt0 hdk3 hloop_eq hbud]
          · have ht3_ne : tag ≠ 3#32 := by rw [← htag_norm]; simpa using ht3
            wp_steps
            wp_branch ht4
            · have ht4_ne : tag ≠ 4#32 := by rw [← htag_norm]; simpa using ht4
              have hgt2' : BitVec.slt 2#32 tag = true := by rw [← htag_norm]; simpa using hgt2
              have ht1_ne : tag ≠ 1#32 := fun h => by rw [h] at hgt2'; revert hgt2'; decide
              have ht2_ne : tag ≠ 2#32 := fun h => by rw [h] at hgt2'; revert hgt2'; decide
              vn_dispatch wp_ds_vn_112 [hwt_tr8 hdk hloop_eq hbud ht1_ne ht2_ne ht3_ne ht4_ne]
            · have ht4_eq : tag = 4#32 := by rw [← htag_norm]; simpa using ht4
              have hdk4 : decodeKey curIn = .ok ((4#32, wt_f), restIn) := by rw [← ht4_eq]; exact hdk
              vn_dispatch wp_ds_vn_110 [hwt_tr8 hdk4 hloop_eq hbud]
        · wp_steps
          wp_branch ht1
          · have ht1_eq : tag = 1#32 := by rw [← htag_norm]; simpa using ht1
            have hdk1 : decodeKey curIn = .ok ((1#32, wt_f), restIn) := by rw [← ht1_eq]; exact hdk
            vn_dispatch wp_ds_vn_113 [hwt_tr8 hdk1 hloop_eq hbud]
          · have ht1_ne : tag ≠ 1#32 := by rw [← htag_norm]; simpa using ht1
            wp_steps
            wp_branch ht2
            · have ht2_ne : tag ≠ 2#32 := by rw [← htag_norm]; simpa using ht2
              have hle2 : BitVec.slt 2#32 tag = false := by rw [← htag_norm]; simpa using hgt2
              have ht3_ne : tag ≠ 3#32 := fun h => by rw [h] at hle2; revert hle2; decide
              have ht4_ne : tag ≠ 4#32 := fun h => by rw [h] at hle2; revert hle2; decide
              vn_dispatch wp_ds_vn_112 [hwt_tr8 hdk hloop_eq hbud ht1_ne ht2_ne ht3_ne ht4_ne]
            · have ht2_eq : tag = 2#32 := by rw [← htag_norm]; simpa using ht2
              have hdk2 : decodeKey curIn = .ok ((2#32, wt_f), restIn) := by rw [← ht2_eq]; exact hdk
              vn_dispatch wp_ds_vn_104 [hwt0 hdk2 hloop_eq hbud]

end VnInner

private theorem wp_ds_vn_loop (fuel : Nat)
    (hB2 : DsB2Cont deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      dataPtr VecShell fuel)
    (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
    (hbs_ne : bs ≠ []) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (curM : PqRatchetState) (cur rest rest0 : List (BitVec 8)) (len : BitVec 64)
    (curPhys curSlots : Nat)
    (hrest_fuel : rest.length ≤ fuel) (hrest_lt : rest.length < cur.length)
    (hcur_le : cur.length ≤ bs.length)
    (hvec_cur : pqMaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hlinks_cur : pqChainLinksLen curM + cur.length ≤ deps.maxEpochCap)
    (hdk_top : decodeKey cur = .ok ((1#32, .lengthDelimited), rest))
    (hbud_top : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
    (hloop_top : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT)
    (hdv0 : decodeVarint rest = .ok (len, rest0))
    (hr0_sub : rest0 = bs.drop (bs.length - rest0.length))
    (hr0_le : rest0.length ≤ rest.length) (hlen_le : len.toNat ≤ rest0.length) :
    ∀ (vnFuel : Nat) (fr : Bool) (vnCur : VersionNegotiationPB) (curIn : List (BitVec 8))
      (paIn saIn : Nat) (v8 : BitVec 128),
      curIn.length - (rest0.length - len.toNat) ≤ vnFuel →
      curIn.length ≤ rest0.length →
      v8.truncate 64 = 1#64 →
      mergeLoopBin VersionNegotiationPB.mergeField
          (rest0.length - (rest0.length - len.toNat)) (curM.versionNegotiation.getD default)
          rest0 (rest0.length - len.toNat) 99 =
        mergeLoopBin VersionNegotiationPB.mergeField
          (curIn.length - (rest0.length - len.toNat)) vnCur curIn (rest0.length - len.toNat) 99 →
      LoopBudgetU mode VersionNegotiationPB.mergeField vnStepCanon
        deps.codec.stepPhys deps.codec.errPhys deps.codec.stepSlots deps.codec.errSlots 3
        curPhys curSlots (mode == .canon) (curM.versionNegotiation.getD default) rest 100
        fr vnCur curIn (rest0.length - len.toNat) 99 paIn saIn →
      VnLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr vnCur curIn paIn saIn ⊢
      DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
        96 (vnB96Args (BitVec.ofNat 64 (rest0.length - len.toNat)) sretPtr v8) := by
  intro vnFuel
  induction vnFuel using Nat.strongRecOn with
  | ind vnFuel ih =>
    intro fr vnCur curIn paIn saIn v8 hfuel hcurIn_le hv8 hloop_eq hbud
    have ⟨hab0, _, hab1, _⟩ := ds_alloca_bounds hab
    have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by pm_omega)
    have hmax_lt := deps.codec.h_maxWireLen_lt
    have hbs_lt : bs.length < 2 ^ 64 := Nat.lt_trans (Nat.lt_of_le_of_lt hbs_max hmax_lt) (by decide)
    have hcurIn_lt64 : curIn.length < 2 ^ 64 := by pm_omega
    have hlim_lt64 : rest0.length - len.toNat < 2 ^ 64 := by pm_omega
    have hstk := deps.calleeStackU_bounds
    have hchk_dv := ds_chk_decodeVarint pl deps.calleeStackU deps.codec.varintStack hstk.2.2.1
    have hsym_dv := ds_symAddr_9 pl deps.calleeStackU
    have hsym_sk := ds_symAddr_7 pl deps.calleeStackU
    have hchk_bm := ds_chk_bytesMerge pl deps.calleeStackU deps.codec.bytesStack hstk.2.2.2.1
    have hsym_bm := ds_symAddr_8 pl deps.calleeStackU
    have hchk_cp := ds_chk_mergeCp pl deps.calleeStackU (deps.codec.stackNeedU 0 5136) hstk.1
    have hsym_cp := ds_symAddr_10 pl deps.calleeStackU
    have h158_addr : (ab 0 + 0x150#64) + 8#64 = ab 0 + 0x158#64 := by fast_bv
    have h190_addr : (ab 0 + 0x160#64) + 0x30#64 = ab 0 + 0x190#64 := by fast_bv
    have h1e0_addr : (ab 0 + 0x160#64) + 0x80#64 = ab 0 + 0x1e0#64 := by fast_bv
    dsimp only [VnLivePre]
    iStart as [#hctx hu150 hcur hdata hvs hvn hch hin hu2c0 hsret hh]
    dsimp only [ProstSubCursorOwn, ProstBufCursorOwn, ptsToU64]
    iDestruct hcur as [%hsub [%hbuf h1 h150 h158]]
    iDestruct (Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes64 (BitVec.ofNat 64 curIn.length))) h158_addr))
      with [h158] as h158
    wp_steps
    have hcur_back : (ptsTo (ab 1) .full (leBytes64 (ab 0 + 0x150#64)) ∗
        ptsTo (ab 0 + 0x150#64) .full (leBytes64 (dataPtr + BitVec.ofNat 64 (bs.length - curIn.length))) ∗
        ptsTo (ab 0 + 0x158#64) .full (leBytes64 (BitVec.ofNat 64 curIn.length))) ⊢
        ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs curIn := by
      dsimp only [ProstSubCursorOwn, ProstBufCursorOwn, ptsToU64]
      iStart as [a b c]; iSplit; · exact hsub
      · iSplit; · exact hbuf
        · rw [h158_addr]; iFrame!
    iDestruct (hcur_back) with [h1 h150 h158] as hcur
    wp_branch hls
    · -- B125: `curIn.length ≤ endLen`
      wp_block
      wp_branch heq
      · -- `curIn.length == endLen`: exit VN loop -> `B123`!
        have heq_lim : curIn.length = rest0.length - len.toNat := by
          simpa [ofNat_eq_iff hcurIn_lt64 hlim_lt64] using heq
        have ⟨hmm, hpa_ok, hsa_ok⟩ :=
          loopU_exit_ok protoPrefixStep_versionNegotiationPB_mergeField hdv0 hlen_le heq_lim hloop_eq hbud
        have hcur_eq_drop : rest0.drop len.toNat = curIn := by
          rw [hr0_sub, List.drop_drop, hsub.2.2]; congr 1; pm_omega
        rw [hcur_eq_drop] at hmm
        obtain ⟨hc_le_rest, hcur_sub_rest⟩ := mergeMessage_suffix hmm
        have hmf : PqRatchetState.mergeField curM 1#32 .lengthDelimited rest RECURSION_LIMIT =
            .ok ({ curM with versionNegotiation := some vnCur }, curIn) := by
          simp only [PqRatchetState.mergeField, RECURSION_LIMIT, show (1#32 == 1#32) = true from rfl,
            ↓reduceIte, mergeOptMessage_ok hmm, Bind.bind, Except.bind]
        have hbud_next := top_vn_exit_u hcur_ne hdk_top hrest_lt hcur_le
          (Nat.le_of_lt hc_le_rest) hmm hbud_top hpa_ok hsa_ok
        iDestruct (vnFlexOwn_to_vnOwn fr block (ab 0 + 0x160#64) vnCur) with [hvn] as hvn_own
        rw [← heq_lim]
        iApply (wp_ds_123 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab dataPtr VecShell fuel
          hB2 hreclose_vec hab hbs_ne hbs_lt hsret_b { curM with versionNegotiation := some vnCur }
          curIn paIn saIn v8 (by pm_omega) (by pm_omega) hsub.2.2
          (by dsimp only [pqMaxVecLen] at hvec_cur ⊢; pm_omega)
          (by dsimp only [pqChainLinksLen] at hlinks_cur ⊢; pm_omega)
          hv8 hbud_next (hloop_top.trans (topLoopBin_step_ok hcur_ne hdk_top hmf)))
        iFrame!
        dsimp only [PqRatchetStatePBOwn, OptVersionNegotiationPBOwn]
        iSplit
        · exact add_bnd_v2 (p := ab 0) (off := 0x160) (sz := 0x160) (by pm_omega)
        · rw [h190_addr, h1e0_addr]; iFrame!
      · -- `curIn.length < endLen`: EOF error -> `B126 -> B208 -> B140`
        have hle_lim : curIn.length ≤ rest0.length - len.toNat := by
          simpa [ofNat_le_iff hcurIn_lt64 hlim_lt64] using hls
        have hne_lim : curIn.length ≠ rest0.length - len.toNat := by
          simpa [ofNat_eq_iff hcurIn_lt64 hlim_lt64] using heq
        obtain ⟨hlin, e, hmm, _, _, _, _⟩ :=
          loopU_err_of_eof protoPrefixStep_versionNegotiationPB_mergeField hdv0 hlen_le hle_lim hne_lim hloop_eq hbud
        subst hlin
        have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
        have hnone : mergeLoopBin VersionNegotiationPB.mergeField
            (curIn.length - (rest0.length - len.toNat)) vnCur curIn (rest0.length - len.toNat) 99 = none := by
          rw [mergeLoopBin.eq_def]; simp [hle_lim, beq_false_of_ne hne_lim]
        have ⟨hp4, hpa_rem⟩ := loopBudget_err4 hnone hbud.1
        have ⟨hs4, hsa_rem⟩ := loopBudget_err4 hnone hbud.2
        unfold mergePhysNeed at hpa_rem hsa_rem; rw [hmm] at hpa_rem hsa_rem; dsimp only at hpa_rem hsa_rem
        rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
        have ⟨_, hp_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
        have ⟨_, hs_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
        wp_block; dsimp only [spqrDecodeState_ir_126]; wp_jump
        wp_steps; dsimp only [spqrDecodeState_ir_208]; wp_jump
        iMod (forget_sub_cursor_v2 ab dataPtr bs curIn) with [hu150 hcur] as [hu160 ha1]
        iDestruct (hreclose_vec) with [hdata hvs] as hvec
        iDestruct (vnFlexOwn_to_vnOwn fr block (ab 0 + 0x160#64) vnCur) with [hvn] as hvn_own
        iApply (wp_ds_140_empty deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab curM vnCur
          (0x8000000000000006#64 + 2#64)
          paIn saIn rfl (vn_mf_err_to_dec bs hbs_ne hcur_ne hdk_top hloop_top hmm) hab hsret_b ⟨8, by decide, by decide⟩
          (bud_err4_2 hep_b.1 hp4 hpa_rem).1 (bud_err4_2 hes_b.1 hs4 hsa_rem).1
          (hp_eb _ (bud_err4_2 hep_b.1 hp4 hpa_rem).2) (hs_eb _ (bud_err4_2 hes_b.1 hs4 hsa_rem).2))
        iFrame!
    · -- B97: `endLen < curIn.length` -> decode key varint!
      have hgt : rest0.length - len.toNat < curIn.length := by
        have : ¬ (curIn.length ≤ rest0.length - len.toNat) := by
          simpa [ofNat_le_iff hcurIn_lt64 hlim_lt64] using hls
        pm_omega
      have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps.codec hgt hbud
      have hcurIn_max : curIn.length ≤ deps.codec.maxWireLen := by pm_omega
      have hdv_spec := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
        (sub_decode_varint_u_ok deps.codec (ab 1) (ab 0 + 0x150#64) dataPtr dq bs curIn paIn saIn hcurIn_max
          (loopBudgetU_decode_varint_ok_or_lin hgt hbud)))
      rw [← hsym_dv] at hdv_spec
      iDestruct (hdv_spec) with [#hctx] as #hdv
      wp_steps
      wp_call (subDecodeVarintV2Spec heap block (ab 1) (ab 0 + 0x150#64) dataPtr dq bs curIn
        paIn saIn deps.codec.varintPhys deps.codec.varintSlots deps.codec.varintStack)
      dsimp only [subDecodeVarintV2Spec, CallSpec.fn1_pair, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
      iSplitL [hcur hdata hh]
      · iSplit
        · exact ⟨rfl, hdv_p, hdv_s⟩
        · iFrame!
      · iIntros %rFlag %rVal hpostDv
        rcases hdv_k : decodeVarint curIn with edv | ⟨keyVal, restIn⟩
        · -- `decodeVarint` error -> `B177`
          dsimp only
          iDestruct hpostDv as ⟨%pa', %sa', %hpdv, h1_p, hu150_16, hdata', herr, hh'⟩
          rcases hpdv with ⟨hrFlag, hpa', hsa'⟩
          obtain ⟨hlin, e, hmm, hp4, hpa_rem, hs4, hsa_rem⟩ :=
            vn_dk_budget deps hdv0 hlen_le hgt hloop_eq hbud
              (by simp [decodeKey, hdv_k, Bind.bind, Except.bind, Except.toOption])
          subst hlin
          have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
          rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
          have ⟨_, hp_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
          have ⟨_, hs_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
          wp_steps
          wp_branch hbit1
          · iMod (ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)) with [h1_p] as ha1
            have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) = ptsToUninit (ab 0) 0x160 :=
              (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
            iDestruct (hreclose_vec) with [hdata' hvs] as hvec
            iDestruct (vnFlexOwn_to_vnOwn fr block (ab 0 + 0x160#64) vnCur) with [hvn] as hvn_own
            iApply (wp_ds_177 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
              { curM with versionNegotiation := some vnCur } rVal 0 pa' sa' rfl (by decide)
              (vn_mf_err_to_dec bs hbs_ne hcur_ne hdk_top hloop_top hmm) hab hsret_b
              (bud_err4_varint_1 hep_b.1 hep_b.2.1 hp4 hpa_rem hpa').1 (bud_err4_varint_1 hes_b.1 hes_b.2.1 hs4 hsa_rem hsa').1
              (hp_eb _ (bud_err4_varint_1 hep_b.1 hep_b.2.1 hp4 hpa_rem hpa').2) (hs_eb _ (bud_err4_varint_1 hes_b.1 hes_b.2.1 hs4 hsa_rem hsa').2))
            rw [← hu160_m]; iFrame!
            dsimp only [PqRatchetStatePBOwn, OptVersionNegotiationPBOwn]
            iSplit
            · exact add_bnd_v2 (p := ab 0) (off := 0x160) (sz := 0x160) (by pm_omega)
            · rw [h190_addr, h1e0_addr]; iFrame!
          · exfalso; simp [hrFlag] at hbit1
        · -- `decodeVarint` ok `(keyVal, restIn)` -> `B98..B101`
          dsimp only
          iDestruct hpostDv as [%hpdv hcurIn' hdata' hh']
          rcases hpdv with ⟨hrFlag, hrVal⟩
          subst rVal
          have hlt_dv := decodeVarint_length_lt hdv_k
          wp_steps
          wp_branch hbit1
          · exfalso; simp [hrFlag] at hbit1
          · -- B98: delegate to `wp_ds_vn_98`
            iApply (wp_ds_vn_98 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
              hreclose_vec hab hbs_ne hbs_max hsret_b curM cur rest rest0 len curPhys curSlots vnFuel ih
              hrest_lt hcur_le hdk_top hbud_top hloop_top hdv0 hr0_le hlen_le
              fr vnCur curIn restIn keyVal paIn saIn _ hfuel hcurIn_le hgt hdv_k
              (v8_after_call hv8) hloop_eq hbud)
            dsimp only [VnLivePre]; iFrame!

private theorem wp_ds_11 (fuel : Nat)
    (hB2 : DsB2Cont deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      dataPtr VecShell fuel)
    (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
    (hbs_ne : bs ≠ []) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (curM : PqRatchetState) (cur rest : List (BitVec 8)) (wt : WireType)
    (curPhys curSlots : Nat) (v8 : BitVec 128)
    (hrest_fuel : rest.length ≤ fuel) (hrest_lt : rest.length < cur.length)
    (hcur_le : cur.length ≤ bs.length)
    (hvec_cur : pqMaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hlinks_cur : pqChainLinksLen curM + cur.length ≤ deps.maxEpochCap)
    (hv8 : v8.truncate 64 = 1#64)
    (hdk_top : decodeKey cur = .ok ((1#32, wt), rest))
    (hbud_top : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
    (hloop_top : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT) :
    VnLivePre deps sretPtr dataPtr dq bs ab VecShell curM (mode == .canon)
      (curM.versionNegotiation.getD default) rest curPhys curSlots ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      11 [.i64 (wt.toU32.setWidth 64), .i64 0x8000000000000006#64, .i64 sretPtr,
          .i64 nicheMinus2Word, .v128 v8, .i64 8#64, .i64 1#64, .i64 vecNoneNicheWord] := by
  have ⟨hab0, _, hab1, _⟩ := ds_alloca_bounds hab
  have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by pm_omega)
  have hrest_max : rest.length ≤ deps.codec.maxWireLen := by pm_omega
  have hmax_lt := deps.codec.h_maxWireLen_lt
  have hstk := deps.calleeStackU_bounds
  have hchk_dv := ds_chk_decodeVarint pl deps.calleeStackU deps.codec.varintStack hstk.2.2.1
  have hsym_dv := ds_symAddr_9 pl deps.calleeStackU
  dsimp only [VnLivePre]
  iStart as [#hctx hu150 hcur hdata hvs hvn hch hin hu2c0 hsret hh]
  wp_steps
  wp_branch hwt2
  · -- `wt ≠ .lengthDelimited` -> `B147 -> B141 -> B177`
    have hwt_ne : wt ≠ .lengthDelimited := fun h => by subst h; revert hwt2; decide
    have hlin : mode = .linear := by
      cases mode with
      | linear => rfl
      | canon =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmc, _⟩ := top_vn_canon_peel hcur_ne hdk_top hbud_top
        cases wt <;> simp_all [mergeMsgCanon]
    subst hlin
    have hmm : mergeMessage VersionNegotiationPB.mergeField wt (curM.versionNegotiation.getD default) rest 100 =
        .error (.unexpectedWireType .lengthDelimited wt) := by
      cases wt <;> simp_all [mergeMessage, checkWireType, Bind.bind, Except.bind]
    have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
    rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
    have ⟨hp_sub, hp_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
    have ⟨hs_sub, hs_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
    iDestruct (Entails.of_eq (uninit_2c0_split10_v2 (ab 0))) with [hu2c0] as [hu0 hu8 hu9 hua hu2f0]
    wp_steps; dsimp only [spqrDecodeState_ir_147]; wp_jump
    let b0 : BitVec 8 := (wt.toU32.setWidth 64).truncate 8
    let initBs := leBytes64 0x8000000000000006#64 ++ [b0, 2#8]
    have hinit_len : initBs.length = 10 := by simp [initBs]
    have hjoin : (ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 0x8000000000000006#64) ∗
        ptsTo (ab 0 + 0x2c8#64) .full [b0] ∗ ptsTo (ab 0 + 0x2c9#64) .full [2#8]) =
        ptsTo (ab 0 + 0x2c0#64) .full initBs := by
      have h1 := (ptsTo_append (addr := ab 0 + 0x2c8#64) (dq := .full) (bs1 := [b0]) (bs2 := [2#8]) (by simp)).symm
      rw [show (ab 0 + 0x2c8#64) + BitVec.ofNat 64 [b0].length = ab 0 + 0x2c9#64 by
          simp only [List.length_cons, List.length_nil]; fast_bv] at h1
      have h2 := (ptsTo_append (addr := ab 0 + 0x2c0#64) (dq := .full)
        (bs1 := leBytes64 0x8000000000000006#64) (bs2 := [b0, 2#8]) (by simp)).symm
      rw [length_leBytes64, show (ab 0 + 0x2c0#64) + BitVec.ofNat 64 8 = ab 0 + 0x2c8#64 by fast_bv] at h2
      rw [h1, show [b0] ++ [2#8] = [b0, 2#8] from rfl, h2]
    iMod (forget_sub_cursor_v2 ab dataPtr bs rest) with [hu150 hcur] as [hu160 ha1]
    iDestruct (hreclose_vec) with [hdata hvs] as hvec
    iDestruct (vnFlexOwn_to_vnOwn false block (ab 0 + 0x160#64) (curM.versionNegotiation.getD default)) with [hvn] as hvn_own
    iApply (wp_ds_141 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab curM
      (curM.versionNegotiation.getD default) initBs curPhys curSlots rfl (vn_mf_err_to_dec bs hbs_ne hcur_ne hdk_top hloop_top hmm) hab hsret_b
      (by rw [hinit_len]; decide) (by rw [hinit_len]; decide) ?_
      (bud_top_err2 hep_b.1 hp_sub).1 (bud_top_err2 hes_b.1 hs_sub).1
      (hp_eb _ (bud_top_err2 hep_b.1 hp_sub).2) (hs_eb _ (bud_top_err2 hes_b.1 hs_sub).2))
    · rw [← hjoin, hinit_len, show 0x2c0 + 10 = 0x2ca from rfl, show (48 - 10 : Nat) = 38 from rfl]
      dsimp only [b0]
      rw [show (2#8 : BitVec 8) = BitVec.truncate 8 2#32 from rfl]
      iFrame!
    · refine ⟨6, by decide, ?_⟩; dsimp only [initBs]
      rw [List.take_append_of_le_length (by rw [length_leBytes64]),
          List.take_of_length_le (by rw [length_leBytes64])]; rfl
  · -- `wt = .lengthDelimited`: `B12` calls `decode_varint` for length
    have hwt_ld : wt = .lengthDelimited := by cases wt <;> simp_all [WireType.toU32]
    subst hwt_ld
    have ⟨hp_ent, hs_ent, hdv_ok, hcan_info⟩ :
        msgPhysNeedU mode VersionNegotiationPB.mergeField vnStepCanon deps.codec.stepPhys deps.codec.errPhys 3
          .lengthDelimited (mode == .canon) (curM.versionNegotiation.getD default) rest 100 ≤ curPhys ∧
        msgSlotsNeedU mode VersionNegotiationPB.mergeField vnStepCanon deps.codec.stepSlots deps.codec.errSlots 3
          .lengthDelimited (mode == .canon) (curM.versionNegotiation.getD default) rest 100 ≤ curSlots ∧
        (mode = .linear ∨ ∃ v r, decodeVarint rest = .ok (v, r)) ∧
        (mode = .canon →
          (mergeMsgCanon VersionNegotiationPB.mergeField vnStepCanon .lengthDelimited (mode == .canon)
            (curM.versionNegotiation.getD default) rest 100).isSome = true) := by
      cases mode with
      | linear =>
        rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
        have ⟨hp_sub, _, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
        have ⟨hs_sub, _, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
        dsimp only [msgPhysNeedU, msgSlotsNeedU]
        exact ⟨Nat.le_trans (mergePhysNeed_le_linear _ _ _ _ _ _ _ _) (by pm_omega),
          Nat.le_trans (mergePhysNeed_le_linear _ _ _ _ _ _ _ _) (by pm_omega),
          Or.inl rfl, fun h => nomatch h⟩
      | canon =>
        obtain ⟨hvn0, _, _, subP, subS, rp, rs, _, _, _, _, hmc, _, _, _, _, hcp, hcs⟩ :=
          top_vn_canon_peel hcur_ne hdk_top hbud_top
        rw [hvn0, Option.getD_none]
        dsimp only [msgPhysNeedU, msgSlotsNeedU]
        rw [show (BudgetMode.canon == BudgetMode.canon) = true from rfl, hmc]; dsimp only
        exact ⟨by pm_omega, by pm_omega, entry_dv_ok_or_lin (fun _ => by rw [hmc]; rfl), fun _ => rfl⟩
    have hdv_p : deps.codec.varintPhys ≤ curPhys := by
      cases mode with
      | linear =>
        rcases hbud_top with ⟨hp_need, _, hp_cur, _⟩
        have ⟨hp_sub, _, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
        have := deps.codec.errPhys_bounds; pm_omega
      | canon => rw [(deps.codec.h_canon_varint rfl).1]; exact Nat.zero_le _
    have hdv_s : deps.codec.varintSlots ≤ curSlots := by
      cases mode with
      | linear =>
        rcases hbud_top with ⟨_, hs_need, _, hs_cur⟩
        have ⟨hs_sub, _, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
        have := deps.codec.errSlots_bounds; pm_omega
      | canon => rw [(deps.codec.h_canon_varint rfl).2]; exact Nat.zero_le _
    have hdv_spec := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
      (sub_decode_varint_u_ok deps.codec (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest curPhys curSlots hrest_max hdv_ok))
    rw [← hsym_dv] at hdv_spec
    iDestruct (hdv_spec) with [#hctx] as #hdv
    wp_steps
    wp_call (subDecodeVarintV2Spec heap block (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest
      curPhys curSlots deps.codec.varintPhys deps.codec.varintSlots deps.codec.varintStack)
    dsimp only [subDecodeVarintV2Spec, CallSpec.fn1_pair, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hcur hdata hh]
    · iSplit; · exact ⟨rfl, hdv_p, hdv_s⟩
      · iFrame!
    · iIntros %rFlag %rVal hpostDv
      rcases hdv0 : decodeVarint rest with edv | ⟨len, rest0⟩
      · -- `decodeVarint` error -> `B13 -> B14 -> B177`
        dsimp only
        iDestruct hpostDv as ⟨%pa', %sa', %hpDv, h1_p, hu150_16, hdata', herr, hh'⟩
        rcases hpDv with ⟨hrFlag, hpa', hsa'⟩
        iDestruct (err_ptr_ne_zero (block := block) (errPtr := rVal) (k := 0)) with [herr] as [%hrVal_ne herr]
        have hlin : mode = .linear := entry_err_dv_is_linear hdv0 hcan_info
        subst hlin
        have hmm : mergeMessage VersionNegotiationPB.mergeField .lengthDelimited
            (curM.versionNegotiation.getD default) rest 100 = .error edv := by
          unfold mergeMessage; simp [checkWireType, hdv0, Bind.bind, Except.bind]
        have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
        rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
        have ⟨hp_sub, hp_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
        have ⟨hs_sub, hs_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
        wp_steps; wp_branch hbz
        · exfalso; simp [hrFlag] at hbz
        · wp_block; wp_branch hcbz
          · exfalso; exact hrVal_ne (by simpa using hcbz)
          · wp_block; dsimp only [spqrDecodeState_ir_14]; wp_jump
            iMod (ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)) with [h1_p] as ha1
            have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) = ptsToUninit (ab 0) 0x160 :=
              (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
            iDestruct (hreclose_vec) with [hdata' hvs] as hvec
            iDestruct (vnFlexOwn_to_vnOwn false block (ab 0 + 0x160#64) (curM.versionNegotiation.getD default)) with [hvn] as hvn_own
            iApply (wp_ds_177 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
              { curM with versionNegotiation := some (curM.versionNegotiation.getD default) } rVal 0
              pa' sa' rfl (by decide) (vn_mf_err_to_dec bs hbs_ne hcur_ne hdk_top hloop_top hmm) hab hsret_b
              (bud_top_varint_err1 hep_b.1 hep_b.2.1 hp_sub hpa').1 (bud_top_varint_err1 hes_b.1 hes_b.2.1 hs_sub hsa').1
              (hp_eb _ (bud_top_varint_err1 hep_b.1 hep_b.2.1 hp_sub hpa').2) (hs_eb _ (bud_top_varint_err1 hes_b.1 hes_b.2.1 hs_sub hsa').2))
            rw [← hu160_m]; iFrame!
            dsimp only [PqRatchetStatePBOwn, OptVersionNegotiationPBOwn]
            iSplit; · exact ab0_bnd hab0
            · rw [show (ab 0 + 0x160#64) + 0x30#64 = ab 0 + 0x190#64 by fast_bv,
                  show (ab 0 + 0x160#64) + 0x80#64 = ab 0 + 0x1e0#64 by fast_bv]
              iFrame!
      · -- `decodeVarint` ok `(len, rest0)` -> `B91`
        dsimp only
        iDestruct hpostDv as [%hpDv hcur0 hdata' hh']
        rcases hpDv with ⟨hrFlag, hrVal⟩; subst rVal
        have hlt0 := decodeVarint_length_lt hdv0
        have hr0_lt64 : rest0.length < 2 ^ 64 := by pm_omega
        wp_steps; wp_branch hbz
        · -- `B91`: load `rest0.length` from `ab 0 + 0x158`, check `len ≤ rest0.length`
          dsimp only [ProstSubCursorOwn, ProstBufCursorOwn, ptsToU64]
          iDestruct hcur0 as [%hsub0 [%hbuf0 h1 h150 h158]]
          have h158_addr : (ab 0 + 0x150#64) + 8#64 = ab 0 + 0x158#64 := by fast_bv
          iDestruct (Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes64 (BitVec.ofNat 64 rest0.length))) h158_addr))
            with [h158] as h158
          wp_steps
          have hcur0_back : (ptsTo (ab 1) .full (leBytes64 (ab 0 + 0x150#64)) ∗
              ptsTo (ab 0 + 0x150#64) .full (leBytes64 (dataPtr + BitVec.ofNat 64 (bs.length - rest0.length))) ∗
              ptsTo (ab 0 + 0x158#64) .full (leBytes64 (BitVec.ofNat 64 rest0.length))) ⊢
              ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs rest0 := by
            dsimp only [ProstSubCursorOwn, ProstBufCursorOwn, ptsToU64]
            iStart as [a b c]; iSplit; · exact hsub0
            · iSplit; · exact hbuf0
              · rw [h158_addr]; iFrame!
          iDestruct (hcur0_back) with [h1 h150 h158] as hcur0
          wp_branch hcs
          · -- `len ≤ rest0.length`: enter `B96` VN inner loop!
            have hlen_le : len.toNat ≤ rest0.length := by
              have h : len ≤ BitVec.ofNat 64 rest0.length := by simpa using hcs
              rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr0_lt64] at h; exact h
            have hsub_bv : BitVec.ofNat 64 rest0.length - len = BitVec.ofNat 64 (rest0.length - len.toNat) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr0_lt64]; exact hlen_le),
                  BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr0_lt64, Nat.mod_eq_of_lt (by pm_omega)]
            rw [hsub_bv]
            have hbud_init := loopBudgetU_init (mode := mode) (sc := vnStepCanon)
              (Cp := deps.codec.stepPhys) (Ep := deps.codec.errPhys)
              (Cs := deps.codec.stepSlots) (Es := deps.codec.errSlots) (k := 3) (depth' := 99)
              protoPrefixStep_versionNegotiationPB_mergeField hdv0 hlen_le hcan_info hp_ent hs_ent
            iApply (wp_ds_vn_loop deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
              fuel hB2 hreclose_vec hab hbs_ne hbs_max hsret_b curM cur rest rest0 len curPhys curSlots
              hrest_fuel hrest_lt hcur_le hvec_cur hlinks_cur hdk_top hbud_top hloop_top
              hdv0 hsub0.2.2 (Nat.le_of_lt hlt0) hlen_le
              (rest0.length - (rest0.length - len.toNat)) (mode == .canon)
              (curM.versionNegotiation.getD default) rest0 curPhys curSlots _
              (Nat.le_refl _) (Nat.le_refl _) (v8_after_call hv8) rfl hbud_init)
            dsimp only [VnLivePre]; iFrame!
          · -- `rest0.length < len`: buffer underflow -> `B92 -> B169 -> B140`
            have hlen_gt : rest0.length < len.toNat := by
              have h : ¬ (len ≤ BitVec.ofNat 64 rest0.length) := by simpa using hcs
              rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr0_lt64] at h; pm_omega
            have hlin : mode = .linear := entry_err_len_is_linear hdv0 hlen_gt hcan_info
            subst hlin
            have hmm : mergeMessage VersionNegotiationPB.mergeField .lengthDelimited
                (curM.versionNegotiation.getD default) rest 100 = .error .bufferUnderflow := by
              unfold mergeMessage
              simp only [checkWireType, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdv0,
                Bind.bind, Except.bind, takeExact_err_of_lt len.toNat rest0 hlen_gt]
            have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
            rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
            have ⟨hp_sub, hp_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
            have ⟨hs_sub, hs_eb, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
            wp_block; dsimp only [spqrDecodeState_ir_92]; wp_jump
            wp_steps; dsimp only [spqrDecodeState_ir_169]; wp_jump
            iMod (forget_sub_cursor_v2 ab dataPtr bs rest0) with [hu150 hcur0] as [hu160 ha1]
            iDestruct (hreclose_vec) with [hdata' hvs] as hvec
            iDestruct (vnFlexOwn_to_vnOwn false block (ab 0 + 0x160#64) (curM.versionNegotiation.getD default)) with [hvn] as hvn_own
            iApply (wp_ds_140_empty deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab curM
              (curM.versionNegotiation.getD default) 0x8000000000000007#64 curPhys curSlots rfl (vn_mf_err_to_dec bs hbs_ne hcur_ne hdk_top hloop_top hmm) hab hsret_b
              ⟨7, by decide, by decide⟩
              (bud_top_err2 hep_b.1 hp_sub).1 (bud_top_err2 hes_b.1 hs_sub).1
              (hp_eb _ (bud_top_err2 hep_b.1 hp_sub).2) (hs_eb _ (bud_top_err2 hes_b.1 hs_sub).2))
            iFrame!
        · exfalso; simp [hrFlag] at hbz

/-- Verified V2 proof of Tag 1 (`B9..B14, B91..B120, ...`, `PqRatchetState.mergeField curM 1#32 wt rest 100`). -/
public theorem wp_ds_9 (fuel : Nat)
    (hB2 : DsB2Cont deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      dataPtr VecShell fuel)
    (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
    (hbs_ne : bs ≠ []) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (curM : PqRatchetState) (cur rest : List (BitVec 8)) (wt : WireType)
    (curPhys curSlots : Nat) (v8 : BitVec 128)
    (hrest_fuel : rest.length ≤ fuel) (hrest_lt : rest.length < cur.length)
    (hcur_le : cur.length ≤ bs.length)
    (hvec_cur : pqMaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hlinks_cur : pqChainLinksLen curM + cur.length ≤ deps.maxEpochCap)
    (hv8 : v8.truncate 64 = 1#64)
    (hdk_top : decodeKey cur = .ok ((1#32, wt), rest))
    (hbud_top : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
    (hloop_top : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT) :
    (ctx ∗
     ptsToUninit (ab 0) 0x150 ∗
     ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs rest ∗
     ptsTo dataPtr dq bs ∗ VecShell ∗
     PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full curM ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
     ptsToUninit sretPtr 0x160 ∗
     heap curPhys curSlots) ⊢
    wpBlock onExit (dsCfg pl deps.calleeStackU) spqrDecodeStateIR ab
      (dsPost heap block vecHdrPtr sretPtr dq bs physAvail slotsAvail
        (deps.physNeedU bs) (deps.slotsNeedU bs) ab)
      9 [.i64 (wt.toU32.setWidth 64), .i64 1#64, .i64 0x8000000000000006#64,
         .i64 sretPtr, .i64 nicheMinus2Word, .v128 v8, .i64 8#64, .i64 vecNoneNicheWord] tailPost := by
  have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
  have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by pm_omega)
  have h160_30 : (ab 0 + 0x160#64).toNat + 0x30 ≤ 2 ^ 64 := add_bnd_v2 (p := ab 0) (off := 0x160) (sz := 0x30) (by pm_omega)
  iStart as [#hctx hu150 hcur hdata hvs hpq hu2c0 hsret hh]
  dsimp only [PqRatchetStatePBOwn]
  iDestruct hpq as [%hpqb hvn hch hin]
  have h190_a : (ab 0 + 0x160#64) + 0x30#64 = ab 0 + 0x190#64 := by fast_bv
  have h1e0_a : (ab 0 + 0x160#64) + 0x80#64 = ab 0 + 0x1e0#64 := by fast_bv
  iDestruct (Entails.of_eq (congrArg (fun a => OptChainPBOwn block a .full curM.chain) h190_a)) with [hch] as hch
  iDestruct (Entails.of_eq (congrArg (fun a => OptPqRatchetInnerPBOwn block a .full curM.inner) h1e0_a)) with [hin] as hin
  rcases hvn_eq : curM.versionNegotiation with _ | vn
  · -- `curM.versionNegotiation = none`: `B9 -> B10 -> B11`
    dsimp only [OptVersionNegotiationPBOwn, ptsToU64]
    iDestruct hvn as ⟨%tail40, %ht40, hvn0, hvn8⟩
    rcases ht40 with ⟨_, htail40⟩
    wp_steps
    wp_branch hne1
    · exfalso; simp only [vecNoneNicheWord] at hne1; revert hne1; decide
    · iMod (ptsTo_u64_to_uninit (ab 0 + 0x160#64) vecNoneNicheWord) with [hvn0] as hu_160
      iMod (ptsTo_uninit_of_full (ab 0 + BitVec.ofNat 64 (0x160 + 8)) tail40) with [hvn8] as hu_168
      rw [htail40]
      have hu48_m : (ptsToUninit (ab 0 + 0x160#64) 8 ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (0x160 + 8)) 40) =
          (ptsToUninit (ab 0 + 0x160#64) 16 ∗ ptsToUninit (ab 0 + 0x170#64) 8 ∗
           ptsToUninit (ab 0 + 0x178#64) 4 ∗ ptsToUninit (ab 0 + 0x17c#64) 8 ∗
           ptsToUninit (ab 0 + 0x184#64) 4 ∗ ptsToUninit (ab 0 + 0x188#64) 4 ∗
           ptsToUninit (ab 0 + 0x18c#64) 4) := by
        have hL := (ptsToUninit_split_len (ab 0 + 0x160#64) 8 40 (by decide)).symm
        rw [show (ab 0 + 0x160#64) + BitVec.ofNat 64 8 = ab 0 + BitVec.ofNat 64 (0x160 + 8) by fast_bv] at hL
        rw [hL]
        rw [show (8 + 40 : Nat) = 16 + (8 + (4 + (8 + (4 + (4 + 4))))) from rfl]
        repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
        simp only [BitVec.add_assoc]; rfl
      iDestruct (Entails.of_eq hu48_m) with [hu_160 hu_168] as [hu_16 hu_170 hu_178 hu_17c hu_184 hu_188 hu_18c]
      wp_steps; dsimp only [spqrDecodeState_ir_10]; wp_jump
      iMaterialize hu_17c as ⟨%cpTail, %hcpTail, hcpT⟩
      iMaterialize hu_18c as ⟨%pad, %hpad, hpadpt⟩
      have hvn_def : curM.versionNegotiation.getD default =
          { authKey := [], chainParams := none, direction := 0#32, minVersion := 0#32 } := by rw [hvn_eq]; rfl
      iApply (wp_ds_11 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell fuel
        hB2 hreclose_vec hab hbs_ne hbs_max hsret_b curM cur rest wt curPhys curSlots v8
        hrest_fuel hrest_lt hcur_le hvec_cur hlinks_cur hv8 hdk_top hbud_top hloop_top)
      dsimp only [VnLivePre]; iFrame!
      rw [hvn_def]
      dsimp only [VersionNegotiationFlexOwn, OptChainParamsPBOwn, ptsToU32]
      iExists pad; iSplit; · exact ⟨h160_30, hpad⟩
      · iSplitR [hu_178 hcpT hu_184 hu_188 hpadpt]
        · iApply (maybeZeroCapByteVec_of_words (mode == .canon) block (ab 0 + 0x160#64) 1#64 (by pm_omega) (by decide))
          dsimp only [ptsToU64]
          rw [show (ab 0 + 0x160#64) + 8#64 = ab 0 + BitVec.ofNat 64 (0x160 + 8) by fast_bv,
              show (ab 0 + 0x160#64) + 0x10#64 = ab 0 + 0x170#64 by fast_bv]
          iFrame!
        · rw [show (ab 0 + 0x160#64) + 0x18#64 = ab 0 + 0x178#64 by fast_bv,
              show (ab 0 + 0x178#64) + 4#64 = ab 0 + 0x17c#64 by fast_bv,
              show (ab 0 + 0x160#64) + 0x24#64 = ab 0 + 0x184#64 by fast_bv,
              show (ab 0 + 0x160#64) + 0x28#64 = ab 0 + 0x188#64 by fast_bv,
              show (ab 0 + 0x160#64) + 0x2c#64 = ab 0 + 0x18c#64 by fast_bv]
          iSplitL [hu_178 hcpT]
          · iExists cpTail; iSplit
            · exact ⟨add_bnd_v2 (p := ab 0) (off := 0x178) (sz := 12) (by pm_omega), hcpTail⟩
            · iFrame!
          · iFrame!
  · -- `curM.versionNegotiation = some vn`: `B9 -> B11`
    have hlin : mode = .linear := by
      cases mode with
      | linear => rfl
      | canon =>
        have hnone := (top_vn_canon_peel hcur_ne hdk_top hbud_top).1
        rw [hvn_eq] at hnone; cases hnone
    subst hlin
    dsimp only [OptVersionNegotiationPBOwn, VersionNegotiationPBOwn, SpqrByteVecOwn, ptsToU64]
    iDestruct hvn as ⟨%pad, %hpadp, ⟨%cap, %bufPtr, %hvecp, hv0, hv1, hv2, hbuf⟩, hcp, hdir, hmin, hpadpt⟩
    rcases hvecp with ⟨h24, hlen_cap, hcap_lt, hbuf_ne, hbuf_b⟩
    wp_steps
    wp_branch hne1
    · have hvn_some : curM.versionNegotiation.getD default = vn := by rw [hvn_eq]; rfl
      iApply (wp_ds_11 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell fuel
        hB2 hreclose_vec hab hbs_ne hbs_max hsret_b curM cur rest wt curPhys curSlots v8
        hrest_fuel hrest_lt hcur_le hvec_cur hlinks_cur hv8 hdk_top hbud_top hloop_top)
      dsimp only [VnLivePre]; iFrame!
      rw [hvn_some, show (BudgetMode.linear == BudgetMode.canon) = false from rfl, vnFlexOwn_false]
      dsimp only [VersionNegotiationPBOwn, SpqrByteVecOwn, ptsToU64]
      iExists pad; iSplit; · exact hpadp
      · iSplitL [hv0 hv1 hv2 hbuf]
        · iExists cap; iExists bufPtr; iSplit
          · exact ⟨h24, hlen_cap, hcap_lt, hbuf_ne, hbuf_b⟩
          · rw [show (ab 0 + 0x160#64) + 8#64 = ab 0 + BitVec.ofNat 64 (352 + 8) by fast_bv,
                show (ab 0 + 0x160#64) + 0x10#64 = ab 0 + BitVec.ofNat 64 (352 + 16) by fast_bv]
            simp only [↓reduceIte]
            iFrame!
        · rw [show (ab 0 + 0x160#64) + 0x18#64 = ab 0 + BitVec.ofNat 64 (352 + 24) by fast_bv,
              show (ab 0 + 0x160#64) + 0x24#64 = ab 0 + BitVec.ofNat 64 (352 + 36) by fast_bv,
              show (ab 0 + 0x160#64) + 0x28#64 = ab 0 + BitVec.ofNat 64 (352 + 40) by fast_bv,
              show (ab 0 + 0x160#64) + 0x2c#64 = ab 0 + BitVec.ofNat 64 (352 + 44) by fast_bv]
          iFrame!
    · exfalso; exact cap_add_one_ne_zero hcap_lt (by simpa using hne1)

end Tag3AndVN

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVN
