/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean
public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import ProofLib.VDec -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendRelocStates -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendChainPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVDecBase -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs
import LibsignalBinary.Proofs.Cli.SpqrSendReloc
import LibsignalBinary.Proofs.Cli.SpqrSend1a
import LibsignalBinary.Proofs.Cli.SpqrSendVDecChainTail
import GeneratedLean.VDec.CliSpqrSendDecomp

/-!
# VDec Chain & Post-Arm Tail (`B50..B75`, `B89..B98`, `B103`) (`Cli.SpqrSendVDecChain`)

Proves the post-`States::send` chain, serialization, state-encoding, and error-cleanup path
(`B50..B75`, `B89..B98`, `B103`) of `GeneratedLean.VDec.CliSpqrSendDecomp.cliSpqrSendIR` for both
the normal (`b50_chain_ok`) and counter-overflow panic (`b50_chain_panic`) paths.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVDecChain

attribute [local irreducible] LibsignalBinary.Proofs.Cli.SpqrSendOwn.StatesOwn

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_comm sepConj_emp
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro bupd_mono bupd_frame_r bupd_sepConj
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Chunk Error Chain ChainPB EpochSecret VersionNegotiationPB
  PqRatchetState V1Send Send Message Version spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith
  pqRatchetStateToPb chainFromVersionNegotiation sendAfterStates
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeState)
open CryptoVerification.SpqrV1Sync.SendTotal (BOkTight)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsJtAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn ChunkOwn ChainOwn ChainPBOwn OptChainPBOwn
  VersionNegotiationPBOwn OptVersionNegotiationPBOwn
  EpochSecretOwn MessageOwn SpqrErrorBytesMatch ChainResultOwn SendKeyResultOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (StatesOwn SendResultOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (
  optAllocPhysCost optAllocSlotsCost
  chainFromPbSpec chainFromVnCallSpec chainAddEpochCallSpec chainSendKeyCallSpec
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (MsgSlotAt0c00 OptEsSlotAt0c00)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (relocatable_optChainPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (
  statesTagWord StatesBodyOwn relocatable_statesBodyOwn statesOwn_iff_tag_and_body
)
open LibsignalBinary.Proofs.Cli.SpqrSend1a (chainSendKeyPanicSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendChainPure (
  Chain0Reached Chain1Reached
  sendAfterStates_chainFromPb_err sendAfterStates_missing_chain_vn
  sendAfterStates_vn_le_zero sendAfterStates_chainFromVn_err
  addEpoch_ok_of_chain0 sendKey_step_of_chain1 chainFromVn_links_len
  sendAfterChain0Cost sendChainPhysNeed sendChainSlotsNeed
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecBase (
  cliSpqrSendCallees ptsTo_split2 ptsTo_join2 ptsToUninit_join2
  ptsTo_full_to_uninit_len ptsToU64_to_uninit q16_roundtrip w64_roundtrip
  spqrByteVecOwn_unfold pack_spqrByteVecOwn ptsTo_join_5x16
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecChainTail (
  ptsToU64_eq_ptsTo errPayloadProp spqrErrorOwn_eq
  chainPB_reloc_with_word0 chainOwn_reloc_with_word0
  b99_finish_chain b66_err_drop_to_b99 b68_chain_not_avail_to_b99
  b57_send_key_err_to_b99 b73_serialize_encode_drop_ok b64_into_pb_to_b73
)
open GeneratedLean.VDec.CliSpqrSendDecomp (cliSpqrSendIR)
open VDec.IR (AllocaId IRReaches Val)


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
      if s == "onExit" || s == "pl" || s == "ctx" || s == "F" || s == "K" || s == "m" || s == "B" || s == "R" || s == "ab" || s == "retQ" || s == "abortPre" || s == "callocStack" || s == "hk" || s == "block" || s == "heap" then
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
    let lim := min t1aSorted.size 6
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

local elab "pm_omega" : tactic => Lean.Elab.Tactic.liftMetaFinishingTactic pmOmegaCore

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

/-! ## 1. Local Pure & Spatial Helpers -/

private def OptEsAt1bc0 (block : BitVec 64 → Nat → SepProp)
    (ab0 esCap x27 : BitVec 64) (optEs : Option EpochSecret) : SepProp :=
  match optEs with
  | none => ⌜esCap = vecNoneNicheWord⌝ ∗ ptsToUninit (ab0 + 0x1bc0#64) 16
  | some es =>
    ∃ₛ cap : Nat,
      ⌜esCap = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
        x27 ≠ 0#64 ∧ x27.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 (ab0 + 0x1bc0#64) .full (BitVec.ofNat 64 es.secret.length) ∗
      ptsToU64 (ab0 + 0x1bc8#64) .full es.epoch ∗
      (if cap = 0 then emp
       else ptsTo x27 .full es.secret ∗
         ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗
         block x27 cap)

private theorem cap_add1_ne_zero {cap : Nat} (hlt : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := by
  intro heq
  have : (BitVec.ofNat 64 cap + 1#64).toNat = 0 := by rw [heq]; rfl
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1] at this; pm_omega

private theorem drop_es_1bc0 (block : BitVec 64 → Nat → SepProp)
    (ab0 esCap x27 : BitVec 64) (optEs : Option EpochSecret) :
    OptEsAt1bc0 block ab0 esCap x27 optEs ⊢
      |==> (ptsToUninit (ab0 + 0x1bc0#64) 16 ∗
        match optEs with
        | none => ⌜esCap = vecNoneNicheWord⌝
        | some es =>
          ∃ₛ cap : Nat,
            ⌜esCap = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
              x27 ≠ 0#64 ∧ x27.toNat + cap ≤ 2 ^ 64⌝ ∗
            (if cap = 0 then emp
             else ptsTo x27 .full es.secret ∗
               ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗
               block x27 cap)) := by
  unfold OptEsAt1bc0
  cases optEs with
  | none => dsimp only; exact Entails.trans (by sep_perm) (bupd_intro _)
  | some es =>
    apply sepExists_elim; intro cap; apply pure_sepConj_elim_left; intro hc
    have hj := ptsToUninit_join2 (ab0 + 0x1bc0#64) (ab0 + 0x1bc8#64) 8 8 (by fast_bv) (by decide)
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 (ab0 + 0x1bc0#64) .full (BitVec.ofNat 64 es.secret.length) ∗
       ptsToU64 (ab0 + 0x1bc8#64) .full es.epoch) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _) (ptsToU64_to_uninit _ _))
        (Entails.trans (bupd_sepConj _ _) (bupd_mono (Entails.of_eq hj))))) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono (sepConj_mono_right _ ?_))
    refine Entails.trans ?_ (sepExists_intro _ cap)
    exact pure_sepConj_intro_left hc Entails.rfl

private theorem merge_uninit_frame (ab0 : BitVec 64) :
    (ptsToUninit ab0 0x30 ∗ ptsToUninit (ab0 + 0x30#64) 0x30 ∗ ptsToUninit (ab0 + 0x60#64) 0x50 ∗
     ptsToUninit (ab0 + 0xb0#64) (0x190 - 0xb0) ∗ ptsToUninit (ab0 + 0x190#64) 0x3a0 ∗
     ptsToUninit (ab0 + 0x530#64) (0x1bc0 - 0x530) ∗ ptsToUninit (ab0 + 0x1bc0#64) 16 ∗
     ptsToUninit (ab0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ ptsToUninit (ab0 + 0x1d70#64) 48 ∗
     ptsToUninit (ab0 + 0x1da0#64) (0x1f20 - 0x1da0)) ⊢ ptsToUninit ab0 0x1f20 := by
  have j1 := ptsToUninit_join2 ab0 (ab0 + 0x30#64) 0x30 0x30 rfl (by decide)
  have j2 := ptsToUninit_join2 ab0 (ab0 + 0x60#64) 0x60 0x50 (by fast_bv) (by decide)
  have j3 := ptsToUninit_join2 ab0 (ab0 + 0xb0#64) 0xb0 (0x190 - 0xb0) (by fast_bv) (by decide)
  have j4 := ptsToUninit_join2 ab0 (ab0 + 0x190#64) 0x190 0x3a0 (by fast_bv) (by decide)
  have j5 := ptsToUninit_join2 ab0 (ab0 + 0x530#64) 0x530 (0x1bc0 - 0x530) (by fast_bv) (by decide)
  have j6 := ptsToUninit_join2 ab0 (ab0 + 0x1bc0#64) 0x1bc0 16 (by fast_bv) (by decide)
  have j7 := ptsToUninit_join2 ab0 (ab0 + 0x1bd0#64) 0x1bd0 (0x1d70 - 0x1bd0) (by fast_bv) (by decide)
  have j8 := ptsToUninit_join2 ab0 (ab0 + 0x1d70#64) 0x1d70 48 (by fast_bv) (by decide)
  have j9 := ptsToUninit_join2 ab0 (ab0 + 0x1da0#64) 0x1da0 (0x1f20 - 0x1da0) (by fast_bv) (by decide)
  rw [← sepConj_assoc, j1, ← sepConj_assoc, j2, ← sepConj_assoc, j3, ← sepConj_assoc, j4,
      ← sepConj_assoc, j5, ← sepConj_assoc, j6, ← sepConj_assoc, j7, ← sepConj_assoc, j8, j9]
  exact Entails.rfl

private theorem messageOwn_to_uninit (ptr : BitVec 64) (msg : Message spqrPolyApi) :
    MessageOwn ptr .full msg ⊢ |==> ptsToUninit ptr 48 := by
  unfold MessageOwn; apply pure_sepConj_elim_left; intro _
  rcases msg with ⟨ep, pay⟩
  cases pay with
  | none | ct1Ack _ =>
    all_goals
      dsimp only
      iStart as [h0 ⟨%tail, [%htail [h1 h2]]⟩]
      iReclaimMerge [h0 h1 h2] as hu; iModIntro; iExact hu
  | hdr c | ek c | ekCt1Ack c | ct1 c | ct2 c =>
    all_goals
      dsimp only [ChunkOwn]
      iStart as [h0 ⟨%p0, %p1, [%hp [h1 [hp0m [[%_h [hd hi]] hp1m]]]]⟩]
      rcases hp with ⟨hp0, hp1⟩
      have h32 := (c : Chunk).data.toList_length
      iReclaimMerge [h0 h1 hp0m hd hi hp1m] as hu; iModIntro; iExact hu

private def Chain1Step (F : ShaCompress) (ch0 ch1 : Chain) (optEs : Option EpochSecret) : Prop :=
  match optEs with
  | none => ch1 = ch0
  | some es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1

private theorem chain1_unique {F : ShaCompress} {ch0 ch1 ch1' : Chain}
    {optEs : Option EpochSecret}
    (h1 : Chain1Step F ch0 ch1' optEs) (h2 : Chain1Step F ch0 ch1 optEs) :
    ch1' = ch1 := by
  unfold Chain1Step at h1 h2
  cases optEs with
  | none => exact h1.trans h2.symm
  | some es => dsimp only at h1 h2; rw [h2] at h1; injection h1 with heq; exact heq.symm

private theorem finish_b99_ret {ab0 : BitVec 64} {P Q : SepProp}
    (h : (P ∗ ptsToUninit ab0 0x1f20) ⊢ |==> Q) :
    (ptsToUninit ab0 0x30 ∗ ptsToUninit (ab0 + 0x30#64) 0x30 ∗ ptsToUninit (ab0 + 0x60#64) 0x50 ∗
     ptsToUninit (ab0 + 0xb0#64) (0x190 - 0xb0) ∗ ptsToUninit (ab0 + 0x190#64) 0x3a0 ∗
     ptsToUninit (ab0 + 0x530#64) (0x1bc0 - 0x530) ∗ ptsToUninit (ab0 + 0x1bc0#64) 16 ∗
     ptsToUninit (ab0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ ptsToUninit (ab0 + 0x1d70#64) 48 ∗
     ptsToUninit (ab0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗ P) ⊢ |==> Q :=
  Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_right _ (merge_uninit_frame ab0)) h)

private theorem sendChainCost_ge_step {F : ShaCompress} {B : CliSpqrSendBudgets}
    {stPb : PqRatchetState} {sOut : V1Send spqrPolyApi (spqrAuthApi F)} {ch0 : Chain}
    {encP encS : Nat} (hc0 : Chain0Reached F stPb ch0) :
    (match stPb.chain with | some _ => 0 | none => B.chainFromVnPhys) +
      (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length) +
      B.chainSendKeyPhys ≤ sendChainPhysNeed F B encP stPb sOut ∧
    (match stPb.chain with | some _ => 0 | none => B.chainFromVnSlots) +
      (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length) +
      B.chainSendKeySlots ≤ sendChainSlotsNeed F B encS stPb sOut := by
  constructor <;>
  · rcases hc0 with ⟨cPb, hch, hfp⟩ | ⟨hch, vn, hvn, hgt, hcv⟩
    · cases hkey : sOut.key <;>
        simp only [sendChainPhysNeed, sendChainSlotsNeed, hch, hfp, sendAfterChain0Cost, hkey] <;>
        exact Nat.le_trans (by pm_omega) (Nat.le_add_right _ _)
    · cases hkey : sOut.key <;>
        simp only [sendChainPhysNeed, sendChainSlotsNeed, hch, hvn, hgt, ite_true, hcv, sendAfterChain0Cost, hkey] <;>
        exact Nat.le_trans (by pm_omega) (Nat.add_le_add_left (Nat.le_add_right _ _) _)

section Chain

variable {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
  (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
  (abortPre : SepProp) (callocStack : Nat)
  (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)

local macro "spqrIR" blk:term "," args:term "," pre:term : term =>
  `(IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ $blk $args $pre)

/-! ## 2. Shared Chain Core (`B50..B56`, `B60..B63`, `B65`, `B71..B72`, `B103`) -/

/-- Shared `B53 -> B54/B55 -> B56`: reassembles `ChainOwn ch0` at `0x590`, optionally calls
`Chain::add_epoch` (`#22`) when `optEs = some es`, checks `epoch ≠ 0`, and enters CPS `hk56`. -/
private theorem b53_to_b56_core
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (ch0 ch1 : Chain) (ch0Cap : Nat) (ch0Tail80 : List (BitVec 8)) (ch0H : SepProp)
    (hch0Tail : ch0Tail80.length = 80)
    (hch0Rec : ∀ dst : BitVec 64, dst.toNat + 0x58 ≤ 2 ^ 64 →
      (ptsToU64 dst .full (BitVec.ofNat 64 ch0Cap) ∗ ptsTo (dst + 8#64) .full ch0Tail80 ∗ ch0H) ⊢
        ChainOwn m.Block dst .full ch0)
    (optEs : Option EpochSecret) (esCap x27 epoch sretPtr x23 : BitVec 64) (hep_ne : epoch ≠ 0#64)
    (pa sa addPhys addSlots : Nat)
    (haddP : addPhys = match (generalizing := false) optEs with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length)
    (haddS : addSlots = match (generalizing := false) optEs with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length)
    (hstep : match (generalizing := false) optEs with
            | none => ch1 = ch0
            | some es => B.chainAddEpochPhys ch0.links.length ≤ pa ∧
                B.chainAddEpochSlots ch0.links.length ≤ sa ∧
                Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1 ∧
                112 * (ch0.links.length + 1) ≤ MAX_MALLOC_REQ)
    (R : SepProp)
    (hk56 : ∀ (pa1 sa1 dropCap : Nat) (dropFlag : BitVec 64),
      pa - addPhys ≤ pa1 → sa - addSlots ≤ sa1 →
      (dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64 ∨ dropCap < 2 ^ 63) →
      (dropFlag.toNat % 2 = 1 → dropCap ≠ 0 → BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64 → x27 ≠ 0#64) →
      (dropFlag.toNat % 2 = 1 → dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64) →
      spqrIR 56, [.i64 epoch, .i64 sretPtr, .i64 dropFlag, .i64 x23, .i64 (BitVec.ofNat 64 dropCap), .i64 x27],
        (ChainOwn m.Block (ab 0 + 0x590#64) .full ch1 ∗ ptsToUninit (ab 0 + 0xde0#64) 0x50 ∗
         ptsToUninit (ab 0 + 0x1260#64) 0x20 ∗ ptsToUninit (ab 0 + 0x1bc0#64) 16 ∗ m.Heap pa1 sa1 ∗ R)) :
    spqrIR 53,
      [.v128 (word128OfBytesLE ((ch0Tail80.take 64).drop 48) 0),
       .v128 (word128OfBytesLE (((ch0Tail80.take 64).take 48).take 32 |>.drop 16) 0),
       .i64 esCap,
       .v128 (word128OfBytesLE (((ch0Tail80.take 64).take 48).take 32 |>.take 16) 0),
       .v128 (word128OfBytesLE ((ch0Tail80.take 64).take 48 |>.drop 32) 0),
       .i64 (BitVec.ofNat 64 ch0Cap), .i64 epoch, .i64 x27, .i64 sretPtr, .i64 x23],
      (ptsTo (ab 0 + 0xe20#64) .full (ch0Tail80.drop 64) ∗ ch0H ∗
       ptsToUninit (ab 0 + 0x590#64) 0x58 ∗ ptsToUninit (ab 0 + 0xde0#64) 0x40 ∗
       ptsToUninit (ab 0 + 0x1260#64) 0x20 ∗ OptEsAt1bc0 m.Block (ab 0) esCap x27 optEs ∗
       m.Heap pa sa ∗ R) := by
  ir_alloca_split (ab 0 + 0xde0#64), [16, 16, 16, 16]
  ir_alloca_split (ab 0 + 0x590#64), [8, 16, 16, 16, 16, 16]
  have hre_ch0 : (ptsToU64 (ab 0 + 0x590#64) .full (BitVec.ofNat 64 ch0Cap) ∗
      ptsTo (ab 0 + 0x590#64 + 8#64) .full ((((ch0Tail80.take 64).take 48).take 32).take 16) ∗
      ptsTo (ab 0 + 0x590#64 + 24#64) .full ((((ch0Tail80.take 64).take 48).take 32).drop 16) ∗
      ptsTo (ab 0 + 0x590#64 + 40#64) .full (((ch0Tail80.take 64).take 48).drop 32) ∗
      ptsTo (ab 0 + 0x590#64 + 56#64) .full ((ch0Tail80.take 64).drop 48) ∗
      ptsTo (ab 0 + 0x590#64 + 72#64) .full (ch0Tail80.drop 64) ∗ ch0H) ⊢
      ChainOwn m.Block (ab 0 + 0x590#64) .full ch0 := by
    have hj5 := ptsTo_join_5x16 (ab 0 + 0x590#64 + 8#64) ch0Tail80 hch0Tail (by fast_bv)
    rw [show ab 0 + 0x590#64 + 8#64 + 16#64 = ab 0 + 0x590#64 + 24#64 by fast_bv,
        show ab 0 + 0x590#64 + 8#64 + 32#64 = ab 0 + 0x590#64 + 40#64 by fast_bv,
        show ab 0 + 0x590#64 + 8#64 + 48#64 = ab 0 + 0x590#64 + 56#64 by fast_bv,
        show ab 0 + 0x590#64 + 8#64 + 64#64 = ab 0 + 0x590#64 + 72#64 by fast_bv] at hj5
    sep_rw [hj5]; exact Entails.trans (by sep_perm) (hch0Rec (ab 0 + 0x590#64) (by fast_bv))
  unfold OptEsAt1bc0
  cases optEs with
  | none =>
    dsimp only at haddP haddS hstep hk56 ⊢
    subst haddP; subst haddS; subst hstep
    ir_pure_left hesCap; subst hesCap
    ir_enter; ir_steps
    repeat (rw [q16_roundtrip] <;> [skip; simp [hch0Tail]])
    ir_branch_bv hbr
    · ir_alloca_reclaim (ab 0 + 0xde0#64), 0x50
      ir_sep_rw [hre_ch0]
      ir_enter; ir_branch_bv hep0
      · exfalso; exact hep_ne (of_decide_eq_true hep0)
      · have hk' := hk56 pa sa (2 ^ 64 - 1) 1#64 (by pm_omega) (by pm_omega)
          (Or.inr (Or.inl (by decide))) (fun _ _ h => absurd (by decide) h) (fun _ => Or.inr (by decide))
        exact VDec.IR.IRReaches.conseq (by sep_perm) hk'
    · exfalso; simp [vecNoneNicheWord] at hbr
  | some es =>
    dsimp only at haddP haddS hstep hk56 ⊢
    subst haddP; subst haddS
    ir_exists cap; ir_pure_left ⟨hesCap, hle, hlt, hnz, hbnd⟩; subst hesCap
    ir_enter; ir_steps
    repeat (rw [q16_roundtrip] <;> [skip; simp [hch0Tail]])
    ir_branch_bv hbr
    · exfalso; exact cap_add1_ne_zero hlt (of_decide_eq_true (by simpa using hbr))
    · ir_enter
      ir_alloca_reclaim (ab 0 + 0xde0#64), 0x50
      ir_sep_rw [hre_ch0]
      ir_alloca_split (ab 0 + 0x1260#64), [8, 8, 16]
      ir_sep_rw [ptsTo_join2 (ab 0 + 0x1bc0#64) (ab 0 + 0x1bc8#64)
        (leBytes64 (BitVec.ofNat 64 es.secret.length)) (leBytes64 es.epoch) 8 8 (by fast_bv) rfl rfl (by fast_bv)]
      ir_steps
      ir_alloca_reclaim (ab 0 + 0x1bc0#64), 16
      rw [q16_roundtrip (by simp [leBytes64])]
      have hsp_es := ptsTo_split2 (ab 0 + 0x1260#64 + 16#64)
        (leBytes64 (BitVec.ofNat 64 es.secret.length) ++ leBytes64 es.epoch) 8 8 (by simp [leBytes64]) (by fast_bv)
      rw [List.take_left' (by simp [leBytes64]), List.drop_left' (by simp [leBytes64])] at hsp_es
      ir_sep_rw [hsp_es]
      have hes_own : (ptsToU64 (ab 0 + 0x1260#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (ab 0 + 0x1260#64 + 8#64) .full x27 ∗
          ptsToU64 (ab 0 + 0x1260#64 + 16#64) .full (BitVec.ofNat 64 es.secret.length) ∗
          ptsToU64 (ab 0 + 0x1260#64 + 16#64 + 8#64) .full es.epoch ∗
          (if cap = 0 then emp else ptsTo x27 .full es.secret ∗
            ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗ m.Block x27 cap)) ⊢
          EpochSecretOwn m.Block (ab 0 + 0x1260#64) .full es := by
        unfold EpochSecretOwn
        have hv := pack_spqrByteVecOwn m.Block (ab 0 + 0x1260#64) x27 cap es.secret ⟨by fast_bv, hle, hlt, hnz, hbnd⟩
        rw [show ab 0 + 0x1260#64 + 0x18#64 = ab 0 + 0x1260#64 + 16#64 + 8#64 by fast_bv]
        sep_rw [hv]; exact pure_sepConj_intro_left (by fast_bv) (by sep_perm)
      ir_sep_rw [hes_own]
      ir_call (chainAddEpochCallSpec F m.Heap m.Block (ab 0 + 0x590#64) (ab 0 + 0x1260#64) ch0 ch1 es
        pa sa (B.chainAddEpochPhys ch0.links.length) (B.chainAddEpochSlots ch0.links.length) B.chainAddEpochStack)
      · ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
        ir_steps; ir_enter; ir_branch_bv hep0
        · exfalso; exact hep_ne (of_decide_eq_true hep0)
        · have hcond : ConditionHolds CondCode.NE (AtomSep.addPState (BitVec.ofNat 64 cap) 1#64) = true := by
            unfold ConditionHolds AtomSep.addPState AtomSep.AddWithCarry
            simp only [Bool.false_eq_true, ite_false, BitVec.zero_add]
            rw [show BitVec.truncate 64 (BitVec.zeroExtend 65 1#64 + BitVec.zeroExtend 65 (BitVec.ofNat 64 cap)) =
                BitVec.ofNat 64 cap + 1#64 by fast_bv, Bool.not_eq_true', beq_eq_false_iff_ne]
            exact cap_add1_ne_zero hlt
          have hzero : BitVec.zeroExtend 64
              (if ConditionHolds CondCode.NE (AtomSep.addPState (BitVec.ofNat 64 cap) 1#64) = true
               then 0#32 else 0#32 + 1#32) = 0#64 := by rw [hcond]; decide
          rw [hzero]
          exact VDec.IR.IRReaches.conseq (by sep_perm)
            (hk56 pa1 sa1 cap 0#64 hpa1 hsa1 (Or.inr (Or.inr hlt)) (fun h => by simp at h) (fun h => by simp at h))
      · exact ⟨ab 0 + 0x590#64, ab 0 + 0x1260#64, ch0, ch1, es, pa, sa, rfl⟩
      · exact ⟨rfl, rfl, hstep.2.2.1, by fast_bv, by fast_bv, by fast_bv, by fast_bv, hstep.2.2.2, hstep.1, hstep.2.1⟩

/-- Shared proof for `B52` (`src24 = 0x1060`, `tmp80 = 0xd40`) and `B63` (`src24 = 0x590`, `tmp80 = 0xcf0`). -/
local macro "prove_chain_shuffle_to_b53" src24:term "," tmp80:term "," ch0Tail80:ident "," hch0Tail:ident "," hk53:ident : tactic =>
  `(tactic| (
    ir_sep_rw [ptsTo_split2 $src24 (($ch0Tail80).take 24) 16 8 (by simp [$hch0Tail:ident]) (by fast_bv)]
    ir_sep_rw [ptsTo_split2 (ab 0 + 0x1280#64) (($ch0Tail80).drop 24) 48 8 (by simp [$hch0Tail:ident]) (by fast_bv)]
    ir_sep_rw [ptsTo_split2 (ab 0 + 0x1280#64) ((($ch0Tail80).drop 24).take 48) 32 16 (by simp [$hch0Tail:ident]) (by fast_bv)]
    ir_sep_rw [ptsTo_split2 (ab 0 + 0x1280#64) (((($ch0Tail80).drop 24).take 48).take 32) 16 16 (by simp [$hch0Tail:ident]) (by fast_bv)]
    ir_alloca_split $tmp80, [16, 8, 16, 16, 16, 8]
    ir_enter; ir_steps
    ir_sep_rw [ptsToU64_eq_ptsTo ($tmp80 + 72#64)]
    repeat (rw [q16_roundtrip] <;> [skip; simp [$hch0Tail:ident]])
    rw [w64_roundtrip (by simp [$hch0Tail:ident])]
    have hj1 := ptsTo_join2 ($tmp80 + 24#64) ($tmp80 + 40#64)
      ((((($ch0Tail80).drop 24).take 48).take 32).take 16) ((((($ch0Tail80).drop 24).take 48).take 32).drop 16)
      16 16 (by fast_bv) (by simp [$hch0Tail:ident]) (by simp [$hch0Tail:ident]) (by fast_bv)
    rw [List.take_append_drop] at hj1
    have hj2 := ptsTo_join2 ($tmp80 + 24#64) ($tmp80 + 56#64)
      (((($ch0Tail80).drop 24).take 48).take 32) (((($ch0Tail80).drop 24).take 48).drop 32)
      32 16 (by fast_bv) (by simp [$hch0Tail:ident]) (by simp [$hch0Tail:ident]) (by fast_bv)
    rw [List.take_append_drop] at hj2
    have hj3 := ptsTo_join2 ($tmp80 + 24#64) ($tmp80 + 72#64)
      ((($ch0Tail80).drop 24).take 48) ((($ch0Tail80).drop 24).drop 48)
      48 8 (by fast_bv) (by simp [$hch0Tail:ident]) (by simp [$hch0Tail:ident]) (by fast_bv)
    rw [List.take_append_drop] at hj3
    ir_sep_rw [hj1, hj2, hj3]
    ir_sep_rw [ptsTo_split2 ($tmp80 + 24#64) (($ch0Tail80).drop 24) 8 48 (by simp [$hch0Tail:ident]) (by fast_bv)]
    ir_sep_rw [ptsTo_split2 ($tmp80 + 24#64 + 8#64) ((($ch0Tail80).drop 24).drop 8) 32 16 (by simp [$hch0Tail:ident]) (by fast_bv)]
    ir_sep_rw [ptsTo_split2 ($tmp80 + 24#64 + 8#64) (((($ch0Tail80).drop 24).drop 8).take 32) 16 16 (by simp [$hch0Tail:ident]) (by fast_bv)]
    ir_steps
    ir_sep_rw [ptsToU64_eq_ptsTo ($tmp80 + 16#64)]
    rw [w64_roundtrip (by simp [$hch0Tail:ident])]
    ir_sep_rw [ptsTo_join2 ($tmp80 + 16#64) ($tmp80 + 24#64)
      ((($ch0Tail80).take 24).drop 16) ((($ch0Tail80).drop 24).take 8) 8 8
      (by fast_bv) (by simp [$hch0Tail:ident]) (by simp [$hch0Tail:ident]) (by fast_bv)]
    ir_steps
    ir_alloca_reclaim $tmp80, 0x50
    ir_alloca_reclaim $src24, 24
    ir_alloca_reclaim (ab 0 + 0x1280#64), 56
    have hs0 : (($ch0Tail80).take 24).take 16 = (((($ch0Tail80).take 64).take 48).take 32).take 16 := by simp [List.take_take]
    have hs1 : (($ch0Tail80).take 24).drop 16 ++ (($ch0Tail80).drop 24).take 8 =
        (((($ch0Tail80).take 64).take 48).take 32).drop 16 := by
      apply List.ext_getElem (by simp [$hch0Tail:ident]); intro i hi1 hi2
      simp only [List.getElem_append, List.length_drop, List.length_take, $hch0Tail:ident] at hi1 ⊢
      split <;> simp [List.getElem_drop, List.getElem_take] <;> (try congr 1; pm_omega)
    have hs2 : (((($ch0Tail80).drop 24).drop 8).take 32).take 16 = ((($ch0Tail80).take 64).take 48).drop 32 := by
      apply List.ext_getElem (by simp [$hch0Tail:ident]); intro i _ _; simp [List.getElem_drop, List.getElem_take]
    have hs3 : (((($ch0Tail80).drop 24).drop 8).take 32).drop 16 = (($ch0Tail80).take 64).drop 48 := by
      apply List.ext_getElem (by simp [$hch0Tail:ident]); intro i _ _; simp [List.getElem_drop, List.getElem_take]; congr 1; pm_omega
    have hs4 : ((($ch0Tail80).drop 24).drop 8).drop 32 = ($ch0Tail80).drop 64 := by simp [List.drop_drop]
    rw [q16_roundtrip (by simp [$hch0Tail:ident]), hs0, hs1, hs2, hs3, hs4]
    exact VDec.IR.IRReaches.conseq (by sep_perm) $hk53
  ))

private theorem b52_shuffle_to_b53 (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (ch0Cap : Nat) (ch0Tail80 : List (BitVec 8)) (hch0Tail : ch0Tail80.length = 80)
    (esCap epoch x27 sretPtr x23 : BitVec 64) (R : SepProp)
    (hk53 : spqrIR 53,
      [.v128 (word128OfBytesLE ((ch0Tail80.take 64).drop 48) 0),
       .v128 (word128OfBytesLE (((ch0Tail80.take 64).take 48).take 32 |>.drop 16) 0),
       .i64 esCap,
       .v128 (word128OfBytesLE (((ch0Tail80.take 64).take 48).take 32 |>.take 16) 0),
       .v128 (word128OfBytesLE ((ch0Tail80.take 64).take 48 |>.drop 32) 0),
       .i64 (BitVec.ofNat 64 ch0Cap), .i64 epoch, .i64 x27, .i64 sretPtr, .i64 x23],
      (ptsTo (ab 0 + 0xe20#64) .full (ch0Tail80.drop 64) ∗ ptsToUninit (ab 0 + 0xd40#64) 0x50 ∗
       ptsToUninit (ab 0 + 0x1060#64) 24 ∗ ptsToUninit (ab 0 + 0x1280#64) 56 ∗ R)) :
    spqrIR 52, [.i64 esCap, .i64 (BitVec.ofNat 64 ch0Cap), .i64 epoch, .i64 x27, .i64 sretPtr, .i64 x23],
      (ptsTo (ab 0 + 0x1060#64) .full (ch0Tail80.take 24) ∗ ptsTo (ab 0 + 0x1280#64) .full (ch0Tail80.drop 24) ∗
       ptsToUninit (ab 0 + 0xd40#64) 0x50 ∗ ptsToUninit (ab 0 + 0xe20#64) 16 ∗ R) := by
  prove_chain_shuffle_to_b53 (ab 0 + 0x1060#64), (ab 0 + 0xd40#64), ch0Tail80, hch0Tail, hk53

private theorem b63_shuffle_to_b53 (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (ch0Cap : Nat) (ch0Tail80 : List (BitVec 8)) (hch0Tail : ch0Tail80.length = 80)
    (esCap epoch x27 sretPtr x23 : BitVec 64) (R : SepProp)
    (hk53 : spqrIR 53,
      [.v128 (word128OfBytesLE ((ch0Tail80.take 64).drop 48) 0),
       .v128 (word128OfBytesLE (((ch0Tail80.take 64).take 48).take 32 |>.drop 16) 0),
       .i64 esCap,
       .v128 (word128OfBytesLE (((ch0Tail80.take 64).take 48).take 32 |>.take 16) 0),
       .v128 (word128OfBytesLE ((ch0Tail80.take 64).take 48 |>.drop 32) 0),
       .i64 (BitVec.ofNat 64 ch0Cap), .i64 epoch, .i64 x27, .i64 sretPtr, .i64 x23],
      (ptsTo (ab 0 + 0xe20#64) .full (ch0Tail80.drop 64) ∗ ptsToUninit (ab 0 + 0xcf0#64) 0x50 ∗
       ptsToUninit (ab 0 + 0x590#64) 24 ∗ ptsToUninit (ab 0 + 0x1280#64) 56 ∗ R)) :
    spqrIR 63, [.i64 esCap, .i64 (BitVec.ofNat 64 ch0Cap), .i64 epoch, .i64 x27, .i64 sretPtr, .i64 x23],
      (ptsTo (ab 0 + 0x590#64) .full (ch0Tail80.take 24) ∗ ptsTo (ab 0 + 0x1280#64) .full (ch0Tail80.drop 24) ∗
       ptsToUninit (ab 0 + 0xcf0#64) 0x50 ∗ ptsToUninit (ab 0 + 0xe20#64) 16 ∗ R) := by
  prove_chain_shuffle_to_b53 (ab 0 + 0x590#64), (ab 0 + 0xcf0#64), ch0Tail80, hch0Tail, hk53

set_option maxHeartbeats 600000 in
/-- Shared `B50` prefix: relocates `StatesBodyOwn` + tag into `StatesOwn` at `0x190..0x530`,
packs `MsgSlotAt0c00` into `MessageOwn` at `0x1d70..0x1da0`, copies `OptEsSlotAt0c00` to `0x1bc0..0x1bd0`,
and dispatches on `stPb.chain` to `B51` (`some`) or `B60` (`none`). -/
private theorem b50_dispatch_core
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (stPb : PqRatchetState) (sOut : V1Send spqrPolyApi (spqrAuthApi F))
    (epoch msgTag esCap x27 sretPtr : BitVec 64) (R : SepProp)
    (hk60 : stPb.chain = none →
      spqrIR 60, [.i64 sretPtr, .i64 esCap, .i64 x27, .i64 vecNoneNicheWord, .i64 sOut.msg.epoch],
        (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
         OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none ∗ ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
         StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗
         ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗ OptEsAt1bc0 m.Block (ab 0) esCap x27 sOut.key ∗
         ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗
         ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗ R))
    (hk51 : ∀ (cPb : ChainPB) (chCap : Nat), stPb.chain = some cPb → chCap * 112 < 2 ^ 63 →
      spqrIR 51, [.i64 sretPtr, .i64 esCap, .i64 x27, .i64 sOut.msg.epoch, .i64 (BitVec.ofNat 64 chCap)],
        (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
         ChainPBOwn m.Block (ab 0 + 0x60#64) .full cPb ∗ ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
         StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗
         ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗ OptEsAt1bc0 m.Block (ab 0) esCap x27 sOut.key ∗
         ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗
         ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗ R)) :
    spqrIR 50,
      [.i64 epoch, .i64 msgTag, .i64 (statesTagWord sOut.state), .i64 sretPtr, .i64 esCap, .i64 x27],
      (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
       OptChainPBOwn m.Block (ab 0 + 0x60#64) .full stPb.chain ∗ ptsToUninit (ab 0 + 0xb0#64) (0x550 - 0xb0) ∗
       MsgSlotAt0c00 (ab 0) epoch msgTag sOut.msg ∗ ptsToUninit (ab 0 + 0x576#64) 10 ∗
       OptEsSlotAt0c00 m.Block (ab 0) esCap x27 sOut.key ∗
       StatesBodyOwn m.Block (ab 0 + 0x590#64) .full sOut.state ∗
       ptsToUninit (ab 0 + 0x928#64) (0x1f20 - 0x928) ∗ R) := by
  have hbody : ∀ (b0 b1a b1b b2 : List (BitVec 8)),
      epoch = sOut.msg.epoch → b0.length = 16 → b1a.length = 14 → b1b.length = 2 → b2.length = 6 →
      (∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
        (ptsToU64 dst .full sOut.msg.epoch ∗ ptsToU8 (dst + 8#64) .full (msgTag.truncate 8) ∗
         ptsToU8 (dst + 9#64) .full 1#8 ∗ ptsTo (dst + 0x0a#64) .full b0 ∗
         ptsTo (dst + 0x1a#64) .full b1a ∗ ptsTo (dst + 0x28#64) .full (b1b ++ b2)) ⊢ MessageOwn dst .full sOut.msg) →
      spqrIR 50, [.i64 epoch, .i64 msgTag, .i64 (statesTagWord sOut.state), .i64 sretPtr, .i64 esCap, .i64 x27],
        (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
         OptChainPBOwn m.Block (ab 0 + 0x60#64) .full stPb.chain ∗ ptsToUninit (ab 0 + 0xb0#64) (0x550 - 0xb0) ∗
         ptsTo (ab 0 + 0x550#64) .full b0 ∗ ptsTo (ab 0 + 0x560#64) .full (b1a ++ b1b) ∗
         ptsTo (ab 0 + 0x570#64) .full b2 ∗ ptsToUninit (ab 0 + 0x576#64) 10 ∗
         OptEsSlotAt0c00 m.Block (ab 0) esCap x27 sOut.key ∗
         StatesBodyOwn m.Block (ab 0 + 0x590#64) .full sOut.state ∗
         ptsToUninit (ab 0 + 0x928#64) (0x1f20 - 0x928) ∗ R) := by
    intro b0 b1a b1b b2 hep hb0 hb1a hb1b hb2 hmsgRec; subst hep
    ir_sep_rw [relocatable_statesBodyOwn m.Block sOut.state (ab 0 + 0x590#64) (by fast_bv)]
    ir_exists sbBs; ir_exists sbH; ir_pure_left ⟨hsbLen, hsbRec⟩
    ir_sep_rw [ptsTo_split2 (ab 0 + 0x590#64) sbBs 24 0x380 hsbLen (by fast_bv)]
    ir_sep_rw [ptsTo_split2 (ab 0 + 0x590#64) (sbBs.take 24) 16 8 (by simp [hsbLen]) (by fast_bv)]
    have hes_body : ∀ (esBytes : List (BitVec 8)) (esH : SepProp), esBytes.length = 16 →
        ((ptsTo (ab 0 + 0x1bc0#64) .full esBytes ∗ esH) ⊢ |==> OptEsAt1bc0 m.Block (ab 0) esCap x27 sOut.key) →
        spqrIR 50, [.i64 sOut.msg.epoch, .i64 msgTag, .i64 (statesTagWord sOut.state), .i64 sretPtr, .i64 esCap, .i64 x27],
          (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
           OptChainPBOwn m.Block (ab 0 + 0x60#64) .full stPb.chain ∗ ptsToUninit (ab 0 + 0xb0#64) (0x550 - 0xb0) ∗
           ptsTo (ab 0 + 0x550#64) .full b0 ∗ ptsTo (ab 0 + 0x560#64) .full (b1a ++ b1b) ∗
           ptsTo (ab 0 + 0x570#64) .full b2 ∗ ptsToUninit (ab 0 + 0x576#64) 10 ∗
           ptsTo (ab 0 + 0x580#64) .full esBytes ∗ esH ∗
           ptsTo (ab 0 + 0x590#64) .full ((sbBs.take 24).take 16) ∗
           ptsTo (ab 0 + 0x590#64 + 16#64) .full ((sbBs.take 24).drop 16) ∗
           ptsTo (ab 0 + 0x590#64 + 24#64) .full (sbBs.drop 24) ∗ sbH ∗
           ptsToUninit (ab 0 + 0x928#64) (0x1f20 - 0x928) ∗ R) := by
      intro esBytes esH hesLen hesRec
      ir_sep_rw [Entails.refl (ptsToUninit (ab 0 + 0xb0#64) 0x4a0)]
      ir_alloca_split (ab 0 + 0xb0#64), [0xe0, 8, 16, 8, 0x380, 16, 8, 8]
      ir_sep_rw [Entails.refl (ptsToUninit (ab 0 + 0x928#64) 0x15f8)]
      ir_alloca_split (ab 0 + 0x928#64), [0x1298, 16, 0x1a0, 8, 1, 1, 16, 16, 6, 0x180]
      have hch_step : ∀ (chW0 : BitVec 64) (chTail : List (BitVec 8)) (chH0 : SepProp), chTail.length = 72 →
          ((stPb.chain = none → chW0 = vecNoneNicheWord) ∧
           (∀ cPb, stPb.chain = some cPb → ∃ c : Nat, c * 112 < 2 ^ 63 ∧ chW0 = BitVec.ofNat 64 c)) →
          ((ptsToU64 (ab 0 + 0x60#64) .full chW0 ∗ ptsTo (ab 0 + 0x60#64 + 8#64) .full chTail ∗ chH0) ⊢
            OptChainPBOwn m.Block (ab 0 + 0x60#64) .full stPb.chain) →
          spqrIR 50, [.i64 sOut.msg.epoch, .i64 msgTag, .i64 (statesTagWord sOut.state), .i64 sretPtr, .i64 esCap, .i64 x27],
            (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
             ptsToU64 (ab 0 + 0x60#64) .full chW0 ∗ ptsTo (ab 0 + 0x60#64 + 8#64) .full chTail ∗ chH0 ∗
             ptsToUninit (ab 0 + 0xb0#64) 0xe0 ∗ ptsToUninit (ab 0 + 0xb0#64 + 0xe0#64) 8 ∗
             ptsToUninit (ab 0 + 0xb0#64 + 0xe8#64) 16 ∗ ptsToUninit (ab 0 + 0xb0#64 + 0xf8#64) 8 ∗
             ptsToUninit (ab 0 + 0xb0#64 + 0x100#64) 0x380 ∗ ptsToUninit (ab 0 + 0xb0#64 + 0x480#64) 16 ∗
             ptsToUninit (ab 0 + 0xb0#64 + 0x490#64) 8 ∗ ptsToUninit (ab 0 + 0xb0#64 + 0x498#64) 8 ∗
             ptsTo (ab 0 + 0x550#64) .full b0 ∗ ptsTo (ab 0 + 0x560#64) .full (b1a ++ b1b) ∗
             ptsTo (ab 0 + 0x570#64) .full b2 ∗ ptsToUninit (ab 0 + 0x576#64) 10 ∗
             ptsTo (ab 0 + 0x580#64) .full esBytes ∗ esH ∗
             ptsTo (ab 0 + 0x590#64) .full ((sbBs.take 24).take 16) ∗
             ptsTo (ab 0 + 0x590#64 + 16#64) .full ((sbBs.take 24).drop 16) ∗
             ptsTo (ab 0 + 0x590#64 + 24#64) .full (sbBs.drop 24) ∗ sbH ∗
             ptsToUninit (ab 0 + 0x928#64) 0x1298 ∗ ptsToUninit (ab 0 + 0x928#64 + 0x1298#64) 16 ∗
             ptsToUninit (ab 0 + 0x928#64 + 0x12a8#64) 0x1a0 ∗ ptsToUninit (ab 0 + 0x928#64 + 0x1448#64) 8 ∗
             ptsToUninit (ab 0 + 0x928#64 + 0x1450#64) 1 ∗ ptsToUninit (ab 0 + 0x928#64 + 0x1451#64) 1 ∗
             ptsToUninit (ab 0 + 0x928#64 + 0x1452#64) 16 ∗ ptsToUninit (ab 0 + 0x928#64 + 0x1462#64) 16 ∗
             ptsToUninit (ab 0 + 0x928#64 + 0x1472#64) 6 ∗ ptsToUninit (ab 0 + 0x928#64 + 0x1478#64) 0x180 ∗ R) := by
        intro chW0 chTail chH0 _ hchW0 hchBack
        ir_enter; ir_steps
        rw [show ab 0 + 0xb0#64 + 0x100#64 = ab 0 + 0x1b0#64 by fast_bv,
            show ab 0 + 0x590#64 + 24#64 = ab 0 + 0x5a8#64 by fast_bv]
        ir_call (memcpyUninitSpec .full (sbBs.drop 24))
        · ir_steps
          have hsp_560 := ptsTo_split2 (ab 0 + 0x560#64) (b1a ++ b1b) 14 2 (by simp [hb1a, hb1b]) (by fast_bv)
          rw [List.take_left' hb1a, List.drop_left' hb1a] at hsp_560
          ir_sep_rw [hsp_560, ptsTo_join2 (ab 0 + 0x560#64 + 14#64) (ab 0 + 0x570#64) b1b b2 2 6 (by fast_bv) hb1b hb2 (by fast_bv)]
          ir_steps
          have hst_re : (ptsToU64 (ab 0 + 0x190#64) .full (statesTagWord sOut.state) ∗
              ptsTo (ab 0 + 0x198#64) .full ((sbBs.take 24).take 16) ∗
              ptsTo (ab 0 + 0x1a8#64) .full ((sbBs.take 24).drop 16) ∗
              ptsTo (ab 0 + 0x1b0#64) .full (sbBs.drop 24) ∗ sbH) ⊢ StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state := by
            have j1 := ptsTo_join2 (ab 0 + 0x198#64) (ab 0 + 0x1a8#64) ((sbBs.take 24).take 16) ((sbBs.take 24).drop 16)
              16 8 (by fast_bv) (by simp [hsbLen]) (by simp [hsbLen]) (by fast_bv)
            rw [List.take_append_drop] at j1
            have j2 := ptsTo_join2 (ab 0 + 0x198#64) (ab 0 + 0x1b0#64) (sbBs.take 24) (sbBs.drop 24)
              24 0x380 (by fast_bv) (by simp [hsbLen]) (by simp [hsbLen]) (by fast_bv)
            rw [List.take_append_drop] at j2
            sep_rw [j1, j2]
            rw [show ab 0 + 0x198#64 = ab 0 + 0x190#64 + 8#64 by fast_bv]
            sep_rw [hsbRec (ab 0 + 0x190#64 + 8#64) (by fast_bv)]
            exact Entails.trans (by sep_perm) (statesOwn_iff_tag_and_body m.Block (ab 0 + 0x190#64) .full sOut.state (by fast_bv)).2
          have hmsg_re : (ptsToU64 (ab 0 + 0x1d70#64) .full sOut.msg.epoch ∗
              ptsToU8 (ab 0 + 0x1d78#64) .full (BitVec.truncate 8 msgTag) ∗
              ptsToU8 (ab 0 + 0x1d79#64) .full (BitVec.truncate 8 1#32) ∗
              ptsTo (ab 0 + 0x1d7a#64) .full b0 ∗ ptsTo (ab 0 + 0x1d8a#64) .full b1a ∗
              ptsTo (ab 0 + 0x1d98#64) .full (b1b ++ b2)) ⊢ MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg := by
            have h := hmsgRec (ab 0 + 0x1d70#64) (by fast_bv)
            rw [show ab 0 + 0x1d70#64 + 8#64 = ab 0 + 0x1d78#64 by fast_bv,
                show ab 0 + 0x1d70#64 + 9#64 = ab 0 + 0x1d79#64 by fast_bv,
                show ab 0 + 0x1d70#64 + 0x0a#64 = ab 0 + 0x1d7a#64 by fast_bv,
                show ab 0 + 0x1d70#64 + 0x1a#64 = ab 0 + 0x1d8a#64 by fast_bv,
                show ab 0 + 0x1d70#64 + 0x28#64 = ab 0 + 0x1d98#64 by fast_bv] at h
            exact h
          have hst_ch : stPb.chain = none ∨ ∃ cPb, stPb.chain = some cPb := by cases stPb.chain <;> simp
          rcases hst_ch with hoptCh | ⟨cPb, hoptCh⟩
          · have hw0 := hchW0.1 hoptCh; subst hw0
            ir_branch_bv hbr
            · ir_sep_rw [ptsToU64_eq_ptsTo (ab 0 + 0x1a8#64), ptsToU64_eq_ptsTo (ab 0 + 0x1d98#64)]
              repeat (rw [q16_roundtrip] <;> [skip; simp [hsbLen, hb0, hb1a, hb1b, hesLen]])
              repeat (rw [w64_roundtrip] <;> [skip; simp [hsbLen, hb1b, hb2]])
              ir_alloca_reclaim (ab 0 + 0x530#64), 0x1690
              rw [List.take_left' hb1a]
              ir_sep_rw [hst_re, hmsg_re, hchBack, hesRec]
              rw [hoptCh]
              exact VDec.IR.IRReaches.conseq (by simp only [BitVec.add_assoc]; sep_perm) (hk60 hoptCh)
            · exfalso; simp [vecNoneNicheWord] at hbr
          · obtain ⟨chCap, hchCap, rfl⟩ := hchW0.2 cPb hoptCh
            ir_branch_bv hbr
            · exfalso; exact cap_add1_ne_zero (cap := chCap) (by pm_omega) (of_decide_eq_true (by simpa using hbr))
            · ir_sep_rw [ptsToU64_eq_ptsTo (ab 0 + 0x1a8#64), ptsToU64_eq_ptsTo (ab 0 + 0x1d98#64)]
              repeat (rw [q16_roundtrip] <;> [skip; simp [hsbLen, hb0, hb1a, hb1b, hesLen]])
              repeat (rw [w64_roundtrip] <;> [skip; simp [hsbLen, hb1b, hb2]])
              ir_alloca_reclaim (ab 0 + 0x530#64), 0x1690
              rw [List.take_left' hb1a]
              ir_sep_rw [hst_re, hmsg_re, hchBack, hesRec]
              rw [hoptCh]
              exact VDec.IR.IRReaches.conseq (by dsimp only [OptChainPBOwn]; simp only [BitVec.add_assoc]; sep_perm)
                (hk51 cPb chCap hoptCh hchCap)
        · exact ⟨.full, sbBs.drop 24, rfl⟩
        · exact ⟨by simp [hsbLen], by fast_bv, by fast_bv⟩
      have hst_ch0 : stPb.chain = none ∨ ∃ cPb, stPb.chain = some cPb := by cases stPb.chain <;> simp
      rcases hst_ch0 with hoptCh | ⟨cPb, hoptCh⟩
      · rw [hoptCh]; dsimp only [OptChainPBOwn]; ir_exists chTail; ir_pure_left ⟨hchBd, hchTail⟩
        exact VDec.IR.IRReaches.conseq (by sep_perm)
          (hch_step vecNoneNicheWord chTail emp hchTail
            ⟨fun _ => rfl, fun _ h => by rw [hoptCh] at h; cases h⟩
            (by rw [hoptCh]; unfold OptChainPBOwn; refine Entails.trans ?_ (sepExists_intro _ chTail)
                exact pure_sepConj_intro_left ⟨hchBd, hchTail⟩ (by sep_perm)))
      · rw [hoptCh]; dsimp only [OptChainPBOwn]
        ir_sep_rw [chainPB_reloc_with_word0 m.Block (ab 0 + 0x60#64) cPb (by fast_bv)]
        ir_exists chCap; ir_exists chTail; ir_exists chH0; ir_pure_left ⟨hchCap, hchTail, hchRec⟩
        exact VDec.IR.IRReaches.conseq (by sep_perm)
          (hch_step (BitVec.ofNat 64 chCap) chTail chH0 hchTail
            ⟨(fun h => by rw [hoptCh] at h; cases h), fun _ _ => ⟨chCap, hchCap, rfl⟩⟩
            (by rw [hoptCh]; exact hchRec (ab 0 + 0x60#64) (by fast_bv)))
    have hkey0 : sOut.key = none ∨ ∃ es, sOut.key = some es := by cases sOut.key <;> simp
    rcases hkey0 with hkey | ⟨es, hkey⟩
    · rw [hkey]; dsimp only [OptEsSlotAt0c00]; ir_pure_left hesCap
      ir_materialize_uninit (ab 0 + 0x580#64), esBytes, hesLen
      exact VDec.IR.IRReaches.conseq (by sep_perm) (hes_body esBytes emp hesLen (by
        rw [hkey]; unfold OptEsAt1bc0; dsimp only
        refine Entails.trans (by sep_perm) (Entails.trans (ptsTo_full_to_uninit_len (ab 0 + 0x1bc0#64) esBytes 16 hesLen) ?_)
        exact bupd_mono (pure_sepConj_intro_left hesCap Entails.rfl)))
    · rw [hkey]; dsimp only [OptEsSlotAt0c00]; ir_exists cap; ir_pure_left ⟨hesCap, hle, hlt, hnz, hbnd⟩
      ir_sep_rw [ptsTo_join2 (ab 0 + 0x580#64) (ab 0 + 0x588#64)
        (leBytes64 (BitVec.ofNat 64 es.secret.length)) (leBytes64 es.epoch) 8 8 (by fast_bv) rfl rfl (by fast_bv)]
      exact VDec.IR.IRReaches.conseq (by sep_perm)
        (hes_body (leBytes64 (BitVec.ofNat 64 es.secret.length) ++ leBytes64 es.epoch)
          (if cap = 0 then emp else ptsTo x27 .full es.secret ∗
            ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗ m.Block x27 cap)
          (by simp [leBytes64]) (by
            rw [hkey]; unfold OptEsAt1bc0; dsimp only; refine Entails.trans ?_ (bupd_intro _)
            have hsp := ptsTo_split2 (ab 0 + 0x1bc0#64)
              (leBytes64 (BitVec.ofNat 64 es.secret.length) ++ leBytes64 es.epoch) 8 8 (by simp [leBytes64]) (by fast_bv)
            rw [List.take_left' (by simp [leBytes64]), List.drop_left' (by simp [leBytes64]),
                show ab 0 + 0x1bc0#64 + 8#64 = ab 0 + 0x1bc8#64 by fast_bv] at hsp
            rw [hsp]; refine Entails.trans ?_ (sepExists_intro _ cap)
            exact pure_sepConj_intro_left ⟨hesCap, hle, hlt, hnz, hbnd⟩ (by sep_perm)))
  unfold MsgSlotAt0c00; ir_pure_left hep
  rcases sOut with ⟨⟨ep, pay⟩, key, st⟩; dsimp only at hep hbody ⊢
  cases pay with
  | none | ct1Ack _ =>
    all_goals
      dsimp only; ir_pure_left htag
      ir_materialize_uninit (ab 0 + 0x550#64), bs, hbs
      have hsp1 := ptsTo_split2 (ab 0 + 0x550#64) bs 16 22 hbs (by fast_bv)
      have hsp2 := ptsTo_split2 (ab 0 + 0x560#64) (bs.drop 16) 16 6 (by simp [hbs]) (by fast_bv)
      rw [show ab 0 + 0x550#64 + 16#64 = ab 0 + 0x560#64 by fast_bv] at hsp1
      rw [show ab 0 + 0x560#64 + 16#64 = ab 0 + 0x570#64 by fast_bv] at hsp2
      ir_sep_rw [hsp1, hsp2]
      let b0 := bs.take 16; let b1 := (bs.drop 16).take 16
      let b1a := b1.take 14; let b1b := b1.drop 14; let b2 := (bs.drop 16).drop 16
      rw [show (bs.drop 16).take 16 = b1a ++ b1b from (List.take_append_drop 14 b1).symm]
      refine VDec.IR.IRReaches.conseq (by sep_perm)
        (hbody b0 b1a b1b b2 hep (by simp [b0, hbs]) (by simp [b1a, b1, hbs])
          (by simp [b1b, b1, hbs]) (by simp [b2, hbs]) fun dst hdst => by
            rw [htag]; unfold MessageOwn; dsimp only
            have hj1 := ptsTo_join2 (dst + 9#64) (dst + 0x0a#64) [1#8] b0 1 16 (by fast_bv) rfl (by simp [b0, hbs]) (by fast_bv)
            have hj2 := ptsTo_join2 (dst + 9#64) (dst + 0x1a#64) ([1#8] ++ b0) b1a 17 14 (by fast_bv) (by simp [b0, hbs]) (by simp [b1a, b1, hbs]) (by fast_bv)
            have hj3 := ptsTo_join2 (dst + 9#64) (dst + 0x28#64) (([1#8] ++ b0) ++ b1a) (b1b ++ b2) 31 8 (by fast_bv) (by simp [b0, b1a, b1, hbs]) (by simp [b1b, b1, b2, hbs]) (by fast_bv)
            refine pure_sepConj_intro_left hdst (sepConj_mono_right _ ?_)
            refine Entails.trans ?_ (sepExists_intro _ ((([1#8] ++ b0) ++ b1a) ++ (b1b ++ b2)))
            refine pure_sepConj_intro_left (by simp [b0, b1a, b1b, b1, b2, hbs]) ?_
            rw [← hj3, ← hj2, ← hj1, show ptsTo (dst + 9#64) .full [1#8] = ptsToU8 (dst + 9#64) .full 1#8 from rfl]
            sep_perm)
  | hdr c | ek c | ekCt1Ack c | ct1 c | ct2 c =>
    all_goals
      dsimp only; ir_pure_left htag; dsimp only [ChunkOwn]; ir_pure_left _
      ir_materialize_uninit (ab 0 + 0x572#64), p1, hp1
      have h32 : (c : Chunk).data.toList.length = 32 := (c : Chunk).data.toList_length
      have hsp := ptsTo_split2 (ab 0 + 0x550#64) (c : Chunk).data.toList 16 16 h32 (by fast_bv)
      rw [show ab 0 + 0x550#64 + 16#64 = ab 0 + 0x560#64 by fast_bv] at hsp
      rw [show ab 0 + 0x550#64 + 0x20#64 = ab 0 + 0x570#64 by fast_bv]
      ir_sep_rw [hsp, ptsTo_join2 (ab 0 + 0x570#64) (ab 0 + 0x572#64) (leBytes16 (c : Chunk).index) p1 2 4 (by fast_bv) rfl hp1 (by fast_bv)]
      let b0 := (c : Chunk).data.toList.take 16; let b1 := (c : Chunk).data.toList.drop 16
      let b1a := b1.take 14; let b1b := b1.drop 14
      have hcat1 : (c : Chunk).data.toList.drop 16 = b1a ++ b1b := (List.take_append_drop 14 b1).symm
      rw [hcat1]
      refine VDec.IR.IRReaches.conseq (by sep_perm)
        (hbody b0 b1a b1b (leBytes16 (c : Chunk).index ++ p1) hep
          (by simp [b0, h32]) (by simp [b1a, b1, h32]) (by simp [b1b, b1, h32]) (by simp [leBytes16, hp1])
          fun dst hdst => by
            rw [htag]; unfold MessageOwn; dsimp only
            refine pure_sepConj_intro_left hdst (sepConj_mono_right _ ?_)
            refine Entails.trans ?_ (sepExists_intro _ [1#8])
            refine Entails.trans ?_ (sepExists_intro _ p1)
            refine pure_sepConj_intro_left ⟨rfl, hp1⟩ ?_
            have hsp_a := ptsTo_split2 (dst + 0x28#64) ((b1b ++ leBytes16 (c : Chunk).index) ++ p1) 4 4
              (by simp [b1b, b1, h32, leBytes16, hp1]) (by fast_bv)
            rw [List.take_left' (by simp [b1b, b1, h32, leBytes16]), List.drop_left' (by simp [b1b, b1, h32, leBytes16])] at hsp_a
            have hsp_b := ptsTo_split2 (dst + 0x28#64) (b1b ++ leBytes16 (c : Chunk).index) 2 2
              (by simp [b1b, b1, h32, leBytes16]) (by fast_bv)
            rw [List.take_left' (by simp [b1b, b1, h32]), List.drop_left' (by simp [b1b, b1, h32])] at hsp_b
            have hj_c1 := ptsTo_join2 (dst + 0x0a#64) (dst + 0x1a#64) b0 b1a 16 14 (by fast_bv) (by simp [b0, h32]) (by simp [b1a, b1, h32]) (by fast_bv)
            have hj_c2 := ptsTo_join2 (dst + 0x0a#64) (dst + 0x28#64) (b0 ++ b1a) b1b 30 2 (by fast_bv) (by simp [b0, b1a, b1, h32]) (by simp [b1b, b1, h32]) (by fast_bv)
            have hcat_c : (b0 ++ b1a) ++ b1b = (c : Chunk).data.toList := by
              rw [List.append_assoc, ← hcat1]; exact List.take_append_drop 16 (c : Chunk).data.toList
            rw [← List.append_assoc, hsp_a, hsp_b,
                show dst + 0x28#64 + 4#64 = dst + 0x2c#64 by fast_bv,
                show dst + 0x28#64 + 2#64 = dst + 0x0a#64 + 0x20#64 by fast_bv]
            have hu8 : ptsToU8 (dst + 9#64) .full 1#8 = ptsTo (dst + 9#64) .full [1#8] := rfl
            have hu16 : ptsTo (dst + 0x0a#64 + 0x20#64) .full (leBytes16 (c : Chunk).index) =
                ptsToU16 (dst + 0x0a#64 + 0x20#64) .full (c : Chunk).index := rfl
            have hchunk_own : (ptsTo (dst + 0x0a#64) .full b0 ∗ ptsTo (dst + 0x1a#64) .full b1a ∗
                ptsTo (dst + 0x28#64) .full b1b ∗ ptsToU16 (dst + 0x0a#64 + 0x20#64) .full (c : Chunk).index) ⊢
                ChunkOwn (dst + 0x0a#64) .full c := by
              unfold ChunkOwn
              refine pure_sepConj_intro_left (by fast_bv) ?_
              rw [← hcat_c, ← hj_c2, ← hj_c1]; sep_perm
            rw [hu8, hu16]; sep_rw [hchunk_own]; sep_perm)

/-- Shared `B51` (`Chain::from_pb`): copies `ChainPBOwn` from `0x60..0xb0` to `0x590..0x5e0`,
calls `#19` (`Chain::from_pb`), and branches to `B65 -> B66` (error) or `B52 -> B53 -> B56` (ok). -/
private theorem b51_from_pb_core
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (cPb : ChainPB) (chCap : Nat) (_hchCap : chCap * 112 < 2 ^ 63)
    (sOut : V1Send spqrPolyApi (spqrAuthApi F))
    (optVn : Option VersionNegotiationPB) (esCap x27 sretPtr : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk66 : ∀ (err : Error) (errBs : List (BitVec 8)),
      Chain.fromPb cPb = .error err → SpqrErrorBytesMatch errBs err →
      spqrIR 66,
        [.i64 sretPtr, .v128 (word128OfBytesLE (errBs.take 16) 0), .i64 (word64OfBytesLE (errBs.drop 16) 0),
         .i64 esCap, .i64 x27, .i64 (BitVec.ofNat 64 chCap)],
        (errPayloadProp err errBs ∗ OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗
         ptsToUninit (ab 0 + 0x60#64) 0x50 ∗ ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
         StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗
         ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗ OptEsAt1bc0 m.Block (ab 0) esCap x27 sOut.key ∗
         ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗
         ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗ m.Heap pa sa ∗ R))
    (hk56 : ∀ (ch0 ch1 : Chain) (pa1 sa1 dropCap : Nat) (dropFlag : BitVec 64),
      Chain.fromPb cPb = .ok ch0 →
      (match sOut.key with | none => ch1 = ch0 | some es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1) →
      pa - (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length) ≤ pa1 →
      sa - (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length) ≤ sa1 →
      (dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64 ∨ dropCap < 2 ^ 63) →
      (dropFlag.toNat % 2 = 1 → dropCap ≠ 0 → BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64 → x27 ≠ 0#64) →
      (dropFlag.toNat % 2 = 1 → dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64) →
      spqrIR 56,
        [.i64 sOut.msg.epoch, .i64 sretPtr, .i64 dropFlag, .i64 (BitVec.ofNat 64 chCap),
         .i64 (BitVec.ofNat 64 dropCap), .i64 x27],
        (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗
         ptsToUninit (ab 0 + 0x60#64) 0x50 ∗ ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
         StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗ ptsToUninit (ab 0 + 0x530#64) 0x60 ∗
         ChainOwn m.Block (ab 0 + 0x590#64) .full ch1 ∗
         ptsToUninit (ab 0 + 0x590#64 + 0x58#64) (0x1bc0 - (0x590 + 0x58)) ∗
         ptsToUninit (ab 0 + 0x1bc0#64) 16 ∗ ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗
         MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗ ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗
         m.Heap pa1 sa1 ∗ R))
    (hadd_ok : ∀ ch0, Chain.fromPb cPb = .ok ch0 →
      (∃ ch1, match sOut.key with
        | none => ch1 = ch0
        | some es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1 ∧ (ch0.links.length + 1) * 112 ≤ MAX_MALLOC_REQ) ∧
      sOut.msg.epoch ≠ 0#64 ∧
      (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length) ≤ pa ∧
      (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length) ≤ sa) :
    spqrIR 51, [.i64 sretPtr, .i64 esCap, .i64 x27, .i64 sOut.msg.epoch, .i64 (BitVec.ofNat 64 chCap)],
      (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗
       OptChainPBOwn m.Block (ab 0 + 0x60#64) .full (some cPb) ∗ ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
       StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗
       ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗ OptEsAt1bc0 m.Block (ab 0) esCap x27 sOut.key ∗
       ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗
       ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗ m.Heap pa sa ∗ R) := by
  ir_sep_rw [relocatable_optChainPBOwn m.Block (some cPb) (ab 0 + 0x60#64) (by fast_bv)]
  ir_exists cpBs; ir_exists cpH; ir_pure_left ⟨hcpLen, hcpRec⟩
  ir_sep_rw [ptsTo_split2 (ab 0 + 0x60#64) cpBs 64 16 hcpLen (by fast_bv)]
  ir_sep_rw [ptsTo_split2 (ab 0 + 0x60#64) (cpBs.take 64) 48 16 (by simp [hcpLen]) (by fast_bv)]
  ir_sep_rw [ptsTo_split2 (ab 0 + 0x60#64) ((cpBs.take 64).take 48) 32 16 (by simp [hcpLen]) (by fast_bv)]
  ir_sep_rw [ptsTo_split2 (ab 0 + 0x60#64) (((cpBs.take 64).take 48).take 32) 16 16 (by simp [hcpLen]) (by fast_bv)]
  ir_sep_rw [Entails.refl (ptsToUninit (ab 0 + 0x530#64) 0x1690)]
  ir_alloca_split (ab 0 + 0x530#64), [0x60, 16, 16, 16, 16, 16, 0x760, 0x50, 0x50, 0x40, 0x10, 0x230, 16, 8, 0x1e8, 0x58, 0x908]
  ir_enter; ir_steps
  repeat (rw [q16_roundtrip] <;> [skip; simp [hcpLen]])
  ir_alloca_reclaim (ab 0 + 0x60#64), 0x50
  have hcp_590 : (ptsTo (ab 0 + 0x590#64) .full ((((cpBs.take 64).take 48).take 32).take 16) ∗
      ptsTo (ab 0 + 0x5a0#64) .full ((((cpBs.take 64).take 48).take 32).drop 16) ∗
      ptsTo (ab 0 + 0x5b0#64) .full (((cpBs.take 64).take 48).drop 32) ∗
      ptsTo (ab 0 + 0x5c0#64) .full ((cpBs.take 64).drop 48) ∗
      ptsTo (ab 0 + 0x5d0#64) .full (cpBs.drop 64) ∗ cpH) ⊢ ChainPBOwn m.Block (ab 0 + 0x590#64) .full cPb := by
    have hj5 := ptsTo_join_5x16 (ab 0 + 0x590#64) cpBs hcpLen (by fast_bv)
    rw [show ab 0 + 0x590#64 + 16#64 = ab 0 + 0x5a0#64 by fast_bv,
        show ab 0 + 0x590#64 + 32#64 = ab 0 + 0x5b0#64 by fast_bv,
        show ab 0 + 0x590#64 + 48#64 = ab 0 + 0x5c0#64 by fast_bv,
        show ab 0 + 0x590#64 + 64#64 = ab 0 + 0x5d0#64 by fast_bv] at hj5
    sep_rw [hj5]; exact hcpRec (ab 0 + 0x590#64) (by fast_bv)
  ir_sep_rw [hcp_590]
  ir_call (VDec.Lift.abiCallSpecSret 1 0 (chainFromPbSpec m.Heap m.Block (ab 0 + 0x590#64)
    (ab 0 + 0x1260#64) cPb pa sa m.freeStackNeed))
  · cases hfp : Chain.fromPb cPb with
    | error err =>
      dsimp only [ChainResultOwn]
      ir_exists tail56; ir_pure_left ⟨_, htail56⟩
      ir_sep_rw [spqrErrorOwn_eq]; ir_exists errBs; ir_pure_left ⟨_, herrBs⟩
      have herrLen : errBs.length = 24 := herrBs.1
      ir_sep_rw [ptsTo_split2 (ab 0 + 0x1260#64 + 8#64) errBs 16 8 herrLen (by fast_bv)]
      ir_steps; ir_branch_bv hbr
      · ir_enter; ir_steps
        ir_alloca_reclaim (ab 0 + 0x530#64), 0x1690
        rw [q16_roundtrip (by simp [herrLen])]
        exact VDec.IR.IRReaches.conseq (by sep_perm) (hk66 err errBs hfp herrBs)
      · exfalso; simp [vecNoneNicheWord] at hbr
    | ok ch0 =>
      dsimp only [ChainResultOwn]
      ir_sep_rw [chainOwn_reloc_with_word0 m.Block (ab 0 + 0x1260#64) ch0 (by fast_bv)]
      ir_exists ch0Cap; ir_exists ch0Tail80; ir_exists ch0H; ir_pure_left ⟨hch0Cap, hch0Tail, hch0Rec⟩
      ir_sep_rw [ptsTo_split2 (ab 0 + 0x1260#64 + 8#64) ch0Tail80 24 56 hch0Tail (by fast_bv)]
      ir_sep_rw [ptsTo_split2 (ab 0 + 0x1260#64 + 8#64) (ch0Tail80.take 24) 16 8 (by simp [hch0Tail]) (by fast_bv)]
      ir_steps; ir_branch_bv hbr
      · exfalso; exact cap_add1_ne_zero (cap := ch0Cap) (by pm_omega) (of_decide_eq_true (by simpa using hbr))
      · ir_sep_rw [ptsToU64_eq_ptsTo (ab 0 + 0x1070#64)]
        rw [q16_roundtrip (by simp [hch0Tail]), w64_roundtrip (by simp [hch0Tail])]
        have hj_1060 := ptsTo_join2 (ab 0 + 0x1060#64) (ab 0 + 0x1070#64)
          ((ch0Tail80.take 24).take 16) ((ch0Tail80.take 24).drop 16) 16 8 (by fast_bv)
          (by simp [hch0Tail]) (by simp [hch0Tail]) (by fast_bv)
        rw [List.take_append_drop] at hj_1060; ir_sep_rw [hj_1060]
        ir_alloca_reclaim (ab 0 + 0x1260#64), 0x20
        ir_sep_rw [show ptsTo (ab 0 + 0x1260#64 + 8#64 + 24#64) .full (ch0Tail80.drop 24) =
          ptsTo (ab 0 + 0x1280#64) .full (ch0Tail80.drop 24) by rw [show ab 0 + 0x1260#64 + 8#64 + 24#64 = ab 0 + 0x1280#64 by fast_bv]]
        obtain ⟨⟨ch1, hadd1⟩, hep_ne, hpa_add, hsa_add⟩ := hadd_ok ch0 hfp
        ir_alloca_split (ab 0 + 0x530#64 + 0xb0#64), [8, 0x758]
        ir_alloca_reclaim (ab 0 + 0x590#64), 0x58
        refine VDec.IR.IRReaches.conseq (by simp only [BitVec.add_assoc]; sep_perm)
          (b52_shuffle_to_b53 pl m F K B abortPre callocStack ab retQ hab_bnd ch0Cap ch0Tail80 hch0Tail
            esCap sOut.msg.epoch x27 sretPtr (BitVec.ofNat 64 chCap) _ ?_)
        have hstep1 : match sOut.key with
            | none => ch1 = ch0
            | some es => B.chainAddEpochPhys ch0.links.length ≤ pa ∧ B.chainAddEpochSlots ch0.links.length ≤ sa ∧
                Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1 ∧ 112 * (ch0.links.length + 1) ≤ MAX_MALLOC_REQ := by
          cases hk' : sOut.key <;> simp only [hk'] at hadd1 hpa_add hsa_add ⊢
          · exact hadd1
          · exact ⟨hpa_add, hsa_add, hadd1.1, by have := hadd1.2; pm_omega⟩
        refine VDec.IR.IRReaches.conseq (by sep_perm)
          (b53_to_b56_core pl m F K B abortPre callocStack ab retQ hab_al hab_bnd ch0 ch1 ch0Cap ch0Tail80 ch0H
            hch0Tail hch0Rec sOut.key esCap x27 sOut.msg.epoch sretPtr (BitVec.ofNat 64 chCap) hep_ne pa sa
            (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length)
            (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length)
            rfl rfl hstep1 _ ?_)
        intro pa1 sa1 dropCap dropFlag hpa1 hsa1 hdc hnz1 hdrop_none
        ir_alloca_reclaim (ab 0 + 0x590#64 + 0x58#64), 0x15d8
        have hadd_pure : match sOut.key with | none => ch1 = ch0 | some es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1 := by
          cases hk' : sOut.key <;> simp only [hk'] at hadd1 ⊢
          · exact hadd1
          · exact hadd1.1
        exact VDec.IR.IRReaches.conseq (by sep_perm) (hk56 ch0 ch1 pa1 sa1 dropCap dropFlag hfp hadd_pure hpa1 hsa1 hdc hnz1 hdrop_none)
  · exact ⟨ab 0 + 0x590#64, ab 0 + 0x1260#64, cPb, pa, sa, rfl⟩
  · exact ⟨rfl, rfl, by fast_bv⟩

/-- Shared `B60 -> B68 / (B61 -> B71/B72/B73 | B62 -> B103/B66 | B63 -> B53 -> B56)`. -/
private theorem b60_from_vn_core
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (optVn : Option VersionNegotiationPB) (sOut : V1Send spqrPolyApi (spqrAuthApi F))
    (esCap x27 sretPtr : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk68 : optVn = none →
      spqrIR 68, [.i64 sretPtr, .i64 esCap, .i64 x27, .i64 vecNoneNicheWord],
        (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full none ∗
         OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none ∗ ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
         StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗
         ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗ OptEsAt1bc0 m.Block (ab 0) esCap x27 sOut.key ∗
         ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗
         ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗ m.Heap pa sa ∗ R))
    (hk71 : ∀ vn, optVn = some vn → Version.v0.toI32.slt vn.minVersion = false →
      spqrIR 71, [.i64 esCap, .i64 sretPtr, .i64 x27, .i64 vecNoneNicheWord],
        (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full (some vn) ∗
         OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none ∗ ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
         StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗
         ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗ OptEsAt1bc0 m.Block (ab 0) esCap x27 sOut.key ∗
         ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗
         ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗ m.Heap pa sa ∗ R))
    (hk66 : ∀ vn (err : Error) (errBs : List (BitVec 8)) (pa1 sa1 : Nat),
      optVn = some vn → Version.v0.toI32.slt vn.minVersion = true →
      chainFromVersionNegotiation (spqrHkdfWith F) vn = .error err → SpqrErrorBytesMatch errBs err →
      pa - B.chainFromVnPhys ≤ pa1 → sa - B.chainFromVnSlots ≤ sa1 →
      spqrIR 66,
        [.i64 sretPtr, .v128 (word128OfBytesLE (errBs.take 16) 0), .i64 (word64OfBytesLE (errBs.drop 16) 0),
         .i64 esCap, .i64 x27, .i64 vecNoneNicheWord],
        (errPayloadProp err errBs ∗ OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full (some vn) ∗
         OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none ∗ ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
         StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗
         ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗ OptEsAt1bc0 m.Block (ab 0) esCap x27 sOut.key ∗
         ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗
         ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗ m.Heap pa1 sa1 ∗ R))
    (hk56 : ∀ vn (ch0 ch1 : Chain) (pa2 sa2 dropCap : Nat) (dropFlag : BitVec 64),
      optVn = some vn → Version.v0.toI32.slt vn.minVersion = true →
      chainFromVersionNegotiation (spqrHkdfWith F) vn = .ok ch0 →
      (match sOut.key with | none => ch1 = ch0 | some es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1) →
      pa - B.chainFromVnPhys - (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length) ≤ pa2 →
      sa - B.chainFromVnSlots - (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length) ≤ sa2 →
      (dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64 ∨ dropCap < 2 ^ 63) →
      (dropFlag.toNat % 2 = 1 → dropCap ≠ 0 → BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64 → x27 ≠ 0#64) →
      (dropFlag.toNat % 2 = 1 → dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64) →
      spqrIR 56,
        [.i64 sOut.msg.epoch, .i64 sretPtr, .i64 dropFlag, .i64 vecNoneNicheWord,
         .i64 (BitVec.ofNat 64 dropCap), .i64 x27],
        (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full (some vn) ∗
         OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none ∗ ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
         StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗ ptsToUninit (ab 0 + 0x530#64) 0x60 ∗
         ChainOwn m.Block (ab 0 + 0x590#64) .full ch1 ∗
         ptsToUninit (ab 0 + 0x590#64 + 0x58#64) (0x1bc0 - (0x590 + 0x58)) ∗
         ptsToUninit (ab 0 + 0x1bc0#64) 16 ∗ ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗
         MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗ ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗
         m.Heap pa2 sa2 ∗ R))
    (hvn_ok : ∀ vn, optVn = some vn → Version.v0.toI32.slt vn.minVersion = true →
      B.chainFromVnPhys ≤ pa ∧ B.chainFromVnSlots ≤ sa ∧
      ∀ ch0, chainFromVersionNegotiation (spqrHkdfWith F) vn = .ok ch0 →
        (∃ ch1, match sOut.key with
          | none => ch1 = ch0
          | some es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1 ∧ (ch0.links.length + 1) * 112 ≤ MAX_MALLOC_REQ) ∧
        sOut.msg.epoch ≠ 0#64 ∧
        B.chainFromVnPhys + (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length) ≤ pa ∧
        B.chainFromVnSlots + (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length) ≤ sa) :
    spqrIR 60, [.i64 sretPtr, .i64 esCap, .i64 x27, .i64 vecNoneNicheWord, .i64 sOut.msg.epoch],
      (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗
       OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none ∗ ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
       StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗
       ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗ OptEsAt1bc0 m.Block (ab 0) esCap x27 sOut.key ∗
       ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗
       ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗ m.Heap pa sa ∗ R) := by
  cases optVn with
  | none =>
    dsimp only [OptVersionNegotiationPBOwn]
    ir_exists vnTail; ir_pure_left ⟨hvnBd, hvnTail⟩; ir_enter; ir_steps; ir_branch_bv hbr
    · have hback : (ptsToU64 (ab 0 + 0x30#64) .full vecNoneNicheWord ∗
          ptsTo (ab 0 + 0x30#64 + 8#64) .full vnTail) ⊢ OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full none := by
        unfold OptVersionNegotiationPBOwn; refine Entails.trans ?_ (sepExists_intro _ vnTail)
        exact pure_sepConj_intro_left ⟨hvnBd, hvnTail⟩ Entails.rfl
      ir_sep_rw [hback]; exact VDec.IR.IRReaches.conseq (by sep_perm) (hk68 rfl)
    · exfalso; simp [vecNoneNicheWord] at hbr
  | some vn =>
    dsimp only [OptVersionNegotiationPBOwn, VersionNegotiationPBOwn]
    ir_exists padV; ir_pure_left ⟨hvnBd, hpadV⟩
    ir_sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0x30#64) vn.authKey]
    ir_exists capA; ir_exists ptrA; ir_pure_left hcA
    have ha58 : ab 0 + 0x30#64 + 0x28#64 = ab 0 + 0x58#64 := by fast_bv
    have hback_vn : (ptsToU64 (ab 0 + 0x30#64) .full (BitVec.ofNat 64 capA) ∗
        ptsToU64 (ab 0 + 0x30#64 + 8#64) .full ptrA ∗
        ptsToU64 (ab 0 + 0x30#64 + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
        (if capA = 0 then emp else ptsTo ptrA .full vn.authKey ∗
          ptsToUninit (ptrA + BitVec.ofNat 64 vn.authKey.length) (capA - vn.authKey.length) ∗ m.Block ptrA capA) ∗
        SpqrSendDefs.OptChainParamsPBOwn (ab 0 + 0x30#64 + 0x18#64) .full vn.chainParams ∗
        ptsToU32 (ab 0 + 0x30#64 + 0x24#64) .full vn.direction ∗
        ptsToU32 (ab 0 + 0x58#64) .full vn.minVersion ∗
        ptsTo (ab 0 + 0x30#64 + 0x2c#64) .full padV) ⊢ VersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full vn := by
      unfold VersionNegotiationPBOwn; rw [ha58]
      sep_rw [pack_spqrByteVecOwn m.Block (ab 0 + 0x30#64) ptrA capA vn.authKey hcA]
      refine Entails.trans ?_ (sepExists_intro _ padV)
      exact pure_sepConj_intro_left ⟨hvnBd, hpadV⟩ (by sep_perm)
    ir_sep_rw [show ptsToU32 (ab 0 + 0x30#64 + 0x28#64) .full vn.minVersion =
        ptsToU32 (ab 0 + 0x58#64) .full vn.minVersion by rw [ha58]]
    ir_enter; ir_steps; ir_branch_bv hbr
    · exfalso; exact cap_add1_ne_zero hcA.2.2.1 (of_decide_eq_true (by simpa using hbr))
    · ir_enter; ir_steps; ir_branch_bv hle
      · have hslt_f : Version.v0.toI32.slt vn.minVersion = false := by
          have h1 : vn.minVersion.sle 0#32 = true := hle
          change (0#32 : BitVec 32).slt vn.minVersion = false
          simp only [BitVec.sle, BitVec.slt, decide_eq_true_eq, decide_eq_false_iff_not] at h1 ⊢; pm_omega
        ir_sep_rw [hback_vn]
        exact VDec.IR.IRReaches.conseq (by dsimp only [OptVersionNegotiationPBOwn]; sep_perm) (hk71 vn rfl hslt_f)
      · have hslt_t : Version.v0.toI32.slt vn.minVersion = true := by
          have h1 : vn.minVersion.sle 0#32 = false := hle
          change (0#32 : BitVec 32).slt vn.minVersion = true
          simp only [BitVec.sle, BitVec.slt, decide_eq_false_iff_not, decide_eq_true_eq] at h1 ⊢; pm_omega
        ir_sep_rw [hback_vn]
        obtain ⟨hpa_vn, hsa_vn, hvn_ch⟩ := hvn_ok vn rfl hslt_t
        ir_sep_rw [Entails.refl (ptsToUninit (ab 0 + 0x530#64) 0x1690)]
        ir_alloca_split (ab 0 + 0x530#64), [0x60, 16, 8, 64, 0x708, 0x50, 0xa0, 0x40, 0x10, 0x430, 0x58, 0x908]
        ir_enter
        ir_call (VDec.Lift.abiCallSpecSret 1 0 (chainFromVnCallSpec F m.Heap m.Block (ab 0 + 0x30#64)
          (ab 0 + 0x1260#64) .full vn pa sa B.chainFromVnPhys B.chainFromVnSlots B.chainFromVnStack))
        · ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
          cases hcv : chainFromVersionNegotiation (spqrHkdfWith F) vn with
          | error err =>
            dsimp only [ChainResultOwn]
            ir_exists tail56; ir_pure_left ⟨_, htail56⟩
            ir_sep_rw [spqrErrorOwn_eq]; ir_exists errBs; ir_pure_left ⟨_, herrBs⟩
            have herrLen : errBs.length = 24 := herrBs.1
            ir_sep_rw [ptsTo_split2 (ab 0 + 0x1260#64 + 8#64) errBs 16 8 herrLen (by fast_bv)]
            ir_steps; ir_branch_bv hbr2
            · ir_enter; ir_steps
              ir_alloca_reclaim (ab 0 + 0x530#64), 0x1690
              rw [q16_roundtrip (by simp [herrLen])]
              exact VDec.IR.IRReaches.conseq (by dsimp only [OptVersionNegotiationPBOwn]; sep_perm)
                (hk66 vn err errBs pa1 sa1 rfl hslt_t hcv herrBs hpa1 hsa1)
            · exfalso; simp [vecNoneNicheWord] at hbr2
          | ok ch0 =>
            dsimp only [ChainResultOwn]
            ir_sep_rw [chainOwn_reloc_with_word0 m.Block (ab 0 + 0x1260#64) ch0 (by fast_bv)]
            ir_exists ch0Cap; ir_exists ch0Tail80; ir_exists ch0H; ir_pure_left ⟨hch0Cap, hch0Tail, hch0Rec⟩
            ir_sep_rw [ptsTo_split2 (ab 0 + 0x1260#64 + 8#64) ch0Tail80 24 56 hch0Tail (by fast_bv)]
            ir_sep_rw [ptsTo_split2 (ab 0 + 0x1260#64 + 8#64) (ch0Tail80.take 24) 16 8 (by simp [hch0Tail]) (by fast_bv)]
            ir_steps; ir_branch_bv hbr2
            · exfalso; exact cap_add1_ne_zero (cap := ch0Cap) (by pm_omega) (of_decide_eq_true (by simpa using hbr2))
            · ir_sep_rw [ptsToU64_eq_ptsTo (ab 0 + 0x5a0#64)]
              rw [q16_roundtrip (by simp [hch0Tail]), w64_roundtrip (by simp [hch0Tail])]
              have hj_590 := ptsTo_join2 (ab 0 + 0x590#64) (ab 0 + 0x5a0#64)
                ((ch0Tail80.take 24).take 16) ((ch0Tail80.take 24).drop 16) 16 8 (by fast_bv)
                (by simp [hch0Tail]) (by simp [hch0Tail]) (by fast_bv)
              rw [List.take_append_drop] at hj_590; ir_sep_rw [hj_590]
              ir_alloca_reclaim (ab 0 + 0x1260#64), 0x20
              ir_sep_rw [show ptsTo (ab 0 + 0x1260#64 + 8#64 + 24#64) .full (ch0Tail80.drop 24) =
                ptsTo (ab 0 + 0x1280#64) .full (ch0Tail80.drop 24) by rw [show ab 0 + 0x1260#64 + 8#64 + 24#64 = ab 0 + 0x1280#64 by fast_bv]]
              obtain ⟨⟨ch1, hadd1⟩, hep_ne, hpa_add, hsa_add⟩ := hvn_ch ch0 hcv
              refine VDec.IR.IRReaches.conseq (by simp only [BitVec.add_assoc]; sep_perm)
                (b63_shuffle_to_b53 pl m F K B abortPre callocStack ab retQ hab_bnd ch0Cap ch0Tail80 hch0Tail
                  esCap sOut.msg.epoch x27 sretPtr vecNoneNicheWord _ ?_)
              ir_alloca_reclaim (ab 0 + 0x590#64), 0x58
              have hstep1 : match sOut.key with
                  | none => ch1 = ch0
                  | some es => B.chainAddEpochPhys ch0.links.length ≤ pa1 ∧ B.chainAddEpochSlots ch0.links.length ≤ sa1 ∧
                      Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1 ∧ 112 * (ch0.links.length + 1) ≤ MAX_MALLOC_REQ := by
                cases hk' : sOut.key <;> simp only [hk'] at hadd1 hpa_add hsa_add ⊢
                · exact hadd1
                · exact ⟨by pm_omega, by pm_omega, hadd1.1, by have := hadd1.2; pm_omega⟩
              refine VDec.IR.IRReaches.conseq (by sep_perm)
                (b53_to_b56_core pl m F K B abortPre callocStack ab retQ hab_al hab_bnd ch0 ch1 ch0Cap ch0Tail80 ch0H
                  hch0Tail hch0Rec sOut.key esCap x27 sOut.msg.epoch sretPtr vecNoneNicheWord hep_ne pa1 sa1
                  (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length)
                  (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length)
                  rfl rfl hstep1 _ ?_)
              intro pa2 sa2 dropCap dropFlag hpa2 hsa2 hdc hnz1 hdrop_none
              ir_alloca_reclaim (ab 0 + 0x590#64 + 0x58#64), 0x15d8
              have hadd_pure : match sOut.key with | none => ch1 = ch0 | some es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1 := by
                cases hk' : sOut.key <;> simp only [hk'] at hadd1 ⊢
                · exact hadd1
                · exact hadd1.1
              exact VDec.IR.IRReaches.conseq (by dsimp only [OptVersionNegotiationPBOwn]; sep_perm)
                (hk56 vn ch0 ch1 pa2 sa2 dropCap dropFlag rfl hslt_t hcv hadd_pure (by pm_omega) (by pm_omega) hdc hnz1 hdrop_none)
        · exact ⟨ab 0 + 0x30#64, ab 0 + 0x1260#64, .full, vn, pa, sa, rfl⟩
        · exact ⟨rfl, rfl, by fast_bv, by fast_bv, by fast_bv, by fast_bv, hpa_vn, hsa_vn⟩

/-! ## 3. Top-Level Chain Entry Points (`b50_chain_ok` & `b50_chain_panic`) -/

set_option maxHeartbeats 600000 in
/-- Top-level VDec `B50 -> B102` chain + serialize + encode + drop theorem (terminating ok/err path). -/
theorem b50_chain_ok (dqJt : Dfrac)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (sretPtr : BitVec 64) (_hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (stPb : PqRatchetState) (sOut : V1Send spqrPolyApi (spqrAuthApi F))
    (hbok : BOkTight sOut.state)
    (epoch msgTag esCap x27 : BitVec 64)
    (pa sa encodePhysNeed encodeSlotsNeed : Nat)
    (hpa : sendChainPhysNeed F B encodePhysNeed stPb sOut ≤ pa)
    (hsa : sendChainSlotsNeed F B encodeSlotsNeed stPb sOut ≤ sa)
    (hnp : ∀ p, sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
      sOut.msg sOut.key sOut.state ≠ .error (.panic p))
    (hmax_links : ∀ cPb ch0, stPb.chain = some cPb → Chain.fromPb cPb = .ok ch0 →
      (ch0.links.length + 1) * 112 ≤ MAX_MALLOC_REQ)
    (hst_le : ∀ s : Send, sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
      sOut.msg sOut.key sOut.state = .ok s → s.state.length ≤ 1360000)
    (henc_p : ∀ pb : PqRatchetState, (encodeState pb).length ≤ 1360000 →
      mallocPhysCost (encodeState pb).length ≤ encodePhysNeed)
    (henc_s : ∀ pb : PqRatchetState, (encodeState pb).length ≤ 1360000 →
      mallocSlotsCost (encodeState pb).length ≤ encodeSlotsNeed)
    (R : SepProp)
    (hret : ∀ pa' sa' : Nat,
      pa - sendChainPhysNeed F B encodePhysNeed stPb sOut ≤ pa' →
      sa - sendChainSlotsNeed F B encodeSlotsNeed stPb sOut ≤ sa' →
      (SendResultOwn m.Block sretPtr .full
         (sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb) sOut.msg sOut.key sOut.state) ∗
       ptsToUninit (ab 0) 0x1f20 ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗
       m.Heap pa' sa' ∗ R) ⊢ |==> retQ []) :
    spqrIR 50,
      [.i64 epoch, .i64 msgTag, .i64 (statesTagWord sOut.state), .i64 sretPtr, .i64 esCap, .i64 x27],
      (ptsToUninit sretPtr 0x48 ∗ ptsToUninit (ab 0) 0x30 ∗
       OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
       OptChainPBOwn m.Block (ab 0 + 0x60#64) .full stPb.chain ∗
       ptsToUninit (ab 0 + 0xb0#64) (0x550 - 0xb0) ∗ MsgSlotAt0c00 (ab 0) epoch msgTag sOut.msg ∗
       ptsToUninit (ab 0 + 0x576#64) 10 ∗ OptEsSlotAt0c00 m.Block (ab 0) esCap x27 sOut.key ∗
       StatesBodyOwn m.Block (ab 0 + 0x590#64) .full sOut.state ∗
       ptsToUninit (ab 0 + 0x928#64) (0x1f20 - 0x928) ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa sa ∗ R) := by
  have h56_ok : ∀ (ch0 ch1 : Chain) (x23 : BitVec 64) (isNone : Bool)
      (pa1 sa1 dropCap : Nat) (dropFlag : BitVec 64),
      Chain0Reached F stPb ch0 →
      (match sOut.key with | none => ch1 = ch0 | some es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1) →
      ((isNone = true → x23 = vecNoneNicheWord) ∧ (isNone = false → x23 + 1#64 ≠ 0#64)) →
      (dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64 ∨ dropCap < 2 ^ 63) →
      (dropFlag.toNat % 2 = 1 → dropCap ≠ 0 → BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64 → x27 ≠ 0#64) →
      (dropFlag.toNat % 2 = 1 → dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64) →
      pa - (match stPb.chain with | some _ => 0 | none => B.chainFromVnPhys) -
        (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length) ≤ pa1 →
      sa - (match stPb.chain with | some _ => 0 | none => B.chainFromVnSlots) -
        (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length) ≤ sa1 →
      spqrIR 56,
        [.i64 sOut.msg.epoch, .i64 sretPtr, .i64 dropFlag, .i64 x23, .i64 (BitVec.ofNat 64 dropCap), .i64 x27],
        (ptsToUninit sretPtr 0x48 ∗ ptsToUninit (ab 0) 0x30 ∗
         OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
         (if isNone then OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none else ptsToUninit (ab 0 + 0x60#64) 0x50) ∗
         ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗ StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗
         ptsToUninit (ab 0 + 0x530#64) 0x60 ∗ ChainOwn m.Block (ab 0 + 0x590#64) .full ch1 ∗
         ptsToUninit (ab 0 + 0x590#64 + 0x58#64) (0x1bc0 - (0x590 + 0x58)) ∗
         ptsToUninit (ab 0 + 0x1bc0#64) 16 ∗ ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗
         MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗ ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗
         ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa1 sa1 ∗ R) := by
    intro ch0 ch1 x23 isNone pa1 sa1 dropCap dropFlag hc0 hadd1 hx23 hdc hnz1 hdrop_none hpa1 hsa1
    obtain ⟨hle_p, hle_s⟩ := sendChainCost_ge_step (B := B) (sOut := sOut) (encP := encodePhysNeed) (encS := encodeSlotsNeed) hc0
    have hcost_p : B.chainSendKeyPhys ≤ pa1 := by
      cases hch' : stPb.chain <;> cases hkey' : sOut.key <;> simp only [hch', hkey'] at hle_p hpa1 <;> pm_omega
    have hcost_s : B.chainSendKeySlots ≤ sa1 := by
      cases hch' : stPb.chain <;> cases hkey' : sOut.key <;> simp only [hch', hkey'] at hle_s hsa1 <;> pm_omega
    obtain ⟨_, hsk_cases⟩ := sendKey_step_of_chain1 ⟨ch0, hc0, hadd1⟩ hnp
    ir_sep_rw [Entails.refl (ptsToUninit (ab 0 + 0x590#64 + 0x58#64) 0x15d8)]
    ir_alloca_split (ab 0 + 0x590#64 + 0x58#64), [0xc78, 0x28, 0x938]
    ir_enter
    rcases hsk_cases with ⟨err, hsk, hres_eq⟩ | ⟨ch2, idx, keyBs, hsk, hlen_ch2, hres_eq⟩
    · ir_call (VDec.Lift.abiCallSpecSret 2 0 (chainSendKeyCallSpec F m.Heap m.Block (ab 0 + 0x590#64)
        (ab 0 + 0x1260#64) ch1 ch1 (sOut.msg.epoch - 1#64) (.error err) pa1 sa1 B.chainSendKeyPhys B.chainSendKeySlots B.chainSendKeyStack))
      · ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2, hsa2⟩
        dsimp only [SendKeyResultOwn]; ir_exists tail8; ir_pure_left ⟨_, htail8⟩
        ir_sep_rw [spqrErrorOwn_eq]; ir_exists errBs; ir_pure_left ⟨_, herrBs⟩
        have herrLen : errBs.length = 24 := herrBs.1
        ir_sep_rw [ptsToU64_eq_ptsTo (ab 0 + 0x1260#64)]
        ir_sep_rw [ptsTo_split2 (ab 0 + 0x1260#64) (leBytes64 1#64) 4 4 (by decide) (by fast_bv)]
        ir_sep_rw [ptsTo_split2 (ab 0 + 0x1260#64 + 8#64) errBs 4 20 herrLen (by fast_bv)]
        rw [show ab 0 + OfNat.ofNat 4704 + OfNat.ofNat 8 = ab 0 + 0x1268#64 by fast_bv]
        ir_steps; ir_branch_bv hbit0
        · exfalso; simp [leBytes64, word32OfBytesLE] at hbit0
        · ir_alloca_reclaim (ab 0 + 0x1260#64), 12
          ir_alloca_reclaim (ab 0 + 0x1260#64 + 0x20#64), 8
          ir_sep_rw [show ptsTo (ab 0 + 0x1268#64 + 4#64) .full (errBs.drop 4) =
            ptsTo (ab 0 + 0x126c#64) .full (errBs.drop 4) by rw [show ab 0 + 0x1268#64 + 4#64 = ab 0 + 0x126c#64 by fast_bv]]
          refine VDec.IR.IRReaches.conseq (by sep_perm)
            (b57_send_key_err_to_b99 pl m F K B abortPre callocStack ab retQ hab_bnd sretPtr hsret_bnd
              err errBs herrBs ch1 sOut.state stPb.versionNegotiation x23 pa2 sa2 _ ?_)
          ir_sep_rw [messageOwn_to_uninit (ab 0 + 0x1d70#64) sOut.msg]
          ir_alloca_reclaim (ab 0 + 0x530#64), 0x1690
          refine VDec.IR.IRReaches.conseq (by sep_perm)
            (b99_finish_chain pl m F K B abortPre callocStack ab retQ x23 isNone pa2 sa2 _ hx23 ?_)
          have hret0 := hret pa2 sa2
            (by cases hch' : stPb.chain <;> cases hkey' : sOut.key <;> simp only [hch', hkey'] at hle_p hpa1 <;> pm_omega)
            (by cases hch' : stPb.chain <;> cases hkey' : sOut.key <;> simp only [hch', hkey'] at hle_s hsa1 <;> pm_omega)
          rw [hres_eq] at hret0
          exact Entails.trans (by sep_perm) (finish_b99_ret (ab0 := ab 0) (Entails.trans (by sep_perm) hret0))
      · exact Or.inl ⟨ab 0 + 0x590#64, ab 0 + 0x1260#64, ch1, ch1, sOut.msg.epoch - 1#64, .error err, pa1, sa1, rfl⟩
      · exact ⟨rfl, rfl, rfl, by rw [hsk]; exact ⟨rfl, rfl⟩, by fast_bv, by fast_bv, by fast_bv, by fast_bv, hcost_p, hcost_s⟩
    · ir_call (VDec.Lift.abiCallSpecSret 2 0 (chainSendKeyCallSpec F m.Heap m.Block (ab 0 + 0x590#64)
        (ab 0 + 0x1260#64) ch1 ch2 (sOut.msg.epoch - 1#64) (.ok (idx, keyBs)) pa1 sa1 B.chainSendKeyPhys B.chainSendKeySlots B.chainSendKeyStack))
      · ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2, hsa2⟩
        dsimp only [SendKeyResultOwn]; ir_exists pad4; ir_pure_left ⟨_, hpad4⟩
        ir_sep_rw [ptsToU64_eq_ptsTo (ab 0 + 0x1260#64)]
        ir_sep_rw [ptsTo_split2 (ab 0 + 0x1260#64) (leBytes64 0#64) 4 4 (by decide) (by fast_bv)]
        ir_steps; ir_branch_bv hbit0
        · ir_alloca_reclaim (ab 0 + 0x1260#64), 16
          ir_alloca_split (ab 0), [4, 4, 0x28]
          ir_alloca_split (ab 0 + 0x590#64 + 0x58#64), [0x88, 0x720, 72, 0x218, 24, 0x58, 0x50, 0x1b0]
          ir_alloca_split (ab 0 + 0x590#64 + 0x58#64 + 0xca0#64), [0x378, 0x5c0]
          ir_sep_rw [Entails.refl (ptsToUninit (ab 0 + 0x1bd0#64) 0x1a0)]
          ir_alloca_split (ab 0 + 0x1bd0#64), [0x10, 0x10, 0x180]
          ir_sep_rw [show SpqrByteVecOwn m.Block (ab 0 + 0x1260#64 + 0x10#64) .full keyBs =
            SpqrByteVecOwn m.Block (ab 0 + 0x1270#64) .full keyBs by rw [BitVec.add_assoc]; rfl]
          have hch1_len : ch1.links.length ≤ ch0.links.length + 1 := by
            cases hkey : sOut.key with
            | none => simp only [hkey] at hadd1; rw [hadd1]; pm_omega
            | some es =>
              simp only [hkey] at hadd1
              obtain ⟨ch1', hadd', hlen'⟩ := addEpoch_ok_of_chain0 hc0 hkey hnp
              rw [hadd1] at hadd'; injection hadd' with hEq; rw [hEq]; pm_omega
          have hch2_mal : 112 * ch2.links.length ≤ MAX_MALLOC_REQ := by
            rcases hc0 with ⟨cPb, hch, hfp⟩ | ⟨_, vn, _, _, hcv⟩
            · have := hmax_links cPb ch0 hch hfp; pm_omega
            · have := chainFromVn_links_len hcv; unfold MAX_MALLOC_REQ; pm_omega
          have hpb_len : (encodeState { inner := some (.v1 sOut.state.into_pb), versionNegotiation := stPb.versionNegotiation, chain := some ch2.intoPb }).length ≤ 1360000 :=
            hst_le _ hres_eq
          have hfit : (encodeState { inner := some (.v1 sOut.state.into_pb), versionNegotiation := stPb.versionNegotiation, chain := some ch2.intoPb }).length ≤ MAX_MALLOC_REQ := by
            unfold MAX_MALLOC_REQ; pm_omega
          have hle_full :
              (match stPb.chain with | some _ => 0 | none => B.chainFromVnPhys) +
                (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length) +
                B.chainSendKeyPhys +
                (optAllocPhysCost (112 * ch2.links.length) + B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed) ≤
                sendChainPhysNeed F B encodePhysNeed stPb sOut ∧
              (match stPb.chain with | some _ => 0 | none => B.chainFromVnSlots) +
                (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length) +
                B.chainSendKeySlots +
                (optAllocSlotsCost (112 * ch2.links.length) + B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed) ≤
                sendChainSlotsNeed F B encodeSlotsNeed stPb sOut := by
            constructor <;>
            · have hsc : ∀ (addF : Nat → Nat) (sk : Nat) (allocF : Nat → Nat) (tail : Nat),
                  sendAfterChain0Cost F addF sk allocF tail sOut ch0 =
                  (match sOut.key with | none => 0 | some _ => addF ch0.links.length) + sk +
                  (allocF (112 * ch2.links.length) + tail) := by
                intro addF sk allocF tail; unfold sendAfterChain0Cost
                cases hkey : sOut.key <;> simp only [hkey] at hadd1 ⊢
                · rw [← hadd1, hsk]
                · rw [hadd1]; dsimp only [Except.toOption]; rw [hsk]
              rcases hc0 with ⟨cPb, hch, hfp⟩ | ⟨hch, vn, hvn, hgt, hcv⟩
              · cases hkey' : sOut.key <;>
                  simp only [sendChainPhysNeed, sendChainSlotsNeed, hch, hfp, hsc, hkey', Nat.zero_add, Nat.add_zero, Nat.add_assoc] <;>
                  exact Nat.le_refl _
              · cases hkey' : sOut.key <;>
                  simp only [sendChainPhysNeed, sendChainSlotsNeed, hch, hvn, hgt, ite_true, hcv, hsc, hkey', Nat.zero_add, Nat.add_zero, Nat.add_assoc] <;>
                  exact Nat.le_refl _
          have hif_emp : (if dropFlag.toNat % 2 = 1 ∧ dropCap ≠ 0 ∧ BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64
              then ptsToUninit x27 dropCap ∗ m.Block x27 dropCap else emp) = emp := by
            split_ifs with h
            · exfalso; rcases hdrop_none h.1 with h0 | hff; exact h.2.1 h0; exact h.2.2 hff
            · rfl
          refine VDec.IR.IRReaches.conseq (by rw [hif_emp]; simp only [BitVec.add_assoc]; sep_perm)
            (b64_into_pb_to_b73 pl m F K B abortPre callocStack ab retQ dqJt hab_al hab_bnd sretPtr hsret_bnd
              sOut.msg idx keyBs ch2 hch2_mal sOut.state hbok stPb.versionNegotiation
              dropCap x27 dropFlag x23 hdc hnz1 encodePhysNeed encodeSlotsNeed pa2 sa2
              { inner := some (.v1 sOut.state.into_pb), versionNegotiation := stPb.versionNegotiation, chain := some ch2.intoPb }
              rfl hfit (henc_p _ hpb_len) (henc_s _ hpb_len)
              (by cases hch' : stPb.chain <;> cases hkey' : sOut.key <;> simp only [hch', hkey'] at hle_full hpa1 <;> pm_omega)
              (by cases hch' : stPb.chain <;> cases hkey' : sOut.key <;> simp only [hch', hkey'] at hle_full hsa1 <;> pm_omega) _ ?_)
          intro pa3 sa3 hpa3 hsa3
          ir_sep_rw [messageOwn_to_uninit (ab 0 + 0x1d70#64) sOut.msg]
          ir_alloca_reclaim (ab 0), 0x30
          ir_alloca_reclaim (ab 0 + 0x530#64), 0x1690
          ir_alloca_reclaim (ab 0 + 0x1bd0#64), 0x1a0
          refine VDec.IR.IRReaches.conseq (by sep_perm)
            (b99_finish_chain pl m F K B abortPre callocStack ab retQ x23 isNone pa3 sa3 _ hx23 ?_)
          have hret0 := hret pa3 sa3
            (by cases hch' : stPb.chain <;> cases hkey' : sOut.key <;> simp only [hch', hkey'] at hle_full hpa1 <;> pm_omega)
            (by cases hch' : stPb.chain <;> cases hkey' : sOut.key <;> simp only [hch', hkey'] at hle_full hsa1 <;> pm_omega)
          rw [hres_eq] at hret0
          exact Entails.trans (by sep_perm) (finish_b99_ret (ab0 := ab 0) (Entails.trans (by sep_perm) hret0))
        · exfalso; simp [leBytes64, word32OfBytesLE] at hbit0
      · exact Or.inl ⟨ab 0 + 0x590#64, ab 0 + 0x1260#64, ch1, ch2, sOut.msg.epoch - 1#64, .ok (idx, keyBs), pa1, sa1, rfl⟩
      · exact ⟨rfl, rfl, rfl, by rw [hsk]; exact ⟨rfl, rfl⟩, by fast_bv, by fast_bv, by fast_bv, by fast_bv, hcost_p, hcost_s⟩
  refine VDec.IR.IRReaches.conseq (by sep_perm)
    (b50_dispatch_core pl m F K B abortPre callocStack ab retQ hab_al hab_bnd stPb sOut
      epoch msgTag esCap x27 sretPtr _ ?_ ?_)
  · intro hch_none
    refine VDec.IR.IRReaches.conseq (by sep_perm)
      (b60_from_vn_core pl m F K B abortPre callocStack ab retQ hab_al hab_bnd stPb.versionNegotiation sOut
        esCap x27 sretPtr pa sa _ ?_ ?_ ?_ ?_ ?_)
    · intro hvn_none
      have hres_eq := sendAfterStates_missing_chain_vn (F := F) (K := K) (sOut := sOut) hch_none hvn_none
      ir_sep_rw [drop_es_1bc0 m.Block (ab 0) esCap x27 sOut.key, messageOwn_to_uninit (ab 0 + 0x1d70#64) sOut.msg]
      refine VDec.IR.IRReaches.conseq (by cases sOut.key <;> simp only [show (OfNat.ofNat 0 : BitVec 64) = 0#64 from rfl] <;> sep_perm)
        (b68_chain_not_avail_to_b99 pl m F K B abortPre callocStack ab retQ sretPtr hsret_bnd
          sOut.state sOut.key esCap x27 vecNoneNicheWord none pa sa
          (ptsToUninit (ab 0) 0x30 ∗ OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none ∗
           ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗ ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗
           ptsToUninit (ab 0 + 0x1bc0#64) 16 ∗ ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗
           ptsToUninit (ab 0 + 0x1d70#64) 48 ∗ ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗
           ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ?_)
      refine VDec.IR.IRReaches.conseq (by simp only [ite_true]; sep_perm)
        (b99_finish_chain pl m F K B abortPre callocStack ab retQ vecNoneNicheWord true pa sa _
          ⟨fun _ => rfl, fun h => by cases h⟩ ?_)
      have hret0 := hret pa sa (by pm_omega) (by pm_omega); rw [hres_eq] at hret0
      exact Entails.trans (by sep_perm) (finish_b99_ret (ab0 := ab 0) (Entails.trans (by sep_perm) hret0))
    · intro vn hvn_some hle
      obtain ⟨hkey_none, hres_eq⟩ := sendAfterStates_vn_le_zero (F := F) (K := K) hch_none hvn_some hle hnp
      rw [hkey_none]; unfold OptEsAt1bc0; dsimp only; ir_pure_left hesCap; subst hesCap
      ir_enter; ir_branch_bv hbr71
      · exfalso; simp [vecNoneNicheWord] at hbr71
      · ir_alloca_split (ab 0), [4, 4, 8, 24, 8]
        ir_sep_rw [Entails.refl (ptsToUninit (ab 0 + 0x530#64) 0x1690)]
        ir_alloca_split (ab 0 + 0x530#64), [0x60, 0xe0, 0x720, 72, 0x218, 24, 0x58, 0x30, 0x1d0, 0x3a0, 0x5c0]
        ir_sep_rw [Entails.refl (ptsToUninit (ab 0 + 0x1bd0#64) 0x1a0)]
        ir_alloca_split (ab 0 + 0x1bd0#64), [0x10, 0x10, 0x180]
        ir_materialize_uninit (ab 0 + 0xd90#64), dummyTail, hdummyTail
        ir_enter; ir_steps
        have hpb_len : (encodeState { inner := some (.v1 sOut.state.into_pb), versionNegotiation := some vn, chain := none }).length ≤ 1360000 :=
          hst_le _ hres_eq
        have hfit : (encodeState { inner := some (.v1 sOut.state.into_pb), versionNegotiation := some vn, chain := none }).length ≤ MAX_MALLOC_REQ := by
          unfold MAX_MALLOC_REQ; pm_omega
        have hrem_p : B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed ≤ pa := by
          simp only [sendChainPhysNeed, hch_none, hvn_some, hle, Bool.false_eq_true, ite_false] at hpa; pm_omega
        have hrem_s : B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed ≤ sa := by
          simp only [sendChainSlotsNeed, hch_none, hvn_some, hle, Bool.false_eq_true, ite_false] at hsa; pm_omega
        rw [show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl,
            show (vecNoneNicheWord : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl]
        refine VDec.IR.IRReaches.conseq (by
            simp only [ite_true, show ¬((1#64 : BitVec 64).toNat % 2 = 1 ∧ 2 ^ 64 - 1 ≠ 0 ∧
              BitVec.ofNat 64 (2 ^ 64 - 1) ≠ 0xffffffffffffffff#64) by decide, ite_false, BitVec.add_assoc]
            sep_perm)
          (b73_serialize_encode_drop_ok pl m F K B abortPre callocStack ab retQ dqJt hab_al hab_bnd sretPtr hsret_bnd
            sOut.msg 0#32 sOut.state hbok (some vn) none (BitVec.ofNat 64 (2 ^ 64 - 1)) dummyTail emp
            hdummyTail ⟨fun _ => rfl, fun _ h => by cases h⟩
            (fun dst hdst => by
              unfold OptChainPBOwn; refine Entails.trans ?_ (sepExists_intro _ dummyTail)
              exact pure_sepConj_intro_left ⟨hdst, hdummyTail⟩ (by sep_perm))
            [] 0 1#64 ⟨Nat.le_refl _, by decide, by decide, by decide⟩
            (2 ^ 64 - 1) x27 1#64 (BitVec.ofNat 64 (2 ^ 64 - 1))
            (Or.inr (Or.inl (by decide))) (fun _ _ h => absurd (by decide) h)
            encodePhysNeed encodeSlotsNeed pa sa _ rfl hfit (henc_p _ hpb_len) (henc_s _ hpb_len) hrem_p hrem_s _ ?_)
        intro pa1 sa1 hpa1 hsa1
        ir_sep_rw [messageOwn_to_uninit (ab 0 + 0x1d70#64) sOut.msg]
        ir_alloca_reclaim (ab 0), 0x30
        ir_alloca_reclaim (ab 0 + 0x530#64), 0x1690
        ir_alloca_reclaim (ab 0 + 0x1bd0#64), 0x1a0
        refine VDec.IR.IRReaches.conseq (by simp only [ite_true]; sep_perm)
          (b99_finish_chain pl m F K B abortPre callocStack ab retQ vecNoneNicheWord true pa1 sa1 _
            ⟨fun _ => rfl, fun h => by cases h⟩ ?_)
        have hpa1_le : pa - sendChainPhysNeed F B encodePhysNeed stPb sOut ≤ pa1 := by
          have := henc_p _ hpb_len; simp only [sendChainPhysNeed, hch_none, hvn_some, hle, Bool.false_eq_true, ite_false]; pm_omega
        have hsa1_le : sa - sendChainSlotsNeed F B encodeSlotsNeed stPb sOut ≤ sa1 := by
          have := henc_s _ hpb_len; simp only [sendChainSlotsNeed, hch_none, hvn_some, hle, Bool.false_eq_true, ite_false]; pm_omega
        have hret0 := hret pa1 sa1 hpa1_le hsa1_le; rw [hres_eq] at hret0
        exact Entails.trans (by sep_perm) (finish_b99_ret (ab0 := ab 0) (Entails.trans (by sep_perm) hret0))
    · intro vn err errBs pa1 sa1 hvn_some hgt hcv herrBs hpa1 hsa1
      have hres_eq := sendAfterStates_chainFromVn_err (F := F) (K := K) (sOut := sOut) hch_none hvn_some hgt hcv
      ir_sep_rw [drop_es_1bc0 m.Block (ab 0) esCap x27 sOut.key, messageOwn_to_uninit (ab 0 + 0x1d70#64) sOut.msg]
      refine VDec.IR.IRReaches.conseq (by dsimp only [OptVersionNegotiationPBOwn]; cases sOut.key <;> simp only [show (OfNat.ofNat 0 : BitVec 64) = 0#64 from rfl] <;> sep_perm)
        (b66_err_drop_to_b99 pl m F K B abortPre callocStack ab retQ sretPtr hsret_bnd err errBs herrBs
          sOut.state sOut.key esCap x27 vecNoneNicheWord (some vn) pa1 sa1
          (ptsToUninit (ab 0) 0x30 ∗ OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none ∗
           ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗ ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗
           ptsToUninit (ab 0 + 0x1bc0#64) 16 ∗ ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗
           ptsToUninit (ab 0 + 0x1d70#64) 48 ∗ ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗
           ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ?_)
      refine VDec.IR.IRReaches.conseq (by simp only [ite_true]; sep_perm)
        (b99_finish_chain pl m F K B abortPre callocStack ab retQ vecNoneNicheWord true pa1 sa1 _
          ⟨fun _ => rfl, fun h => by cases h⟩ ?_)
      have hpa1_le : pa - sendChainPhysNeed F B encodePhysNeed stPb sOut ≤ pa1 := by
        simp only [sendChainPhysNeed, hch_none, hvn_some, hgt, ite_true, hcv]; pm_omega
      have hsa1_le : sa - sendChainSlotsNeed F B encodeSlotsNeed stPb sOut ≤ sa1 := by
        simp only [sendChainSlotsNeed, hch_none, hvn_some, hgt, ite_true, hcv]; pm_omega
      have hret0 := hret pa1 sa1 hpa1_le hsa1_le; rw [hres_eq] at hret0
      exact Entails.trans (by sep_perm) (finish_b99_ret (ab0 := ab 0) (Entails.trans (by sep_perm) hret0))
    · intro vn ch0 ch1 pa2 sa2 dropCap dropFlag hvn_some hgt hcv hadd1 hpa2 hsa2 hdc hnz1 hdrop_none
      have hc0 : Chain0Reached F stPb ch0 := Or.inr ⟨hch_none, vn, hvn_some, hgt, hcv⟩
      rw [← hvn_some]
      refine VDec.IR.IRReaches.conseq (by simp only [ite_true]; sep_perm)
        (h56_ok ch0 ch1 vecNoneNicheWord true pa2 sa2 dropCap dropFlag hc0 hadd1
          ⟨fun _ => rfl, fun h => by cases h⟩ hdc hnz1 hdrop_none (by simp [hch_none]; pm_omega) (by simp [hch_none]; pm_omega))
    · intro vn hvn_some hgt
      refine ⟨by simp only [sendChainPhysNeed, hch_none, hvn_some, hgt, ite_true] at hpa; cases chainFromVersionNegotiation (spqrHkdfWith F) vn <;> pm_omega,
        by simp only [sendChainSlotsNeed, hch_none, hvn_some, hgt, ite_true] at hsa; cases chainFromVersionNegotiation (spqrHkdfWith F) vn <;> pm_omega, ?_⟩
      intro ch0 hcv
      have hc0 : Chain0Reached F stPb ch0 := Or.inr ⟨hch_none, vn, hvn_some, hgt, hcv⟩
      have hlen0 := chainFromVn_links_len hcv
      cases hkey : sOut.key with
      | none =>
        obtain ⟨hep_ne, _⟩ := sendKey_step_of_chain1 (ch1 := ch0) ⟨ch0, hc0, by simp [hkey]⟩ hnp
        refine ⟨⟨ch0, rfl⟩, hep_ne,
          by simp only [sendChainPhysNeed, hch_none, hvn_some, hgt, ite_true, hcv, sendAfterChain0Cost, hkey] at hpa ⊢; pm_omega,
          by simp only [sendChainSlotsNeed, hch_none, hvn_some, hgt, ite_true, hcv, sendAfterChain0Cost, hkey] at hsa ⊢; pm_omega⟩
      | some es =>
        obtain ⟨ch1, hadd_ok, _⟩ := addEpoch_ok_of_chain0 hc0 hkey hnp
        obtain ⟨hep_ne, _⟩ := sendKey_step_of_chain1 (ch1 := ch1) ⟨ch0, hc0, by simp [hkey, hadd_ok]⟩ hnp
        obtain ⟨hle_p, hle_s⟩ := sendChainCost_ge_step (B := B) (sOut := sOut) (encP := encodePhysNeed) (encS := encodeSlotsNeed) hc0
        simp only [hch_none, hkey] at hle_p hle_s
        dsimp only at hle_p hle_s ⊢
        exact ⟨⟨ch1, ⟨hadd_ok, by rw [hlen0]; unfold MAX_MALLOC_REQ; decide⟩⟩, hep_ne, by pm_omega, by pm_omega⟩
  · intro cPb chCap hch_some hchCap
    have hne : BitVec.ofNat 64 chCap + 1#64 ≠ 0#64 := cap_add1_ne_zero (by pm_omega)
    refine VDec.IR.IRReaches.conseq (by dsimp only [OptChainPBOwn]; sep_perm)
      (b51_from_pb_core pl m F K B abortPre callocStack ab retQ hab_al hab_bnd cPb chCap hchCap sOut
        stPb.versionNegotiation esCap x27 sretPtr pa sa _ ?_ ?_ ?_)
    · intro err errBs hfp herrBs
      have hres_eq := sendAfterStates_chainFromPb_err (F := F) (K := K) (sOut := sOut) hch_some hfp
      ir_sep_rw [drop_es_1bc0 m.Block (ab 0) esCap x27 sOut.key, messageOwn_to_uninit (ab 0 + 0x1d70#64) sOut.msg]
      refine VDec.IR.IRReaches.conseq (by cases sOut.key <;> simp only [show (OfNat.ofNat 0 : BitVec 64) = 0#64 from rfl] <;> sep_perm)
        (b66_err_drop_to_b99 pl m F K B abortPre callocStack ab retQ sretPtr hsret_bnd err errBs herrBs
          sOut.state sOut.key esCap x27 (BitVec.ofNat 64 chCap) stPb.versionNegotiation pa sa
          (ptsToUninit (ab 0) 0x30 ∗ ptsToUninit (ab 0 + 0x60#64) 0x50 ∗
           ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗ ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗
           ptsToUninit (ab 0 + 0x1bc0#64) 16 ∗ ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗
           ptsToUninit (ab 0 + 0x1d70#64) 48 ∗ ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗
           ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ?_)
      refine VDec.IR.IRReaches.conseq (by simp only [Bool.false_eq_true, ite_false]; sep_perm)
        (b99_finish_chain pl m F K B abortPre callocStack ab retQ (BitVec.ofNat 64 chCap) false pa sa _
          ⟨(fun h => by cases h), fun _ => hne⟩ ?_)
      have hret0 := hret pa sa (by pm_omega) (by pm_omega); rw [hres_eq] at hret0
      exact Entails.trans (by sep_perm) (finish_b99_ret (ab0 := ab 0) (Entails.trans (by sep_perm) hret0))
    · intro ch0 ch1 pa1 sa1 dropCap dropFlag hfp hadd1 hpa1 hsa1 hdc hnz1 hdrop_none
      have hc0 : Chain0Reached F stPb ch0 := Or.inl ⟨cPb, hch_some, hfp⟩
      refine VDec.IR.IRReaches.conseq (by simp only [Bool.false_eq_true, ite_false]; sep_perm)
        (h56_ok ch0 ch1 (BitVec.ofNat 64 chCap) false pa1 sa1 dropCap dropFlag hc0 hadd1
          ⟨(fun h => by cases h), fun _ => hne⟩ hdc hnz1 hdrop_none (by simp [hch_some]; pm_omega) (by simp [hch_some]; pm_omega))
    · intro ch0 hfp
      have hc0 : Chain0Reached F stPb ch0 := Or.inl ⟨cPb, hch_some, hfp⟩
      cases hkey : sOut.key with
      | none =>
        obtain ⟨hep_ne, _⟩ := sendKey_step_of_chain1 (ch1 := ch0) ⟨ch0, hc0, by simp [hkey]⟩ hnp
        refine ⟨⟨ch0, rfl⟩, hep_ne,
          by simp only [sendChainPhysNeed, hch_some, hfp, sendAfterChain0Cost, hkey] at hpa ⊢; pm_omega,
          by simp only [sendChainSlotsNeed, hch_some, hfp, sendAfterChain0Cost, hkey] at hsa ⊢; pm_omega⟩
      | some es =>
        obtain ⟨ch1, hadd_ok, _⟩ := addEpoch_ok_of_chain0 hc0 hkey hnp
        obtain ⟨hep_ne, _⟩ := sendKey_step_of_chain1 (ch1 := ch1) ⟨ch0, hc0, by simp [hkey, hadd_ok]⟩ hnp
        refine ⟨⟨ch1, ⟨hadd_ok, hmax_links cPb ch0 hch_some hfp⟩⟩, hep_ne,
          by simp only [sendChainPhysNeed, hch_some, hfp, sendAfterChain0Cost, hkey] at hpa ⊢; pm_omega,
          by simp only [sendChainSlotsNeed, hch_some, hfp, sendAfterChain0Cost, hkey] at hsa ⊢; pm_omega⟩

/-- Top-level VDec `B50 -> B56` panic theorem (`Chain::send_key` counter-overflow panic -> `⌜False⌝`). -/
theorem b50_chain_panic
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (sretPtr : BitVec 64)
    (stPb : PqRatchetState) (sOut : V1Send spqrPolyApi (spqrAuthApi F))
    (ch0 ch1 : Chain) (epoch msgTag esCap x27 : BitVec 64) (pa sa : Nat)
    (hc0 : Chain0Reached F stPb ch0)
    (hadd_ok : match sOut.key with | none => ch1 = ch0 | some es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1)
    (hep_ne : sOut.msg.epoch ≠ 0#64)
    (hsk_err : Chain.sendKey (spqrHkdfWith F) ch1 (sOut.msg.epoch - 1#64) = .error (.panic .ctrOverflow))
    (hmax_links : ∀ cPb ch, stPb.chain = some cPb → Chain.fromPb cPb = .ok ch →
      (ch.links.length + 1) * 112 ≤ MAX_MALLOC_REQ)
    (hpa : B.chainFromVnPhys + (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length) +
      B.chainSendKeyPhys ≤ pa)
    (hsa : B.chainFromVnSlots + (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length) +
      B.chainSendKeySlots ≤ sa)
    (R : SepProp) :
    spqrIR 50,
      [.i64 epoch, .i64 msgTag, .i64 (statesTagWord sOut.state), .i64 sretPtr, .i64 esCap, .i64 x27],
      (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
       OptChainPBOwn m.Block (ab 0 + 0x60#64) .full stPb.chain ∗ ptsToUninit (ab 0 + 0xb0#64) (0x550 - 0xb0) ∗
       MsgSlotAt0c00 (ab 0) epoch msgTag sOut.msg ∗ ptsToUninit (ab 0 + 0x576#64) 10 ∗
       OptEsSlotAt0c00 m.Block (ab 0) esCap x27 sOut.key ∗
       StatesBodyOwn m.Block (ab 0 + 0x590#64) .full sOut.state ∗
       ptsToUninit (ab 0 + 0x928#64) (0x1f20 - 0x928) ∗ m.Heap pa sa ∗ abortPre ∗ R) := by
  have h56_pan : ∀ (x23 dropFlag dropCap : BitVec 64) (pa1 sa1 : Nat) (Q : SepProp),
      B.chainSendKeyPhys ≤ pa1 → B.chainSendKeySlots ≤ sa1 →
      spqrIR 56, [.i64 sOut.msg.epoch, .i64 sretPtr, .i64 dropFlag, .i64 x23, .i64 dropCap, .i64 x27],
        (ChainOwn m.Block (ab 0 + 0x590#64) .full ch1 ∗
         ptsToUninit (ab 0 + 0x590#64 + 0x58#64) (0x1bc0 - (0x590 + 0x58)) ∗ m.Heap pa1 sa1 ∗ abortPre ∗ Q) := by
    intro x23 dropFlag dropCap pa1 sa1 Q hpa1 hsa1
    ir_sep_rw [Entails.refl (ptsToUninit (ab 0 + 0x590#64 + 0x58#64) 0x15d8)]
    ir_alloca_split (ab 0 + 0x590#64 + 0x58#64), [0xc78, 0x28, 0x938]
    ir_enter
    ir_call (VDec.Lift.abiCallSpecSret 2 0 (chainSendKeyPanicSpec F m.Heap m.Block (ab 0 + 0x590#64)
      (ab 0 + 0x1260#64) ch1 (sOut.msg.epoch - 1#64) .ctrOverflow abortPre pa1 sa1
      B.chainSendKeyPhys B.chainSendKeySlots B.chainSendKeyStack))
    · ir_pure_left h; exact False.elim h
    · exact Or.inr ⟨ab 0 + 0x590#64, ab 0 + 0x1260#64, ch1, sOut.msg.epoch - 1#64, pa1, sa1, rfl⟩
    · exact ⟨rfl, rfl, rfl, hsk_err, by fast_bv, by fast_bv, by fast_bv, by fast_bv, hpa1, hsa1⟩
  refine VDec.IR.IRReaches.conseq (by sep_perm)
    (b50_dispatch_core pl m F K B abortPre callocStack ab retQ hab_al hab_bnd stPb sOut
      epoch msgTag esCap x27 sretPtr _ ?_ ?_)
  · intro hch_none
    rcases hc0 with ⟨cPb, hch_s, _⟩ | ⟨_, vn0, hvn0, hgt0, hcv0⟩
    · rw [hch_none] at hch_s; cases hch_s
    · refine VDec.IR.IRReaches.conseq (by sep_perm)
        (b60_from_vn_core pl m F K B abortPre callocStack ab retQ hab_al hab_bnd stPb.versionNegotiation sOut
          esCap x27 sretPtr pa sa _ ?_ ?_ ?_ ?_ ?_)
      · intro hvn_n; rw [hvn0] at hvn_n; cases hvn_n
      · intro vn hvn_s hle; rw [hvn0] at hvn_s; injection hvn_s with heq; subst heq; rw [hgt0] at hle; cases hle
      · intro vn err _ _ _ hvn_s _ hcv_e; rw [hvn0] at hvn_s; injection hvn_s with heq; subst heq; rw [hcv0] at hcv_e; cases hcv_e
      · intro vn ch0' ch1' pa2 sa2 dropCap dropFlag hvn_s _ hcv' hadd' hpa2 hsa2 _ _ _
        rw [hvn0] at hvn_s; injection hvn_s with heq; subst heq
        rw [hcv0] at hcv'; injection hcv' with hch0_eq; subst hch0_eq
        have hch1_eq := chain1_unique hadd' hadd_ok; subst hch1_eq
        exact VDec.IR.IRReaches.conseq (by sep_perm)
          (h56_pan vecNoneNicheWord dropFlag (BitVec.ofNat 64 dropCap) pa2 sa2 _
            (by cases hkey : sOut.key <;> simp only [hkey] at hpa hpa2 <;> pm_omega)
            (by cases hkey : sOut.key <;> simp only [hkey] at hsa hsa2 <;> pm_omega))
      · intro vn hvn_s _
        rw [hvn0] at hvn_s; injection hvn_s with heq; subst heq
        refine ⟨by pm_omega, by pm_omega, fun ch0' hcv' => ?_⟩
        rw [hcv0] at hcv'; injection hcv' with hch0_eq; subst hch0_eq
        have hlen0 := chainFromVn_links_len hcv0
        refine ⟨⟨ch1, ?_⟩, hep_ne,
          by cases hkey : sOut.key <;> simp only [hkey] at hpa ⊢ <;> pm_omega,
          by cases hkey : sOut.key <;> simp only [hkey] at hsa ⊢ <;> pm_omega⟩
        cases hkey : sOut.key <;> simp only [hkey] at hadd_ok ⊢
        · exact hadd_ok
        · exact ⟨hadd_ok, by rw [hlen0]; unfold MAX_MALLOC_REQ; decide⟩
  · intro cPb chCap hch_some hchCap
    rcases hc0 with ⟨cPb0, hch0, hfp0⟩ | ⟨hch_n, _⟩
    · rw [hch_some] at hch0; injection hch0 with heq; subst heq
      refine VDec.IR.IRReaches.conseq (by dsimp only [OptChainPBOwn]; sep_perm)
        (b51_from_pb_core pl m F K B abortPre callocStack ab retQ hab_al hab_bnd cPb chCap hchCap sOut
          stPb.versionNegotiation esCap x27 sretPtr pa sa _ ?_ ?_ ?_)
      · intro err _ hfp_e; rw [hfp0] at hfp_e; cases hfp_e
      · intro ch0' ch1' pa1 sa1 dropCap dropFlag hfp' hadd' hpa1 hsa1 _ _ _
        rw [hfp0] at hfp'; injection hfp' with hch0_eq; subst hch0_eq
        have hch1_eq := chain1_unique hadd' hadd_ok; subst hch1_eq
        exact VDec.IR.IRReaches.conseq (by sep_perm)
          (h56_pan (BitVec.ofNat 64 chCap) dropFlag (BitVec.ofNat 64 dropCap) pa1 sa1 _
            (by cases hkey : sOut.key <;> simp only [hkey] at hpa hpa1 <;> pm_omega)
            (by cases hkey : sOut.key <;> simp only [hkey] at hsa hsa1 <;> pm_omega))
      · intro ch0' hfp'
        rw [hfp0] at hfp'; injection hfp' with hch0_eq; subst hch0_eq
        refine ⟨⟨ch1, ?_⟩, hep_ne,
          by cases hkey : sOut.key <;> simp only [hkey] at hpa ⊢ <;> pm_omega,
          by cases hkey : sOut.key <;> simp only [hkey] at hsa ⊢ <;> pm_omega⟩
        cases hkey : sOut.key <;> simp only [hkey] at hadd_ok ⊢
        · exact hadd_ok
        · exact ⟨hadd_ok, hmax_links cPb ch0 hch_some hfp0⟩
    · rw [hch_some] at hch_n; cases hch_n

end Chain

end LibsignalBinary.Proofs.Cli.SpqrSendVDecChain
