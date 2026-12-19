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
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendRelocStates -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVDecBase -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.Cli.SpqrSendReloc
import LibsignalBinary.Proofs.Cli.SpqrSendDropBase
import LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers
import LibsignalBinary.Proofs.Cli.SpqrSendVDecArmsSimple
import GeneratedLean.VDec.CliSpqrSendDecomp

/-!
# VDec `States::HeaderReceived` Arm (`B23..B32 -> B33 -> B50`) (`Cli.SpqrSendVDecArmHR`)

Proves the `States::HeaderReceived` arm (`B23 -> B33 -> B50`) of
`GeneratedLean.VDec.CliSpqrSendDecomp.cliSpqrSendIR`, parametric over the `B50` continuation.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVDecArmHR

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_mono sepConj_mono_right sepExists_intro sepExists_elim
  sepExists_sepConj_right pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface CALLOC_ALLZEROP_ZERO_MAX)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec rdlAllocZeroedSpec)
open CryptoGames.MLKEM (Mlkem768Encaps1Terminates)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Chunk PolyEncoder PolyDecoder Authenticator States
  sckaKeyInfoPrefix u64ToBeBytes spqrPolyApi spqrAuthApi spqrHkdfWith
)
open LibsignalBinary.Generated.Cli (cst32_off0Atom)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length coinsFillSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn AuthenticatorOwn PolyDecoderOwn ChunkOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  StatesOwn UnchunkedHeaderReceivedOwn UnchunkedCt1SentOwn PolyEncoderTag64Own
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (hkdfToVecCallSpec authUpdateCallSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  CliSpqrSendBudgets NextChunkExtraPre NextChunkExtraPost mlkemEncaps1CallSpec MlkemEncaps1OutOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (
  MsgSlotAt0c00 OptEsSlotAt0c00 sckaKeyInfoAtom PolyEncoderEncodeResTag64Own
  polyEncoderEncodeBytesTag64CallSpec polyEncoderNextChunkTag64PtrSpec relocatable_polyEncoderTag64Own
)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (encWF_of_encodeBytes_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (relocatable_polyDecoderOwn relocatable_authenticatorOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (
  statesTagWord StatesBodyOwn PolyEncoderBodyOwn relocatable_polyEncoderBodyOwn
  relocatable_unchunkedCt1SentOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers (leBytes64_rev64_eq_u64ToBeBytes)
open LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 (
  headerReceivedArmPhys headerReceivedArmSlots
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecBase (
  cliSpqrSendCallees cliSpqrSendCalleesWithMlKem irReaches_cliSpqrSend_to_withMlKem
  ptsToUninit_split_at ptsToUninit_join2 ptsTo_split2 ptsTo_split2_dq ptsTo_join2 ptsTo_join2_dq
  q16_roundtrip ptsToU64_pair_eq_ptsTo16 ptsTo16_eq_ptsToU64_pair repack_3x16_q16
  chunk_idx_ext ncExtraPre_intro pack_spqrByteVecOwn pack_spqrByteVecOwn_exact
  ptsTo_full_to_uninit_len cliSpqrSendCallees_symAddr_66
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecArmsSimple (
  chunkOwn_split16_at chunkOwn_pack16 b33_ct1_sampled_join_ok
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

private theorem bv_add_congr_left {a b c : BitVec 64} (h : a = b) : a + c = b + c :=
  congrArg (· + c) h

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
  else if e.isAppOfArity ``BitVec.ofInt 2 then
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
        if lsum % (2 ^ 64) == rsum % (2 ^ 64) && !loffs.isEmpty && !roffs.isEmpty then
          let mkBvAdd (a b : Lean.Expr) : Lean.MetaM Lean.Expr :=
            Lean.Meta.mkAppM ``HAdd.hAdd #[a, b]
          let normChain (base : Lean.Expr) (offs : List Nat) : Lean.MetaM (Option (Lean.Expr × Nat)) := do
            match offs with
            | [] => return none
            | [o0] =>
              let s0 := o0 % (2 ^ 64)
              return some (← Lean.Meta.mkEqRefl (← mkBvAdd base (mkBv s0)), s0)
            | o0 :: o1 :: rest =>
              let s01 := (o0 + o1) % (2 ^ 64)
              let mut curLhs ← mkBvAdd (← mkBvAdd base (mkBv o0)) (mkBv o1)
              let mut prf := Lean.mkApp5 (Lean.mkConst ``bv_add_assoc_eq) base (mkBv o0) (mkBv o1) (mkBv s01)
                (← Lean.Meta.mkEqRefl (mkBv s01))
              let mut acc := s01
              for oi in rest do
                let nxt := (acc + oi) % (2 ^ 64)
                let curRhs ← mkBvAdd base (mkBv acc)
                let h1 := Lean.mkApp4 (Lean.mkConst ``bv_add_congr_left) curLhs curRhs (mkBv oi) prf
                let h2 := Lean.mkApp5 (Lean.mkConst ``bv_add_assoc_eq) base (mkBv acc) (mkBv oi) (mkBv nxt)
                  (← Lean.Meta.mkEqRefl (mkBv nxt))
                prf ← Lean.Meta.mkEqTrans h1 h2
                curLhs ← mkBvAdd curLhs (mkBv oi)
                acc := nxt
              return some (prf, acc)
          if let (some (prfL, _), some (prfR, _)) := (← normChain lb loffs, ← normChain rb roffs) then
            let prf ← Lean.Meta.mkEqTrans prfL (← Lean.Meta.mkEqSymm prfR)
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

private theorem z32_join (p : BitVec 64) (hbnd : p.toNat + 32 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes128 0#128) ∗ ptsTo (p + 16#64) .full (leBytes128 0#128)) =
    ptsTo p .full (List.replicate 32 0#8) := by
  rw [ptsTo_join2 p (p + 16#64) (leBytes128 0#128) (leBytes128 0#128) 16 16 rfl
    (by decide) (by decide) hbnd]; rfl

private theorem split_32_2x16 (p : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 32)
    (hbnd : p.toNat + 32 ≤ 2 ^ 64) :
    ptsTo p .full bs = (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full (bs.drop 16)) :=
  ptsTo_split2 p bs 16 16 (by pm_omega) hbnd

private theorem join_32_2x16 (p : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 32)
    (hbnd : p.toNat + 32 ≤ 2 ^ 64) :
    (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full (bs.drop 16)) = ptsTo p .full bs := by
  have h := ptsTo_join2 p (p + 16#64) (bs.take 16) (bs.drop 16) 16 16 rfl
    (by simp [hlen]) (by simp [hlen]) hbnd
  rwa [List.take_append_drop] at h

private theorem cliSpqrSendCallees_symAddr_64 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (B : CliSpqrSendBudgets) (abortPre : SepProp) (callocStack : Nat) :
    (cliSpqrSendCalleesWithMlKem pl m F K B abortPre callocStack).symAddr 64 =
      pl.atomAddr sckaKeyInfoAtom.id := by
  simp [cliSpqrSendCalleesWithMlKem, VDec.Lift.calleeEnvOfList, VDec.Lift.symAddrOfSigs,
    GeneratedLean.VDec.CliSpqrSendDecomp.cliSpqrSendMachCFG, sckaKeyInfoAtom,
    LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_29Atom]

private theorem cliSpqrSendCallees_symAddr_65 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (B : CliSpqrSendBudgets) (abortPre : SepProp) (callocStack : Nat) :
    (cliSpqrSendCalleesWithMlKem pl m F K B abortPre callocStack).symAddr 65 =
      pl.atomAddr cst32_off0Atom.id := by
  simp [cliSpqrSendCalleesWithMlKem, VDec.Lift.calleeEnvOfList, VDec.Lift.symAddrOfSigs,
    GeneratedLean.VDec.CliSpqrSendDecomp.cliSpqrSendMachCFG, cst32_off0Atom]

private theorem even_or_one (x : BitVec 64) (heven : x.toNat % 2 = 0) :
    (x ||| 1#64) = x + 1#64 := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_or, BitVec.toNat_add]
  have hlt : x.toNat + 1 < 2 ^ 64 := by have := x.isLt; pm_omega
  rw [show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hlt,
      show x.toNat = 2 * (x.toNat / 2) by pm_omega]
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
  cases i with
  | zero =>
    simp only [Nat.testBit_zero, show 2 * (x.toNat / 2) % 2 = 0 by pm_omega,
      show (2 * (x.toNat / 2) + 1) % 2 = 1 by pm_omega]; decide
  | succ k =>
    simp only [Nat.testBit_succ, show 2 * (x.toNat / 2) / 2 = x.toNat / 2 by pm_omega,
      show (2 * (x.toNat / 2) + 1) / 2 = x.toNat / 2 by pm_omega,
      show (1 : Nat) / 2 = 0 from rfl, Nat.zero_testBit, Bool.or_false]

private theorem scka_prefix_eq : sckaKeyInfoAtom.bytes.take 32 ++ [0x79#8] = sckaKeyInfoPrefix := by
  decide

private theorem cst32_0_eq : cst32_off0Atom.bytes = List.replicate 32 0#8 := by decide

private theorem scka_len_eq : sckaKeyInfoAtom.bytes.length = 33 := by decide

private theorem polyEncoderTag64Own_split_tag (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (enc : PolyEncoder) :
    PolyEncoderTag64Own block ptr .full enc ⊢
      ∃ₛ (tag64 : BitVec 64) (rest : SepProp),
        ⌜tag64 = (match enc.s with | .points _ => 0#64 | .polys _ => 1#64) ∧
          (ptsToU64 ptr .full tag64 ∗ rest ⊢ PolyEncoderTag64Own block ptr .full enc)⌝ ∗
        ptsToU64 ptr .full tag64 ∗ rest := by
  have step : ∀ (tag : BitVec 64) (sliceP : SepProp) (lenProp : Prop),
      (∃ₛ pad1 : List (BitVec 8),
        ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ pad1.length = 4⌝ ∗
        ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1 ∗
        ⌜lenProp⌝ ∗ ptsToU64 ptr .full tag ∗ sliceP) ⊢
      ∃ₛ (tag64 : BitVec 64) (rest : SepProp),
        ⌜tag64 = tag ∧ (ptsToU64 ptr .full tag64 ∗ rest ⊢
          ∃ₛ pad1 : List (BitVec 8),
            ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ pad1.length = 4⌝ ∗
            ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1 ∗
            ⌜lenProp⌝ ∗ ptsToU64 ptr .full tag ∗ sliceP)⌝ ∗
        ptsToU64 ptr .full tag64 ∗ rest := by
    intro tag sliceP lenProp
    refine Entails.trans ?_ (sepExists_intro _ tag)
    refine Entails.trans ?_ (sepExists_intro _
      (∃ₛ pad1 : List (BitVec 8),
        ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ pad1.length = 4⌝ ∗
        ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1 ∗
        ⌜lenProp⌝ ∗ sliceP))
    refine pure_sepConj_intro_left ⟨rfl, ?_⟩ ?_
    · rw [sepExists_sepConj_right]; apply sepExists_elim; intro pad1
      refine Entails.trans ?_ (sepExists_intro _ pad1)
      refine Entails.trans (by sep_perm) (pure_sepConj_elim_left fun h =>
        pure_sepConj_intro_left h (by sep_perm))
    · apply sepExists_elim; intro pad1; apply pure_sepConj_elim_left; intro h
      refine Entails.trans (by sep_perm) (sepConj_mono_right _ ?_)
      refine Entails.trans ?_ (sepExists_intro _ pad1)
      exact pure_sepConj_intro_left h (by sep_perm)
  unfold PolyEncoderTag64Own
  cases hs : enc.s with
  | points pts => exact step 0#64 _ _
  | polys polys => exact step 1#64 _ _

private theorem polyEncoderTag64Own_eq_tag_and_body (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (enc : PolyEncoder) :
    PolyEncoderTag64Own block ptr .full enc ⊢
      ptsToU64 ptr .full (match enc.s with | .points _ => 0#64 | .polys _ => 1#64) ∗
      PolyEncoderBodyOwn block (ptr + 8#64) .full enc := by
  cases hs : enc.s <;> {
    unfold PolyEncoderTag64Own PolyEncoderBodyOwn; simp only [hs]
    apply sepExists_elim; intro pad1; apply pure_sepConj_elim_left; rintro ⟨h1, h2⟩
    refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 ptr .full _ ∗ _) (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ pad1)
    refine pure_sepConj_intro_left ⟨by fast_bv, h2⟩ ?_
    rw [show ptr + 8#64 + 0x180#64 = ptr + 0x188#64 by fast_bv,
        show ptr + 8#64 + 0x184#64 = ptr + 0x18c#64 by fast_bv]
    sep_perm
  }

private theorem ct1Sampled_tagWord_eq {F : ShaCompress}
    (s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F)) :
    statesTagWord (.ct1Sampled s') = (match s'.sending_ct1.s with | .points _ => 0#64 | .polys _ => 1#64) :=
  rfl

private theorem ct1Sampled_tag_cmn1_false (enc : PolyEncoder) :
    ((match enc.s with | .points _ => 0#64 | .polys _ => 1#64) + 1#64 == 0#64) = false := by
  cases enc.s <;> simp

private theorem tag01_ne_two (enc : PolyEncoder) :
    ((match enc.s with | .points _ => 0#64 | .polys _ => 1#64) == 2#64) = false := by
  cases enc.s <;> rfl

private theorem pack_uc_ct1Sent_1420 {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ab0 : BitVec 64)
    (hab_bnd : ab0.toNat + 0x1f20 ≤ 2 ^ 64) (auth' : Authenticator)
    (hdr es ct1 : List (BitVec 8)) (hdrCap : Nat) (hdrPtr esPtr ct1Ptr epoch : BitVec 64)
    (_hhdr_len : hdr.length = 64) (hes_len : es.length = 2080) (hct1_len : ct1.length = 960)
    (hhdr_vec : hdr.length ≤ hdrCap ∧ hdrCap < 2 ^ 63 ∧ hdrPtr ≠ 0#64 ∧ hdrPtr.toNat + hdrCap ≤ 2 ^ 64)
    (hes_nz : esPtr ≠ 0#64) (hes_bd : esPtr.toNat + 2080 ≤ 2 ^ 64)
    (hct1_nz : ct1Ptr ≠ 0#64) (hct1_bd : ct1Ptr.toNat + 960 ≤ 2 ^ 64) :
    (AuthenticatorOwn block (ab0 + 0x13f0#64) .full auth' ∗
     ptsToU64 (ab0 + 0x1420#64) .full (BitVec.ofNat 64 hdrCap) ∗
     ptsToU64 (ab0 + 0x1428#64) .full hdrPtr ∗
     ptsToU64 (ab0 + 0x1430#64) .full (BitVec.ofNat 64 hdr.length) ∗
     (if hdrCap = 0 then emp else
       ptsTo hdrPtr .full hdr ∗ ptsToUninit (hdrPtr + BitVec.ofNat 64 hdr.length) (hdrCap - hdr.length) ∗
       block hdrPtr hdrCap) ∗
     ptsToU64 (ab0 + 0x1438#64) .full (BitVec.zeroExtend 64 0x820#32) ∗
     ptsToU64 (ab0 + 0x1440#64) .full esPtr ∗
     ptsToU64 (ab0 + 0x1448#64) .full (BitVec.zeroExtend 64 0x820#32) ∗
     ptsTo esPtr .full es ∗ block esPtr 2080 ∗
     ptsToU64 (ab0 + 0x1450#64) .full (BitVec.zeroExtend 64 0x3c0#32) ∗
     ptsToU64 (ab0 + 0x1458#64) .full ct1Ptr ∗
     ptsToU64 (ab0 + 0x1460#64) .full (BitVec.zeroExtend 64 0x3c0#32) ∗
     ptsTo ct1Ptr .full ct1 ∗ block ct1Ptr 960 ∗
     ptsToU64 (ab0 + 0x1468#64) .full epoch) ⊢
    UnchunkedCt1SentOwn (F := F) block (ab0 + 0x13f0#64) .full
      { epoch := epoch, auth := auth', hdr := hdr, es := es, ct1 := ct1 } := by
  have h1 := pack_spqrByteVecOwn block (ab0 + 0x13f0#64 + 0x30#64) hdrPtr hdrCap hdr ⟨by fast_bv, hhdr_vec⟩
  have h2 := pack_spqrByteVecOwn_exact block (ab0 + 0x13f0#64 + 0x48#64) esPtr 2080 es hes_len
    (by decide) (by decide) (by fast_bv) hes_nz hes_bd
  have h3 := pack_spqrByteVecOwn_exact block (ab0 + 0x13f0#64 + 0x60#64) ct1Ptr 960 ct1 hct1_len
    (by decide) (by decide) (by fast_bv) hct1_nz hct1_bd
  simp only [show ab0 + 0x13f0#64 + 0x30#64 = ab0 + 0x1420#64 by fast_bv,
    show ab0 + 0x1420#64 + 8#64 = ab0 + 0x1428#64 by fast_bv,
    show ab0 + 0x1420#64 + 16#64 = ab0 + 0x1430#64 by fast_bv,
    show ab0 + 0x13f0#64 + 0x48#64 = ab0 + 0x1438#64 by fast_bv,
    show ab0 + 0x1438#64 + 8#64 = ab0 + 0x1440#64 by fast_bv,
    show ab0 + 0x1438#64 + 16#64 = ab0 + 0x1448#64 by fast_bv,
    show ab0 + 0x13f0#64 + 0x60#64 = ab0 + 0x1450#64 by fast_bv,
    show ab0 + 0x1450#64 + 8#64 = ab0 + 0x1458#64 by fast_bv,
    show ab0 + 0x1450#64 + 16#64 = ab0 + 0x1460#64 by fast_bv] at h1 h2 h3
  unfold UnchunkedCt1SentOwn
  rw [show ab0 + 0x13f0#64 + 0x30#64 = ab0 + 0x1420#64 by fast_bv,
      show ab0 + 0x13f0#64 + 0x48#64 = ab0 + 0x1438#64 by fast_bv,
      show ab0 + 0x13f0#64 + 0x60#64 = ab0 + 0x1450#64 by fast_bv,
      show ab0 + 0x13f0#64 + 0x78#64 = ab0 + 0x1468#64 by fast_bv,
      show BitVec.zeroExtend 64 0x820#32 = BitVec.ofNat 64 2080 from rfl,
      show BitVec.zeroExtend 64 0x3c0#32 = BitVec.ofNat 64 960 from rfl]
  refine pure_sepConj_intro_left (by fast_bv) ?_
  refine Entails.trans (by sep_perm)
    (sepConj_mono_right _ (sepConj_mono h1 (sepConj_mono h2 (sepConj_mono h3 Entails.rfl))))

section ArmHR

variable {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
  (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
  (abortPre : SepProp) (callocStack : Nat) (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)

local macro "spqrIR" bid:term "," args:term "," pre:term : term =>
  `(IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ
      $bid $args $pre)

local macro "spqrIRMl" bid:term "," args:term "," pre:term : term =>
  `(IRReaches cliSpqrSendIR (cliSpqrSendCalleesWithMlKem pl m F K B abortPre callocStack) ab retQ
      $bid $args $pre)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 900000 in
/-- Second half of the `States::HeaderReceived` arm (`B29 -> B30 -> B32 -> B33 -> B50`). -/
private theorem b29_to_b50 (dqLog : Dfrac)
    (auth' : Authenticator) (receiving_ek : PolyDecoder)
    (hdr es ct1 secret : List (BitVec 8)) (epoch : BitVec 64)
    (hhdr_len : hdr.length = 64) (hes_len : es.length = 2080)
    (hct1_len : ct1.length = 960) (_hsec_len : secret.length = 32)
    (enc0 enc1 : PolyEncoder) (chunk : Chunk)
    (henc : PolyEncoder.encodeBytes ct1 = .ok (.ok enc0))
    (hnc : enc0.nextChunk = .ok (enc1, chunk))
    (ct1Buf1 ct1Buf2 infoPtr ssPtr hdrPtr esPtr sretPtr x23 : BitVec 64) (hdrCap : Nat)
    (hct1Buf1_nz : ct1Buf1 ≠ 0#64) (hct1Buf1_bd : ct1Buf1.toNat + 960 ≤ 2 ^ 64)
    (hct1Buf2_nz : ct1Buf2 ≠ 0#64) (hct1Buf2_bd : ct1Buf2.toNat + 960 ≤ 2 ^ 64)
    (hinfo_nz : infoPtr ≠ 0#64) (hss_nz : ssPtr ≠ 0#64)
    (hhdr_vec : hdr.length ≤ hdrCap ∧ hdrCap < 2 ^ 63 ∧ hdrPtr ≠ 0#64 ∧ hdrPtr.toNat + hdrCap ≤ 2 ^ 64)
    (hes_nz : esPtr ≠ 0#64) (hes_bd : esPtr.toNat + 2080 ≤ 2 ^ 64)
    (pa_in sa_in : Nat)
    (hpa_in : B.encodeBytesPhys 960 + B.nextChunkPhys ≤ pa_in)
    (hsa_in : B.encodeBytesSlots 960 + B.nextChunkSlots ≤ sa_in)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64) (R : SepProp)
    (hk : ∀ (pa' sa' : Nat) (esCap esPtr' : BitVec 64),
      pa_in - (B.encodeBytesPhys 960 + B.nextChunkPhys) ≤ pa' →
      sa_in - (B.encodeBytesSlots 960 + B.nextChunkSlots) ≤ sa' →
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F) :=
        { uc := { epoch := epoch, auth := auth', hdr := hdr, es := es, ct1 := ct1 },
          sending_ct1 := enc1, receiving_ek := receiving_ek }
      spqrIR 50, [.i64 epoch, .i64 5#64, .i64 (statesTagWord (.ct1Sampled s')),
        .i64 sretPtr, .i64 esCap, .i64 esPtr'],
        (MsgSlotAt0c00 (ab 0) epoch 5#64 { epoch := epoch, payload := .ct1 chunk } ∗
         OptEsSlotAt0c00 m.Block (ab 0) esCap esPtr' (some { epoch := epoch, secret := secret }) ∗
         StatesBodyOwn m.Block (ab 0 + 0x590#64) .full (.ct1Sampled s') ∗
         ptsToUninit (ab 0 + 0x20#64) 16 ∗ ptsToUninit (ab 0 + 0x190#64) 0x398 ∗
         ptsToUninit (ab 0 + 0x9a8#64) 0x190 ∗ ptsToUninit (ab 0 + 0xfe0#64) 16 ∗
         ptsToUninit (ab 0 + 0xff0#64) 0x30 ∗ ptsToUninit (ab 0 + 0x1060#64) 0x200 ∗
         ptsToUninit (ab 0 + 0x1260#64) 0x3a0 ∗ ptsToUninit (ab 0 + 0x1600#64) 0x48 ∗
         ptsToUninit (ab 0 + 0x1bc0#64) 0x20 ∗ ptsToUninit (ab 0 + 0x1be0#64) 0x190 ∗
         ptsToUninit (ab 0 + 0x1d70#64) 0x190 ∗
         ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
         SpqrOnceStorageInv pl ∗ m.Heap pa' sa' ∗ R)) :
    spqrIRMl 29, [.i64 ct1Buf1, .i64 ct1Buf2, .i64 infoPtr, .i64 ssPtr, .i64 hdrPtr, .i64 esPtr,
      .i64 epoch, .i64 sretPtr, .i64 x23],
      (ptsTo ct1Buf1 .full ct1 ∗ m.Block ct1Buf1 960 ∗
       ptsToUninit ct1Buf2 960 ∗ m.Block ct1Buf2 960 ∗
       ptsToUninit infoPtr 41 ∗ m.Block infoPtr 41 ∗
       ptsToUninit ssPtr 32 ∗ m.Block ssPtr 32 ∗
       (if hdrCap = 0 then emp else
         ptsTo hdrPtr .full hdr ∗ ptsToUninit (hdrPtr + BitVec.ofNat 64 hdr.length) (hdrCap - hdr.length) ∗
         m.Block hdrPtr hdrCap) ∗
       ptsTo esPtr .full es ∗ m.Block esPtr 2080 ∗
       ptsToU64 (ab 0 + 0x20#64) .full (BitVec.ofNat 64 hdr.length) ∗
       ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 hdrCap) ∗
       ptsToUninit (ab 0 + 0x190#64) 0x398 ∗ ptsToUninit (ab 0 + 0x550#64) 38 ∗
       ptsToUninit (ab 0 + 0x580#64) 16 ∗ ptsToUninit (ab 0 + 0x590#64) 0x398 ∗
       PolyDecoderOwn m.Block (ab 0 + 0x9a8#64) .full receiving_ek ∗
       ptsToUninit (ab 0 + 0xfe0#64) 16 ∗ ptsToUninit (ab 0 + 0xff0#64) 0x30 ∗
       ptsToUninit (ab 0 + 0x1060#64) 0x200 ∗
       AuthenticatorOwn m.Block (ab 0 + 0x1260#64) .full auth' ∗
       ptsToUninit (ab 0 + 0x1290#64) 0x370 ∗ ptsToUninit (ab 0 + 0x1600#64) 0x48 ∗
       ptsToUninit (ab 0 + 0x1bc0#64) 0x20 ∗ ptsToUninit (ab 0 + 0x1be0#64) 0x190 ∗
       SpqrByteVecOwn m.Block (ab 0 + 0x1d70#64) .full secret ∗
       ptsToUninit (ab 0 + 0x1d88#64) 0x178 ∗
       ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
       SpqrOnceStorageInv pl ∗ m.Heap pa_in sa_in ∗ R) := by
  ir_enter; ir_steps
  ir_call (memcpyUninitSpec .full ct1)
  · ir_sep_rw [relocatable_authenticatorOwn m.Block auth' (ab 0 + 0x1260#64) (by fast_bv)]
    ir_exists authBs; ir_exists authH; ir_pure_left ⟨hauthLen, hauthRec⟩
    ir_sep_rw [ptsTo_split2 (ab 0 + 0x1260#64) authBs 16 32 hauthLen (by fast_bv)]
    ir_sep_rw [ptsTo_split2 (ab 0 + 0x1260#64 + 16#64) (authBs.drop 16) 16 16 (by simp [hauthLen]) (by fast_bv)]
    dsimp only [SpqrByteVecOwn, Protocol.DefsLayout.RustVecU8Own]
    ir_exists secCap; ir_exists secPtr; ir_pure_left hsecVec; simp only [ite_true]
    ir_sep_rw [ptsToU64_pair_eq_ptsTo16 (ab 0 + 0x1d70#64) (ab 0 + 0x1d70#64 + 8#64) (BitVec.ofNat 64 secCap) secPtr rfl (by fast_bv)]
    ir_alloca_split (ab 0 + 0xff0#64), [16, 16, 16]
    ir_alloca_split (ab 0 + 0x1bc0#64), [16, 8, 8]
    ir_steps
    ir_alloca_reclaim (ab 0 + 0x1260#64), 0x3a0, [16, 16, 16, 0x370]
    ir_alloca_reclaim (ab 0 + 0x1d70#64), 0x190, [16, 8, 0x178]
    ir_call (freeBlockNoRefundSpec m.Heap m.Block infoPtr 41 pa_in sa_in m.freeStackNeed)
    · ir_steps
      ir_call (freeBlockNoRefundSpec m.Heap m.Block ssPtr 32 pa_in sa_in m.freeStackNeed)
      · ir_steps
        have hpa_enc : B.encodeBytesPhys ct1.length ≤ pa_in := by rw [hct1_len]; pm_omega
        have hsa_enc : B.encodeBytesSlots ct1.length ≤ sa_in := by rw [hct1_len]; pm_omega
        ir_call (VDec.Lift.abiCallSpecSret 2 0 (polyEncoderEncodeBytesTag64CallSpec m.Heap m.Block
          (ab 0 + 0x1be0#64) ct1Buf1 .full ct1 (.ok enc0)
          pa_in sa_in (B.encodeBytesPhys ct1.length) (B.encodeBytesSlots ct1.length) B.encodeBytesStack))
        · ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
          dsimp only [PolyEncoderEncodeResTag64Own]
          ir_sep_rw [polyEncoderTag64Own_split_tag m.Block (ab 0 + 0x1be0#64) enc0]
          ir_exists tag64; ir_exists encRest; ir_pure_left ⟨htag64, henc_back⟩
          ir_steps; ir_branch_bv htag_eq2
          · exfalso; subst htag64
            change ((match enc0.s with | .points _ => 0#64 | .polys _ => 1#64) == 2#64) = true at htag_eq2
            rw [tag01_ne_two enc0] at htag_eq2; exact absurd htag_eq2 (by decide)
          · ir_sep_rw [henc_back]
            ir_sep_rw [relocatable_polyEncoderTag64Own m.Block enc0 (ab 0 + 0x1be0#64) (by fast_bv)]
            ir_exists enc0Bs; ir_exists enc0H; ir_pure_left ⟨henc0Len, henc0Rec⟩
            ir_enter; ir_steps
            ir_call (memcpyUninitSpec .full enc0Bs)
            · ir_sep_rw [henc0Rec (ab 0 + 0x1d70#64) (by fast_bv)]
              ir_alloca_reclaim (ab 0 + 0x1be0#64), 0x190
              ir_alloca_split (ab 0 + 0x1600#64), [0x22, 6, 16, 8, 8]
              have hpa_nc : B.nextChunkPhys ≤ pa1 := by rw [hct1_len] at hpa1; pm_omega
              have hsa_nc : B.nextChunkSlots ≤ sa1 := by rw [hct1_len] at hsa1; pm_omega
              ir_sep_rw [ncExtraPre_intro pl m.Heap B hpa_nc hsa_nc]
              ir_steps
              ir_call (VDec.Lift.abiCallSpecSret 1 0 (polyEncoderNextChunkTag64PtrSpec m.Block
                (ab 0 + 0x1d70#64) (ab 0 + 0x1600#64) enc0 enc1 chunk
                (NextChunkExtraPre pl m.Heap B pa1 sa1) (NextChunkExtraPost pl m.Heap B pa1 sa1) B.nextChunkStack))
              · dsimp only [NextChunkExtraPost]
                ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2, hsa2⟩
                ir_sep_rw [relocatable_polyEncoderTag64Own m.Block enc1 (ab 0 + 0x1d70#64) (by fast_bv)]
                ir_exists enc1Bs; ir_exists enc1H; ir_pure_left ⟨henc1Len, henc1Rec⟩
                ir_alloca_split (ab 0 + 0x1060#64), [0x190, 16, 16, 16, 0x40]
                ir_steps
                ir_call (memcpyUninitSpec .full enc1Bs)
                · ir_alloca_reclaim (ab 0 + 0x1d70#64), 0x190
                  ir_sep_rw [relocatable_polyDecoderOwn m.Block receiving_ek (ab 0 + 0x9a8#64) (by fast_bv)]
                  ir_exists decBs; ir_exists decH; ir_pure_left ⟨hdecLen, hdecRec⟩
                  ir_alloca_split (ab 0 + 0x1260#64), [0x1c0, 0x50, 0x190]
                  ir_sep_rw [show ptsToUninit (ab 0 + 0x1260#64 + 0x210#64) 0x190 =
                    ptsToUninit (ab 0 + 0x1470#64) 0x190 by rw [BitVec.add_assoc]; rfl]
                  ir_steps
                  ir_call (memcpyUninitSpec .full decBs)
                  · ir_alloca_reclaim (ab 0 + 0x9a8#64), 0x190
                    ir_alloca_reclaim (ab 0 + 0xff0#64), 0x30, [16, 16, 16]
                    rw [q16_roundtrip (by simp [hauthLen]), q16_roundtrip (by simp [hauthLen]),
                        q16_roundtrip (by simp [hauthLen])]
                    ir_sep_rw [repack_3x16_q16 (ab 0 + 0x11f0#64) (ab 0 + 0x1200#64) (ab 0 + 0x1210#64)
                      authBs (by fast_bv) (by fast_bv) hauthLen (by fast_bv)]
                    ir_sep_rw [ptsTo_join2 (ab 0 + 0x1060#64) (ab 0 + 0x11f0#64) enc1Bs authBs 0x190 0x30
                      (by fast_bv) henc1Len hauthLen (by fast_bv)]
                    ir_steps
                    ir_call (memcpyUninitSpec .full (enc1Bs ++ authBs))
                    · ir_alloca_reclaim (ab 0 + 0x1060#64), 0x200, [0x1c0, 0x40]
                      ir_alloca_split (ab 0 + 0x1420#64), [8, 8, 8, 8, 8, 8, 8, 8, 8, 8]
                      ir_steps
                      ir_alloca_reclaim (ab 0 + 0x20#64), 16, [8, 8]
                      ir_alloca_reclaim (ab 0 + 0x1bc0#64), 0x20, [16, 8, 8]
                      ir_sep_rw [ptsTo_full_to_uninit_len ct1Buf1 ct1 960 hct1_len]
                      ir_call (freeBlockNoRefundSpec m.Heap m.Block ct1Buf1 960 pa2 sa2 m.freeStackNeed)
                      · ir_sep_rw [ptsTo_split2 (ab 0 + 0x1260#64) (enc1Bs ++ authBs) 0x190 0x30 (by simp [henc1Len, hauthLen]) (by fast_bv)]
                        rw [List.take_left' henc1Len, List.drop_left' henc1Len]
                        ir_sep_rw [henc1Rec (ab 0 + 0x1260#64) (by fast_bv)]
                        ir_sep_rw [polyEncoderTag64Own_eq_tag_and_body m.Block (ab 0 + 0x1260#64) enc1]
                        ir_sep_rw [show ptsTo (ab 0 + 0x1260#64 + BitVec.ofNat 64 0x190) .full authBs =
                          ptsTo (ab 0 + 0x13f0#64) .full authBs by rw [BitVec.add_assoc]; rfl]
                        ir_sep_rw [hauthRec (ab 0 + 0x13f0#64) (by fast_bv)]
                        ir_sep_rw [pack_uc_ct1Sent_1420 (F := F) m.Block (ab 0) hab_bnd auth' hdr es ct1
                          hdrCap hdrPtr esPtr ct1Buf2 epoch hhdr_len hes_len hct1_len hhdr_vec
                          hes_nz hes_bd hct1Buf2_nz hct1Buf2_bd]
                        ir_sep_rw [hdecRec (ab 0 + 0x1470#64) (by fast_bv)]
                        let uc' : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent (spqrAuthApi F) :=
                          { epoch := epoch, auth := auth', hdr := hdr, es := es, ct1 := ct1 }
                        let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F) :=
                          { uc := uc', sending_ct1 := enc1, receiving_ek := receiving_ek }
                        ir_sep_rw [relocatable_polyEncoderBodyOwn m.Block enc1 (ab 0 + 0x1260#64 + 8#64) (by fast_bv)]
                        ir_exists pbBs; ir_exists pbH; ir_pure_left ⟨hpbLen, hpbRec⟩
                        ir_sep_rw [relocatable_unchunkedCt1SentOwn m.Block uc' (ab 0 + 0x13f0#64) (by fast_bv)]
                        ir_exists ucBs; ir_exists ucH; ir_pure_left ⟨hucLen, hucRec⟩
                        ir_sep_rw [relocatable_polyDecoderOwn m.Block receiving_ek (ab 0 + 0x1470#64) (by fast_bv)]
                        ir_exists dec2Bs; ir_exists dec2H; ir_pure_left ⟨hdec2Len, hdec2Rec⟩
                        ir_sep_rw [ptsTo_join2 (ab 0 + 0x1260#64 + 8#64) (ab 0 + 0x13f0#64) pbBs ucBs 0x188 0x80 (by fast_bv) hpbLen hucLen (by fast_bv)]
                        ir_sep_rw [ptsTo_join2 (ab 0 + 0x1260#64 + 8#64) (ab 0 + 0x1470#64) (pbBs ++ ucBs) dec2Bs 0x208 0x190 (by fast_bv) (by simp [hpbLen, hucLen]) hdec2Len (by fast_bv)]
                        ir_sep_rw [show ptsTo (ab 0 + 0x1260#64 + 8#64) .full ((pbBs ++ ucBs) ++ dec2Bs) =
                          ptsTo (ab 0 + 0x1268#64) .full ((pbBs ++ ucBs) ++ dec2Bs) by rw [BitVec.add_assoc]; rfl]
                        ir_steps
                        ir_call (memcpyUninitSpec .full ((pbBs ++ ucBs) ++ dec2Bs))
                        · ir_alloca_reclaim (ab 0 + 0x1260#64), 0x3a0, [8, 0x398]
                          ir_sep_rw [chunkOwn_split16_at (ab 0 + 0x1600#64) (ab 0 + 0x1600#64) (ab 0 + 0x1610#64) (ab 0 + 0x1620#64) chunk rfl (by fast_bv) (by fast_bv)]
                          ir_exists c0; ir_exists c1; ir_pure_left ⟨hc0, hc1, hcat⟩
                          rw [q16_roundtrip (by simp [leBytes64]), q16_roundtrip (by simp [leBytes64])]
                          ir_sep_rw [ptsTo16_eq_ptsToU64_pair (ab 0 + 0x1628#64) (ab 0 + 0x1630#64) (BitVec.ofNat 64 secCap) secPtr (by fast_bv) (by fast_bv)]
                          ir_sep_rw [ptsToU64_pair_eq_ptsTo16 (ab 0 + 0x1638#64) (ab 0 + 0x1640#64) (BitVec.ofNat 64 secret.length) epoch (by fast_bv) (by fast_bv)]
                          ir_alloca_split (ab 0 + 0x1060#64), [16, 16, 2, 0x1de]
                          ir_steps; rw [cliSpqrSendCallees_symAddr_66]; ir_steps
                          ir_branch_bv hlog
                          · ir_alloca_reclaim (ab 0 + 0x1600#64), 0x48, [16, 16, 2, 6, 8, 8, 16]
                            ir_alloca_split (ab 0 + 0x550#64), [16, 16, 2, 4]
                            ir_enter; ir_steps
                            ir_call (memcpyUninitSpec .full ((pbBs ++ ucBs) ++ dec2Bs))
                            · ir_alloca_reclaim (ab 0 + 0x190#64), 0x398
                              ir_alloca_reclaim (ab 0 + 0xfe0#64), 16
                              ir_alloca_reclaim (ab 0 + 0x1060#64), 0x200, [16, 16, 2, 0x1de]
                              rw [q16_roundtrip hc0, q16_roundtrip hc1, q16_roundtrip hc0, q16_roundtrip hc1,
                                  chunk_idx_ext, chunk_idx_ext]
                              ir_sep_rw [chunkOwn_pack16 (ab 0 + 0x550#64) chunk c0 c1 (by fast_bv) hc0 hc1 hcat]
                              have hmsg : (ChunkOwn (ab 0 + 0x550#64) .full chunk ∗ ptsToUninit (ab 0 + 0x550#64 + 34#64) 4) ⊢
                                  MsgSlotAt0c00 (ab 0) epoch 5#64 { epoch := epoch, payload := .ct1 chunk } := by
                                rw [show ab 0 + 0x550#64 + 34#64 = ab 0 + 0x572#64 by fast_bv]
                                dsimp only [MsgSlotAt0c00]
                                exact pure_sepConj_intro_left rfl (pure_sepConj_intro_left rfl Entails.rfl)
                              ir_sep_rw [hmsg]
                              have hes_slot :
                                  (ptsTo (ab 0 + 0x580#64) .full (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 secret.length) ++ leBytes64 epoch) 0)) 0)) ∗
                                   (if secCap = 0 then emp else
                                     ptsTo secPtr .full secret ∗
                                     ptsToUninit (secPtr + BitVec.ofNat 64 secret.length) (secCap - secret.length) ∗
                                     m.Block secPtr secCap)) ⊢
                                  OptEsSlotAt0c00 m.Block (ab 0) (BitVec.ofNat 64 secCap) secPtr
                                    (some { epoch := epoch, secret := secret }) := by
                                rw [q16_roundtrip (by simp [leBytes64]), q16_roundtrip (by simp [leBytes64]),
                                    ptsTo16_eq_ptsToU64_pair (ab 0 + 0x580#64) (ab 0 + 0x588#64) (BitVec.ofNat 64 secret.length) epoch (by fast_bv) (by fast_bv)]
                                unfold OptEsSlotAt0c00
                                refine Entails.trans ?_ (sepExists_intro _ secCap)
                                exact pure_sepConj_intro_left ⟨rfl, hsecVec.2.1, hsecVec.2.2.1, hsecVec.2.2.2.1, hsecVec.2.2.2.2⟩ (by sep_perm)
                              ir_sep_rw [hes_slot]
                              ir_sep_rw [ptsTo_split2 (ab 0 + 0x590#64) ((pbBs ++ ucBs) ++ dec2Bs) 0x208 0x190 (by simp [hpbLen, hucLen, hdec2Len]) (by fast_bv)]
                              rw [List.take_left' (by simp [hpbLen, hucLen]), List.drop_left' (by simp [hpbLen, hucLen])]
                              ir_sep_rw [ptsTo_split2 (ab 0 + 0x590#64) (pbBs ++ ucBs) 0x188 0x80 (by simp [hpbLen, hucLen]) (by fast_bv)]
                              rw [List.take_left' hpbLen, List.drop_left' hpbLen]
                              ir_sep_rw [hpbRec (ab 0 + 0x590#64) (by fast_bv)]
                              ir_sep_rw [hucRec (ab 0 + 0x590#64 + 0x188#64) (by fast_bv)]
                              ir_sep_rw [hdec2Rec (ab 0 + 0x590#64 + 0x208#64) (by fast_bv)]
                              have hbody : (PolyEncoderBodyOwn m.Block (ab 0 + 0x590#64) .full enc1 ∗
                                  UnchunkedCt1SentOwn m.Block (ab 0 + 0x590#64 + 0x188#64) .full uc' ∗
                                  PolyDecoderOwn m.Block (ab 0 + 0x590#64 + 0x208#64) .full receiving_ek) ⊢
                                  StatesBodyOwn m.Block (ab 0 + 0x590#64) .full (.ct1Sampled s') :=
                                pure_sepConj_intro_left (by fast_bv) Entails.rfl
                              ir_sep_rw [hbody]; ir_steps
                              have hpa2_le : pa_in - (B.encodeBytesPhys 960 + B.nextChunkPhys) ≤ pa2 := by rw [hct1_len] at hpa1; pm_omega
                              have hsa2_le : sa_in - (B.encodeBytesSlots 960 + B.nextChunkSlots) ≤ sa2 := by rw [hct1_len] at hsa1; pm_omega
                              have hk' := hk pa2 sa2 (BitVec.ofNat 64 secCap) secPtr hpa2_le hsa2_le
                              dsimp only at hk'; rw [ct1Sampled_tagWord_eq s'] at hk'
                              exact irReaches_cliSpqrSend_to_withMlKem pl m F K B abortPre callocStack
                                (b33_ct1_sampled_join_ok pl m F K B abortPre callocStack ab retQ
                                  (match enc1.s with | .points _ => 0#64 | .polys _ => 1#64)
                                  sretPtr x23 epoch (BitVec.ofNat 64 secCap) secPtr
                                  (ct1Sampled_tag_cmn1_false enc1) _
                                  (VDec.IR.IRReaches.conseq (by sep_perm) hk'))
                            · exact ⟨.full, (pbBs ++ ucBs) ++ dec2Bs, rfl⟩
                            · exact ⟨by simp [hpbLen, hucLen, hdec2Len], by fast_bv, by fast_bv⟩
                          · exfalso; revert hlog; decide
                        · exact ⟨.full, (pbBs ++ ucBs) ++ dec2Bs, rfl⟩
                        · exact ⟨by simp [hpbLen, hucLen, hdec2Len], by fast_bv, by fast_bv⟩
                      · exact ⟨ct1Buf1, 960, pa2, sa2, rfl⟩
                    · exact ⟨.full, enc1Bs ++ authBs, rfl⟩
                    · exact ⟨by simp [henc1Len, hauthLen], by fast_bv, by fast_bv⟩
                  · exact ⟨.full, decBs, rfl⟩
                  · exact ⟨by rw [hdecLen]; rfl, by fast_bv, by fast_bv⟩
                · exact ⟨.full, enc1Bs, rfl⟩
                · exact ⟨by rw [henc1Len]; rfl, by fast_bv, by fast_bv⟩
              · exact Or.inr ⟨ab 0 + 0x1d70#64, ab 0 + 0x1600#64, enc0, enc1, chunk, pa1, sa1,
                  encWF_of_encodeBytes_ok henc (by pm_omega) (by pm_omega), hnc, rfl⟩
              · exact ⟨rfl, rfl, by fast_bv, by fast_bv, by fast_bv⟩
            · exact ⟨.full, enc0Bs, rfl⟩
            · exact ⟨by rw [henc0Len]; rfl, by fast_bv, by fast_bv⟩
        · exact Or.inr ⟨ab 0 + 0x1be0#64, ct1Buf1, .full, ct1, .ok enc0, pa_in, sa_in, rfl⟩
        · exact ⟨rfl, rfl, by rw [hct1_len]; rfl, henc, by fast_bv, by fast_bv, by pm_omega, by pm_omega, hpa_enc, hsa_enc⟩
      · exact ⟨ssPtr, 32, pa_in, sa_in, rfl⟩
    · exact ⟨infoPtr, 41, pa_in, sa_in, rfl⟩
  · exact ⟨.full, ct1, rfl⟩

private theorem hr_bud_ge1 {a1 a2 a3 a4 a5 a6 a7 a8 a9 pa : Nat}
    (h : a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 ≤ pa) :
    a1 ≤ pa ∧ a2 ≤ pa - a1 ∧ a3 ≤ pa - a1 - a2 ∧ a4 ≤ pa - a1 - a2 - a3 ∧
    a5 ≤ pa - a1 - a2 - a3 - a4 := by
  have h5 : a1 + a2 + a3 + a4 + a5 ≤ pa :=
    Nat.le_trans (Nat.le_add_right _ a6) (Nat.le_trans (Nat.le_add_right _ a7)
      (Nat.le_trans (Nat.le_add_right _ a8) (Nat.le_trans (Nat.le_add_right _ a9) h)))
  have h4 : a1 + a2 + a3 + a4 ≤ pa := Nat.le_trans (Nat.le_add_right _ a5) h5
  have h3 : a1 + a2 + a3 ≤ pa := Nat.le_trans (Nat.le_add_right _ a4) h4
  have h2 : a1 + a2 ≤ pa := Nat.le_trans (Nat.le_add_right _ a3) h3
  have h1 : a1 ≤ pa := Nat.le_trans (Nat.le_add_right _ a2) h2
  refine ⟨h1, Nat.le_sub_of_add_le (Nat.add_comm a1 a2 ▸ h2), ?_, ?_, ?_⟩
  · rw [← Nat.sub_add_eq pa a1 a2]; exact Nat.le_sub_of_add_le (Nat.add_comm (a1 + a2) a3 ▸ h3)
  · rw [← Nat.sub_add_eq pa a1 a2, ← Nat.sub_add_eq pa (a1 + a2) a3]
    exact Nat.le_sub_of_add_le (Nat.add_comm _ a4 ▸ h4)
  · rw [← Nat.sub_add_eq pa a1 a2, ← Nat.sub_add_eq pa (a1 + a2) a3, ← Nat.sub_add_eq pa (a1 + a2 + a3) a4]
    exact Nat.le_sub_of_add_le (Nat.add_comm _ a5 ▸ h5)

private theorem hr_bud_after5 {a1 a2 a3 a4 a5 a6 a7 a8 a9 pa pa5 : Nat}
    (h : a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 ≤ pa)
    (h5 : pa - a1 - a2 - a3 - a4 - a5 ≤ pa5) :
    a6 ≤ pa5 := by
  have h6 : a1 + a2 + a3 + a4 + a5 + a6 ≤ pa :=
    Nat.le_trans (Nat.le_add_right _ a7) (Nat.le_trans (Nat.le_add_right _ a8)
      (Nat.le_trans (Nat.le_add_right _ a9) h))
  rw [← Nat.sub_add_eq pa a1 a2, ← Nat.sub_add_eq pa (a1 + a2) a3,
      ← Nat.sub_add_eq pa (a1 + a2 + a3) a4, ← Nat.sub_add_eq pa (a1 + a2 + a3 + a4) a5] at h5
  exact Nat.le_trans (Nat.le_sub_of_add_le (Nat.add_comm _ a6 ▸ h6)) h5

private theorem hr_bud_after6 {a1 a2 a3 a4 a5 a6 a7 a8 a9 pa pa5 pa6 : Nat}
    (h : a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 ≤ pa)
    (h5 : pa - a1 - a2 - a3 - a4 - a5 ≤ pa5)
    (h6 : pa5 - a6 ≤ pa6) :
    a7 ≤ pa6 ∧ a8 + a9 ≤ pa6 - a7 := by
  have h56 : pa - (a1 + a2 + a3 + a4 + a5 + a6) ≤ pa6 := by
    rw [← Nat.sub_add_eq pa a1 a2, ← Nat.sub_add_eq pa (a1 + a2) a3,
        ← Nat.sub_add_eq pa (a1 + a2 + a3) a4, ← Nat.sub_add_eq pa (a1 + a2 + a3 + a4) a5] at h5
    exact Nat.sub_add_eq pa _ a6 ▸ Nat.le_trans (Nat.sub_le_sub_right h5 a6) h6
  have h7 : a1 + a2 + a3 + a4 + a5 + a6 + a7 ≤ pa :=
    Nat.le_trans (Nat.le_add_right _ a8) (Nat.le_trans (Nat.le_add_right _ a9) h)
  have h789 : (a1 + a2 + a3 + a4 + a5 + a6 + a7) + (a8 + a9) ≤ pa := by
    rwa [← Nat.add_assoc]
  refine ⟨Nat.le_trans (Nat.le_sub_of_add_le (Nat.add_comm _ a7 ▸ h7)) h56, ?_⟩
  exact Nat.le_trans (Nat.sub_add_eq pa _ a7 ▸ Nat.le_sub_of_add_le (Nat.add_comm _ (a8 + a9) ▸ h789))
    (Nat.sub_le_sub_right h56 a7)

private theorem hr_bud_final {a1 a2 a3 a4 a5 a6 a7 a8 a9 pa pa5 pa6 pa' : Nat}
    (h5 : pa - a1 - a2 - a3 - a4 - a5 ≤ pa5)
    (h6 : pa5 - a6 ≤ pa6)
    (h7 : pa6 - a7 - (a8 + a9) ≤ pa') :
    pa - (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9) ≤ pa' := by
  rw [← Nat.sub_add_eq pa a1 a2, ← Nat.sub_add_eq pa (a1 + a2) a3,
      ← Nat.sub_add_eq pa (a1 + a2 + a3) a4, ← Nat.sub_add_eq pa (a1 + a2 + a3 + a4) a5] at h5
  have h56 : pa - (a1 + a2 + a3 + a4 + a5 + a6) ≤ pa6 :=
    Nat.sub_add_eq pa _ a6 ▸ Nat.le_trans (Nat.sub_le_sub_right h5 a6) h6
  have h567 : pa - (a1 + a2 + a3 + a4 + a5 + a6 + a7) ≤ pa6 - a7 :=
    Nat.sub_add_eq pa _ a7 ▸ Nat.sub_le_sub_right h56 a7
  have h56789 : pa - (a1 + a2 + a3 + a4 + a5 + a6 + a7 + (a8 + a9)) ≤ pa' :=
    Nat.sub_add_eq pa _ (a8 + a9) ▸ Nat.le_trans (Nat.sub_le_sub_right h567 (a8 + a9)) h7
  rwa [← Nat.add_assoc] at h56789

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
/-- Complete VDec proof of the `States::HeaderReceived` arm (`B23 -> B33 -> B50`), parametric over `hk`. -/
theorem b23_arm_headerReceived_ok
    (dqTape dqScka dqZ32 dqLog : Dfrac) (nextPtr : BitVec 64) (tape : List (BitVec 8))
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F))
    (hhdr_len : s.uc.hdr.length = 64) (hauth_rk : s.uc.auth.rootKey.length = 32)
    (letRand : List.Vector (BitVec 8) 32 := ⟨(coinsDraw tape 32).1, coinsDraw_fst_length tape 32⟩)
    (hletRand : letRand = ⟨(coinsDraw tape 32).1, coinsDraw_fst_length tape 32⟩ := by rfl)
    (hterm : Mlkem768Encaps1Terminates s.uc.hdr)
    (ct1Vec : List.Vector (BitVec 8) 960) (esVec : List.Vector (BitVec 8) 2080)
    (ssVec : List.Vector (BitVec 8) 32)
    (henc1 : K.encaps1 s.uc.hdr letRand = some (ct1Vec, esVec, ssVec))
    (enc0 enc1 : PolyEncoder) (chunk : Chunk)
    (henc : PolyEncoder.encodeBytes ct1Vec.toList = .ok (.ok enc0))
    (hnc : enc0.nextChunk = .ok (enc1, chunk))
    (hscka_bd : (pl.atomAddr sckaKeyInfoAtom.id).toNat + sckaKeyInfoAtom.bytes.length ≤ 2 ^ 64)
    (hz32_bd : (pl.atomAddr cst32_off0Atom.id).toNat + 32 ≤ 2 ^ 64)
    (pa sa : Nat) (hpa : headerReceivedArmPhys B ≤ pa) (hsa : headerReceivedArmSlots B ≤ sa)
    (sretPtr x23 : BitVec 64)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64) (R : SepProp)
    (hk : ∀ (pa' sa' : Nat) (esCap esPtr' : BitVec 64),
      pa - headerReceivedArmPhys B ≤ pa' → sa - headerReceivedArmSlots B ≤ sa' →
      let info := sckaKeyInfoPrefix ++ u64ToBeBytes s.uc.epoch
      let secret := spqrHkdfWith F (List.replicate 32 0#8) ssVec.toList info 32
      let auth' := s.uc.auth.update F s.uc.epoch secret
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F) :=
        { uc := { epoch := s.uc.epoch, auth := auth', hdr := s.uc.hdr,
                  es := esVec.toList, ct1 := ct1Vec.toList },
          sending_ct1 := enc1, receiving_ek := s.receiving_ek }
      spqrIR 50, [.i64 s.uc.epoch, .i64 5#64, .i64 (statesTagWord (.ct1Sampled s')),
        .i64 sretPtr, .i64 esCap, .i64 esPtr'],
        (MsgSlotAt0c00 (ab 0) s.uc.epoch 5#64 { epoch := s.uc.epoch, payload := .ct1 chunk } ∗
         OptEsSlotAt0c00 m.Block (ab 0) esCap esPtr' (some { epoch := s.uc.epoch, secret := secret }) ∗
         StatesBodyOwn m.Block (ab 0 + 0x590#64) .full (.ct1Sampled s') ∗
         ptsToUninit (ab 0 + 0x20#64) 16 ∗ ptsToUninit (ab 0 + 0x190#64) 0x398 ∗
         ptsToUninit (ab 0 + 0x950#64) (0x1f20 - 0x950) ∗
         ptsTo nextPtr dqTape (tape.take (min tape.length 32)) ∗
         CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 32)) (tape.drop (min tape.length 32)) ∗
         ptsTo (pl.atomAddr sckaKeyInfoAtom.id) dqScka sckaKeyInfoAtom.bytes ∗
         ptsTo (pl.atomAddr cst32_off0Atom.id) dqZ32 cst32_off0Atom.bytes ∗
         ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
         SpqrOnceStorageInv pl ∗ m.Heap pa' sa' ∗ R)) :
    spqrIRMl 23, [.i64 sretPtr, .i64 x23],
      (ptsToUninit (ab 0 + 0x20#64) 16 ∗ ptsToUninit (ab 0 + 0x190#64) 0x398 ∗
       ptsToUninit (ab 0 + 0x550#64) 38 ∗ ptsToUninit (ab 0 + 0x580#64) 16 ∗
       ptsToUninit (ab 0 + 0x590#64) 0x398 ∗
       StatesOwn m.Block (ab 0 + 0x950#64) .full (.headerReceived s) ∗
       ptsToUninit (ab 0 + 0xcf0#64) (0x1f20 - 0xcf0) ∗
       CoinsState pl dqTape nextPtr tape ∗
       ptsTo (pl.atomAddr sckaKeyInfoAtom.id) dqScka sckaKeyInfoAtom.bytes ∗
       ptsTo (pl.atomAddr cst32_off0Atom.id) dqZ32 cst32_off0Atom.bytes ∗
       ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
       SpqrOnceStorageInv pl ∗ m.Heap pa sa ∗ R) := by
  let info := sckaKeyInfoPrefix ++ u64ToBeBytes s.uc.epoch
  let secret := spqrHkdfWith F (List.replicate 32 0#8) ssVec.toList info 32
  let auth' := s.uc.auth.update F s.uc.epoch secret
  have hinfo_len : info.length = 41 := by
    simp [info, sckaKeyInfoPrefix, CryptoVerification.LibsignalSpqrV1.asciiBytes, u64ToBeBytes]
  have hsec_len : secret.length = 32 :=
    SpqrSendKemHelpers.spqrHkdfWith_length_32 F (List.replicate 32 0#8) ssVec.toList info
  have hab_1260_even : (ab 0 + 0x1260#64).toNat % 2 = 0 := by fast_bv
  have hab_1be0_32 : (ab 0 + 0x1be0#64).toNat + 32 ≤ 2 ^ 64 := by fast_bv
  have hab_1d70_32 : (ab 0 + 0x1d70#64).toNat + 32 ≤ 2 ^ 64 := by fast_bv
  have hab_1d70_24 : (ab 0 + 0x1d70#64).toNat + 24 ≤ 2 ^ 64 := by fast_bv
  have hab_1d70_al : (ab 0 + 0x1d70#64).toNat % 8 = 0 := by fast_bv
  have hab_1260_961 : (ab 0 + 0x1260#64).toNat + 961 ≤ 2 ^ 64 := by fast_bv
  have hab_1261_960 : (ab 0 + 0x1260#64 + 1#64).toNat + 960 ≤ 2 ^ 64 := by fast_bv
  have hab_1060_48 : (ab 0 + 0x1060#64).toNat + 48 ≤ 2 ^ 64 := by fast_bv
  have hab_1060_al : (ab 0 + 0x1060#64).toNat % 8 = 0 := by fast_bv
  dsimp only [StatesOwn, UnchunkedHeaderReceivedOwn]
  ir_exists tail440; ir_pure_left ⟨_, htail440⟩; ir_pure_left huc_bd
  rw [show ab 0 + 0x950#64 + 8#64 + 0x30#64 = ab 0 + 0x988#64 by fast_bv,
      show ab 0 + 0x950#64 + 8#64 + 0x48#64 = ab 0 + 0x9a0#64 by fast_bv,
      show ab 0 + 0x950#64 + 0x58#64 = ab 0 + 0x9a8#64 by fast_bv,
      show ab 0 + 0x950#64 + 0x1e8#64 = ab 0 + 0xb38#64 by fast_bv]
  ir_sep_rw [relocatable_authenticatorOwn m.Block s.uc.auth (ab 0 + 0x950#64 + 8#64) (by fast_bv)]
  ir_exists auth0Bs; ir_exists auth0H; ir_pure_left ⟨hauth0Len, hauth0Rec⟩
  ir_sep_rw [ptsTo_split2 (ab 0 + 0x950#64 + 8#64) auth0Bs 16 32 hauth0Len (by fast_bv)]
  ir_sep_rw [ptsTo_split2 (ab 0 + 0x950#64 + 8#64 + 16#64) (auth0Bs.drop 16) 16 16 (by simp [hauth0Len]) (by fast_bv)]
  dsimp only [SpqrByteVecOwn, Protocol.DefsLayout.RustVecU8Own]
  ir_exists hdrCap; ir_exists hdrPtr; ir_pure_left hhdrVec; simp only [ite_true]
  ir_alloca_split (ab 0 + 0x20#64), [8, 8]
  ir_sep_rw [Entails.refl (ptsToUninit (ab 0 + 0xcf0#64) 0x1230)]
  ir_alloca_split (ab 0 + 0xcf0#64), [0x2e8, 8, 16, 0x30, 0x40, 16, 16, 16, 0x1d0, 0x3a0, 0x48, 0x578, 0x20, 16, 16, 0x170, 0x190, 0x20]
  ir_enter; ir_steps
  ir_sep_rw [z32_join (ab 0 + 0x1be0#64) (by fast_bv)]
  ir_call (coinsFillSpec pl dqTape (ab 0 + 0x1be0#64) nextPtr (List.replicate 32 0#8) tape)
  · ir_call rustNoAllocShimSpec
    · ir_steps
      have ⟨hpa1_ok, hpa2_ok, hpa3_ok, hpa4_ok, hpa_hk⟩ :=
        hr_bud_ge1 (a1 := mallocPhysCost 2080) (a2 := mallocPhysCost 32) (a3 := mallocPhysCost 960)
          (a4 := mallocPhysCost 41) (a5 := B.hkdfToVecPhys) (a6 := B.authUpdatePhys)
          (a7 := mallocPhysCost 960) (a8 := B.encodeBytesPhys 960) (a9 := B.nextChunkPhys) hpa
      have ⟨hsa1_ok, hsa2_ok, hsa3_ok, hsa4_ok, hsa_hk⟩ :=
        hr_bud_ge1 (a1 := mallocSlotsCost 2080) (a2 := mallocSlotsCost 32) (a3 := mallocSlotsCost 960)
          (a4 := mallocSlotsCost 41) (a5 := B.hkdfToVecSlots) (a6 := B.authUpdateSlots)
          (a7 := mallocSlotsCost 960) (a8 := B.encodeBytesSlots 960) (a9 := B.nextChunkSlots) hsa
      ir_call (rdlAllocZeroedSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa sa (Nat.max 48 callocStack))
      · revert r0; intro esPtr; ir_pure_left ⟨hes_nz, hes_al, _, hes_bd⟩
        ir_steps; ir_branch_bv hes_z
        · exfalso; exact hes_nz (of_decide_eq_true hes_z)
        · ir_enter; ir_call rustNoAllocShimSpec
          · ir_steps
            ir_call (rdlAllocZeroedSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX
              (pa - mallocPhysCost 2080) (sa - mallocSlotsCost 2080) (Nat.max 48 callocStack))
            · revert r0; intro ssPtr; ir_pure_left ⟨hss_nz, hss_al, _, hss_bd⟩
              ir_steps; ir_branch_bv hss_z
              · exfalso; exact hss_nz (of_decide_eq_true hss_z)
              · have hrand_len : (coinsDraw tape 32).1.length = 32 := coinsDraw_fst_length tape 32
                ir_sep_rw [split_32_2x16 (ab 0 + 0x1be0#64) (coinsDraw tape 32).1 hrand_len (by fast_bv)]
                ir_alloca_split (ab 0 + 0x1d70#64), [16, 16, 0x170]
                ir_enter; ir_steps
                rw [q16_roundtrip (by simp [hrand_len]), q16_roundtrip (by simp [hrand_len])]
                ir_sep_rw [join_32_2x16 (ab 0 + 0x1d70#64) (coinsDraw tape 32).1 hrand_len (by fast_bv)]
                ir_sep_rw [show ptsTo (ab 0 + 0x1d70#64) .full (coinsDraw tape 32).1 =
                  ptsTo (ab 0 + 0x1d70#64) .full letRand.toList by rw [hletRand]; rfl]
                ir_alloca_reclaim (ab 0 + 0x1be0#64), 0x190, [16, 16, 0x170]
                ir_sep_rw [ptsTo_full_to_uninit_len esPtr (List.replicate (BitVec.zeroExtend 64 0x820#32).toNat 0#8) 2080 (by decide)]
                ir_sep_rw [ptsTo_full_to_uninit_len ssPtr (List.replicate (BitVec.zeroExtend 64 0x20#32).toNat 0#8) 32 (by decide)]
                have hhdr_nz : hdrCap ≠ 0 := by intro h; have := hhdrVec.2.1; rw [hhdr_len, h] at this; pm_omega
                simp only [hhdr_nz, ite_false]
                ir_alloca_reclaim (ab 0 + 0x1260#64), 0x3e8, [0x3a0, 0x48]
                ir_alloca_split (ab 0 + 0x1260#64), [961, 0x27]
                ir_call (VDec.Lift.abiCallSpecSret 7 0 (mlkemEncaps1CallSpec K hdrPtr (ab 0 + 0x1d70#64) esPtr ssPtr
                  (ab 0 + 0x1260#64) .full .full s.uc.hdr letRand B.mlkemEncaps1Stack))
                · rw [henc1]; dsimp only [MlkemEncaps1OutOwn]
                  ir_sep_rw [ptsTo_full_to_uninit_len (ab 0 + 0x1d70#64) letRand.toList 32 letRand.2]
                  ir_alloca_reclaim (ab 0 + 0x1d70#64), 0x190, [32, 0x170]
                  ir_steps; ir_branch_bv htag1
                  · exfalso; revert htag1; decide
                  · ir_enter; ir_steps; ir_call rustNoAllocShimSpec
                    · ir_steps
                      let pa2 := pa - mallocPhysCost 2080 - mallocPhysCost 32
                      let sa2 := sa - mallocSlotsCost 2080 - mallocSlotsCost 32
                      ir_call (rdlAllocSpec m.Heap m.Block pa2 sa2 m.mallocStackNeed)
                      · revert r0; intro ct1Buf1; ir_pure_left ⟨hct1_nz, hct1_al, _, hct1_bd⟩
                        ir_steps; ir_branch_bv hct1_z
                        · exfalso; exact hct1_nz (of_decide_eq_true hct1_z)
                        · ir_enter; ir_steps
                          have hor1 : (ab 0 + BitVec.ofInt 64 4704) ||| 1#64 = ab 0 + 0x1260#64 + 1#64 :=
                            even_or_one (ab 0 + 0x1260#64) hab_1260_even
                          rw [hor1]
                          ir_call (memcpyUninitSpec .full ct1Vec.toList)
                          · ir_sep_rw [ptsTo_full_to_uninit_len (ab 0 + 0x1260#64 + 1#64) ct1Vec.toList 960 ct1Vec.2]
                            ir_alloca_reclaim (ab 0 + 0x1260#64), 0x3e8, [1, 960, 0x27]
                            ir_alloca_split (ab 0 + 0x1260#64), [0x3a0, 0x48]
                            ir_call rustNoAllocShimSpec
                            · ir_steps
                              let pa3 := pa2 - mallocPhysCost 960
                              let sa3 := sa2 - mallocSlotsCost 960
                              ir_call (rdlAllocSpec m.Heap m.Block pa3 sa3 m.mallocStackNeed)
                              · revert r0; intro infoPtr; ir_pure_left ⟨hinfo_nz, hinfo_al, _, hinfo_bd⟩
                                ir_steps; ir_branch_bv hinfo_z
                                · exfalso; exact hinfo_nz (of_decide_eq_true hinfo_z)
                                · ir_sep_rw [ptsTo_split2_dq (pl.atomAddr sckaKeyInfoAtom.id) dqScka sckaKeyInfoAtom.bytes 32 1 scka_len_eq hscka_bd]
                                  ir_sep_rw [ptsTo_split2_dq (pl.atomAddr sckaKeyInfoAtom.id) dqScka (sckaKeyInfoAtom.bytes.take 32) 16 16 (by decide) (by rw [scka_len_eq] at hscka_bd; pm_omega)]
                                  ir_sep_rw [Entails.refl (ptsToUninit infoPtr 41)]
                                  ir_alloca_split infoPtr, [16, 16, 1, 8]
                                  ir_alloca_split (ab 0 + 0x1d70#64), [24, 0x178]
                                  ir_enter; ir_steps; rw [cliSpqrSendCallees_symAddr_64]
                                  ir_steps; rw [cliSpqrSendCallees_symAddr_65]
                                  have hscka_re : (ptsTo (pl.atomAddr sckaKeyInfoAtom.id) dqScka ((sckaKeyInfoAtom.bytes.take 32).take 16) ∗
                                      ptsTo (pl.atomAddr sckaKeyInfoAtom.id + 16#64) dqScka ((sckaKeyInfoAtom.bytes.take 32).drop 16) ∗
                                      ptsTo (pl.atomAddr sckaKeyInfoAtom.id + 32#64) dqScka (sckaKeyInfoAtom.bytes.drop 32)) =
                                      ptsTo (pl.atomAddr sckaKeyInfoAtom.id) dqScka sckaKeyInfoAtom.bytes := by
                                    have j1 := ptsTo_join2_dq (pl.atomAddr sckaKeyInfoAtom.id) (pl.atomAddr sckaKeyInfoAtom.id + 16#64) dqScka
                                      ((sckaKeyInfoAtom.bytes.take 32).take 16) ((sckaKeyInfoAtom.bytes.take 32).drop 16) 16 16 rfl (by decide) (by decide) (by rw [scka_len_eq] at hscka_bd; pm_omega)
                                    rw [List.take_append_drop] at j1
                                    have j2 := ptsTo_join2_dq (pl.atomAddr sckaKeyInfoAtom.id) (pl.atomAddr sckaKeyInfoAtom.id + 32#64) dqScka
                                      (sckaKeyInfoAtom.bytes.take 32) (sckaKeyInfoAtom.bytes.drop 32) 32 1 rfl (by decide) (by decide) (by rw [scka_len_eq] at hscka_bd; pm_omega)
                                    rw [List.take_append_drop] at j2; rw [← sepConj_assoc, j1, j2]
                                  ir_sep_rw [hscka_re]
                                  have hinfo_re : (ptsTo infoPtr .full (leBytes128 (word128OfBytesLE ((sckaKeyInfoAtom.bytes.take 32).take 16) 0)) ∗
                                      ptsTo (infoPtr + 16#64) .full (leBytes128 (word128OfBytesLE ((sckaKeyInfoAtom.bytes.take 32).drop 16) 0)) ∗
                                      ptsToU8 (infoPtr + 32#64) .full (BitVec.truncate 8 0x79#32) ∗
                                      ptsToU64 (infoPtr + 33#64) .full (rev64 s.uc.epoch)) =
                                      ptsTo infoPtr .full info := by
                                    unfold ptsToU8 ptsToU64
                                    rw [q16_roundtrip (by decide), q16_roundtrip (by decide),
                                        leBytes64_rev64_eq_u64ToBeBytes, show BitVec.truncate 8 0x79#32 = 0x79#8 from rfl]
                                    have j1 := ptsTo_join2 infoPtr (infoPtr + 16#64)
                                      ((sckaKeyInfoAtom.bytes.take 32).take 16) ((sckaKeyInfoAtom.bytes.take 32).drop 16) 16 16 rfl (by decide) (by decide) (by fast_bv)
                                    rw [List.take_append_drop] at j1
                                    have j2 := ptsTo_join2 (infoPtr + 32#64) (infoPtr + 33#64) [0x79#8] (u64ToBeBytes s.uc.epoch) 1 8 (by fast_bv) rfl (by simp [u64ToBeBytes]) (by fast_bv)
                                    have j3 := ptsTo_join2 infoPtr (infoPtr + 32#64) (sckaKeyInfoAtom.bytes.take 32) ([0x79#8] ++ u64ToBeBytes s.uc.epoch) 32 9 rfl (by decide) (by simp [u64ToBeBytes]) (by fast_bv)
                                    rw [← sepConj_assoc, j1, j2, j3, ← List.append_assoc, scka_prefix_eq]
                                  ir_sep_rw [hinfo_re]
                                  ir_sep_rw [show ptsTo (pl.atomAddr cst32_off0Atom.id) dqZ32 cst32_off0Atom.bytes =
                                    ptsTo (pl.atomAddr cst32_off0Atom.id) dqZ32 (List.replicate 32 0#8) by rw [cst32_0_eq]]
                                  let pa4 := pa3 - mallocPhysCost 41
                                  let sa4 := sa3 - mallocSlotsCost 41
                                  ir_call (VDec.Lift.abiCallSpecSret 7 0 (hkdfToVecCallSpec F m.Heap m.Block
                                    (pl.atomAddr cst32_off0Atom.id) ssPtr infoPtr (ab 0 + 0x1d70#64)
                                    dqZ32 .full .full (List.replicate 32 0#8) ssVec.toList info 32
                                    pa4 sa4 B.hkdfToVecPhys B.hkdfToVecSlots B.hkdfToVecStack))
                                  · ir_exists pa5; ir_exists sa5; ir_pure_left ⟨hpa5, hsa5⟩
                                    ir_sep_rw [show ptsTo (pl.atomAddr cst32_off0Atom.id) dqZ32 (List.replicate 32 0#8) =
                                      ptsTo (pl.atomAddr cst32_off0Atom.id) dqZ32 cst32_off0Atom.bytes by rw [cst32_0_eq]]
                                    ir_sep_rw [repack_3x16_q16 (ab 0 + 0x1060#64) (ab 0 + 0x1070#64) (ab 0 + 0x1080#64) auth0Bs
                                      (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) hauth0Len hab_1060_48]
                                    ir_sep_rw [hauth0Rec (ab 0 + 0x1060#64) hab_1060_48]
                                    dsimp only [SpqrByteVecOwn, Protocol.DefsLayout.RustVecU8Own]
                                    ir_exists secCap; ir_exists secPtr; ir_pure_left hsecVec
                                    have hsec_nz : secCap ≠ 0 := by intro h; have := hsecVec.2.1; rw [hsec_len, h] at this; pm_omega
                                    simp only [hsec_nz, ite_false, ite_true]
                                    ir_steps
                                    have hpa_au : B.authUpdatePhys ≤ pa5 :=
                                      hr_bud_after5 (a1 := mallocPhysCost 2080) (a2 := mallocPhysCost 32) (a3 := mallocPhysCost 960)
                                        (a4 := mallocPhysCost 41) (a5 := B.hkdfToVecPhys) (a6 := B.authUpdatePhys)
                                        (a7 := mallocPhysCost 960) (a8 := B.encodeBytesPhys 960) (a9 := B.nextChunkPhys) hpa hpa5
                                    have hsa_au : B.authUpdateSlots ≤ sa5 :=
                                      hr_bud_after5 (a1 := mallocSlotsCost 2080) (a2 := mallocSlotsCost 32) (a3 := mallocSlotsCost 960)
                                        (a4 := mallocSlotsCost 41) (a5 := B.hkdfToVecSlots) (a6 := B.authUpdateSlots)
                                        (a7 := mallocSlotsCost 960) (a8 := B.encodeBytesSlots 960) (a9 := B.nextChunkSlots) hsa hsa5
                                    ir_call (authUpdateCallSpec F m.Heap m.Block (ab 0 + 0x1060#64) secPtr .full
                                      s.uc.auth s.uc.epoch secret pa5 sa5 B.authUpdatePhys B.authUpdateSlots B.authUpdateStack)
                                    · ir_exists pa6; ir_exists sa6; ir_pure_left ⟨hpa6, hsa6⟩
                                      have hsec_re := pack_spqrByteVecOwn m.Block (ab 0 + 0x1d70#64) secPtr secCap secret hsecVec
                                      simp only [hsec_nz, ite_false] at hsec_re; ir_sep_rw [hsec_re]
                                      ir_sep_rw [relocatable_authenticatorOwn m.Block auth' (ab 0 + 0x1060#64) (by fast_bv)]
                                      ir_exists auth1Bs; ir_exists auth1H; ir_pure_left ⟨hauth1Len, hauth1Rec⟩
                                      ir_sep_rw [ptsTo_split2 (ab 0 + 0x1060#64) auth1Bs 16 32 hauth1Len (by fast_bv)]
                                      ir_sep_rw [ptsTo_split2 (ab 0 + 0x1060#64 + 16#64) (auth1Bs.drop 16) 16 16 (by simp [hauth1Len]) (by fast_bv)]
                                      ir_alloca_split (ab 0 + 0x1260#64), [16, 16, 16, 0x370]
                                      ir_steps; ir_call rustNoAllocShimSpec
                                      · ir_steps
                                        have ⟨hpa7_ok, hpa_b29⟩ :=
                                          hr_bud_after6 (a1 := mallocPhysCost 2080) (a2 := mallocPhysCost 32) (a3 := mallocPhysCost 960)
                                            (a4 := mallocPhysCost 41) (a5 := B.hkdfToVecPhys) (a6 := B.authUpdatePhys)
                                            (a7 := mallocPhysCost 960) (a8 := B.encodeBytesPhys 960) (a9 := B.nextChunkPhys) hpa hpa5 hpa6
                                        have ⟨hsa7_ok, hsa_b29⟩ :=
                                          hr_bud_after6 (a1 := mallocSlotsCost 2080) (a2 := mallocSlotsCost 32) (a3 := mallocSlotsCost 960)
                                            (a4 := mallocSlotsCost 41) (a5 := B.hkdfToVecSlots) (a6 := B.authUpdateSlots)
                                            (a7 := mallocSlotsCost 960) (a8 := B.encodeBytesSlots 960) (a9 := B.nextChunkSlots) hsa hsa5 hsa6
                                        ir_call (rdlAllocSpec m.Heap m.Block pa6 sa6 m.mallocStackNeed)
                                        · revert r0; intro ct1Buf2; ir_pure_left ⟨hct12_nz, hct12_al, _, hct12_bd⟩
                                          ir_steps; ir_branch_bv hct12_z
                                          · exfalso; exact hct12_nz (of_decide_eq_true hct12_z)
                                          · ir_sep_rw [repack_3x16_q16 (ab 0 + 0x1260#64) (ab 0 + 0x1270#64) (ab 0 + 0x1280#64) auth1Bs
                                              (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) hauth1Len (by fast_bv)]
                                            ir_sep_rw [hauth1Rec (ab 0 + 0x1260#64) (by fast_bv)]
                                            ir_alloca_reclaim (ab 0 + 0x1060#64), 0x200, [16, 16, 16, 0x1d0]
                                            ir_alloca_reclaim (ab 0 + 0x950#64), 0x58, [8, 16, 16, 16, 8, 8, 8, 8]
                                            ir_alloca_reclaim (ab 0 + 0xb38#64), 440
                                            ir_alloca_reclaim (ab 0 + 0xfd8#64), 8
                                            ir_sep_rw [ptsTo_full_to_uninit_len infoPtr info 41 hinfo_len]
                                            ir_sep_rw [ptsTo_full_to_uninit_len ssPtr ssVec.toList 32 ssVec.2]
                                            -- Normalize split offsets passed directly into b29_to_b50
                                            ir_alloca_reclaim (ab 0 + 0xfe0#64), 16, [16]
                                            ir_alloca_reclaim (ab 0 + 0xff0#64), 0x30, [0x30]
                                            ir_alloca_reclaim (ab 0 + 0x1290#64), 0x370, [0x370]
                                            ir_alloca_reclaim (ab 0 + 0x1600#64), 0x48, [0x48]
                                            ir_alloca_reclaim (ab 0 + 0x1bc0#64), 0x20, [0x20]
                                            ir_alloca_reclaim (ab 0 + 0x1d88#64), 0x178, [0x178]
                                            refine VDec.IR.IRReaches.conseq (by
                                              simp only [hhdr_nz, ite_false,
                                                show (BitVec.zeroExtend 64 0x820#32).toNat = 2080 from rfl,
                                                show (BitVec.zeroExtend 64 0x3c0#32).toNat = 960 from rfl,
                                                show (BitVec.zeroExtend 64 0x20#32).toNat = 32 from rfl,
                                                show (BitVec.zeroExtend 64 0x29#32).toNat = 41 from rfl]
                                              sep_perm)
                                              (b29_to_b50 pl m F K B abortPre callocStack ab retQ dqLog
                                                auth' s.receiving_ek s.uc.hdr esVec.toList ct1Vec.toList secret s.uc.epoch
                                                hhdr_len esVec.2 ct1Vec.2 hsec_len enc0 enc1 chunk henc hnc
                                                ct1Buf1 ct1Buf2 infoPtr ssPtr hdrPtr esPtr sretPtr x23 hdrCap
                                                hct1_nz (by simpa [BitVec.zeroExtend] using hct1_bd)
                                                hct12_nz (by simpa [BitVec.zeroExtend] using hct12_bd)
                                                hinfo_nz hss_nz hhdrVec.2
                                                hes_nz (by simpa [BitVec.zeroExtend] using hes_bd)
                                                (pa6 - mallocPhysCost 960) (sa6 - mallocSlotsCost 960)
                                                hpa_b29 hsa_b29 hab_al hab_bnd _ fun pa' sa' esCap esPtr' hpa' hsa' => ?_)
                                            have hpa'_le : pa - headerReceivedArmPhys B ≤ pa' :=
                                              hr_bud_final (a1 := mallocPhysCost 2080) (a2 := mallocPhysCost 32) (a3 := mallocPhysCost 960)
                                                (a4 := mallocPhysCost 41) (a5 := B.hkdfToVecPhys) (a6 := B.authUpdatePhys)
                                                (a7 := mallocPhysCost 960) (a8 := B.encodeBytesPhys 960) (a9 := B.nextChunkPhys) hpa5 hpa6 hpa'
                                            have hsa'_le : sa - headerReceivedArmSlots B ≤ sa' :=
                                              hr_bud_final (a1 := mallocSlotsCost 2080) (a2 := mallocSlotsCost 32) (a3 := mallocSlotsCost 960)
                                                (a4 := mallocSlotsCost 41) (a5 := B.hkdfToVecSlots) (a6 := B.authUpdateSlots)
                                                (a7 := mallocSlotsCost 960) (a8 := B.encodeBytesSlots 960) (a9 := B.nextChunkSlots) hsa5 hsa6 hsa'
                                            ir_alloca_reclaim (ab 0 + 0x950#64), (0x1f20 - 0x950)
                                            exact VDec.IR.IRReaches.conseq (by simp only [List.length_replicate]; sep_perm)
                                              (hk pa' sa' esCap esPtr' hpa'_le hsa'_le)
                                        · exact ⟨pa6, sa6, rfl⟩
                                        · exact ⟨by decide, by unfold MAX_MALLOC_REQ; decide, by decide, by decide, hpa7_ok, hsa7_ok⟩
                                      · rfl
                                    · exact ⟨ab 0 + 0x1060#64, secPtr, .full, s.uc.auth, s.uc.epoch, secret, pa5, sa5,
                                        hauth_rk, hsec_len, rfl⟩
                                    · exact ⟨rfl, rfl, rfl, rfl, hab_1060_al, hab_1060_48,
                                        by have h1 := hsecVec.2.2.2.2; have h2 := hsecVec.2.1; dsimp only [secret] at hsec_len ⊢; pm_omega,
                                        by rw [hauth_rk, hsec_len]; unfold MAX_MALLOC_REQ; decide, hpa_au, hsa_au⟩
                                  · exact ⟨pl.atomAddr cst32_off0Atom.id, ssPtr, infoPtr, ab 0 + 0x1d70#64,
                                      dqZ32, .full, .full, List.replicate 32 0#8, ssVec.toList, info, 32, pa4, sa4,
                                      by decide, rfl⟩
                                  · exact ⟨rfl, rfl, rfl, by rw [List.Vector.toList_length]; rfl, rfl, by rw [hinfo_len]; rfl, rfl, rfl,
                                      by simpa using hz32_bd, by rw [List.Vector.toList_length]; simpa [BitVec.zeroExtend] using hss_bd,
                                      by rw [hinfo_len]; simpa [BitVec.zeroExtend] using hinfo_bd,
                                      hab_1d70_al, hab_1d70_24, by decide, by unfold MAX_MALLOC_REQ; decide, hpa_hk, hsa_hk⟩
                              · exact ⟨pa3, sa3, rfl⟩
                              · exact ⟨by decide, by unfold MAX_MALLOC_REQ; decide, by decide, by decide, hpa4_ok, hsa4_ok⟩
                            · rfl
                          · exact ⟨.full, ct1Vec.toList, rfl⟩
                          · exact ⟨by rw [List.Vector.toList_length]; rfl, by simpa [BitVec.zeroExtend] using hct1_bd, hab_1261_960⟩
                      · exact ⟨pa2, sa2, rfl⟩
                      · exact ⟨by decide, by unfold MAX_MALLOC_REQ; decide, by decide, by decide, hpa3_ok, hsa3_ok⟩
                    · rfl
                · exact ⟨hdrPtr, ab 0 + 0x1d70#64, esPtr, ssPtr, ab 0 + 0x1260#64, .full, .full, s.uc.hdr, letRand, rfl⟩
                · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hterm, by pm_omega,
                    by have := hhdrVec.2.2.2.2; have := hhdrVec.2.1; pm_omega,
                    hab_1d70_32, by simpa [BitVec.zeroExtend] using hes_bd, by simpa [BitVec.zeroExtend] using hss_bd, hab_1260_961⟩
            · exact ⟨pa - mallocPhysCost 2080, sa - mallocSlotsCost 2080, rfl⟩
            · exact ⟨by decide, by unfold CALLOC_ALLZEROP_ZERO_MAX; decide, by decide, by decide, hpa2_ok, hsa2_ok⟩
          · rfl
      · exact ⟨pa, sa, rfl⟩
      · exact ⟨by decide, by unfold CALLOC_ALLZEROP_ZERO_MAX; decide, by decide, by decide, hpa1_ok, hsa1_ok⟩
    · rfl
  · exact Or.inr ⟨dqTape, ab 0 + 0x1be0#64, nextPtr, List.replicate 32 0#8, tape, rfl⟩
  · exact ⟨rfl, by decide, by simpa [List.length_replicate] using hab_1be0_32⟩

end ArmHR

end LibsignalBinary.Proofs.Cli.SpqrSendVDecArmHR
