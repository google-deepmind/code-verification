/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean
public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunInit1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunInit2 -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.MainRunReloc
import LibsignalBinary.Proofs.Cli.MainRunReloc2
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves

/-!
# `libsignal_cli::run` `Call::Init` `read_bundle` Stages 1 & 2a (`+0x0654..+0x0c6c`, `Cli.MainRunInit3`)

Proves `run_init_to_074c_at` (`identity-key` read & `IdentityKey::decode`) and
`run_init_074c_to_0c6c_at` (`registration-id` file read) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunInit3

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent CalleeSavedPreserved Dfrac Entails Reaches ReachesAt MachineRegs regsOwn StackBelow emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsToUninit_add fdCredit fsEntries sepExists_intro sepConj_mono_left pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoGames.LibsignalSession (IdentityKey ShaCompress SignalProtocolError)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word speTagBaseWord RustVecU8Own IdentityKeyAt PublicKeyAt ResultNeg2Own)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.IoDefs (IO_CALL_PHYS IO_CALL_SLOTS)
open LibsignalBinary.Proofs.Cli.ParseDefs (pathBytes)
open LibsignalBinary.Proofs.Cli.StoresDefs (regIdFileBytes PATH_PHYS PATH_SLOTS)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_runtime_ctx reaches_forget_ptsTo reaches_merge_uninit ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn StoresState StoresOwn CliCallOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (identityKeyDecodeSpec_frameX16 identityKeyDecodeSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_storesDrop cliRunAtom)
open LibsignalBinary.Proofs.Cli.MainRunDefs (idKeyFileBytes BundleAllValidRead bundleReadFileOpt readBundleData? storesPathSpec_frameX16 storesPathSpec_frameX30 CliMainRunLeafDeps VecU8Tail rustVecU8Own_open_slice speOwn_to_any)
open LibsignalBinary.Proofs.Cli.MainRunReloc (SpeDetached6 speAnyOwn_detach6)
open LibsignalBinary.Proofs.Cli.MainRunReloc2 (word64OfBytesLE_leBytes64_append cliAddr_detach_qpair)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (pers_pair reaches_drop_ro ptsToU64_pair_eq readSlice_leBytes64_pair reaches_prep_overlap22 extract_unreadable_slices readFileBundleSpec_frameX16 readFileBundleSpec_frameX30 read_file_bundle_sym_ok)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (RunSimdSaved runSimdSaved_step RawHeapBuf rawHeapBuf_zero reaches_raw_ne_zero reaches_vecTail_to_raw)
open LibsignalBinary.Proofs.Cli.MainRunInit1 (sp_off_props hrm_to_io extract_ro_pts_bnd hrm_ro_50 hrm_ro_13 hrm_ro_65 cliAddr_reattach_stp reaches_forget_u64 reaches_forget_u32 reaches_forget_u64_2 reaches_forget_u64_3 reaches_reclaim_init_call56 liftRunSymOk reaches_enter_cliRunSub reaches_exit_cliRunSub)
open LibsignalBinary.Proofs.Cli.MainRunInit2 (mov_lsr56_tr8 lsr_w8_tr24 mov_lsr_w8_tr24 ptsTo_32_to_4u64 le128_w128_le128 le32_tr32_ze64 reachesAt_mono_post InitFrame2Gap carve_init_frame2 InitBundlePass InitErrPost pack_overlap_spe6 reaches_forget_u64_6 reaches_finish_2bf0)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl_no_veneers checkSubCodeAtom)
open LibsignalBinary.Generated.Cli (cst4_offcAtom lanon_003f00a79e91920624d59726495b7b90_13Atom lanon_003f00a79e91920624d59726495b7b90_50Atom lanon_003f00a79e91920624d59726495b7b90_65Atom)
attribute [local irreducible] CliHwStorageInv

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 storesPathSpec_frameX16 storesPathSpec_frameX30
  readFileBundleSpec_frameX16 readFileBundleSpec_frameX30 identityKeyDecodeSpec_frameX16 identityKeyDecodeSpec_frameX30
  readSlice_leBytes64_pair le128_w128_le128 le32_tr32_ze64

@[expose] def INIT_READ5_PHYS : Nat := 5 * (PATH_PHYS + IO_CALL_PHYS) + 5 * mallocPhysCost 22 + 5 * mallocPhysCost 14
@[expose] def INIT_READ5_SLOTS : Nat := 5 * (PATH_SLOTS + IO_CALL_SLOTS) + 5 * mallocSlotsCost 22 + 5 * mallocSlotsCost 14
theorem w64_pair_0 (a b : BitVec 64) : word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := word64OfBytesLE_leBytes64_append a (leBytes64 b)
theorem w64_pair_8 (a b : BitVec 64) : word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := AtomSep.Pure.word64OfBytesLE_leBytes64 b
attribute [local simp] w64_pair_0 w64_pair_8

theorem reaches_pack_spe22 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (bufPtr w4 w5 : BitVec 64) {a b : List (BitVec 8)} (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + 22 ≤ 2 ^ 64)
    (hperm : P ⊢ (ptsTo bufPtr .full a ∗ ptsTo (bufPtr + 14#64) .full b ∗ block bufPtr 22) ∗ R) (ha : a.length = 14) (hb : b.length = 8)
    (hk : Reaches onExit pc (SpeDetached6 block (speTagBaseWord + 1#64) 22#64 bufPtr 22#64 w4 w5 ∗ R) post) : Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (sepConj_mono_left R (pack_overlap_spe6 (n := 22) ha hb (by decide) (by decide) hne hbnd))) hk

@[expose] def cliRunSub090cAtom : CodeAtom :=
  { id := { unit := "__cli_run_sub", idx := 0x090c }, align := 4,
    bytes := [
      0xca#8, 0x7e#8, 0x08#8, 0x53#8, 0xe0#8, 0x03#8, 0x1b#8, 0xaa#8, 0xe1#8, 0x03#8, 0x19#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0xf9#8, 0x03#8, 0x0b#8, 0xaa#8, 0xfb#8, 0x03#8, 0x0c#8, 0xaa#8, 0xea#8, 0xdb#8, 0x19#8, 0xa9#8, 0xf6#8, 0x03#8,
      0x13#8, 0xaa#8, 0xf3#8, 0x03#8, 0x14#8, 0xaa#8, 0xf4#8, 0x03#8, 0x15#8, 0xaa#8, 0xf5#8, 0x03#8, 0x09#8, 0xaa#8, 0xe8#8, 0xdf#8, 0x1a#8, 0xa9#8, 0xf7#8, 0x03#8, 0x1c#8, 0xaa#8, 0xfc#8, 0x03#8, 0x0d#8, 0xaa#8, 0xf8#8, 0x03#8, 0x0e#8, 0xaa#8,
      0xfa#8, 0x03#8, 0x10#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xed#8, 0x03#8, 0x1c#8, 0xaa#8, 0xfc#8, 0x03#8, 0x17#8, 0xaa#8, 0xe9#8, 0x03#8, 0x15#8, 0xaa#8, 0xf5#8, 0x03#8, 0x14#8, 0xaa#8, 0xf4#8, 0x03#8, 0x13#8, 0xaa#8, 0xf3#8, 0x03#8,
      0x16#8, 0xaa#8, 0xef#8, 0xdb#8, 0x59#8, 0xa9#8, 0xec#8, 0x03#8, 0x1b#8, 0xaa#8, 0xfb#8, 0xdf#8, 0x5a#8, 0xa9#8, 0xf0#8, 0x03#8, 0x1a#8, 0xaa#8, 0xee#8, 0x03#8, 0x18#8, 0xaa#8, 0xeb#8, 0x03#8, 0x19#8, 0xaa#8, 0x9c#8, 0x08#8, 0x00#8, 0x14#8
    ],
    relocs := [{ offset := 0x040, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }] }

set_option maxRecDepth 100000 in
private theorem cliRunSub090cAtom_ok : checkSubCodeAtom cliRunAtom cliRunSub090cAtom 0x090c = true := rfl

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
      if s == "onExit" || s == "pl" || s == "ctx" || s == "F" || s == "K" || s == "m" || s == "B" || s == "R" || s == "ab" || s == "retQ" || s == "abortPre" || s == "callocStack" || s == "hk" || s == "block" || s == "heap" || s == "bs" || s == "deps" || s == "mode" || s == "dq" || s == "tailPost" || s == "curM" || s == "curF" || s == "cur" || s == "rest" || s == "rest0" || s == "bp" || s == "sp" || s == "dp" || s == "mp" || s == "bl" || s == "msgPtr" || s == "bufPtrPtr" || s == "slicePtr" || s == "dataPtr" || s == "sretPtr" || s == "srcPtr" || s == "sd" || s == "Frame" || s == "post" || s == "rb" || s == "rb0" || s == "hpl" || s == "hctx" || s == "hrt" || s == "hm" || s == "spF" || s == "storesPtr" || s == "sessPtr" || s == "msgPtr" || s == "addrPtr" || s == "nextPtr" || s == "dqTape" || s == "dqIn" || s == "dqFs" || s == "tape" || s == "entries" || s == "st" || s == "sess" || s == "msg" || s == "addr" || s == "tr" || s == "fp" || s == "abortEnv" || s == "Q" || s == "R" || s == "P" || s == "post" || s == "Frame" then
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
    let lim := min t1aSorted.size 5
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

/-! ## 1. Stage 1 (`+0x0654..+0x074c`): Unpack `Call::Init`, Read & Decode `identity-key` -/

set_option maxHeartbeats 400000 in
private theorem run_init_0710_dec_err_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv Q : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (pan : Bool) (rb0 rbD : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr idPtr : BitVec 64)
    (lCap bCap idCap : Nat) (qTail : BitVec 128) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName bundleDir lName _idBs input tape : List (BitVec 8)) (rDev : BitVec 8) (err : SignalProtocolError) (st : StoresState)
    (pa1 sa1 physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hb_le : bundleDir.length ≤ bCap) (hb63 : bCap < 2 ^ 63) (hb_ne : bPtr ≠ 0#64) (hb_bnd : bPtr.toNat + bCap ≤ 2 ^ 64)
    (hid63 : idCap < 2 ^ 63) (hstack : 8500 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ remCap)
    (hpan0 : pan = false) (hpa1 : physFloor ≤ pa1) (hsa1 : slotsFloor ≤ sa1)
    (hspD : rbD.sp = spF) (hx19D : rbD.x19 = storesPtr) (hx20D : rbD.x20 = sretPtr) (hx21D : rbD.x21 = BitVec.ofNat 64 lCap)
    (hx25D : rbD.x25 = BitVec.ofNat 64 idCap) (hx27D : rbD.x27 = idPtr) (hx28D : rbD.x28 = BitVec.ofNat 64 bundleDir.length)
    (hsimdD : RunSimdSaved rb0 rbD)
    (herr : InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap ⊢ Q) :
    Reaches onExit (pl.atomAddr cliRunAtom.id + 0x0710#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbD ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x130#64) 0x80 ∗ ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗
        ptsToUninit (spF + 0x1b4#64) 4 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗
        ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
        CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗
        ResultNeg2Own m.Block 32 IdentityKeyAt (spF + 0x4d0#64) .full (.error err) ∗
        ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
        RawHeapBuf m.Block idCap idPtr ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
        ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗
        InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail)
      (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗ Q) := by
  have v094c := hpl.hrm.no_veneers cliRunAtom.id 0x094c
  have hpl_d := hpl.storesDrop; have hctx_d := cliAllLoadedCtx_to_storesDrop hctx
  have hstk_free : 96 + m.freeStackNeed ≤ remCap := by clear * - hstack; pm_omega
  have hrbD : rbD = { rbD with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
                               x25 := BitVec.ofNat 64 idCap, x27 := idPtr, x28 := BitVec.ofNat 64 bundleDir.length } := by
    cases rbD; dsimp only at *; rw [hspD, hx19D, hx20D, hx21D, hx25D, hx27D, hx28D]
  rw [hrbD]; dsimp only [ResultNeg2Own]; sep_rw [speOwn_to_any m.Block (spF + 0x4d0#64) .full err]
  sep_rw [speAnyOwn_detach6 m.Block (spF + 0x4d0#64)]
  sym_open_inv as ⟨w0, w1, w2, w3, w4, w5, _, hw0_ne, _⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hw0_add2 : w0 + 2#64 ≠ 0#64 := by dsimp [resultOkNeg2Word] at hw0_ne; clear * - hw0_ne; fast_bv
  sym_steps to 0x0728; sym_branch hdec_ok
  · sym_steps to 0x0908
    refine reaches_forget_u64_6 (spF + 0x4d0#64) w0 w1 w2 w3 w4 w5 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_vecTail_to_raw m.Block bCap bPtr bundleDir hb_le hb_ne hb_bnd (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (spF + 0x1b0#64) (rDev.zeroExtend 32) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x1b0#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_branch hid_cbz
    · have hid0 : idCap = 0 := (ofNat64_eq_zero_iff (by pm_omega)).mp hid_cbz
      subst hid0; rw [rawHeapBuf_zero, AtomSep.emp_sepConj]
      refine reaches_merge_uninit (spF + 0x130#64) 0x80 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x0ce8; sym_step; sym_bind_regs rbE
      exact Reaches.mono_pre (by dsimp only [Nat.reduceAdd, ptsToU64, ptsToU32]; sep_perm)
        (reachesAt_mono_post herr (reaches_finish_2bf0 (abortEnv := abortEnv) m pan rb0 rbE spF sretPtr callPtr storesPtr inputPtr nextPtr
          lPtr bPtr lCap bCap qTail w0 w1 w2 w3 w4 w5 dqIn dqFs dqTape entries rName lName input tape rDev st
          physFloor slotsFloor pa1 sa1 remCap hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstk_free
          hl_le hl63 hl_ne hl_bnd hb63 hpan0 hpa1 hsa1 rfl rfl rfl rfl
          ⟨rfl, rfl, rfl, rfl, mov_lsr56_tr8 w2, rfl, mov_lsr_w8_tr24 w3, rfl, rfl, rfl, rfl⟩ hsimdD))
    · have hid_ne0 : idCap ≠ 0 := fun h0 => by subst h0; simp at hid_cbz
      have v040 := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub090cAtom.id)
        (startOff := 0x090c) hpl.hrm.no_veneers cliRunSub090cAtom.id 0x040
      refine reaches_raw_ne_zero m.Block idPtr hid_ne0 (by sep_frame; exact Entails.rfl) fun _ => ?_
      rw [ptsToUninit_add (addr := spF + 0x130#64) (m := 0x68) (n := 0x18) (by decide), ptsToUninit_add (addr := (spF + 0x130#64) + 0x68#64) (m := 16) (n := 8) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_merge_uninit (spF + 0x1a8#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_enter_cliRunSub cliRunSub090cAtom 0x090c 0x000 cliRunSub090cAtom_ok rfl (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x040
      sym_call (liftRunSymOk cliRunSub090cAtom 0x090c (dealloc_no_refund_in_runtime_ctx m idPtr idCap pa1 sa1 hpl_d hrt hm))
      have hcsF := ‹CalleeSavedPreserved _ _›; sym_steps to 0x074; sym_step
      refine reaches_exit_cliRunSub cliRunSub090cAtom 0x090c 0x22e4 0x2bf0#64 rfl (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo (spF + 0x198#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_; refine reaches_forget_ptsTo (spF + 0x1a8#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
      refine reaches_merge_uninit (spF + 0x130#64) 0x68 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x130#64) 0x78 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbE
      exact Reaches.mono_pre (by dsimp only [Nat.reduceAdd, ptsToU64, ptsToU32]; sep_perm)
        (reachesAt_mono_post herr (reaches_finish_2bf0 (abortEnv := abortEnv) m pan rb0 rbE spF sretPtr callPtr storesPtr inputPtr nextPtr
          lPtr bPtr lCap bCap qTail w0 w1 w2 w3 w4 w5 dqIn dqFs dqTape entries rName lName input tape rDev st
          physFloor slotsFloor pa1 sa1 remCap hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstk_free
          hl_le hl63 hl_ne hl_bnd hb63 hpan0 hpa1 hsa1 rfl rfl rfl rfl
          ⟨rfl, rfl, by simp [rbE], by simp [rbE], mov_lsr56_tr8 w2, by simp [rbE],
           by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [rbE, hi, show i < 64 by pm_omega, show 8 + i < 32 by pm_omega, show 8 + i < 64 by pm_omega],
           rfl, rfl, rfl, rfl⟩ (runSimdSaved_step hcsF hsimdD)))
  · exfalso; exact hw0_add2 (bne_eq_false_iff_eq.mp hdec_ok)

set_option maxHeartbeats 400000 in
private theorem run_init_06f4_to_074c_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv abortPre Q : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (F : ShaCompress) (K : MlKem) (ops : CliProtocolModelOps)
    (ext : CliExtProtocol onExit pl ctx m F K ops abortPre) (pan : Bool) (rb0 rbP : MachineRegs)
    (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr idPtr : BitVec 64)
    (lCap bCap idCap : Nat) (qTail : BitVec 128) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName bundleDir lName idBs input tape : List (BitVec 8)) (rDev : BitVec 8) (st : StoresState)
    (paCur saCur pa1 sa1 physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hb_le : bundleDir.length ≤ bCap) (hb63 : bCap < 2 ^ 63) (hb_ne : bPtr ≠ 0#64) (hb_bnd : bPtr.toNat + bCap ≤ 2 ^ 64)
    (hid_le : idBs.length ≤ idCap) (hid63 : idCap < 2 ^ 63) (hid_ne : idPtr ≠ 0#64) (hid_bnd : idPtr.toNat + idCap ≤ 2 ^ 64)
    (hstack : 8500 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ remCap)
    (hb_panic : readBundleData? entries bundleDir rDev = none → pan = false)
    (hidRead : bundleReadFileOpt entries bundleDir idKeyFileBytes = some idBs)
    (hpa_fl : physFloor ≤ paCur - (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22))
    (hsa_fl : slotsFloor ≤ saCur - (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22))
    (hpa1 : paCur - PATH_PHYS - IO_CALL_PHYS ≤ pa1) (hsa1 : saCur - PATH_SLOTS - IO_CALL_SLOTS ≤ sa1)
    (hspP : rbP.sp = spF) (hx19P : rbP.x19 = storesPtr) (hx20P : rbP.x20 = sretPtr) (hx21P : rbP.x21 = BitVec.ofNat 64 lCap)
    (hx22P : rbP.x22 = BitVec.ofNat 64 idBs.length) (hx23P : rbP.x23 = BitVec.ofNat 64 idCap)
    (hx24P : rbP.x24 = BitVec.ofNat 64 bCap) (hx25P : rbP.x25 = BitVec.ofNat 64 idCap)
    (hx27P : rbP.x27 = idPtr) (hx28P : rbP.x28 = BitVec.ofNat 64 bundleDir.length) (hsimdP : RunSimdSaved rb0 rbP)
    (herr : pan = false → InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap ⊢ Q)
    (hok : ∀ (bCap : Nat) (bPtr : BitVec 64) (idBs : List (BitVec 8)) (ik : IdentityKey) (pa1 sa1 : Nat) (rb1 : MachineRegs),
      bundleReadFileOpt entries bundleDir idKeyFileBytes = some idBs → decodeIdentityKey idBs = .ok ik →
      bundleDir.length ≤ bCap → bCap < 2 ^ 63 → bPtr ≠ 0#64 → bPtr.toNat + bCap ≤ 2 ^ 64 →
      paCur - (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22) ≤ pa1 →
      saCur - (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22) ≤ sa1 →
      rb1.sp = spF → rb1.x19 = storesPtr → rb1.x20 = sretPtr → rb1.x21 = BitVec.ofNat 64 lCap →
      rb1.x22 = word64OfBytesLE ik.publicKey.bytes.toList 16 → rb1.x28 = BitVec.ofNat 64 bundleDir.length →
      RunSimdSaved rb0 rb1 →
      ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x074c#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
        (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
          ptsToUninit (spF + 0x130#64) 0x50 ∗ ptsToU64 (spF + 0x180#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
          ptsToUninit (spF + 0x188#64) 8 ∗ ptsToU64 (spF + 0x190#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
          ptsToUninit (spF + 0x198#64) 16 ∗ ptsToU64 (spF + 0x1a8#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (spF + 0x1b4#64) 4 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗
          ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
          CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗ ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗
          ptsToUninit (spF + 0x23b0#64) 48 ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
          ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗ ptsToUninit sretPtr 344 ∗
          StoresOwn pl m.Block storesPtr .full st ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗
          InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail) Q) :
    Reaches onExit (pl.atomAddr cliRunAtom.id + 0x06f4#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbP ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x130#64) 0x80 ∗ ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗
        ptsToUninit (spF + 0x1b4#64) 4 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToUninit (spF + 0x1c0#64) 8 ∗
        ptsToU64 (spF + 0x1c8#64) .full bPtr ∗ CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗
        ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
        ptsTo idPtr .full idBs ∗ VecU8Tail m.Block idCap idPtr .full idBs ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗ ptsToUninit sretPtr 344 ∗
        StoresOwn pl m.Block storesPtr .full st ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗
        InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail)
      (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗ Q) := by
  rcases sp_off_props 0x4d0 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨_, _, h4d0_bnd⟩
  have v070c := hpl.hrm.no_veneers cliRunAtom.id 0x070c; have v0748 := hpl.hrm.no_veneers cliRunAtom.id 0x0748
  have v094c := hpl.hrm.no_veneers cliRunAtom.id 0x094c
  have hpl_d := hpl.storesDrop; have hctx_d := cliAllLoadedCtx_to_storesDrop hctx
  have hstk_free : 96 + m.freeStackNeed ≤ remCap := by clear * - hstack; pm_omega
  have hrbP : rbP = { rbP with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
                               x22 := BitVec.ofNat 64 idBs.length, x23 := BitVec.ofNat 64 idCap,
                               x24 := BitVec.ofNat 64 bCap, x25 := BitVec.ofNat 64 idCap,
                               x27 := idPtr, x28 := BitVec.ofNat 64 bundleDir.length } := by
    cases rbP; dsimp only at *; rw [hspP, hx19P, hx20P, hx21P, hx22P, hx23P, hx24P, hx25P, hx27P, hx28P]
  have hid_ne_neg1 : BitVec.ofNat 64 idCap + 1#64 ≠ 0#64 := by clear * - hid63; fast_bv
  rw [hrbP]; sym_steps to 0x06fc; sym_branch hcmn2
  · exfalso; exact hid_ne_neg1 (beq_iff_eq.mp hcmn2)
  · sym_steps to 0x070c
    sym_call (ext.identity_key_decode_ok (spF + 0x4d0#64) idPtr .full idBs)
    have hcsD := ‹CalleeSavedPreserved _ _›; have hsimdD := runSimdSaved_step hcsD hsimdP
    refine reaches_vecTail_to_raw m.Block idCap idPtr idBs hid_le hid_ne hid_bnd (by sep_frame; exact Entails.rfl) ?_
    cases hidDec : decodeIdentityKey idBs with
    | error err =>
      have hpan0 : pan = false := hb_panic (by simp [readBundleData?, hidRead, hidDec, Except.toOption])
      sym_bind_regs rbD
      refine Reaches.mono_pre ?_
        (run_init_0710_dec_err_at (abortEnv := abortEnv) m pan rb0 rbD spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr idPtr
          lCap bCap idCap qTail dqIn dqFs dqTape entries rName bundleDir lName idBs input tape rDev err st
          pa1 sa1 physFloor slotsFloor remCap hpl hctx hrt hm hsp_al hsp_bnd hsret
          hl_le hl63 hl_ne hl_bnd hb_le hb63 hb_ne hb_bnd hid63 hstack hpan0 (by pm_omega) (by pm_omega)
          rfl rfl rfl rfl rfl rfl rfl hsimdD (herr hpan0))
      dsimp only [ptsToU64, ptsToU32]; sep_perm
    | ok ik =>
      dsimp only [ResultNeg2Own, IdentityKeyAt, PublicKeyAt]; sym_open_inv as ⟨padIk8, _, _, hpadIk8⟩
      sep_rw [Entails.of_eq (ptsTo_32_to_4u64 (spF + 0x4d8#64) ik.publicKey.bytes.toList_length)]
      rw [ptsToUninit_add (addr := spF + 0x130#64) (m := 0x50) (n := 0x30) (by decide), ptsToUninit_add (addr := (spF + 0x130#64) + 0x50#64) (m := 8) (n := 0x28) (by decide),
          ptsToUninit_add (addr := ((spF + 0x130#64) + 0x50#64) + 8#64) (m := 8) (n := 0x20) (by decide), ptsToUninit_add (addr := (((spF + 0x130#64) + 0x50#64) + 8#64) + 8#64) (m := 8) (n := 0x18) (by decide),
          ptsToUninit_add (addr := ((((spF + 0x130#64) + 0x50#64) + 8#64) + 8#64) + 8#64) (m := 16) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0728; sym_branch _hdec_err; sym_steps to 0x0738
      refine reaches_forget_u64_3 (spF + 0x4d0#64) resultOkNeg2Word (word64OfBytesLE ik.publicKey.bytes.toList 0) (word64OfBytesLE ik.publicKey.bytes.toList 8) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64_2 (spF + 0x4e8#64) (word64OfBytesLE ik.publicKey.bytes.toList 16) (word64OfBytesLE ik.publicKey.bytes.toList 24) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo (spF + 0x4f8#64) 8 (by sep_frame; exact Entails.rfl) hpadIk8 ?_
      refine reaches_merge_uninit (spF + 0x4e8#64) 16 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x4d0#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_branch hid_cbz
      · have hid0 : idCap = 0 := (ofNat64_eq_zero_iff (by pm_omega)).mp hid_cbz
        subst hid0; rw [rawHeapBuf_zero, AtomSep.emp_sepConj]; sym_bind_regs rb1
        exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_perm) (hok bCap bPtr idBs ik pa1 sa1 rb1 hidRead hidDec hb_le hb63 hb_ne hb_bnd (by pm_omega) (by pm_omega) rfl rfl rfl rfl rfl rfl hsimdD)
      · have hid_ne0 : idCap ≠ 0 := fun h0 => by subst h0; simp at hid_cbz
        refine reaches_raw_ne_zero m.Block idPtr hid_ne0 (by sep_frame; exact Entails.rfl) fun _ => ?_
        sym_steps to 0x0748; sym_call (dealloc_no_refund_in_runtime_ctx m idPtr idCap pa1 sa1 hpl_d hrt hm)
        have hcsF := ‹CalleeSavedPreserved _ _›; sym_bind_regs rb1
        exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_perm) (hok bCap bPtr idBs ik pa1 sa1 rb1 hidRead hidDec hb_le hb63 hb_ne hb_bnd (by pm_omega) (by pm_omega) rfl rfl rfl rfl rfl rfl (runSimdSaved_step hcsF hsimdD))

set_option maxHeartbeats 400000 in
private def fastRelaxableAdrpAdd (relocs : List AtomSep.ObjLink.RelocSite) (off : Nat)
    (w0 w1 : BitVec 32) : Option (BitVec 32 × AtomSep.ObjLink.RelocSite) :=
  match AtomSep.ObjLink.relocSiteAt relocs off with
  | none => none
  | some r1 =>
    if r1.kind != .adrpHi21 then none
    else match AtomSep.ObjLink.relocSiteAt relocs (off + 4) with
      | none => none
      | some r2 =>
        let rd := w0 &&& 0x1f#32
        if r2.kind == .addLo12 && r1.target == r2.target && r1.addend == r2.addend &&
           AtomSep.ObjLink.isAdrpWord w0 && AtomSep.ObjLink.isAdrpWord (0x90000000#32 ||| rd) &&
           AtomSep.ObjLink.isAddImm64Word w1 && rd == (w1 &&& 0x1f#32) &&
           rd == ((w1 >>> 5) &&& 0x1f#32) && rd != 0x1f#32 then some (rd, r1) else none

private theorem relaxableAdrpAddAt_of_wtree {atom : CodeAtom} {tree : AtomSep.ObjLink.CodeWordTree}
    {nWords off : Nat} {w0 w1 : BitVec 32} {res : Option (BitVec 32 × AtomSep.ObjLink.RelocSite)}
    (hvalid : tree.Valid atom nWords = true)
    (hoff0 : off % 4 = 0 := by decide) (hoff1 : (off + 4) % 4 = 0 := by decide)
    (hw0 : tree.lookupRaw (off / 4) = some w0 := by rfl)
    (hw1 : tree.lookupRaw ((off + 4) / 4) = some w1 := by rfl)
    (hres : fastRelaxableAdrpAdd atom.relocs off w0 w1 = res := by rfl) :
    AtomSep.ObjLink.relaxableAdrpAddAt atom off = res := by
  have hl0 := AtomSep.ObjLink.CodeWordTree.word32OfBytesLE_of_lookupRaw hvalid hoff0 hw0
  have hl1 := AtomSep.ObjLink.CodeWordTree.word32OfBytesLE_of_lookupRaw hvalid hoff1 hw1
  unfold AtomSep.ObjLink.relaxableAdrpAddAt fastRelaxableAdrpAdd at *
  rw [hl0, hl1]; exact hres

private theorem step_cliRun_adrpAdd {onExit : ProcessOutcome → Prop} {P R : SepProp}
    {pl : LinkPlacement} (off : Nat) {w0 w1 rdBits : BitVec 32} {r1 : AtomSep.ObjLink.RelocSite} {rd : BitVec 5}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hpull : P ⊢ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ R)
    (hoff0 : off % 4 = 0 := by decide) (hoff1 : (off + 4) % 4 = 0 := by decide)
    (hw0 : LibsignalBinary.Proofs.Cli.HrmSpecs.cliRunAtom_wtree.lookupRaw (off / 4) = some w0 := by rfl)
    (hw1 : LibsignalBinary.Proofs.Cli.HrmSpecs.cliRunAtom_wtree.lookupRaw ((off + 4) / 4) = some w1 := by rfl)
    (hres : fastRelaxableAdrpAdd cliRunAtom.relocs off w0 w1 = some (rdBits, r1) := by rfl)
    (hrd : Arm64.Reg.fromZRBits (rdBits.setWidth 5) = .gpr rd := by rfl)
    (hcont : Reaches onExit (pl.atomAddr cliRunAtom.id + BitVec.ofNat 64 (off + 8))
      (CodeAtomLoaded cliRunAtom pl ∗ regsOwn (rb.writeGpr rd (pl.resolveTarget r1.target r1.addend)) ∗ R) post) :
    Reaches onExit (pl.atomAddr cliRunAtom.id + BitVec.ofNat 64 off) P post :=
  Reaches.mono_pre hpull
    (AtomSep.ObjLink.step_atom_adrpAdd Entails.rfl
      (relaxableAdrpAddAt_of_wtree LibsignalBinary.Proofs.Cli.HrmSpecs.cliRunAtom_wtree_ok hoff0 hoff1 hw0 hw1 hres)
      (by decide)
      (by rw [hrd, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hcont))

local macro "sym_cliRun_adrpAdd" off:term : tactic =>
  `(tactic| (
    refine step_cliRun_adrpAdd $off (by sep_frame; exact Entails.rfl) (by decide) (by decide) rfl rfl rfl rfl ?_
    simp only [BitVec.reduceAnd, BitVec.reduceSetWidth]
    first
    | rw [AtomSep.writeGpr_0] | rw [AtomSep.writeGpr_1] | rw [AtomSep.writeGpr_2]
    | rw [AtomSep.writeGpr_3] | rw [AtomSep.writeGpr_4] | rw [AtomSep.writeGpr_5]
    | rw [AtomSep.writeGpr_6] | rw [AtomSep.writeGpr_7] | rw [AtomSep.writeGpr_8]
    | rw [AtomSep.writeGpr_9] | rw [AtomSep.writeGpr_10] | rw [AtomSep.writeGpr_11]
    | rw [AtomSep.writeGpr_12] | rw [AtomSep.writeGpr_13] | rw [AtomSep.writeGpr_14]
    | rw [AtomSep.writeGpr_15] | rw [AtomSep.writeGpr_16] | rw [AtomSep.writeGpr_17]
    | rw [AtomSep.writeGpr_18] | rw [AtomSep.writeGpr_19] | rw [AtomSep.writeGpr_20]
    | rw [AtomSep.writeGpr_21] | rw [AtomSep.writeGpr_22] | rw [AtomSep.writeGpr_23]
    | rw [AtomSep.writeGpr_24] | rw [AtomSep.writeGpr_25] | rw [AtomSep.writeGpr_26]
    | rw [AtomSep.writeGpr_27] | rw [AtomSep.writeGpr_28] | rw [AtomSep.writeGpr_29]
    | rw [AtomSep.writeGpr_30]
    simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase,
      BitVec.reduceOfInt, BitVec.add_zero]))

private theorem run_init_06bc_id_err_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv Q : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (pan : Bool) (rb0 rbR : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr pPtr : BitVec 64)
    (lCap bCap pCap : Nat) (qTail : BitVec 128) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName bundleDir lName input tape : List (BitVec 8)) (rDev : BitVec 8) (st : StoresState)
    (paR saR physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hb_le : bundleDir.length ≤ bCap) (hb63 : bCap < 2 ^ 63) (hb_ne : bPtr ≠ 0#64) (hb_bnd : bPtr.toNat + bCap ≤ 2 ^ 64)
    (hp63 : pCap < 2 ^ 63) (hstack : 8500 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ remCap)
    (hpan0 : pan = false) (hpa_in : mallocPhysCost 22 ≤ paR) (hsa_in : mallocSlotsCost 22 ≤ saR)
    (hpa_fl : physFloor ≤ paR - mallocPhysCost 22) (hsa_fl : slotsFloor ≤ saR - mallocSlotsCost 22)
    (hspR : rbR.sp = spF) (hx19R : rbR.x19 = storesPtr) (hx20R : rbR.x20 = sretPtr)
    (hx21R : rbR.x21 = BitVec.ofNat 64 lCap) (hx24R : rbR.x24 = BitVec.ofNat 64 bCap) (hx26R : rbR.x26 = pPtr)
    (hsimdR : RunSimdSaved rb0 rbR)
    (herr : InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap ⊢ Q) :
    Reaches onExit (pl.atomAddr cliRunAtom.id + 0x06bc#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbR ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x130#64) 0x80 ∗ ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗
        ptsToUninit (spF + 0x1b4#64) 4 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗
        ptsToUninit (spF + 0x1c0#64) 8 ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
        CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗ ptsToUninit (spF + 0x4d0#64) 48 ∗
        ptsToU64 (spF + 0x1750#64) .full (BitVec.ofNat 64 pCap) ∗ ptsToU64 (spF + 0x1758#64) .full pPtr ∗
        ptsToU64 (spF + 0x1760#64) .full (BitVec.ofNat 64 (pathBytes bundleDir idKeyFileBytes).length) ∗
        ptsToUninit (spF + 0x1768#64) 24 ∗ ptsToU64 (spF + 0x23b0#64) .full (-1#64) ∗
        ptsToUninit (spF + 0x23b8#64) 16 ∗ ptsToUninit (spF + 0x23c8#64) 24 ∗
        RawHeapBuf m.Block pCap pPtr ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
        ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap paR saR ∗
        InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail)
      (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗ Q) := by
  have v06ec := hpl.hrm.no_veneers cliRunAtom.id 0x06ec; have v0878 := hpl.hrm.no_veneers cliRunAtom.id 0x0878
  have v0884 := hpl.hrm.no_veneers cliRunAtom.id 0x0884
  have hpl_d := hpl.storesDrop; have hctx_d := cliAllLoadedCtx_to_storesDrop hctx
  have hstk_free : 96 + m.freeStackNeed ≤ remCap := by clear * - hstack; pm_omega
  have hrbR : rbR = { rbR with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap, x24 := BitVec.ofNat 64 bCap, x26 := pPtr } := by
    cases rbR; dsimp only at *; rw [hspR, hx19R, hx20R, hx21R, hx24R, hx26R]
  rw [hrbR]; sym_steps to 0x06c4; sym_branch _hcmn; sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt)
  have hcs3 := ‹CalleeSavedPreserved _ _›; sym_steps to 0x0884
  have hpure_a22 : 1 ≤ (22#64 : BitVec 64).toNat ∧ (22#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
      (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (22#64 : BitVec 64).toNat ∧
      mallocPhysCost (22#64 : BitVec 64).toNat ≤ paR ∧ mallocSlotsCost (22#64 : BitVec 64).toNat ≤ saR :=
    ⟨by decide, by decide, by decide, by decide, hpa_in, hsa_in⟩
  sym_call (rust_alloc_in_runtime_ctx m paR saR hpl.hrm.runtime hrt hm)
  have hcs4 := ‹CalleeSavedPreserved _ _›; have hsimd4 := runSimdSaved_step hcs4 (runSimdSaved_step hcs3 hsimdR)
  sym_open_inv as ⟨hbuf_ne, _, _, hbuf_bnd⟩
  rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 22#64)).toNat = 22 from rfl] at hbuf_bnd ⊢
  sym_bind_regs rbAlloc; have hbuf_eq : rb_ret.x0 = rbAlloc.x0 := rfl; rw [hbuf_eq] at hbuf_ne hbuf_bnd ⊢
  sym_branch hoom
  · exfalso; exact hbuf_ne (beq_iff_eq.mp hoom)
  · have hro65 := Entails.trans (hrm_ro_65 hctx) (extract_unreadable_slices pl)
    refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _) (sepConj_mono_left _ (pers_pair Entails.rfl hro65))) ?_
    rw [ptsToUninit_add (addr := rbAlloc.x0) (m := 16) (n := 6) (by decide)]
    sym_steps to 0x088c; sym_cliRun_adrpAdd 0x088c; sym_steps to 0x08b0
    refine reaches_prep_overlap22 rbAlloc.x0 hbuf_bnd (by sep_frame; exact Entails.rfl) rfl ?_; sym_steps to 0x08b8
    refine reaches_drop_ro (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id) .discarded _ ∗
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id + 14#64) .discarded _) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_pack_spe22 m.Block rbAlloc.x0 (pl.atomAddr cst4_offcAtom.id) 4#64 hbuf_ne hbuf_bnd (by sep_frame; exact Entails.rfl) (by simp) rfl ?_
    refine reaches_vecTail_to_raw m.Block bCap bPtr bundleDir hb_le hb_ne hb_bnd (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (spF + 0x1b0#64) (rDev.zeroExtend 32) (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x1b0#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x130#64) 0x80 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x23b0#64) (-1#64) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x23b0#64) 8 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x23b0#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    have h_at_06f4 : ∀ (rbQ : MachineRegs),
        rbQ.sp = spF → rbQ.x12 = speTagBaseWord + 1#64 → rbQ.x19 = storesPtr → rbQ.x20 = sretPtr →
        rbQ.x21 = BitVec.ofNat 64 lCap → rbQ.x22 = 22#64 → rbQ.x23 = -1#64 →
        rbQ.x24 = BitVec.ofNat 64 bCap → rbQ.x25 = 22#64 → rbQ.x27 = rbAlloc.x0 → RunSimdSaved rb0 rbQ →
        Reaches onExit (pl.atomAddr cliRunAtom.id + 0x06f4#64)
          (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbQ ∗ StackBelow spF remCap ∗
            ptsToUninit (spF + 0x130#64) 0x88 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗
            ptsToUninit (spF + 0x1c0#64) 8 ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
            CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗ ptsToUninit (spF + 0x4d0#64) 48 ∗
            ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
            SpeDetached6 m.Block (speTagBaseWord + 1#64) 22#64 rbAlloc.x0 22#64 (pl.atomAddr cst4_offcAtom.id) 4#64 ∗
            ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗ RawHeapBuf m.Block bCap bPtr ∗
            ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ openatCap ∗ fsEntries dqFs entries ∗
            m.Heap (paR - mallocPhysCost 22) (saR - mallocSlotsCost 22) ∗
            InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail)
          (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗ Q) := by
      intro rbQ hspQ hx12Q hx19Q hx20Q hx21Q hx22Q hx23Q hx24Q hx25Q hx27Q hsimdQ
      have hrbQ : rbQ = { rbQ with sp := spF, x12 := speTagBaseWord + 1#64, x19 := storesPtr, x20 := sretPtr,
                                   x21 := BitVec.ofNat 64 lCap, x22 := 22#64, x23 := -1#64,
                                   x24 := BitVec.ofNat 64 bCap, x25 := 22#64, x27 := rbAlloc.x0 } := by
        cases rbQ; dsimp only at *; rw [hspQ, hx12Q, hx19Q, hx20Q, hx21Q, hx22Q, hx23Q, hx24Q, hx25Q, hx27Q]
      rw [hrbQ]; sym_steps to 0x06fc; sym_branch _hcmn2; sym_steps to 0x08d4; sym_cliRun_adrpAdd 0x08d4; sym_steps to 0x08ec; sym_step; sym_bind_regs rbE
      exact Reaches.mono_pre (by dsimp only [Nat.reduceAdd, ptsToU64, ptsToU32]; sep_perm)
        (reachesAt_mono_post herr (reaches_finish_2bf0 (abortEnv := abortEnv) m pan rb0 rbE spF sretPtr callPtr storesPtr inputPtr nextPtr
          lPtr bPtr lCap bCap qTail (speTagBaseWord + 1#64) 22#64 rbAlloc.x0 22#64 (pl.atomAddr cst4_offcAtom.id) 4#64
          dqIn dqFs dqTape entries rName lName input tape rDev st physFloor slotsFloor (paR - mallocPhysCost 22) (saR - mallocSlotsCost 22) remCap
          hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstk_free hl_le hl63 hl_ne hl_bnd hb63 hpan0 hpa_fl hsa_fl rfl rfl rfl rfl
          ⟨rfl, rfl, rfl, rfl, mov_lsr56_tr8 rbAlloc.x0, rfl, rfl, rfl, rfl, rfl, rfl⟩ hsimdQ))
    sym_branch hp_nz
    · have hp_ne0 : pCap ≠ 0 := fun h0 => by subst h0; simp at hp_nz
      refine reaches_raw_ne_zero m.Block pPtr hp_ne0 (by sep_frame; exact Entails.rfl) fun _ => ?_
      sym_steps to 0x06ec; sym_call (dealloc_no_refund_in_runtime_ctx m pPtr pCap (paR - mallocPhysCost 22) (saR - mallocSlotsCost 22) hpl_d hrt hm)
      have hcs5 := ‹CalleeSavedPreserved _ _›; sym_step
      refine reaches_forget_u64_3 (spF + 0x1750#64) (BitVec.ofNat 64 pCap) pPtr (BitVec.ofNat 64 (pathBytes bundleDir idKeyFileBytes).length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x1750#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbQ
      exact Reaches.mono_pre (by dsimp only [Nat.reduceAdd]; sep_perm) (h_at_06f4 rbQ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (runSimdSaved_step hcs5 hsimd4))
    · have hp0 : pCap = 0 := (ofNat64_eq_zero_iff (by pm_omega)).mp (by simpa using hp_nz)
      subst hp0; rw [rawHeapBuf_zero, AtomSep.emp_sepConj]; sym_step
      refine reaches_forget_u64_3 (spF + 0x1750#64) 0#64 pPtr (BitVec.ofNat 64 (pathBytes bundleDir idKeyFileBytes).length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x1750#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbQ
      exact Reaches.mono_pre (by dsimp only [Nat.reduceAdd]; sep_perm) (h_at_06f4 rbQ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd4)

set_option maxHeartbeats 400000 in
theorem run_init_to_074c_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv abortPre Q : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (F : ShaCompress) (K : MlKem) (ops : CliProtocolModelOps)
    (ext : CliExtProtocol onExit pl ctx m F K ops abortPre) (deps : CliMainRunLeafDeps onExit pl ctx m)
    (pan : Bool) (rb0 rb : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr : BitVec 64)
    (lCap : Nat) (qTail : BitVec 128) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName bundleDir lName input tape : List (BitVec 8)) (rDev : BitVec 8) (st : StoresState)
    (paCur saCur physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hstack : 8500 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ remCap)
    (hbv : BundleAllValidRead entries bundleDir) (hb_panic : readBundleData? entries bundleDir rDev = none → pan = false)
    (hpa_in : PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22 ≤ paCur) (hsa_in : PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22 ≤ saCur)
    (hpa_fl : physFloor ≤ paCur - (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22)) (hsa_fl : slotsFloor ≤ saCur - (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22))
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx25 : rb.x25 = callPtr) (hx28 : rb.x28 = lPtr) (hsimd : RunSimdSaved rb0 rb)
    (herr : pan = false → InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap ⊢ Q)
    (hok : ∀ (bCap : Nat) (bPtr : BitVec 64) (idBs : List (BitVec 8)) (ik : IdentityKey) (pa1 sa1 : Nat) (rb1 : MachineRegs),
      bundleReadFileOpt entries bundleDir idKeyFileBytes = some idBs → decodeIdentityKey idBs = .ok ik →
      bundleDir.length ≤ bCap → bCap < 2 ^ 63 → bPtr ≠ 0#64 → bPtr.toNat + bCap ≤ 2 ^ 64 →
      paCur - (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22) ≤ pa1 → saCur - (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22) ≤ sa1 →
      rb1.sp = spF → rb1.x19 = storesPtr → rb1.x20 = sretPtr → rb1.x21 = BitVec.ofNat 64 lCap →
      rb1.x22 = word64OfBytesLE ik.publicKey.bytes.toList 16 → rb1.x28 = BitVec.ofNat 64 bundleDir.length → RunSimdSaved rb0 rb1 →
      ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x074c#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
        (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
          ptsToUninit (spF + 0x130#64) 0x50 ∗ ptsToU64 (spF + 0x180#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
          ptsToUninit (spF + 0x188#64) 8 ∗ ptsToU64 (spF + 0x190#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
          ptsToUninit (spF + 0x198#64) 16 ∗ ptsToU64 (spF + 0x1a8#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (spF + 0x1b4#64) 4 ∗
          ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
          CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗
          ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
          ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
          ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
          ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗
          InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail) Q) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0654#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit spF 0x1d0 ∗ ptsToU128 (spF + 0x1d0#64) .full qTail ∗
        ptsToUninit (spF + 0x1e0#64) (10736 - 0x1e0) ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗ ptsToUninit sretPtr 344 ∗
        CliCallOwn m.Block callPtr .full (.init rName rDev bundleDir) ∗ StoresOwn pl m.Block storesPtr .full st ∗
        ptsTo inputPtr dqIn input ∗ CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap paCur saCur ∗ (if pan then abortEnv else emp)) Q := by
  rcases sp_off_props 0x2a0 32 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨_, _, h2a0_bnd⟩
  rcases sp_off_props 0x4d0 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨_, _, h4d0_bnd⟩
  rcases sp_off_props 0x1750 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨_, _, h1750_bnd⟩
  rcases sp_off_props 0x23b0 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨h23b0_nz, h23b0_al, h23b0_bnd⟩
  have v06a0 := hpl.hrm.no_veneers cliRunAtom.id 0x06a0; have v06b8 := hpl.hrm.no_veneers cliRunAtom.id 0x06b8
  have v06ec := hpl.hrm.no_veneers cliRunAtom.id 0x06ec; have v070c := hpl.hrm.no_veneers cliRunAtom.id 0x070c
  have v0748 := hpl.hrm.no_veneers cliRunAtom.id 0x0748; have v0878 := hpl.hrm.no_veneers cliRunAtom.id 0x0878
  have v0884 := hpl.hrm.no_veneers cliRunAtom.id 0x0884; have v094c := hpl.hrm.no_veneers cliRunAtom.id 0x094c
  have hpl_d := hpl.storesDrop; have hctx_d := cliAllLoadedCtx_to_storesDrop hctx
  have hstk_free : 96 + m.freeStackNeed ≤ remCap := by clear * - hstack; pm_omega
  rcases hbv with ⟨hbv_id, _, _, _, _⟩; have _ := hbv_id.1; unfold ReachesAt
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr,
                            x21 := BitVec.ofNat 64 lCap, x25 := callPtr, x28 := lPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx25 hx28; rw [hsp, hx19, hx20, hx21, hx25, hx28]
  rw [hrb]; dsimp only [CliCallOwn]; sym_open_inv as ⟨_⟩
  sep_rw [cliAddr_detach_qpair m.Block callPtr rName rDev]; sym_open_inv as ⟨q0, q1, _, _⟩
  sep_rw [rustVecU8Own_open_slice m.Block (callPtr + 32#64) .full bundleDir]
  sym_open_inv as ⟨bCap, bPtr, _, hb_le, hb63, hb_ne, hb_bnd, hb_len_bnd⟩
  sep_rw [carve_init_frame2 spF]
  rw [ptsToUninit_add (addr := spF + 0x1b0#64) (m := 4) (n := 4) (by decide),
      ptsToUninit_add (addr := spF + 0x1750#64) (m := 24) (n := 24) (by decide),
      ptsToUninit_add (addr := spF + 0x23b0#64) (m := 24) (n := 24) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hl_ne_neg1 : BitVec.ofNat 64 lCap + 1#64 ≠ 0#64 := by clear * - hl63; fast_bv
  sym_steps to 0x0664; sym_branch hme_eq
  · exfalso; exact hl_ne_neg1 (beq_iff_eq.mp hme_eq)
  · sym_steps to 0x0670
    refine reaches_reclaim_init_call56 callPtr q0 q1 (BitVec.ofNat 64 bCap) bPtr
      (BitVec.ofNat 64 bundleDir.length) (by sep_frame; exact Entails.rfl) ?_
    sep_rw [cliAddr_reattach_stp m.Block (dst := spF + 0x2a0#64) (name := rName) (dev := rDev) (q0 := q0) (q1 := q1) h2a0_bnd]
    dsimp only [CliAddressOwn]; sym_open_inv as ⟨padR7, hp2a0, hpadR7⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0678
    refine reaches_forget_ptsTo (spF + 0x1d0#64) 16 (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) rfl ?_
    have hcloseR : (RustVecU8Own m.Block (spF + 0x2a0#64) .full rName ∗
        ptsToU8 (spF + 0x2b8#64) .full rDev ∗ ptsTo (spF + 0x2b9#64) .full padR7) ⊢
        CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev := by
      dsimp only [CliAddressOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine Entails.trans ?_ (sepExists_intro _ padR7)
      exact pure_sepConj_intro_left ⟨hp2a0, hpadR7⟩ Entails.rfl
    sep_rw [hcloseR]
    have hro50 := extract_ro_pts_bnd (hrm_ro_50 hctx)
    change ctx ⊢ ⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id).toNat + idKeyFileBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id) .discarded idKeyFileBytes at hro50
    refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _) (sepConj_mono_left _ (pers_pair Entails.rfl hro50))) ?_
    sym_open_inv as ⟨hro50_bnd⟩; sym_steps to 0x067c; sym_cliRun_adrpAdd 0x067c; sym_steps to 0x06a0
    have hfold_pass : (ptsToUninit (spF + 0x1d0#64) 16 ∗ ptsToU128 (spF + 0x260#64) .full qTail ∗
        InitFrame2Gap spF ∗ ptsToUninit callPtr 56 ∗ ptsTo inputPtr dqIn input ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ (if pan then abortEnv else emp)) ⊢
        InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail := Entails.rfl
    sep_rw [hfold_pass]
    sym_call (deps.path_ok (spF + 0x1750#64) bPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id)
      .full .discarded bundleDir idKeyFileBytes paCur saCur)
    have hcs1 := ‹CalleeSavedPreserved _ _›
    refine reaches_drop_ro (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id) .discarded idKeyFileBytes) (by sep_frame; exact Entails.rfl) ?_
    sep_rw [rustVecU8Own_open_slice m.Block (spF + 0x1750#64) .full (pathBytes bundleDir idKeyFileBytes)]
    sym_open_inv as ⟨pCap, pPtr, _, hp_le, hp63, hp_ne, hp_bnd, hp_len_bnd⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x06b8
    sym_call (read_file_bundle_sym_ok m (spF + 0x23b0#64) pPtr dqFs .full entries bundleDir idKeyFileBytes
      (paCur - PATH_PHYS) (saCur - PATH_SLOTS) hpl.io (hrm_to_io hctx) hm)
    have hcs2 := ‹CalleeSavedPreserved _ _›
    have hsimd2 := runSimdSaved_step hcs2 (runSimdSaved_step hcs1 hsimd)
    refine reaches_vecTail_to_raw m.Block pCap pPtr (pathBytes bundleDir idKeyFileBytes) hp_le hp_ne hp_bnd (by sep_frame; exact Entails.rfl) ?_
    cases hidRead : bundleReadFileOpt entries bundleDir idKeyFileBytes with
    | none =>
      have hpan0 : pan = false := hb_panic (by simp [readBundleData?, hidRead])
      dsimp only; sym_open_inv as ⟨paR, saR, hpaR, hsaR⟩; sym_bind_regs rbR
      refine Reaches.mono_pre ?_
        (run_init_06bc_id_err_at (abortEnv := abortEnv) m pan rb0 rbR spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr pPtr
          lCap bCap pCap qTail dqIn dqFs dqTape entries rName bundleDir lName input tape rDev st
          paR saR physFloor slotsFloor remCap hpl hctx hrt hm hsp_al hsp_bnd hsret
          hl_le hl63 hl_ne hl_bnd hb_le hb63 hb_ne hb_bnd hp63 hstack hpan0 (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)
          rfl rfl rfl rfl rfl rfl hsimd2 (herr hpan0))
      dsimp only [ptsToU64, ptsToU32]; simp only [BitVec.reduceNeg]; sep_perm
    | some idBs =>
      dsimp only; sym_open_inv as ⟨idCap, idPtr, pa1, sa1, _, _, hpa1, hsa1, hid_le, hid63, hid_ne, hid_bnd⟩
      have hid_ne_neg1 : BitVec.ofNat 64 idCap + 1#64 ≠ 0#64 := by clear * - hid63; fast_bv
      sym_steps to 0x06c4; sym_branch hcmn
      · exfalso; exact hid_ne_neg1 (beq_iff_eq.mp hcmn)
      · sym_steps to 0x06dc
        refine reaches_forget_u64_3 (spF + 0x1750#64) (BitVec.ofNat 64 pCap) pPtr (BitVec.ofNat 64 (pathBytes bundleDir idKeyFileBytes).length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x1750#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u64_3 (spF + 0x23b0#64) (BitVec.ofNat 64 idCap) idPtr (BitVec.ofNat 64 idBs.length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x23b0#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        sym_branch hp_cbz
        · have hp0 : pCap = 0 := (ofNat64_eq_zero_iff (by pm_omega)).mp hp_cbz
          subst hp0; rw [rawHeapBuf_zero, AtomSep.emp_sepConj]; sym_bind_regs rbP
          exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_perm) (run_init_06f4_to_074c_at m F K ops ext pan rb0 rbP spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr idPtr lCap bCap idCap qTail dqIn dqFs dqTape entries rName bundleDir lName idBs input tape rDev st paCur saCur pa1 sa1 physFloor slotsFloor remCap hpl hctx hrt hm hsp_nz hsp_al hsp_bnd hsret hl_le hl63 hl_ne hl_bnd hb_le hb63 hb_ne hb_bnd hid_le hid63 hid_ne hid_bnd hstack hb_panic hidRead hpa_fl hsa_fl (by pm_omega) (by pm_omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd2 herr hok)
        · have hp_ne0 : pCap ≠ 0 := fun h0 => by subst h0; simp at hp_cbz
          refine reaches_raw_ne_zero m.Block pPtr hp_ne0 (by sep_frame; exact Entails.rfl) fun _ => ?_
          sym_steps to 0x06ec; sym_call (dealloc_no_refund_in_runtime_ctx m pPtr pCap pa1 sa1 hpl_d hrt hm)
          have hcsP := ‹CalleeSavedPreserved _ _›; sym_step; sym_bind_regs rbP
          exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_perm) (run_init_06f4_to_074c_at m F K ops ext pan rb0 rbP spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr idPtr lCap bCap idCap qTail dqIn dqFs dqTape entries rName bundleDir lName idBs input tape rDev st paCur saCur pa1 sa1 physFloor slotsFloor remCap hpl hctx hrt hm hsp_nz hsp_al hsp_bnd hsret hl_le hl63 hl_ne hl_bnd hb_le hb63 hb_ne hb_bnd hid_le hid63 hid_ne hid_bnd hstack hb_panic hidRead hpa_fl hsa_fl (by pm_omega) (by pm_omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (runSimdSaved_step hcsP hsimd2) herr hok)

/-! ## 2. Stage 2a (`+0x074c..+0x0c6c`): Read `registration-id` -/

set_option maxHeartbeats 400000 in
private theorem run_init_0c6c_reg_err_tail_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv Q : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pan : Bool) (rb0 rbQ : MachineRegs)
    (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr bufPtr : BitVec 64) (lCap bCap : Nat) (qTail : BitVec 128)
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry) (rName lName input tape : List (BitVec 8))
    (rDev : BitVec 8) (st : StoresState) (pa1 sa1 physFloor slotsFloor remCap : Nat)
    (hpl_d : StoresDrop1.CliStoresDropPlacement pl) (hctx_d : ctx ⊢ StoresDrop1.CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstk_free : 96 + m.freeStackNeed ≤ remCap)
    (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hb63 : bCap < 2 ^ 63) (hpan0 : pan = false) (hpa_fl : physFloor ≤ pa1) (hsa_fl : slotsFloor ≤ sa1)
    (hspQ : rbQ.sp = spF) (hx12Q : rbQ.x12 = speTagBaseWord + 1#64) (hx19Q : rbQ.x19 = storesPtr) (hx20Q : rbQ.x20 = sretPtr)
    (hx21Q : rbQ.x21 = BitVec.ofNat 64 lCap) (hx23Q : rbQ.x23 = -1#64) (hx25Q : rbQ.x25 = 22#64) (hsimdQ : RunSimdSaved rb0 rbQ)
    (herr : InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap ⊢ Q) :
    Reaches onExit (pl.atomAddr cliRunAtom.id + 0x0c6c#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbQ ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x130#64) 0x50 ∗ ptsToUninit (spF + 0x180#64) 8 ∗ ptsToUninit (spF + 0x188#64) 8 ∗
        ptsToUninit (spF + 0x190#64) 8 ∗ ptsTo (spF + 0x198#64) .full (leBytes64 22#64 ++ leBytes64 bufPtr) ∗
        ptsToUninit (spF + 0x1a8#64) 8 ∗ ptsToUninit (spF + 0x1b0#64) 4 ∗ ptsToUninit (spF + 0x1b4#64) 4 ∗
        ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗
        ptsToU64 (spF + 0x1c8#64) .full bPtr ∗ CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗
        ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
        SpeDetached6 m.Block (speTagBaseWord + 1#64) 22#64 bufPtr 22#64 (pl.atomAddr cst4_offcAtom.id) 4#64 ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗ RawHeapBuf m.Block bCap bPtr ∗
        ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ openatCap ∗ fsEntries dqFs entries ∗
        m.Heap pa1 sa1 ∗ InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail)
      (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗ Q) := by
  have hrbQ : rbQ = { rbQ with sp := spF, x12 := speTagBaseWord + 1#64, x19 := storesPtr, x20 := sretPtr,
                               x21 := BitVec.ofNat 64 lCap, x23 := -1#64, x25 := 22#64 } := by
    cases rbQ; dsimp only at *; rw [hspQ, hx12Q, hx19Q, hx20Q, hx21Q, hx23Q, hx25Q]
  rw [hrbQ]; sym_steps to 0x0c70; sym_branch _hcmn2; sym_steps to 0x0cfc; sym_cliRun_adrpAdd 0x0cfc; sym_steps to 0x0d20; sym_step
  refine reaches_forget_ptsTo (spF + 0x198#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit (spF + 0x1b0#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x1a8#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x198#64) 16 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x190#64) 8 32 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x188#64) 8 40 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x180#64) 8 48 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x130#64) 0x50 56 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rbE
  exact Reaches.mono_pre (by dsimp only [Nat.reduceAdd, ptsToU64, ptsToU32]; sep_perm)
    (reachesAt_mono_post herr (reaches_finish_2bf0 (abortEnv := abortEnv) m pan rb0 rbE spF sretPtr callPtr storesPtr inputPtr nextPtr
      lPtr bPtr lCap bCap qTail (speTagBaseWord + 1#64) 22#64 bufPtr 22#64 (pl.atomAddr cst4_offcAtom.id) 4#64
      dqIn dqFs dqTape entries rName lName input tape rDev st physFloor slotsFloor pa1 sa1 remCap
      hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstk_free hl_le hl63 hl_ne hl_bnd hb63 hpan0 hpa_fl hsa_fl rfl rfl rfl rfl
      ⟨rfl, by simp [rbE], by simp [rbE], by simp [rbE], mov_lsr56_tr8 bufPtr,
       rfl, rfl, rfl, rfl, rfl, rfl⟩ hsimdQ))

set_option maxHeartbeats 400000 in
private theorem run_init_0784_reg_err_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv Q : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (pan : Bool) (rb0 rbR : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr pPtr : BitVec 64)
    (lCap bCap pCap : Nat) (qTail : BitVec 128) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName bundleDir lName input tape : List (BitVec 8)) (rDev : BitVec 8) (ik : IdentityKey) (st : StoresState)
    (paR saR physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hb_le : bundleDir.length ≤ bCap) (hb63 : bCap < 2 ^ 63) (hb_ne : bPtr ≠ 0#64) (hb_bnd : bPtr.toNat + bCap ≤ 2 ^ 64)
    (hp63 : pCap < 2 ^ 63) (hstack : 8500 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ remCap)
    (hpan0 : pan = false) (hpa_in : mallocPhysCost 22 ≤ paR) (hsa_in : mallocSlotsCost 22 ≤ saR)
    (hpa_fl : physFloor ≤ paR - mallocPhysCost 22) (hsa_fl : slotsFloor ≤ saR - mallocSlotsCost 22)
    (hspR : rbR.sp = spF) (hx19R : rbR.x19 = storesPtr) (hx20R : rbR.x20 = sretPtr)
    (hx21R : rbR.x21 = BitVec.ofNat 64 lCap) (hx26R : rbR.x26 = bPtr) (hx27R : rbR.x27 = pPtr) (hsimdR : RunSimdSaved rb0 rbR)
    (herr : InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap ⊢ Q) :
    Reaches onExit (pl.atomAddr cliRunAtom.id + 0x0784#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbR ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x130#64) 0x50 ∗ ptsToU64 (spF + 0x180#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
        ptsToUninit (spF + 0x188#64) 8 ∗ ptsToU64 (spF + 0x190#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
        ptsToUninit (spF + 0x198#64) 16 ∗ ptsToU64 (spF + 0x1a8#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
        ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (spF + 0x1b4#64) 4 ∗
        ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗
        ptsToU64 (spF + 0x1c8#64) .full bPtr ∗ CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗
        ptsToU64 (spF + 0x4d0#64) .full (BitVec.ofNat 64 pCap) ∗ ptsToU64 (spF + 0x4d8#64) .full pPtr ∗
        ptsToU64 (spF + 0x4e0#64) .full (BitVec.ofNat 64 (pathBytes bundleDir regIdFileBytes).length) ∗
        ptsToUninit (spF + 0x4e8#64) 24 ∗ ptsToU64 (spF + 0x1750#64) .full (-1#64) ∗
        ptsToUninit (spF + 0x1758#64) 16 ∗ ptsToUninit (spF + 0x1768#64) 24 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
        RawHeapBuf m.Block pCap pPtr ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
        ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap paR saR ∗
        InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail)
      (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗ Q) := by
  have v0c14 := hpl.hrm.no_veneers cliRunAtom.id 0x0c14; have v0c20 := hpl.hrm.no_veneers cliRunAtom.id 0x0c20
  have v0c64 := hpl.hrm.no_veneers cliRunAtom.id 0x0c64
  have hpl_d := hpl.storesDrop; have hctx_d := cliAllLoadedCtx_to_storesDrop hctx
  have hstk_free : 96 + m.freeStackNeed ≤ remCap := by clear * - hstack; pm_omega
  have hrbR : rbR = { rbR with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap, x26 := bPtr, x27 := pPtr } := by
    cases rbR; dsimp only at *; rw [hspR, hx19R, hx20R, hx21R, hx26R, hx27R]
  rw [hrbR]; sym_steps to 0x078c; sym_branch _hcmn
  sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt)
  have hcs3 := ‹CalleeSavedPreserved _ _›; sym_steps to 0x0c20
  have hpure_a22 : 1 ≤ (22#64 : BitVec 64).toNat ∧ (22#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
      (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (22#64 : BitVec 64).toNat ∧
      mallocPhysCost (22#64 : BitVec 64).toNat ≤ paR ∧ mallocSlotsCost (22#64 : BitVec 64).toNat ≤ saR :=
    ⟨by decide, by decide, by decide, by decide, hpa_in, hsa_in⟩
  sym_call (rust_alloc_in_runtime_ctx m paR saR hpl.hrm.runtime hrt hm)
  have hcs4 := ‹CalleeSavedPreserved _ _›; have hsimd4 := runSimdSaved_step hcs4 (runSimdSaved_step hcs3 hsimdR)
  sym_open_inv as ⟨hbuf_ne, _, _, hbuf_bnd⟩
  rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 22#64)).toNat = 22 from rfl] at hbuf_bnd ⊢
  sym_bind_regs rbAlloc; have hbuf_eq : rb_ret.x0 = rbAlloc.x0 := rfl; rw [hbuf_eq] at hbuf_ne hbuf_bnd ⊢
  sym_branch hoom
  · exfalso; exact hbuf_ne (beq_iff_eq.mp hoom)
  · have hro65 := Entails.trans (hrm_ro_65 hctx) (extract_unreadable_slices pl)
    refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _) (sepConj_mono_left _ (pers_pair Entails.rfl hro65))) ?_
    rw [ptsToUninit_add (addr := rbAlloc.x0) (m := 16) (n := 6) (by decide)]
    sym_steps to 0x0c28; sym_cliRun_adrpAdd 0x0c28; sym_steps to 0x0c44
    refine reaches_prep_overlap22 rbAlloc.x0 hbuf_bnd (by sep_frame; exact Entails.rfl) rfl ?_; sym_steps to 0x0c54
    rw [show leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 22#64)) ++ leBytes64 rb_ret.x0 = leBytes64 22#64 ++ leBytes64 rbAlloc.x0 from rfl]
    refine reaches_pack_spe22 m.Block rbAlloc.x0 (pl.atomAddr cst4_offcAtom.id) 4#64 hbuf_ne hbuf_bnd (by sep_frame; exact Entails.rfl) (by simp) rfl ?_
    refine reaches_vecTail_to_raw m.Block bCap bPtr bundleDir hb_le hb_ne hb_bnd (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x180#64) (word64OfBytesLE ik.publicKey.bytes.toList 0) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x190#64) (word64OfBytesLE ik.publicKey.bytes.toList 24) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x1a8#64) (word64OfBytesLE ik.publicKey.bytes.toList 8) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 (spF + 0x1b0#64) (rDev.zeroExtend 32) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x1750#64) (-1#64) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x1750#64) 8 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x1750#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64_3 (spF + 0x4d0#64) (BitVec.ofNat 64 pCap) pPtr (BitVec.ofNat 64 (pathBytes bundleDir regIdFileBytes).length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x4d0#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_branch hp_cbz
    · have hp0 : pCap = 0 := (ofNat64_eq_zero_iff (by pm_omega)).mp hp_cbz
      subst hp0; rw [rawHeapBuf_zero, AtomSep.emp_sepConj]; sym_bind_regs rbQ
      exact Reaches.mono_pre (by dsimp only [Nat.reduceAdd]; sep_cancel)
        (run_init_0c6c_reg_err_tail_at m pan rb0 rbQ spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rbAlloc.x0
          lCap bCap qTail dqIn dqFs dqTape entries rName lName input tape rDev st (paR - mallocPhysCost 22) (saR - mallocSlotsCost 22)
          physFloor slotsFloor remCap hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstk_free hl_le hl63 hl_ne hl_bnd hb63 hpan0 hpa_fl hsa_fl
          rfl rfl rfl rfl rfl rfl rfl hsimd4 herr)
    · have hp_ne0 : pCap ≠ 0 := fun h0 => by subst h0; simp at hp_cbz
      refine reaches_raw_ne_zero m.Block pPtr hp_ne0 (by sep_frame; exact Entails.rfl) fun _ => ?_
      sym_steps to 0x0c64; sym_call (dealloc_no_refund_in_runtime_ctx m pPtr pCap (paR - mallocPhysCost 22) (saR - mallocSlotsCost 22) hpl_d hrt hm)
      have hcs5 := ‹CalleeSavedPreserved _ _›; sym_step; sym_bind_regs rbQ
      exact Reaches.mono_pre (by dsimp only [Nat.reduceAdd]; sep_cancel)
        (run_init_0c6c_reg_err_tail_at m pan rb0 rbQ spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rbAlloc.x0
          lCap bCap qTail dqIn dqFs dqTape entries rName lName input tape rDev st (paR - mallocPhysCost 22) (saR - mallocSlotsCost 22)
          physFloor slotsFloor remCap hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstk_free hl_le hl63 hl_ne hl_bnd hb63 hpan0 hpa_fl hsa_fl
          rfl rfl rfl rfl rfl rfl rfl (runSimdSaved_step hcs5 hsimd4) herr)

set_option maxHeartbeats 400000 in
theorem run_init_074c_to_0c6c_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv Q : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (deps : CliMainRunLeafDeps onExit pl ctx m) (pan : Bool) (rb0 rb1 : MachineRegs)
    (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr : BitVec 64) (lCap bCap : Nat) (qTail : BitVec 128)
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName bundleDir lName idBs input tape : List (BitVec 8)) (rDev : BitVec 8) (ik : IdentityKey) (st : StoresState)
    (pa1 sa1 physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hb_le : bundleDir.length ≤ bCap) (hb63 : bCap < 2 ^ 63) (hb_ne : bPtr ≠ 0#64) (hb_bnd : bPtr.toNat + bCap ≤ 2 ^ 64)
    (hstack : 8500 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ remCap)
    (hbv : BundleAllValidRead entries bundleDir) (hb_panic : readBundleData? entries bundleDir rDev = none → pan = false)
    (hidRead : bundleReadFileOpt entries bundleDir idKeyFileBytes = some idBs) (_hidDec : decodeIdentityKey idBs = .ok ik)
    (hpa_in : PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22 ≤ pa1) (hsa_in : PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22 ≤ sa1)
    (hpa_fl : physFloor ≤ pa1 - (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22)) (hsa_fl : slotsFloor ≤ sa1 - (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22))
    (hsp : rb1.sp = spF) (hx19 : rb1.x19 = storesPtr) (hx20 : rb1.x20 = sretPtr)
    (hx21 : rb1.x21 = BitVec.ofNat 64 lCap) (hx22 : rb1.x22 = word64OfBytesLE ik.publicKey.bytes.toList 16)
    (hx28 : rb1.x28 = BitVec.ofNat 64 bundleDir.length) (hsimd : RunSimdSaved rb0 rb1)
    (herr : pan = false → InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap ⊢ Q)
    (hok : ∀ (rCap : Nat) (rPtr : BitVec 64) (regBs : List (BitVec 8)) (pa2 sa2 : Nat) (rb2 : MachineRegs),
      bundleReadFileOpt entries bundleDir regIdFileBytes = some regBs →
      regBs.length ≤ rCap → rCap < 2 ^ 63 → rPtr ≠ 0#64 → rPtr.toNat + rCap ≤ 2 ^ 64 →
      pa1 - (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22) ≤ pa2 → sa1 - (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22) ≤ sa2 →
      rb2.sp = spF → rb2.x19 = storesPtr → rb2.x20 = sretPtr → rb2.x21 = BitVec.ofNat 64 lCap →
      rb2.x22 = word64OfBytesLE ik.publicKey.bytes.toList 16 → rb2.x23 = BitVec.ofNat 64 rCap →
      rb2.x25 = BitVec.ofNat 64 regBs.length → rb2.x26 = bPtr → rb2.x28 = BitVec.ofNat 64 bundleDir.length → RunSimdSaved rb0 rb2 →
      ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0c6c#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
        (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb2 ∗ StackBelow spF remCap ∗
          ptsToUninit (spF + 0x130#64) 0x50 ∗ ptsToU64 (spF + 0x180#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
          ptsToUninit (spF + 0x188#64) 8 ∗ ptsToU64 (spF + 0x190#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
          ptsToU64 (spF + 0x198#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (spF + 0x1a0#64) .full rPtr ∗
          ptsToU64 (spF + 0x1a8#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (spF + 0x1b4#64) 4 ∗
          ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
          CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗
          ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
          ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs ∗
          ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
          ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
          ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗
          InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail) Q) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x074c#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x130#64) 0x50 ∗ ptsToU64 (spF + 0x180#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
        ptsToUninit (spF + 0x188#64) 8 ∗ ptsToU64 (spF + 0x190#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
        ptsToUninit (spF + 0x198#64) 16 ∗ ptsToU64 (spF + 0x1a8#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
        ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (spF + 0x1b4#64) 4 ∗
        ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
        CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗
        ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
        ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗
        InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail) Q := by
  rcases sp_off_props 0x4d0 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨_, _, h4d0_bnd⟩
  rcases sp_off_props 0x1750 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨h1750_nz, h1750_al, h1750_bnd⟩
  have v0768 := hpl.hrm.no_veneers cliRunAtom.id 0x0768; have v0780 := hpl.hrm.no_veneers cliRunAtom.id 0x0780
  have v0c14 := hpl.hrm.no_veneers cliRunAtom.id 0x0c14; have v0c20 := hpl.hrm.no_veneers cliRunAtom.id 0x0c20
  have v0c64 := hpl.hrm.no_veneers cliRunAtom.id 0x0c64
  have hpl_d := hpl.storesDrop; have hctx_d := cliAllLoadedCtx_to_storesDrop hctx
  have hstk_free : 96 + m.freeStackNeed ≤ remCap := by clear * - hstack; pm_omega
  have hb_len_bnd : bPtr.toNat + bundleDir.length ≤ 2 ^ 64 := by pm_omega
  rcases hbv with ⟨_, hbv_reg, _, _, _⟩; have _ := hbv_reg.1; unfold ReachesAt
  have hrb1 : rb1 = { rb1 with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
                               x22 := word64OfBytesLE ik.publicKey.bytes.toList 16, x28 := BitVec.ofNat 64 bundleDir.length } := by
    cases rb1; dsimp only at *; rw [hsp, hx19, hx20, hx21, hx22, hx28]
  rw [hrb1, ptsToUninit_add (addr := spF + 0x4d0#64) (m := 24) (n := 24) (by decide), ptsToUninit_add (addr := spF + 0x1750#64) (m := 24) (n := 24) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hro13 := extract_ro_pts_bnd (hrm_ro_13 hctx)
  change ctx ⊢ ⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id).toNat + regIdFileBytes.length ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) .discarded regIdFileBytes at hro13
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _) (sepConj_mono_left _ (pers_pair Entails.rfl hro13))) ?_
  sym_open_inv as ⟨hro13_bnd⟩; sym_steps to 0x0750; sym_cliRun_adrpAdd 0x0750; sym_steps to 0x0768
  sym_call (deps.path_ok (spF + 0x4d0#64) bPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) .full .discarded bundleDir regIdFileBytes pa1 sa1)
  have hcs1 := ‹CalleeSavedPreserved _ _›
  refine reaches_drop_ro (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) .discarded regIdFileBytes) (by sep_frame; exact Entails.rfl) ?_
  sep_rw [rustVecU8Own_open_slice m.Block (spF + 0x4d0#64) .full (pathBytes bundleDir regIdFileBytes)]
  sym_open_inv as ⟨pCap, pPtr, _, hp_le, hp63, hp_ne, hp_bnd, hp_len_bnd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0780
  sym_call (read_file_bundle_sym_ok m (spF + 0x1750#64) pPtr dqFs .full entries bundleDir regIdFileBytes (pa1 - PATH_PHYS) (sa1 - PATH_SLOTS) hpl.io (hrm_to_io hctx) hm)
  have hcs2 := ‹CalleeSavedPreserved _ _›; have hsimd2 := runSimdSaved_step hcs2 (runSimdSaved_step hcs1 hsimd)
  refine reaches_vecTail_to_raw m.Block pCap pPtr (pathBytes bundleDir regIdFileBytes) hp_le hp_ne hp_bnd (by sep_frame; exact Entails.rfl) ?_
  cases hregRead : bundleReadFileOpt entries bundleDir regIdFileBytes with
  | none =>
    have hpan0 : pan = false := hb_panic (by simp [readBundleData?, hidRead, hregRead, Except.toOption])
    dsimp only; sym_open_inv as ⟨paR, saR, hpaR, hsaR⟩; sym_bind_regs rbR
    refine Reaches.mono_pre ?_ (run_init_0784_reg_err_at (abortEnv := abortEnv) m pan rb0 rbR spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr pPtr lCap bCap pCap qTail dqIn dqFs dqTape entries rName bundleDir lName input tape rDev ik st paR saR physFloor slotsFloor remCap hpl hctx hrt hm hsp_al hsp_bnd hsret hl_le hl63 hl_ne hl_bnd hb_le hb63 hb_ne hb_bnd hp63 hstack hpan0 (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega) rfl rfl rfl rfl rfl rfl hsimd2 (herr hpan0))
    dsimp only [ptsToU64, ptsToU32]; simp only [BitVec.reduceNeg]; sep_perm
  | some regBs =>
    dsimp only; sym_open_inv as ⟨rCap, rPtr, pa2, sa2, _, _, hpa2, hsa2, hr_le, hr63, hr_ne, hr_bnd⟩
    have hr_ne_neg1 : BitVec.ofNat 64 rCap + 1#64 ≠ 0#64 := by clear * - hr63; fast_bv
    sym_steps to 0x078c; sym_branch hcmn
    · exfalso; exact hr_ne_neg1 (beq_iff_eq.mp hcmn)
    · sym_steps to 0x0c54
      have hp198 := (ptsToU64_pair_eq (spF + 0x198#64) (BitVec.ofNat 64 rCap) rPtr).symm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp198; sep_rw [Entails.of_eq hp198]
      refine reaches_forget_u64_3 (spF + 0x4d0#64) (BitVec.ofNat 64 pCap) pPtr (BitVec.ofNat 64 (pathBytes bundleDir regIdFileBytes).length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x4d0#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64_3 (spF + 0x1750#64) (BitVec.ofNat 64 rCap) rPtr (BitVec.ofNat 64 regBs.length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x1750#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_branch hp_cbz
      · have hp0 : pCap = 0 := (ofNat64_eq_zero_iff (by pm_omega)).mp hp_cbz
        subst hp0; rw [rawHeapBuf_zero, AtomSep.emp_sepConj]; sym_bind_regs rb2
        exact Reaches.mono_pre (by sep_perm) (hok rCap rPtr regBs pa2 sa2 rb2 hregRead hr_le hr63 hr_ne hr_bnd (by pm_omega) (by pm_omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd2)
      · have hp_ne0 : pCap ≠ 0 := fun h0 => by subst h0; simp at hp_cbz
        refine reaches_raw_ne_zero m.Block pPtr hp_ne0 (by sep_frame; exact Entails.rfl) fun _ => ?_
        sym_steps to 0x0c64; sym_call (dealloc_no_refund_in_runtime_ctx m pPtr pCap pa2 sa2 hpl_d hrt hm)
        have hcsP := ‹CalleeSavedPreserved _ _›; sym_step; sym_bind_regs rb2
        exact Reaches.mono_pre (by sep_perm) (hok rCap rPtr regBs pa2 sa2 rb2 hregRead hr_le hr63 hr_ne hr_bnd (by pm_omega) (by pm_omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl (runSimdSaved_step hcsP hsimd2))

end LibsignalBinary.Proofs.Cli.MainRunInit3
