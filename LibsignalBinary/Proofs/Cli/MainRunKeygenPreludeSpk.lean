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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunKeygenBase -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.PlacementExtra
import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5d
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.ParseConcat2
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.MainRunDefs
import LibsignalBinary.Proofs.Cli.MainRunReloc2
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves
import LibsignalBinary.Proofs.Cli.MainRunInit1
import LibsignalBinary.Proofs.Cli.MainRunInit5
import LibsignalBinary.Proofs.Cli.KeygenPlacement
import LibsignalBinary.Proofs.Cli.KeygenPublicKyber
import LibsignalBinary.Proofs.Cli.AutoCliEngine
import LibsignalBinary.Proofs.Common.RflKernel
import GeneratedLean.CliAtoms

/-!
# `libsignal_cli::run` `Call::Keygen` Prelude Stages 1b–4 (`Cli.MainRunKeygenPreludeSpk`)

Proves Stages 1b–4 of the `Call::Keygen` prelude (`cliRunAtom + 0x0354..+0x14c8`):
public `identity-key` and `registration-id` writes, X25519 signed pre-key generation and XEdDSA
signing, `SignedPreKeyRecordStructure` assembly and `signed/1` write, `PublicKey::deserialize` +
3-slice `concat`, and `public/signed-pre-keys/1` write over full-range `.gib2` `DeserHeap0` (`C12a`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunKeygenPreludeSpk

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Qp Entails GName MachineRegs AbiSpec AbiCallOk Reaches ReachesAt
  CalleeSavedPreserved CodeAtomLoaded RODataAtomLoaded regsOwn StackBelow emp
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append ptsToUninit_add ptsToUninit_zero
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc
  sepExists_intro sepExists_mono pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtom)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 memcpy_uninit_sym_ok
)
open VerifiedLibraries.Mallocng (MallocngBlock)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30)
open CryptoGames.LibsignalSession (PublicKey IdentityKey PrivateKey KeyPair)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.RFC7748 (x25519Pubkey)
open CryptoGames.XEdDSA (realXeddsaSignVec)
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure)
open CryptoVerification.SignalSession (le32)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (Sha512HwStorageInv)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own RustBoxSliceOwn IdentityKeyPairAt IdentityKeyAt PublicKeyAt PrivateKeyAt
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  x25519PublicFromStaticCallSpec_frameX16 x25519PublicFromStaticCallSpec_frameX30
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn CurvePubKeyResultOwn
  publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (
  publicKeySerializeDeserSpec_frameX16 publicKeySerializeDeserSpec_frameX30
  privateKeySerializeDeserSpec_frameX16 privateKeySerializeDeserSpec_frameX30
  curvePubKeySerdeDeserSpec_frameX16 curvePubKeySerdeDeserSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments listNatSum ptsToUninit_eq_segments)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsCodeCtx CoinsState coinsDraw coinsDraw_fst_length reaches_coins_merge
  ratchetCoinsFillBytesUninitSpec_frameX16 ratchetCoinsFillBytesUninitSpec_frameX30
  ratchet_coins_fill_bytes_uninit_sym_ok
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliMainCoreLoadedCtx CliMainDataCtxPart1)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  decimalBytes pathBytes DirOwn StoresState StoresOwn SignedPreKeyRecordStructureOwn
)
open LibsignalBinary.Proofs.Cli.StoresDefs (dirUpsert regIdFileBytes)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  reaches_bind_framed reaches_forget_ptsTo reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (cliSliceConcatAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  carveSubAtom checkSubCodeAtom shiftAtomPl shiftAtomPl_no_veneers shiftAtomPl_atomAddr_ne
)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open LibsignalBinary.Proofs.Cli.AutoCliEngine (
  leBytes128_pair_of_len32 ptsTo_split_1_30_1 clamp_bfxil_u8 clamp_and_f8_u8
)
open LibsignalBinary.Proofs.Cli.KeygenPublicKyber (
  sliceConcat3NzDeserSpec sliceConcat3NzDeserSpec_frameX16 sliceConcat3NzDeserSpec_frameX30
  slice_concat3_nz_deser_gen_ok
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_mainCore cliAllLoadedCtx_to_parse cliRunAtom
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  VecU8Tail rustVecU8Own_open_slice rustVecU8Own_close_slice
)
open LibsignalBinary.Proofs.Cli.MainRunReloc2 (
  leBytes128_append64 ptsTo_half_split ptsTo_half_merge_agree ptsToU64_half_merge_agree
  VecHalfWitness rustVecU8_borrow_half
)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (reaches_drop_ro)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (RunSimdSaved runSimdSaved_step)
open LibsignalBinary.Proofs.Cli.MainRunInit1 (
  hrm_to_memcpy hrm_to_main_data1 extract_ro_pts_bnd hrm_ro_13 hrm_ro_50
  reaches_forget_u64 liftRunSymOk liftRunAtomOk reaches_enter_cliRunSub reaches_exit_cliRunSub
)
open LibsignalBinary.Proofs.Cli.MainRunInit5 (reaches_exit_cliRunSub_bv)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (
  DECIMAL_POOL_PHYS DECIMAL_POOL_SLOTS6400
  dirPutStrPoolPhys dirPutStrPoolSlots6400
  dirPutStringPoolPhys dirPutStringPoolSlots6400
  pathPoolPhys pathPoolSlots6400
  dirPutStrDeserSpec_frameX16 dirPutStrDeserSpec_frameX30
  dirPutStringDeserSpec_frameX16 dirPutStringDeserSpec_frameX30
  decimalDeserSpec_frameX16 decimalDeserSpec_frameX30
  pathDeserSpec_frameX16 pathDeserSpec_frameX30
  cliDoReserveFreshU8DeserSpec_frameX16 cliDoReserveFreshU8DeserSpec_frameX30
  rustDeallocDeserSpec_frameX16 rustDeallocDeserSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenBase (
  tapeSliceVec keygenCurveKeyPair keygenRegId
  keygenPubIdentityKeyFileBytes keygenSignedPreKeysSubdirBytes
  spkEncodeToVecPoolPhys spkEncodeToVecPoolSlots6400
  cliSpkEncodeToVecDeserSpec_frameX16 cliSpkEncodeToVecDeserSpec_frameX30
  xeddsaSignDeserSpec_frameX16 xeddsaSignDeserSpec_frameX30
  KeygenRunDeps clamp_split32 coinsDraw_eq_tapeSliceVec tapeSliceVec_drop
  keygenCurveKeyPair_pub_eq keygenCurveKeyPair_priv_eq ptsTo_32_split_u128 pack_rustVecU8_exact
)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_13Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_50Atom
  lanon_003f00a79e91920624d59726495b7b90_53Atom
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
  rustDeallocDeserSpec_frameX16 rustDeallocDeserSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  ratchetCoinsFillBytesUninitSpec_frameX16 ratchetCoinsFillBytesUninitSpec_frameX30
  x25519PublicFromStaticCallSpec_frameX16 x25519PublicFromStaticCallSpec_frameX30
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
  publicKeySerializeDeserSpec_frameX16 publicKeySerializeDeserSpec_frameX30
  privateKeySerializeDeserSpec_frameX16 privateKeySerializeDeserSpec_frameX30
  curvePubKeySerdeDeserSpec_frameX16 curvePubKeySerdeDeserSpec_frameX30
  publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30
  dirPutStrDeserSpec_frameX16 dirPutStrDeserSpec_frameX30
  dirPutStringDeserSpec_frameX16 dirPutStringDeserSpec_frameX30
  decimalDeserSpec_frameX16 decimalDeserSpec_frameX30
  pathDeserSpec_frameX16 pathDeserSpec_frameX30
  cliDoReserveFreshU8DeserSpec_frameX16 cliDoReserveFreshU8DeserSpec_frameX30
  cliSpkEncodeToVecDeserSpec_frameX16 cliSpkEncodeToVecDeserSpec_frameX30
  xeddsaSignDeserSpec_frameX16 xeddsaSignDeserSpec_frameX30
  sliceConcat3NzDeserSpec_frameX16 sliceConcat3NzDeserSpec_frameX30

/-! ## 1. Public `DeserHeap0` Budget Constants (`spkStagePhys`, `spkStageSlots`) -/

/-- Exact amortized physical-byte charge of `Call::Keygen` prelude Stages 1b–4
(`cliRunAtom + 0x0354..+0x14c8`). -/
@[expose] def spkStagePhys : Nat :=
  (poolAllocPhys 33 + dirPutStrPoolPhys 12 0 + poolAllocPhys 4 + dirPutStrPoolPhys 15 1 +
    poolAllocPhys 33 + poolAllocPhys 64) +
  (2 * poolAllocPhys 33 + poolAllocPhys 32) +
  (poolAllocPhys 64 + poolAllocPhys 8 + (poolAllocPhys 137 + 1024) + dirPutStringPoolPhys 0) +
  (poolAllocPhys 33 + poolAllocPhys 64) +
  (poolAllocPhys 101 + DECIMAL_POOL_PHYS + pathPoolPhys 15 1 + dirPutStringPoolPhys 2)

/-- Exact amortized `1/6400`-slot charge of `Call::Keygen` prelude Stages 1b–4
(`cliRunAtom + 0x0354..+0x14c8`). -/
@[expose] def spkStageSlots : Nat :=
  (poolAllocSlots6400 33 + dirPutStrPoolSlots6400 12 0 + poolAllocSlots6400 4 +
    dirPutStrPoolSlots6400 15 1 + poolAllocSlots6400 33 + poolAllocSlots6400 64) +
  (2 * poolAllocSlots6400 33 + poolAllocSlots6400 32) +
  (poolAllocSlots6400 64 + poolAllocSlots6400 8 + (poolAllocSlots6400 137 + 1024) +
    dirPutStringPoolSlots6400 0) +
  (poolAllocSlots6400 33 + poolAllocSlots6400 64) +
  (poolAllocSlots6400 101 + DECIMAL_POOL_SLOTS6400 + pathPoolSlots6400 15 1 +
    dirPutStringPoolSlots6400 2)

/-- Stages 1b–4 physical-byte charge fits comfortably within the `250,000` budget. -/
theorem spkStagePhys_le : spkStagePhys ≤ 250000 := by decide

/-- Stages 1b–4 `1/6400`-slot charge fits comfortably within the `200,000` budget. -/
theorem spkStageSlots_le : spkStageSlots ≤ 200000 := by decide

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

/-! ## 2. Private Stage Costs, Macros, & Pure / Separation-Logic Helpers -/

private def stage1bPhys : Nat :=
  poolAllocPhys 33 + dirPutStrPoolPhys 12 0 + poolAllocPhys 4 + dirPutStrPoolPhys 15 1 +
    poolAllocPhys 33 + poolAllocPhys 64
private def stage1bSlots : Nat :=
  poolAllocSlots6400 33 + dirPutStrPoolSlots6400 12 0 + poolAllocSlots6400 4 +
    dirPutStrPoolSlots6400 15 1 + poolAllocSlots6400 33 + poolAllocSlots6400 64
private def stage2Phys : Nat := 2 * poolAllocPhys 33 + poolAllocPhys 32
private def stage2Slots : Nat := 2 * poolAllocSlots6400 33 + poolAllocSlots6400 32
private def stage3Phys : Nat :=
  poolAllocPhys 64 + poolAllocPhys 8 + (poolAllocPhys 137 + 1024) + dirPutStringPoolPhys 0
private def stage3Slots : Nat :=
  poolAllocSlots6400 64 + poolAllocSlots6400 8 + (poolAllocSlots6400 137 + 1024) + dirPutStringPoolSlots6400 0
private def stage4aPhys : Nat := poolAllocPhys 33 + poolAllocPhys 64
private def stage4aSlots : Nat := poolAllocSlots6400 33 + poolAllocSlots6400 64
private def stage4bPhys : Nat :=
  poolAllocPhys 101 + DECIMAL_POOL_PHYS + pathPoolPhys 15 1 + dirPutStringPoolPhys 2
private def stage4bSlots : Nat :=
  poolAllocSlots6400 101 + DECIMAL_POOL_SLOTS6400 + pathPoolSlots6400 15 1 + dirPutStringPoolSlots6400 2

private theorem budget4 {a b c d r : Nat} (h : a + b + c + d ≤ r) :
    a ≤ r ∧ b ≤ r - a ∧ c ≤ r - a - b ∧ d ≤ r - a - b - c ∧
      r - a - b - c - d = r - (a + b + c + d) := by pm_omega

private theorem hrm_to_coins {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ CoinsCodeCtx pl :=
  Entails.trans (cliAllLoadedCtx_to_mainCore h) (by unfold CliMainCoreLoadedCtx; sep_cancel)

private theorem hrm_ro_46 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_46Atom pl :=
  Entails.trans (hrm_to_main_data1 h) (by unfold CliMainDataCtxPart1; sep_cancel)

private theorem ro50_bytes_eq : lanon_003f00a79e91920624d59726495b7b90_50Atom.bytes = keygenPubIdentityKeyFileBytes := by decide
private theorem ro13_bytes_eq : lanon_003f00a79e91920624d59726495b7b90_13Atom.bytes = regIdFileBytes := by decide
private theorem ro46_bytes_eq : lanon_003f00a79e91920624d59726495b7b90_46Atom.bytes = keygenSignedPreKeysSubdirBytes := by decide

private theorem ctx_add_ro {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : AtomSep.ObjLink.ObjDataAtom} {bs : List (BitVec 8)}
    (hro : ctx ⊢ RODataAtomLoaded atom pl) (heq : atom.bytes = bs)
    (hnorel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by decide) :
    ctx ⊢ ctx ∗ (⌜(pl.atomAddr atom.id).toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr atom.id) .discarded bs) := by
  have h := extract_ro_pts_bnd hro hnorel hlen; rw [heq] at h
  exact Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right _ h)

private theorem publicKey_deserialize_serialize (pk : PublicKey) : PublicKey.deserialize pk.serialize = .ok pk := by
  rcases pk with ⟨⟨bs, h32⟩⟩
  unfold PublicKey.deserialize PublicKey.serialize
  simp only [List.Vector.toList, ne_eq, not_true_eq_false, ↓reduceIte, h32, Nat.le_refl]
  exact congrArg Except.ok (congrArg PublicKey.mk (Subtype.ext (List.take_of_length_le (Nat.le_of_eq h32))))

private theorem spkRec_encode_len {pub priv sig : List (BitVec 8)}
    (hpub : pub.length = 33) (hpriv : priv.length = 32) (hsig : sig.length = 64) :
    (SignedPreKeyRecordStructure.encode ⟨1#32, pub, priv, sig, 0#64⟩).length = 137 := by
  have hbf : ∀ (tag : Nat) (bs : List (BitVec 8)) (n : Nat), bs.length = n → 0 < n → n < 128 →
      (CryptoVerification.RecordCodecs.encodeProto3BytesField tag bs).length =
        (CryptoVerification.LibsignalProtoCodec.encodeKey tag .lengthDelimited).length +
        (CryptoVerification.LibsignalProtoCodec.encodeVarint (BitVec.ofNat 64 n)).length + n := by
    intro tag bs n hn hpos _
    have hne : bs ≠ [] := by intro h; simp [h] at hn; pm_omega
    unfold CryptoVerification.RecordCodecs.encodeProto3BytesField CryptoVerification.LibsignalProtoCodec.encodeBytesField
    simp [hne, hn, Nat.add_assoc]
  unfold SignedPreKeyRecordStructure.encode
  simp only [List.length_append,
    show (CryptoVerification.RecordCodecs.encodeProto3Uint32Field 1 1#32).length = 2 by decide,
    show (CryptoVerification.RecordCodecs.encodeProto3Fixed64Field 5 0#64).length = 0 by decide,
    hbf 2 pub 33 hpub (by decide) (by decide), hbf 3 priv 32 hpriv (by decide) (by decide),
    hbf 4 sig 64 hsig (by decide) (by decide)]
  decide

private theorem ptsToU128_append64 (addr : BitVec 64) (dq : Dfrac) (hi lo : BitVec 64) :
    ptsToU128 addr dq (hi ++ lo) = (ptsToU64 addr dq lo ∗ ptsToU64 (addr + 8#64) dq hi) := by
  unfold ptsToU128 ptsToU64; rw [leBytes128_append64, ptsTo_append (by simp [Arm64.leBytes64])]; rfl

private theorem own_half_ne_full : Dfrac.own Qp.half ≠ Dfrac.full := by
  intro h
  have hq : Qp.half.val = Qp.full.val := congrArg (fun d => match d with | .own q => q.val | .discarded => 0) h
  dsimp only [Qp.half, Qp.full] at hq; grind

private theorem reaches_vec_unborrow_full {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (cap : Nat)
    (bufPtr : BitVec 64) (bs : List (BitVec 8))
    (hperm : P ⊢ (RustVecU8Own block hdrPtr (.own Qp.half) bs ∗ VecHalfWitness block hdrPtr cap bufPtr bs) ∗ R)
    (hk : Reaches onExit pc
      (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
       ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo bufPtr .full bs ∗
       VecU8Tail block cap bufPtr .full bs ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  sep_rw [rustVecU8Own_open_slice block hdrPtr (.own Qp.half) bs]
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro cap'
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro bufPtr'
  rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨_, _, _, _, _, _⟩
  unfold VecHalfWitness
  refine Reaches.assert_pure
    (φ := hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64)
    (by sep_cancel) fun _ => ?_
  sep_rw [ptsToU64_half_merge_agree (addr := hdrPtr) (w1 := BitVec.ofNat 64 cap') (w2 := BitVec.ofNat 64 cap)]
  sep_rw [ptsToU64_half_merge_agree (addr := hdrPtr + 8#64) (w1 := bufPtr') (w2 := bufPtr)]
  sep_rw [ptsToU64_half_merge_agree (addr := hdrPtr + 16#64) (w1 := BitVec.ofNat 64 bs.length) (w2 := BitVec.ofNat 64 bs.length)]
  refine Reaches.assert_pure (φ := bufPtr' = bufPtr) (by sep_cancel) fun hptr_eq => ?_
  subst hptr_eq
  sep_rw [ptsTo_half_merge_agree (addr := bufPtr') (bs1 := bs) (bs2 := bs) rfl]
  rw [show VecU8Tail block cap' bufPtr' (.own Qp.half) bs = emp by
    unfold VecU8Tail; split_ifs with hc hdq <;> [rfl; exact absurd hdq own_half_ne_full; rfl]]
  exact Reaches.mono_pre (by sep_cancel) hk

private theorem trunc8_zext64 (b : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by revert b; decide
private theorem trunc16_zext64 (h : BitVec 16) : BitVec.truncate 16 (BitVec.zeroExtend 64 h) = h := by fast_bv

private theorem ptsTo_32_split_7chunks (addr : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} (hbs : bs.length = 32) :
    ptsTo addr dq bs =
      (ptsToU64 addr dq (Arm64.word64OfBytesLE bs 0) ∗ ptsToU8 (addr + 8#64) dq (bs.getD 8 0#8) ∗
       ptsToU32 (addr + 9#64) dq (Arm64.word32OfBytesLE bs 9) ∗ ptsToU16 (addr + 13#64) dq (Arm64.word16OfBytesLE bs 13) ∗
       ptsToU64 (addr + 15#64) dq (Arm64.word64OfBytesLE bs 15) ∗ ptsToU64 (addr + 23#64) dq (Arm64.word64OfBytesLE bs 23) ∗
       ptsToU8 (addr + 31#64) dq (bs.getD 31 0#8)) := by
  have hd : ∀ k n, bs.drop k = (bs.drop k).take n ++ bs.drop (k + n) := fun k n => by rw [← List.drop_drop, List.take_append_drop]
  have hg : ∀ k, k < bs.length → bs.drop k = [bs.getD k 0#8] ++ bs.drop (k + 1) := fun k hk => by
    rw [List.drop_eq_getElem_cons hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  have heq : bs = Arm64.leBytes64 (Arm64.word64OfBytesLE bs 0) ++ [bs.getD 8 0#8] ++
      Arm64.leBytes32 (Arm64.word32OfBytesLE bs 9) ++ Arm64.leBytes16 (Arm64.word16OfBytesLE bs 13) ++
      Arm64.leBytes64 (Arm64.word64OfBytesLE bs 15) ++ Arm64.leBytes64 (Arm64.word64OfBytesLE bs 23) ++ [bs.getD 31 0#8] := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by pm_omega), AtomSep.Pure.leBytes32_word32OfBytesLE (by pm_omega),
        AtomSep.Pure.leBytes16_word16OfBytesLE (by pm_omega), AtomSep.Pure.leBytes64_word64OfBytesLE (by pm_omega),
        AtomSep.Pure.leBytes64_word64OfBytesLE (by pm_omega)]
    have h31 : bs.drop 31 = [bs.getD 31 0#8] := by
      rw [hg 31 (by pm_omega), List.drop_of_length_le (by pm_omega), List.append_nil]
    conv => lhs; rw [(List.take_append_drop 8 bs).symm, hg 8 (by pm_omega), hd 9 4, hd 13 2, hd 15 8, hd 23 8, h31]
    simp only [List.drop_zero, List.append_assoc]
  conv => lhs; rw [heq]
  simp only [List.append_assoc]
  rw [ptsTo_append (by simp [Arm64.leBytes64, Arm64.leBytes32, Arm64.leBytes16]),
      ptsTo_append (by simp [Arm64.leBytes64, Arm64.leBytes32, Arm64.leBytes16]),
      ptsTo_append (by simp [Arm64.leBytes64, Arm64.leBytes32, Arm64.leBytes16]),
      ptsTo_append (by simp [Arm64.leBytes64, Arm64.leBytes16]),
      ptsTo_append (by simp [Arm64.leBytes64]), ptsTo_append (by simp [Arm64.leBytes64])]
  simp only [Arm64.leBytes64, Arm64.leBytes32, Arm64.leBytes16, List.length_cons, List.length_nil, BitVec.add_assoc]; rfl

set_option hygiene false in
local macro "split_u" p:term "," segs:term : tactic => `(tactic| (
  have hseg := ptsToUninit_eq_segments $segs $p (by decide)
  simp only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd] at hseg
  sep_rw [Entails.of_eq hseg]; clear hseg))

local macro "forget_p" p:term "," sz:term "," hl:term : tactic => `(tactic|
  refine reaches_forget_ptsTo $p $sz (by sep_frame; exact Entails.rfl) $hl ?_)

local macro "forget_u64" p:term "," v:term : tactic => `(tactic|
  refine reaches_forget_u64 $p $v (by sep_frame; exact Entails.rfl) ?_)

local macro "merge_u" p:term "," m:term "," n:term : tactic => `(tactic|
  refine reaches_merge_uninit $p $m $n (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)

set_option hygiene false in
local macro "step_simd_r" : tactic => `(tactic|
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd)

/-! ## 3. Private 3-Slice `slice::concat` (`4 + 33 + 64 = 101` B) & Carved Sub-Atoms -/

private def cliSliceConcat3FixedDeserSpec (γ : GName) (pl : LinkPlacement)
    (sretPtr slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac)
    (s0 s1 s2 : List (BitVec 8)) (gid0 ma0 m0 paF saF rp rs : Nat) : AbiSpec where
  stackNeed := 96 + 4880
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = slicesPtr ∧ rb.x2 = 3#64 ∧
      s0.length = 4 ∧ s1.length = 33 ∧ s2.length = 64 ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ slicesPtr.toNat + 48 ≤ 2 ^ 64 ∧
      p0.toNat + 4 ≤ 2 ^ 64 ∧ p1.toNat + 33 ≤ 2 ^ 64 ∧ p2.toNat + 64 ≤ 2 ^ 64 ∧
      poolAllocPhys 101 ≤ rp ∧ poolAllocSlots6400 101 ≤ rs⌝ ∗
    ptsToUninit sretPtr 24 ∗
    ptsToU64 slicesPtr dqArr p0 ∗ ptsToU64 (slicesPtr + 8#64) dqArr 4#64 ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗ ptsToU64 (slicesPtr + 24#64) dqArr 33#64 ∗
    ptsToU64 (slicesPtr + 32#64) dqArr p2 ∗ ptsToU64 (slicesPtr + 40#64) dqArr 64#64 ∗
    ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗ ptsTo p2 dq2 s2 ∗ DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs
  post := fun _ _ =>
    RustVecU8Own (MallocngBlock γ) sretPtr .full (s0 ++ s1 ++ s2) ∗
    ptsToU64 slicesPtr dqArr p0 ∗ ptsToU64 (slicesPtr + 8#64) dqArr 4#64 ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗ ptsToU64 (slicesPtr + 24#64) dqArr 33#64 ∗
    ptsToU64 (slicesPtr + 32#64) dqArr p2 ∗ ptsToU64 (slicesPtr + 40#64) dqArr 64#64 ∗
    ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗ ptsTo p2 dq2 s2 ∗
    DeserHeap0 γ pl gid0 ma0 m0 paF saF (rp - poolAllocPhys 101) (rs - poolAllocSlots6400 101)

private #derive_abi_frames cliSliceConcat3FixedDeserSpec

private theorem cli_slice_concat3_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ) (sretPtr slicesPtr p0 p1 p2 : BitVec 64)
    (dqArr dq0 dq1 dq2 : Dfrac) (s0 s1 s2 : List (BitVec 8)) (gid0 ma0 m0 paF saF rp rs : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr cliSliceConcatAtom.id) ctx
      (cliSliceConcat3FixedDeserSpec γ pl sretPtr slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2 gid0 ma0 m0 paF saF rp rs) := by
  have hparse := cliAllLoadedCtx_to_parse hctx
  have hbase := slice_concat3_nz_deser_gen_ok hpl.hrm.runtime (hpl.hrm.no_veneers cliSliceConcatAtom.id)
    (Entails.trans hparse (by unfold Cli.ParseDefs.CliParseLoadedCtx; sep_cancel))
    (Entails.trans hparse (by unfold Cli.ParseDefs.CliParseLoadedCtx; sep_cancel))
    hrt deps.pool sretPtr slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2 gid0 ma0 m0 paF saF rp rs
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [cliSliceConcat3FixedDeserSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hs0, hs1, hs2, hb1, hb2, hb3, hb4, hb5, hp, hs⟩
  have hrun := hbase rb (96 + 4880) hsp (Nat.le_refl _)
  dsimp only [sliceConcat3NzDeserSpec] at hrun; rw [hs0, hs1, hs2] at hrun
  have hpure : rb.x0 = sretPtr ∧ rb.x1 = slicesPtr ∧ rb.x2 = 3#64 ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ slicesPtr.toNat + 48 ≤ 2 ^ 64 ∧
      p0.toNat + 4 ≤ 2 ^ 64 ∧ p1.toNat + 33 ≤ 2 ^ 64 ∧ p2.toNat + 64 ≤ 2 ^ 64 ∧
      4 ≠ 0 ∧ 33 ≠ 0 ∧ 64 ≠ 0 ∧ 4 + 33 + 64 ≤ 2 ^ 30 ∧
      poolAllocPhys (4 + 33 + 64) ≤ rp ∧ poolAllocSlots6400 (4 + 33 + 64) ≤ rs :=
    ⟨hx0, hx1, hx2, hb1, hb2, hb3, hb4, hb5, by decide, by decide, by decide, by decide, hp, hs⟩
  exact Reaches.mono_pre (Entails.trans (pure_sepConj_intro_left hpure Entails.rfl) (by sep_perm)) hrun

private theorem drop8C_eq (xs : List (BitVec 8)) :
    LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.drop8C xs = xs.drop 8 := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> rfl

private theorem drop32C_eq (xs : List (BitVec 8)) :
    LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.drop32C xs = xs.drop 32 := by
  simp only [LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.drop32C, drop8C_eq, List.drop_drop]

private theorem drop256C_eq (xs : List (BitVec 8)) :
    LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.drop256C xs = xs.drop 256 := by
  simp only [LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.drop256C, drop32C_eq, List.drop_drop]

private theorem drop1024C_eq (xs : List (BitVec 8)) :
    LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.drop1024C xs = xs.drop 1024 := by
  simp only [LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.drop1024C, drop256C_eq, List.drop_drop]

private theorem iterDropC_eq (step : List (BitVec 8) → List (BitVec 8)) (k : Nat)
    (hs : ∀ xs, step xs = xs.drop k) : ∀ n xs,
    LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.iterDropC step n xs = xs.drop (n * k)
  | 0, xs => by simp [LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.iterDropC]
  | n + 1, xs => by
    simp only [LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.iterDropC, iterDropC_eq step k hs n,
      hs, List.drop_drop, Nat.succ_mul]
    congr 1; omega

private theorem fastDropBytesC_eq (n : Nat) (xs : List (BitVec 8)) :
    LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.fastDropBytesC n xs = xs.drop n := by
  unfold LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.fastDropBytesC
  dsimp only
  rw [iterDropC_eq _ 1024 drop1024C_eq, iterDropC_eq _ 256 drop256C_eq, iterDropC_eq _ 32 drop32C_eq]
  simp only [List.drop_drop]; congr 1; omega

private theorem fastTakeAuxC_eq : ∀ (n : Nat) (xs acc : List (BitVec 8)),
    LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.fastTakeAuxC n xs acc = acc.reverse ++ xs.take n
  | 0, _, acc => by simp [LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.fastTakeAuxC]
  | _ + 1, [], acc => by simp [LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.fastTakeAuxC]
  | n + 1, x :: xs, acc => by
    simp [LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.fastTakeAuxC, fastTakeAuxC_eq n xs (x :: acc)]

private theorem fastTakeBytesC_eq (n : Nat) (xs : List (BitVec 8)) :
    LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.fastTakeBytesC n xs = xs.take n := by
  simp [LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.fastTakeBytesC, fastTakeAuxC_eq]

private theorem matchWindowRelocs_extract (s e : Nat) : ∀ rs,
    LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.matchWindowRelocs s e rs
      (LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.extractWindowRelocs s e rs) = true
  | [] => rfl
  | r :: rs => by
    unfold LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.extractWindowRelocs
    by_cases h : (Nat.ble s r.offset && Nat.blt r.offset e) = true
    · simp only [h, ↓reduceIte]
      unfold LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.matchWindowRelocs
      simp [h, matchWindowRelocs_extract s e rs]
    · simp only [h]
      unfold LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.matchWindowRelocs
      simp only [h]
      exact matchWindowRelocs_extract s e rs

private theorem noRelaxablePairAtFast_of_reloc (rs : List AtomSep.ObjLink.RelocSite) (off : Nat)
    (getWords : Unit → BitVec 32 × BitVec 32)
    (h : (match LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.findRelocAt off rs with
      | none => true
      | some r1 => !LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.isRelaxablePairFirstKind r1.kind ||
          (LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.findRelocAt (off + 4) rs).isNone) = true) :
    LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.noRelaxablePairAtFast rs off getWords = true := by
  unfold LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.noRelaxablePairAtFast
  cases hf : LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.findRelocAt off rs with
  | none => rfl
  | some r1 =>
    rw [hf] at h
    by_cases hk : (!LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.isRelaxablePairFirstKind r1.kind) = true
    · simp only [hk, ↓reduceIte]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      simp only [hk, Bool.false_or] at h
      cases hf2 : LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.findRelocAt (off + 4) rs with
      | none => rfl
      | some r2 => rw [hf2] at h; cases h

private theorem checkSubCodeAtom_carve (atom : CodeAtom) (u : String) (startOff len : Nat)
    (halign : Nat.max atom.align 4 % 4 = 0) (hs0 : 4 ≤ startOff) (hs4 : startOff % 4 = 0)
    (hl4 : len % 4 = 0) (hl0 : 0 < len) (hlen : startOff + len ≤ atom.bytes.length)
    (hwf : LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.checkSubRelocsWf
      { unit := u, idx := startOff } len
      (LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.extractWindowRelocs startOff (startOff + len) atom.relocs) = true)
    (hr1 : (match LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.findRelocAt (startOff - 4) atom.relocs with
      | none => true
      | some r1 => !LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.isRelaxablePairFirstKind r1.kind ||
          (LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.findRelocAt ((startOff - 4) + 4) atom.relocs).isNone) = true)
    (hr2 : (match LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.findRelocAt (startOff + len - 4) atom.relocs with
      | none => true
      | some r1 => !LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.isRelaxablePairFirstKind r1.kind ||
          (LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.findRelocAt ((startOff + len - 4) + 4) atom.relocs).isNone) = true) :
    checkSubCodeAtom atom (carveSubAtom atom u startOff len) startOff = true := by
  unfold checkSubCodeAtom
  rw [AtomSep.Process.withNat_eq, AtomSep.Process.fastLenBytes_eq_length]
  have hsubBytes : (carveSubAtom atom u startOff len).bytes = (atom.bytes.drop startOff).take len := by
    simp only [carveSubAtom, fastTakeBytesC_eq, fastDropBytesC_eq]
  have hsubLen : (carveSubAtom atom u startOff len).bytes.length = len := by
    rw [hsubBytes, List.length_take, List.length_drop]; omega
  rw [hsubLen]
  have hcond : (Nat.beq (Nat.max atom.align 4 % 4) 0 && Nat.beq (carveSubAtom atom u startOff len).align 4 &&
      Nat.beq (startOff % 4) 0 && Nat.beq (len % 4) 0) = true := by
    simp [carveSubAtom, halign, hs4, hl4]
  have hrel : LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.relocsWindowAgree startOff (startOff + len)
      atom.relocs (carveSubAtom atom u startOff len).relocs = true := by
    unfold LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.relocsWindowAgree
    simp only [carveSubAtom, matchWindowRelocs_extract, Bool.true_or]
  have hwf' : LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.checkSubRelocsWf
      (carveSubAtom atom u startOff len).id len (carveSubAtom atom u startOff len).relocs = true := hwf
  have hsne : Nat.beq startOff 0 = false := by cases startOff with | zero => omega | succ _ => rfl
  simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, AtomSep.Process.withNat_eq,
    hwf', hrel, hsne, AtomSep.Process.fastDropBytes_eq_drop]
  have hd_len : 4 ≤ (atom.bytes.drop (startOff - 4)).length := by rw [List.length_drop]; omega
  rcases hdrop : atom.bytes.drop (startOff - 4) with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, tail0⟩⟩⟩⟩
  · rw [hdrop] at hd_len; simp at hd_len
  · rw [hdrop] at hd_len; simp at hd_len
  · rw [hdrop] at hd_len; simp at hd_len
  · rw [hdrop] at hd_len; simp at hd_len
  · have htail0 : tail0 = atom.bytes.drop startOff := by
      have h := congrArg (List.drop 4) hdrop
      simp only [List.drop_drop, show startOff - 4 + 4 = startOff by omega] at h
      exact h.symm
    simp only [noRelaxablePairAtFast_of_reloc _ _ _ hr1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    unfold LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.checkSubBytesAndEnd
    have hsplit : tail0 = (carveSubAtom atom u startOff len).bytes ++ tail0.drop len := by
      rw [hsubBytes, ← htail0, List.take_append_drop]
    have hmatch : FastElfCore.fastMatchBytes (carveSubAtom atom u startOff len).bytes tail0 = some (tail0.drop len) := by
      conv_lhs => rw [hsplit]
      exact FastElfCore.fastMatchBytes_of_prefix _ _
    rw [hmatch]
    have hlne : Nat.beq len 0 = false := by cases len with | zero => omega | succ _ => rfl
    simp only [hlne, Bool.false_eq_true, ↓reduceIte]
    exact noRelaxablePairAtFast_of_reloc _ _ _ hr2

private theorem cliRunAtom_bytes_ge : 0x2500 ≤ cliRunAtom.bytes.length := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]
  exact Nat.le_of_ble_eq_true (by rfl_kernel)

private def cliRunSub0354Atom : CodeAtom := carveSubAtom cliRunAtom "__cli_run_sub" 0x0354 0x118
private theorem cliRunSub0354Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub0354Atom 0x0354 = true :=
  checkSubCodeAtom_carve cliRunAtom "__cli_run_sub" 0x0354 0x118 (by decide) (by decide) (by decide) (by decide) (by decide)
    (Nat.le_trans (by decide) cliRunAtom_bytes_ge) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel)
private def cliRunSub0e54Atom : CodeAtom := carveSubAtom cliRunAtom "__cli_run_sub" 0x0e54 0x50
private theorem cliRunSub0e54Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub0e54Atom 0x0e54 = true :=
  checkSubCodeAtom_carve cliRunAtom "__cli_run_sub" 0x0e54 0x50 (by decide) (by decide) (by decide) (by decide) (by decide)
    (Nat.le_trans (by decide) cliRunAtom_bytes_ge) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel)
private def cliRunSub1018Atom : CodeAtom := carveSubAtom cliRunAtom "__cli_run_sub" 0x1018 0xc4
private theorem cliRunSub1018Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub1018Atom 0x1018 = true :=
  checkSubCodeAtom_carve cliRunAtom "__cli_run_sub" 0x1018 0xc4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (Nat.le_trans (by decide) cliRunAtom_bytes_ge) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel)
private def cliRunSub10dcAtom : CodeAtom := carveSubAtom cliRunAtom "__cli_run_sub" 0x10dc 0xd8
private theorem cliRunSub10dcAtom_ok : checkSubCodeAtom cliRunAtom cliRunSub10dcAtom 0x10dc = true :=
  checkSubCodeAtom_carve cliRunAtom "__cli_run_sub" 0x10dc 0xd8 (by decide) (by decide) (by decide) (by decide) (by decide)
    (Nat.le_trans (by decide) cliRunAtom_bytes_ge) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel)
private def cliRunSub140cAtom : CodeAtom := carveSubAtom cliRunAtom "__cli_run_sub" 0x140c 0xbc
private theorem cliRunSub140cAtom_ok : checkSubCodeAtom cliRunAtom cliRunSub140cAtom 0x140c = true :=
  checkSubCodeAtom_carve cliRunAtom "__cli_run_sub" 0x140c 0xbc (by decide) (by decide) (by decide) (by decide) (by decide)
    (Nat.le_trans (by decide) cliRunAtom_bytes_ge) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel)

private abbrev SpkBaseRegsNo24 (rb0 rb : MachineRegs) (spF fp sretPtr storesPtr : BitVec 64)
    (cap23 : Nat) (x28Val : BitVec 64) : Prop :=
  rb.sp = spF ∧ rb.x29 = fp ∧ rb.x19 = storesPtr ∧ rb.x20 = sretPtr ∧
  rb.x21 = 0xffffffffffffffff#64 ∧ rb.x23 = BitVec.ofNat 64 cap23 ∧ rb.x28 = x28Val ∧ RunSimdSaved rb0 rb

private abbrev SpkBaseRegs (rb0 rb : MachineRegs) (spF fp sretPtr storesPtr : BitVec 64)
    (cap23 : Nat) (ptr23 x28Val : BitVec 64) : Prop :=
  SpkBaseRegsNo24 rb0 rb spF fp sretPtr storesPtr cap23 x28Val ∧ rb.x24 = ptr23

/-! ## 4. Stages 1b–4 (`+0x0354 → +0x0e54 → +0x1018 → +0x10dc → +0x140c → +0x14c8`) -/

section SpkStages

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {γ : GName}
  (deps : KeygenRunDeps onExit pl ctx γ)
  (rb0 rb : MachineRegs) (spF fp sretPtr storesPtr : BitVec 64)
  (tape : List (BitVec 8)) (cap23 : Nat) (ptr23 x28Val : BitVec 64)
  (gid0 ma0 m0 paFloor saFloor remPhys remSlots remCap : Nat)
  (hpl : CliAllPlacement pl)
  (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hstack : 16384 ≤ remCap)

include deps hpl hsp_al hsp_bnd hstack

set_option maxHeartbeats 400000 in
private theorem run_prelude_0354_at
    (nextPtr : BitVec 64) (dqTape : Dfrac)
    (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hphys : stage1bPhys ≤ remPhys) (hslots : stage1bSlots ≤ remSlots)
    (hbase : SpkBaseRegs rb0 rb spF fp sretPtr storesPtr cap23 ptr23 x28Val)
    (hx26 : rb.x26.truncate 32 = keygenRegId tape) (hx27 : rb.x27 = spF + 0x1750#64) :
    let idKp := keygenCurveKeyPair tape 0; let regId := keygenRegId tape
    let spkKp := keygenCurveKeyPair tape 36; let spkPub := spkKp.publicKey.serialize
    let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0354#64) (pl.atomAddr cliRunAtom.id + 0x0e54#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        DirOwn (MallocngBlock γ) (storesPtr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full [] ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        ptsToUninit (spF + 0x260#64) 64 ∗ ptsToUninit (spF + 0x4d0#64) 64 ∗ ptsToUninit (spF + 0x1750#64) 32 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 36 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 36 tape.length)) (tape.drop 36) ∗
        Sha512HwStorageInv pl ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
      (∃ₛ (rb1 : MachineRegs) (spkPubPtr : BitVec 64),
        ⌜SpkBaseRegs rb0 rb1 spF fp sretPtr storesPtr cap23 ptr23 x28Val ∧
          rb1.x22 = 33#64 ∧ rb1.x25 = spkPubPtr ∧ rb1.x26 = spF + 0x260#64 ∧
          rb1.x27 = spF + 0x1750#64 ∧ spkPubPtr ≠ 0#64⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        DirOwn (MallocngBlock γ) (storesPtr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full
          [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize), (regIdFileBytes, le32 regId)] ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        PublicKeyAt (spF + 0x260#64) .full spkKp.publicKey ∗ PrivateKeyAt (spF + 0x280#64) .full spkKp.privateKey ∗
        ptsTo spkPubPtr .full spkPub ∗ MallocngBlock γ spkPubPtr 33 ∗
        ptsToU64 (spF + 0x4d0#64) .full 0#64 ∗ RustBoxSliceOwn (MallocngBlock γ) (spF + 0x4d8#64) .full spkSig ∗
        ptsToUninit (spF + 0x4e8#64) 40 ∗ ptsToUninit (spF + 0x1750#64) 32 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 132 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 132 tape.length)) (tape.drop 132) ∗
        Sha512HwStorageInv pl ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - stage1bPhys) (remSlots - stage1bSlots)) := by
  dsimp only; unfold ReachesAt
  rcases hbase with ⟨⟨hsp, hfp, hx19, hx20, hx21, hx23, hx28, hsimd⟩, hx24⟩
  have hcoins := hrm_to_coins hctx
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub0354Atom.id) (startOff := 0x0354) hpl.hrm.no_veneers
  have v04 := hnv cliRunSub0354Atom.id 0x04; have v28 := hnv cliRunSub0354Atom.id 0x28
  have v2c := hnv cliRunSub0354Atom.id 0x2c; have v38 := hnv cliRunSub0354Atom.id 0x38
  have v68 := hnv cliRunSub0354Atom.id 0x68; have v84 := hnv cliRunSub0354Atom.id 0x84
  have vc4 := hnv cliRunSub0354Atom.id 0xc4; have vdc := hnv cliRunSub0354Atom.id 0xdc
  have ve4 := hnv cliRunSub0354Atom.id 0xe4; have v108 := hnv cliRunSub0354Atom.id 0x108
  have hro50_ne : (shiftAtomPl pl cliRunAtom.id cliRunSub0354Atom.id 0x0354).atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_50AtomId =
      pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id :=
    shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub0354Atom.id lanon_003f00a79e91920624d59726495b7b90_50Atom.id 0x0354 (by decide)
  have hro13_ne : (shiftAtomPl pl cliRunAtom.id cliRunSub0354Atom.id 0x0354).atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_13AtomId =
      pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id :=
    shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub0354Atom.id lanon_003f00a79e91920624d59726495b7b90_13Atom.id 0x0354 (by decide)
  sep_rw [ctx_add_ro (hrm_ro_50 hctx) ro50_bytes_eq]; sym_open_inv as ⟨hro50_bnd⟩
  sep_rw [ctx_add_ro (hrm_ro_13 hctx) ro13_bytes_eq]; sym_open_inv as ⟨hro13_bnd⟩
  have hrb : rb = { rb with sp := spF, x29 := fp, x19 := storesPtr, x20 := sretPtr, x21 := 0xffffffffffffffff#64, x23 := BitVec.ofNat 64 cap23, x24 := ptr23, x27 := spF + 0x1750#64, x28 := x28Val } := by
    cases rb; dsimp only at hsp hfp hx19 hx20 hx21 hx23 hx24 hx27 hx28; rw [hsp, hfp, hx19, hx20, hx21, hx23, hx24, hx27, hx28]
  rw [hrb]
  sep_rw [(by unfold IdentityKeyPairAt IdentityKeyAt; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl :
    IdentityKeyPairAt (spF + 0x220#64) .full ⟨(keygenCurveKeyPair tape 0).publicKey⟩ (keygenCurveKeyPair tape 0).privateKey ⊢
      ⌜(spF + 0x220#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ PublicKeyAt (spF + 0x220#64) .full (keygenCurveKeyPair tape 0).publicKey ∗
      PrivateKeyAt (spF + 0x240#64) .full (keygenCurveKeyPair tape 0).privateKey)]
  sym_open_inv as ⟨hidkp64⟩
  have h4d0_24 : (spF + 0x4d0#64).toNat + 24 ≤ 2 ^ 64 := by fast_bv
  have h4d0_32 : (spF + 0x4d0#64).toNat + 32 ≤ 2 ^ 64 := by fast_bv
  have h1750_32 : (spF + 0x1750#64).toNat + 32 ≤ 2 ^ 64 := by fast_bv
  have hname : ∀ {x : BitVec 64}, x ≠ 0#64 → ∃ b : BitVec 64, x = b := fun _ => ⟨_, rfl⟩
  split_u spF + 0x4d0#64, [24, 40]
  refine reaches_enter_cliRunSub cliRunSub0354Atom 0x0354 0x00 cliRunSub0354Atom_ok rfl (by sep_frame; exact Entails.rfl) ?_
  -- 1. `PublicKey::serialize(sp + 0x220)` -> `Dir::put(pubDir, "identity-key")`
  sym_steps to 0x04
  have hp1_le : poolAllocPhys 33 ≤ remPhys := by unfold stage1bPhys at hphys; pm_omega
  have hs1_le : poolAllocSlots6400 33 ≤ remSlots := by unfold stage1bSlots at hslots; pm_omega
  sym_call (liftRunSymOk cliRunSub0354Atom 0x0354
    (deps.proto.public_key_serialize_ok (spF + 0x220#64) .full (keygenCurveKeyPair tape 0).publicKey gid0 ma0 m0 paFloor saFloor remPhys remSlots))
  step_simd_r; dsimp only [BoxSliceRegsOwn]; sym_open_inv as ⟨hidpk_63, hidpk_ne, hidpk_bnd, hidpk_len⟩
  obtain ⟨idPkPtr, hidPkPtr_eq⟩ := hname hidpk_ne; rw [hidPkPtr_eq] at hidpk_ne hidpk_bnd ⊢
  have hidpk_len33 : (keygenCurveKeyPair tape 0).publicKey.serialize.length = 33 := by simp [PublicKey.serialize]
  simp only [hidpk_len33, show (33 : Nat) ≠ 0 by decide, ↓reduceIte] at hidpk_63 hidpk_bnd hidpk_len ⊢
  split_u spF + 0x4d0#64, [8, 8, 8]; sym_steps to 0x28; rw [hro50_ne, hidpk_len]
  have hpack_idpk := pack_rustVecU8_exact (γ := γ) (spF + 0x4d0#64) idPkPtr (keygenCurveKeyPair tape 0).publicKey.serialize
    h4d0_24 (by rw [hidpk_len33]; decide) (by pm_omega) hidpk_ne (by rw [hidpk_len33]; exact hidpk_bnd)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, hidpk_len33] at hpack_idpk; sep_rw [hpack_idpk]
  let rp1 := remPhys - poolAllocPhys 33; let rs1 := remSlots - poolAllocSlots6400 33
  have hp2_le : dirPutStrPoolPhys 12 0 ≤ rp1 := by dsimp only [rp1]; unfold stage1bPhys at hphys; pm_omega
  have hs2_le : dirPutStrPoolSlots6400 12 0 ≤ rs1 := by dsimp only [rs1]; unfold stage1bSlots at hslots; pm_omega
  sym_call (liftRunAtomOk cliRunSub0354Atom 0x0354
    (deps.pool.dir_put_str_ok (storesPtr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id) (spF + 0x4d0#64) 6 .discarded []
      keygenPubIdentityKeyFileBytes (keygenCurveKeyPair tape 0).publicKey.serialize gid0 ma0 m0 paFloor saFloor rp1 rs1))
  step_simd_r
  -- 2. `shim`, `alloc(4)`, `str w26`, `Dir::put(pubDir, "registration-id")`
  sym_call (liftRunSymOk cliRunSub0354Atom 0x0354 (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt))
  step_simd_r; sym_steps to 0x38
  let rp2 := rp1 - dirPutStrPoolPhys 12 0; let rs2 := rs1 - dirPutStrPoolSlots6400 12 0
  have h4_le : 1 ≤ (4 : Nat) ∧ (4 : Nat) ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧ (1 : Nat) ≤ 16 ∧ (1 : Nat) ≤ (4 : Nat) := by decide
  have hp3_le : poolAllocPhys 4 ≤ rp2 := by dsimp only [rp2, rp1]; unfold stage1bPhys at hphys; pm_omega
  have hs3_le : poolAllocSlots6400 4 ≤ rs2 := by dsimp only [rs2, rs1]; unfold stage1bSlots at hslots; pm_omega
  sym_call (liftRunSymOk cliRunSub0354Atom 0x0354 (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 4 rp2 rs2))
  step_simd_r; sym_open_inv as ⟨hbuf4_ne, _, _, hbuf4_bnd⟩
  obtain ⟨buf4, hbuf4_eq⟩ := hname hbuf4_ne; rw [hbuf4_eq] at hbuf4_ne hbuf4_bnd ⊢
  split_u spF + 0x4d0#64, [8, 8, 8]
  sym_branch hoom4; · exfalso; exact hbuf4_ne (by simpa using hoom4)
  sym_steps to 0x68; rw [hro13_ne, hx26]
  have hpack_reg := pack_rustVecU8_exact (γ := γ) (spF + 0x4d0#64) buf4 (le32 (keygenRegId tape))
    h4d0_24 (by simp [le32]) (by simp [le32]) hbuf4_ne (by simpa [le32] using hbuf4_bnd)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, show (le32 (keygenRegId tape)).length = 4 from rfl] at hpack_reg
  sep_rw [hpack_reg]
  let rp3 := rp2 - poolAllocPhys 4; let rs3 := rs2 - poolAllocSlots6400 4
  have hp4_le : dirPutStrPoolPhys 15 1 ≤ rp3 := by dsimp only [rp3, rp2, rp1]; unfold stage1bPhys at hphys; pm_omega
  have hs4_le : dirPutStrPoolSlots6400 15 1 ≤ rs3 := by dsimp only [rs3, rs2, rs1]; unfold stage1bSlots at hslots; pm_omega
  rw [show dirUpsert [] keygenPubIdentityKeyFileBytes (keygenCurveKeyPair tape 0).publicKey.serialize =
    [(keygenPubIdentityKeyFileBytes, (keygenCurveKeyPair tape 0).publicKey.serialize)] from rfl]
  sym_call (liftRunAtomOk cliRunSub0354Atom 0x0354
    (deps.pool.dir_put_str_ok (storesPtr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) (spF + 0x4d0#64) 6 .discarded
      [(keygenPubIdentityKeyFileBytes, (keygenCurveKeyPair tape 0).publicKey.serialize)]
      regIdFileBytes (le32 (keygenRegId tape)) gid0 ma0 m0 paFloor saFloor rp3 rs3))
  step_simd_r
  -- 3. `spkKp`: zero `[sp+0x4d0..0x4f0)`, `Coins::fill_bytes(32)`, clamp, `derive_public_key_bytes`, `drop`
  merge_u spF + 0x4d0#64, 24, 40; split_u spF + 0x4d0#64, [16, 16, 32]
  sym_steps to 0x84
  forget_p spF + 0x4d0#64, 16, rfl; forget_p spF + 0x4e0#64, 16, rfl; merge_u spF + 0x4d0#64, 16, 16
  sym_call (liftRunSymOk cliRunSub0354Atom 0x0354
    (ratchet_coins_fill_bytes_uninit_sym_ok dqTape (spF + 0x4d0#64) (nextPtr + BitVec.ofNat 64 (Nat.min 36 tape.length)) 32 (tape.drop 36) hpl.coins hcoins))
  step_simd_r
  refine reaches_coins_merge pl nextPtr dqTape tape 36 32 68 (by decide) (by decide) (by sep_frame; exact Entails.rfl) ?_
  let raw1 := (coinsDraw (tape.drop 36) 32).1; have hraw1_32 : raw1.length = 32 := coinsDraw_fst_length _ 32
  let cl1Vec := clampScalar (tapeSliceVec tape 36 32); let cl1 := cl1Vec.toList; have hcl1_32 : cl1.length = 32 := cl1Vec.2
  rcases clamp_split32 hraw1_32 with ⟨b0, mid30, b31, hmid30, hraw_sp, hcl_sp⟩
  rw [show (⟨raw1, hraw1_32⟩ : List.Vector (BitVec 8) 32) = tapeSliceVec tape 36 32 from Subtype.ext (coinsDraw_eq_tapeSliceVec tape 36 32)] at hcl_sp
  sep_rw [(by rw [hraw_sp, ptsTo_split_1_30_1 _ b0 mid30 b31 hmid30]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl :
    ptsTo (spF + 0x4d0#64) .full raw1 ⊢ ptsToU8 (spF + 0x4d0#64) .full b0 ∗ ptsTo (spF + 0x4d1#64) .full mid30 ∗ ptsToU8 (spF + 0x4ef#64) .full b31)]
  sym_steps to 0xb4; rw [clamp_bfxil_u8 b31, clamp_and_f8_u8 b0]
  sep_rw [(by dsimp only [cl1, cl1Vec]; rw [hcl_sp, ptsTo_split_1_30_1 _ _ mid30 _ hmid30]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl :
    (ptsToU8 (spF + 0x4d0#64) .full (b0 &&& 0xf8#8) ∗ ptsTo (spF + 0x4d1#64) .full mid30 ∗ ptsToU8 (spF + 0x4ef#64) .full ((b31 &&& 0x7f#8) ||| 0x40#8)) ⊢
      ptsTo (spF + 0x4d0#64) .full cl1)]
  have hcl_sp := ptsTo_32_split_u128 (spF + 0x4d0#64) .full hcl1_32; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hcl_sp
  have h1750_sp := ptsTo_32_split_u128 (spF + 0x1750#64) .full hcl1_32; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1750_sp
  sep_rw [Entails.of_eq hcl_sp]; split_u spF + 0x1750#64, [16, 16]; split_u spF + 0x260#64, [32, 32]
  sym_steps to 0xc4; sep_rw [Entails.of_eq h1750_sp.symm]
  forget_p spF + 0x4d0#64, 16, rfl; forget_p spF + 0x4e0#64, 16, rfl
  merge_u spF + 0x4d0#64, 16, 16; merge_u spF + 0x4d0#64, 32, 32
  have h260_32 : (spF + 0x260#64).toNat + 32 ≤ 2 ^ 64 := by fast_bv
  sym_call (liftRunSymOk cliRunSub0354Atom 0x0354 (deps.crypto.derive_public_key_bytes_ok (spF + 0x260#64) (spF + 0x1750#64) .full cl1))
  step_simd_r; sep_rw [Entails.of_eq h1750_sp]; sym_steps to 0xdc
  sep_rw [Entails.of_eq h1750_sp.symm]; rw [leBytes128_pair_of_len32 hcl1_32]
  sym_call (liftRunSymOk cliRunSub0354Atom 0x0354 (deps.crypto.static_secret_drop_ok (spF + 0x1750#64) cl1))
  step_simd_r
  sep_rw [(by dsimp only [cl1, cl1Vec]; rw [keygenCurveKeyPair_pub_eq tape 36]; unfold PublicKeyAt; exact pure_sepConj_intro_left h260_32 Entails.rfl :
    ptsTo (spF + 0x260#64) .full (x25519Pubkey cl1) ⊢ PublicKeyAt (spF + 0x260#64) .full (keygenCurveKeyPair tape 36).publicKey)]
  sep_rw [(by dsimp only [cl1, cl1Vec]; rw [keygenCurveKeyPair_priv_eq tape 36]; unfold PrivateKeyAt; exact pure_sepConj_intro_left (by fast_bv) Entails.rfl :
    ptsTo (spF + 0x280#64) .full cl1 ⊢ PrivateKeyAt (spF + 0x280#64) .full (keygenCurveKeyPair tape 36).privateKey)]
  -- 4. `PublicKey::serialize(sp + 0x260)` -> `xeddsa_sign(sp + 0x4d0, idPriv, spkPub, coins)` -> `b.ne +0x0e54`
  sym_steps to 0xe4
  let rp4 := rp3 - dirPutStrPoolPhys 15 1; let rs4 := rs3 - dirPutStrPoolSlots6400 15 1
  have hp5_le : poolAllocPhys 33 ≤ rp4 := by dsimp only [rp4, rp3, rp2, rp1]; unfold stage1bPhys at hphys; pm_omega
  have hs5_le : poolAllocSlots6400 33 ≤ rs4 := by dsimp only [rs4, rs3, rs2, rs1]; unfold stage1bSlots at hslots; pm_omega
  sym_call (liftRunSymOk cliRunSub0354Atom 0x0354
    (deps.proto.public_key_serialize_ok (spF + 0x260#64) .full (keygenCurveKeyPair tape 36).publicKey gid0 ma0 m0 paFloor saFloor rp4 rs4))
  step_simd_r; dsimp only [BoxSliceRegsOwn]; sym_open_inv as ⟨hspk_63, hspk_ne, hspk_bnd, hspk_len⟩
  have hspk_len33 : (keygenCurveKeyPair tape 36).publicKey.serialize.length = 33 := by simp [PublicKey.serialize]
  simp only [hspk_len33, show (33 : Nat) ≠ 0 by decide, ↓reduceIte] at hspk_63 hspk_bnd hspk_len ⊢
  obtain ⟨spkPubPtr, hspkPtr_eq⟩ := hname hspk_ne; rw [hspkPtr_eq] at hspk_ne hspk_bnd ⊢
  split_u spF + 0x4d0#64, [24, 40]; sym_steps to 0x108; rw [hspk_len]
  let rp5 := rp4 - poolAllocPhys 33; let rs5 := rs4 - poolAllocSlots6400 33
  have hp6_le : poolAllocPhys 64 ≤ rp5 := by dsimp only [rp5, rp4, rp3, rp2, rp1]; unfold stage1bPhys at hphys; pm_omega
  have hs6_le : poolAllocSlots6400 64 ≤ rs5 := by dsimp only [rs5, rs4, rs3, rs2, rs1]; unfold stage1bSlots at hslots; pm_omega
  have hxed_atom := deps.crypto.xeddsa_sign_ok (spF + 0x4d0#64) (spF + 0x240#64) spkPubPtr (fp - 17#64)
    (nextPtr + BitVec.ofNat 64 (Nat.min 68 tape.length)) .full .full dqTape
    (keygenCurveKeyPair tape 0).privateKey (keygenCurveKeyPair tape 36).publicKey.serialize (tape.drop 68)
    gid0 ma0 m0 paFloor saFloor rp5 rs5
  rw [deps.crypto.sym_xeddsa_sign] at hxed_atom
  have h33_le : (keygenCurveKeyPair tape 36).publicKey.serialize.length ≤ 4096 := by rw [hspk_len33]; decide
  have hspk_bnd' : spkPubPtr.toNat + (keygenCurveKeyPair tape 36).publicKey.serialize.length ≤ 2 ^ 64 := by rw [hspk_len33]; exact hspk_bnd
  have hspk_len_bv : (33#64 : BitVec 64) = BitVec.ofNat 64 (keygenCurveKeyPair tape 36).publicKey.serialize.length := by rw [hspk_len33]
  sym_call (liftRunAtomOk cliRunSub0354Atom 0x0354 hxed_atom)
  step_simd_r
  refine reaches_coins_merge pl nextPtr dqTape tape 68 64 132 (by decide) (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x114; sym_branch hne1
  refine reaches_exit_cliRunSub_bv cliRunSub0354Atom 0x0354 0xb00#64 0x0e54#64 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_drop_ro (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id) .discarded keygenPubIdentityKeyFileBytes) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_drop_ro (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) .discarded regIdFileBytes) (by sep_frame; exact Entails.rfl) ?_
  sep_rw [(by unfold IdentityKeyPairAt IdentityKeyAt; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact pure_sepConj_intro_left hidkp64 Entails.rfl :
    (PublicKeyAt (spF + 0x220#64) .full (keygenCurveKeyPair tape 0).publicKey ∗ PrivateKeyAt (spF + 0x240#64) .full (keygenCurveKeyPair tape 0).privateKey) ⊢
      IdentityKeyPairAt (spF + 0x220#64) .full ⟨(keygenCurveKeyPair tape 0).publicKey⟩ (keygenCurveKeyPair tape 0).privateKey)]
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
  refine Entails.trans ?_ (sepExists_intro _ spkPubPtr)
  rw [show dirUpsert [(keygenPubIdentityKeyFileBytes, (keygenCurveKeyPair tape 0).publicKey.serialize)] regIdFileBytes (le32 (keygenRegId tape)) =
      [(keygenPubIdentityKeyFileBytes, (keygenCurveKeyPair tape 0).publicKey.serialize), (regIdFileBytes, le32 (keygenRegId tape))] by
        simp [dirUpsert, keygenPubIdentityKeyFileBytes, regIdFileBytes],
      show rp5 - poolAllocPhys 64 = remPhys - stage1bPhys by dsimp only [rp5, rp4, rp3, rp2, rp1]; unfold stage1bPhys; pm_omega,
      show rs5 - poolAllocSlots6400 64 = remSlots - stage1bSlots by dsimp only [rs5, rs4, rs3, rs2, rs1]; unfold stage1bSlots; pm_omega,
      tapeSliceVec_drop]
  refine pure_sepConj_intro_left ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩, rfl⟩, rfl, rfl, rfl, rfl, hspk_ne⟩ ?_
  sep_cancel

set_option maxHeartbeats 400000 in
private theorem run_prelude_0e54_at
    (spkPubPtr : BitVec 64)
    (hphys : stage2Phys ≤ remPhys) (hslots : stage2Slots ≤ remSlots)
    (hbase : SpkBaseRegs rb0 rb spF fp sretPtr storesPtr cap23 ptr23 x28Val)
    (hx22 : rb.x22 = 33#64) (hx25 : rb.x25 = spkPubPtr) (hx26 : rb.x26 = spF + 0x260#64)
    (hx27 : rb.x27 = spF + 0x1750#64) (hspk_ne : spkPubPtr ≠ 0#64) :
    let idKp := keygenCurveKeyPair tape 0; let spkKp := keygenCurveKeyPair tape 36
    let spkPub := spkKp.publicKey.serialize
    let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0e54#64) (pl.atomAddr cliRunAtom.id + 0x1018#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x1b0#64) 8 ∗ ptsToUninit (spF + 0x1b8#64) 16 ∗
        PublicKeyAt (spF + 0x260#64) .full spkKp.publicKey ∗ PrivateKeyAt (spF + 0x280#64) .full spkKp.privateKey ∗
        ptsTo spkPubPtr .full spkPub ∗ MallocngBlock γ spkPubPtr 33 ∗
        ptsToU64 (spF + 0x4d0#64) .full 0#64 ∗ RustBoxSliceOwn (MallocngBlock γ) (spF + 0x4d8#64) .full spkSig ∗
        ptsToUninit (spF + 0x4e8#64) 40 ∗ ptsToUninit (spF + 0x1750#64) 32 ∗ ptsToUninit (spF + 0x23b0#64) 24 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
      (∃ₛ (rb1 : MachineRegs) (spkSigPtr : BitVec 64),
        ⌜SpkBaseRegs rb0 rb1 spF fp sretPtr storesPtr cap23 ptr23 x28Val ∧
          rb1.x22 = 1#64 ∧ rb1.x26 = 64#64 ∧ rb1.x27 = spF + 0x1750#64 ∧
          spkSigPtr ≠ 0#64 ∧ spkSigPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToU64 (spF + 0x1b0#64) .full ptr23 ∗ ptsToU64 (spF + 0x1b8#64) .full spkSigPtr ∗ ptsToU64 (spF + 0x1c0#64) .full 64#64 ∗
        ptsTo spkSigPtr .full spkSig ∗ MallocngBlock γ spkSigPtr 64 ∗
        ptsToUninit (spF + 0x260#64) 64 ∗ ptsToUninit (spF + 0x4d0#64) 64 ∗
        RustVecU8Own (MallocngBlock γ) (spF + 0x1750#64) .full spkKp.privateKey.bytes.toList ∗
        ptsToUninit (spF + 0x1768#64) 8 ∗ RustVecU8Own (MallocngBlock γ) (spF + 0x23b0#64) .full spkPub ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - stage2Phys) (remSlots - stage2Slots)) := by
  dsimp only; unfold ReachesAt
  rcases hbase with ⟨⟨hsp, hfp, hx19, hx20, hx21, hx23, hx28, hsimd⟩, hx24⟩
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub0e54Atom.id) (startOff := 0x0e54) hpl.hrm.no_veneers
  have v1c := hnv cliRunSub0e54Atom.id 0x1c; have v2c := hnv cliRunSub0e54Atom.id 0x2c; have v3c := hnv cliRunSub0e54Atom.id 0x3c
  let idKp := keygenCurveKeyPair tape 0; let spkKp := keygenCurveKeyPair tape 36
  let spkPub := spkKp.publicKey.serialize
  let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
  have hsig_len : spkSig.length = 64 := List.Vector.toList_length _
  have hpub_len : spkPub.length = 33 := by simp [spkPub, PublicKey.serialize]
  sep_rw [(by unfold RustBoxSliceOwn; rw [hsig_len]; simp only [show (64 : Nat) ≠ 0 by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl :
    RustBoxSliceOwn (MallocngBlock γ) (spF + 0x4d8#64) .full spkSig ⊢
      ∃ₛ spkSigPtr : BitVec 64, ⌜(spF + 0x4d8#64).toNat + 16 ≤ 2 ^ 64 ∧ 64 < 2 ^ 63 ∧ spkSigPtr ≠ 0#64 ∧ spkSigPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗
        ptsToU64 (spF + 0x4d8#64) .full spkSigPtr ∗ ptsToU64 (spF + 0x4e0#64) .full 64#64 ∗ ptsTo spkSigPtr .full spkSig ∗ MallocngBlock γ spkSigPtr 64)]
  sym_open_inv as ⟨spkSigPtr, _, _, hsig_ne, hsig_bnd⟩
  have hrb : rb = { rb with sp := spF, x29 := fp, x19 := storesPtr, x20 := sretPtr, x21 := 0xffffffffffffffff#64, x22 := 33#64, x23 := BitVec.ofNat 64 cap23, x24 := ptr23, x25 := spkPubPtr, x26 := spF + 0x260#64, x27 := spF + 0x1750#64, x28 := x28Val } := by
    cases rb; dsimp only at hsp hfp hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28; rw [hsp, hfp, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28]
  rw [hrb]
  refine reaches_enter_cliRunSub cliRunSub0e54Atom 0x0e54 0x00 cliRunSub0e54Atom_ok rfl (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x1c
  sep_rw [(by rw [ptsTo_append (by simp [Arm64.leBytes64])]; simp only [BitVec.add_assoc]; exact Entails.rfl :
    ptsTo (spF + 0x1b8#64) .full (Arm64.leBytes64 spkSigPtr ++ Arm64.leBytes64 64#64) ⊢
      ptsToU64 (spF + 0x1b8#64) .full spkSigPtr ∗ ptsToU64 (spF + 0x1c0#64) .full 64#64)]
  forget_p spkPubPtr, 33, hpub_len
  sym_call (liftRunSymOk cliRunSub0e54Atom 0x0e54 (deps.pool.rust_dealloc_ok spkPubPtr 33 gid0 ma0 m0 paFloor saFloor remPhys remSlots))
  step_simd_r
  have h23b0_24 : (spF + 0x23b0#64).toNat + 24 ≤ 2 ^ 64 := by fast_bv
  have hp1_le : 2 * poolAllocPhys 33 ≤ remPhys := by unfold stage2Phys at hphys; pm_omega
  have hs1_le : 2 * poolAllocSlots6400 33 ≤ remSlots := by unfold stage2Slots at hslots; pm_omega
  sym_steps to 0x2c
  sym_call (liftRunSymOk cliRunSub0e54Atom 0x0e54
    (deps.proto.curve_pub_key_serde_ok (spF + 0x23b0#64) (spF + 0x260#64) .full spkKp.publicKey gid0 ma0 m0 paFloor saFloor remPhys remSlots))
  step_simd_r; split_u spF + 0x1750#64, [24, 8]
  have h1750_24 : (spF + 0x1750#64).toNat + 24 ≤ 2 ^ 64 := by fast_bv
  let rp1 := remPhys - 2 * poolAllocPhys 33; let rs1 := remSlots - 2 * poolAllocSlots6400 33
  have hp2_le : poolAllocPhys 32 ≤ rp1 := by dsimp only [rp1]; unfold stage2Phys at hphys; pm_omega
  have hs2_le : poolAllocSlots6400 32 ≤ rs1 := by dsimp only [rs1]; unfold stage2Slots at hslots; pm_omega
  sym_steps to 0x3c
  sym_call (liftRunSymOk cliRunSub0e54Atom 0x0e54
    (deps.proto.curve_priv_key_serde_ok (spF + 0x1750#64) (spF + 0x280#64) .full spkKp.privateKey gid0 ma0 m0 paFloor saFloor rp1 rs1))
  step_simd_r; sym_steps to 0x4c; sym_branch hcbnz
  refine reaches_exit_cliRunSub_bv cliRunSub0e54Atom 0x0e54 0x1c4#64 0x1018#64 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sep_rw [(by unfold PublicKeyAt; exact pure_sepConj_elim_left fun _ => Entails.rfl : PublicKeyAt (spF + 0x260#64) .full spkKp.publicKey ⊢ ptsTo (spF + 0x260#64) .full spkKp.publicKey.bytes.toList)]
  sep_rw [(by unfold PrivateKeyAt; exact pure_sepConj_elim_left fun _ => Entails.rfl : PrivateKeyAt (spF + 0x280#64) .full spkKp.privateKey ⊢ ptsTo (spF + 0x280#64) .full spkKp.privateKey.bytes.toList)]
  forget_p spF + 0x260#64, 32, List.Vector.toList_length _; forget_p spF + 0x280#64, 32, List.Vector.toList_length _
  merge_u spF + 0x260#64, 32, 32
  forget_u64 spF + 0x4d0#64, 0#64; forget_u64 spF + 0x4d8#64, spkSigPtr; forget_u64 spF + 0x4e0#64, 64#64
  merge_u spF + 0x4d0#64, 8, 8; merge_u spF + 0x4d0#64, 16, 8; merge_u spF + 0x4d0#64, 24, 40
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
  refine Entails.trans ?_ (sepExists_intro _ spkSigPtr)
  rw [show rp1 - poolAllocPhys 32 = remPhys - stage2Phys by dsimp only [rp1]; unfold stage2Phys; pm_omega,
      show rs1 - poolAllocSlots6400 32 = remSlots - stage2Slots by dsimp only [rs1]; unfold stage2Slots; pm_omega]
  refine pure_sepConj_intro_left ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩, rfl⟩, rfl, rfl, rfl, hsig_ne, hsig_bnd⟩ ?_
  sep_cancel

set_option maxHeartbeats 600000 in
private theorem run_prelude_1018_at
    (spkSigPtr : BitVec 64)
    (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hphys : stage3Phys ≤ remPhys) (hslots : stage3Slots ≤ remSlots)
    (hbase : SpkBaseRegs rb0 rb spF fp sretPtr storesPtr cap23 ptr23 x28Val)
    (hx22 : rb.x22 = 1#64) (hx26 : rb.x26 = 64#64) (hx27 : rb.x27 = spF + 0x1750#64)
    (hsig_ne : spkSigPtr ≠ 0#64) (hsig_bnd : spkSigPtr.toNat + 64 ≤ 2 ^ 64) :
    let idKp := keygenCurveKeyPair tape 0; let spkKp := keygenCurveKeyPair tape 36
    let spkPub := spkKp.publicKey.serialize; let spkPriv := spkKp.privateKey.bytes.toList
    let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
    let spkRec : SignedPreKeyRecordStructure := { id := 1#32, publicKey := spkPub, privateKey := spkPriv, signature := spkSig, timestamp := 0#64 }
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x1018#64) (pl.atomAddr cliRunAtom.id + 0x10dc#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        DirOwn (MallocngBlock γ) (storesPtr + 80#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full [] ∗
        ptsToU64 (spF + 0x1b8#64) .full spkSigPtr ∗ ptsToU64 (spF + 0x1c0#64) .full 64#64 ∗
        ptsTo spkSigPtr .full spkSig ∗ MallocngBlock γ spkSigPtr 64 ∗
        ptsToUninit (spF + 0x2a0#64) 88 ∗ ptsToUninit (spF + 0x4d0#64) 64 ∗
        RustVecU8Own (MallocngBlock γ) (spF + 0x1750#64) .full spkPriv ∗ ptsToUninit (spF + 0x1768#64) 8 ∗
        RustVecU8Own (MallocngBlock γ) (spF + 0x23b0#64) .full spkPub ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
      (∃ₛ (rb1 : MachineRegs) (pkCap : Nat) (pkPtr spkSigCopy1 : BitVec 64) (pad4 : List (BitVec 8)),
        ⌜SpkBaseRegsNo24 rb0 rb1 spF fp sretPtr storesPtr cap23 x28Val ∧
          rb1.x22 = 1#64 ∧ rb1.x24 = spF + 0x4d0#64 ∧ rb1.x25 = spkSigCopy1 ∧
          rb1.x26 = 64#64 ∧ rb1.x27 = spF + 0x1750#64 ∧
          33 ≤ pkCap ∧ pkCap < 2 ^ 63 ∧ pkPtr ≠ 0#64 ∧ pkPtr.toNat + pkCap ≤ 2 ^ 64 ∧
          spkSigCopy1 ≠ 0#64 ∧ spkSigCopy1.toNat + 64 ≤ 2 ^ 64 ∧ pad4.length = 4⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        DirOwn (MallocngBlock γ) (storesPtr + 80#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full
          [(decimalBytes 1, SignedPreKeyRecordStructure.encode spkRec)] ∗
        RustBoxSliceOwn (MallocngBlock γ) (spF + 0x1b8#64) .full spkSig ∗
        ptsToU64 (spF + 0x2a0#64) .full (BitVec.ofNat 64 pkCap) ∗ ptsToU64 (spF + 0x2a8#64) .full pkPtr ∗
        ptsToU64 (spF + 0x2b0#64) .full 33#64 ∗ ptsTo pkPtr .full spkPub ∗ VecU8Tail (MallocngBlock γ) pkCap pkPtr .full spkPub ∗
        RustVecU8Own (MallocngBlock γ) (spF + 0x2b8#64) .full spkPriv ∗
        ptsToU64 (spF + 0x2d0#64) .full 64#64 ∗ ptsToU64 (spF + 0x2d8#64) .full spkSigCopy1 ∗
        ptsToU64 (spF + 0x2e0#64) .full 64#64 ∗ ptsTo spkSigCopy1 .full spkSig ∗ MallocngBlock γ spkSigCopy1 64 ∗
        ptsToU64 (spF + 0x2e8#64) .full 0#64 ∗ ptsToU32 (spF + 0x2f0#64) .full 1#32 ∗ ptsTo (spF + 0x2f4#64) .full pad4 ∗
        ptsToUninit (spF + 0x4d0#64) 64 ∗ ptsToUninit (spF + 0x1750#64) 32 ∗ ptsToUninit (spF + 0x23b0#64) 24 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - stage3Phys) (remSlots - stage3Slots)) := by
  dsimp only; unfold ReachesAt
  rcases hbase with ⟨⟨hsp, hfp, hx19, hx20, hx21, hx23, hx28, hsimd⟩, hx24⟩
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub1018Atom.id) (startOff := 0x1018) hpl.hrm.no_veneers
  have v00 := hnv cliRunSub1018Atom.id 0x00; have v0c := hnv cliRunSub1018Atom.id 0x0c
  have v20 := hnv cliRunSub1018Atom.id 0x20; have v88 := hnv cliRunSub1018Atom.id 0x88
  have vac := hnv cliRunSub1018Atom.id 0xac; have vc0 := hnv cliRunSub1018Atom.id 0xc0
  let idKp := keygenCurveKeyPair tape 0; let spkKp := keygenCurveKeyPair tape 36
  let spkPub := spkKp.publicKey.serialize; let spkPriv := spkKp.privateKey.bytes.toList
  let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
  let spkRec : SignedPreKeyRecordStructure := { id := 1#32, publicKey := spkPub, privateKey := spkPriv, signature := spkSig, timestamp := 0#64 }
  have hpub_len : spkPub.length = 33 := by simp [spkPub, PublicKey.serialize]
  have hpriv_len : spkPriv.length = 32 := List.Vector.toList_length _
  have hsig_len : spkSig.length = 64 := List.Vector.toList_length _
  have henc_len : (SignedPreKeyRecordStructure.encode spkRec).length = 137 := spkRec_encode_len hpub_len hpriv_len hsig_len
  have hrb : rb = { rb with sp := spF, x29 := fp, x19 := storesPtr, x20 := sretPtr, x21 := 0xffffffffffffffff#64, x22 := 1#64, x23 := BitVec.ofNat 64 cap23, x24 := ptr23, x26 := 64#64, x27 := spF + 0x1750#64, x28 := x28Val } := by
    cases rb; dsimp only at hsp hfp hx19 hx20 hx21 hx22 hx23 hx24 hx26 hx27 hx28; rw [hsp, hfp, hx19, hx20, hx21, hx22, hx23, hx24, hx26, hx27, hx28]
  rw [hrb]
  refine reaches_enter_cliRunSub cliRunSub1018Atom 0x1018 0x00 cliRunSub1018Atom_ok rfl (by sep_frame; exact Entails.rfl) ?_
  -- 1. `shim`, `alloc(64)` -> `spkSigCopy1`, `memcpy(spkSigCopy1, spkSigPtr, 64)`
  sym_call (liftRunSymOk cliRunSub1018Atom 0x1018 (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt))
  step_simd_r; sym_steps to 0x0c
  have h64_le : 1 ≤ (64 : Nat) ∧ (64 : Nat) ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧ (1 : Nat) ≤ 16 ∧ (1 : Nat) ≤ (64 : Nat) := by decide
  obtain ⟨hp1_le, hp2_le', hp3_le', hp4_le', hp_end⟩ := budget4 hphys
  obtain ⟨hs1_le, hs2_le', hs3_le', hs4_le', hs_end⟩ := budget4 hslots
  sym_call (liftRunSymOk cliRunSub1018Atom 0x1018 (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 64 remPhys remSlots))
  step_simd_r; sym_open_inv as ⟨hsig1_ne, _, _, hsig1_bnd⟩
  have hname : ∀ {x : BitVec 64}, x ≠ 0#64 → ∃ b : BitVec 64, x = b := fun _ => ⟨_, rfl⟩
  obtain ⟨spkSigCopy1, hsig1_eq⟩ := hname hsig1_ne; rw [hsig1_eq] at hsig1_ne hsig1_bnd ⊢
  sym_branch hoom1; · exfalso; exact hsig1_ne (by simpa using hoom1)
  sym_steps to 0x20
  have hsig_len_bv : (64#64 : BitVec 64) = BitVec.ofNat 64 spkSig.length := by rw [hsig_len]
  have hsig_bnd' : spkSigPtr.toNat + spkSig.length ≤ 2 ^ 64 := by rw [hsig_len]; exact hsig_bnd
  have hsig1_bnd64 : spkSigCopy1.toNat + 64 ≤ 2 ^ 64 := by pm_omega
  have hsig1_bnd' : spkSigCopy1.toNat + spkSig.length ≤ 2 ^ 64 := by rw [hsig_len]; exact hsig1_bnd64
  rw [show ptsToUninit spkSigCopy1 64 = ptsToUninit spkSigCopy1 spkSig.length by rw [hsig_len]]
  sym_call (liftRunSymOk cliRunSub1018Atom 0x1018 (AbiCallOk.mono_ctx (hrm_to_memcpy hctx) (memcpy_uninit_sym_ok .full spkSig hpl.hrm.sym_memcpy)))
  step_simd_r
  sep_rw [(by unfold RustBoxSliceOwn; refine Entails.trans ?_ (sepExists_intro _ spkSigPtr); rw [hsig_len]
              refine pure_sepConj_intro_left ⟨by fast_bv, by decide, hsig_ne, hsig_bnd⟩ ?_
              simp only [show (64 : Nat) ≠ 0 by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel :
    (ptsToU64 (spF + 0x1b8#64) .full spkSigPtr ∗ ptsToU64 (spF + 0x1c0#64) .full 64#64 ∗ ptsTo spkSigPtr .full spkSig ∗ MallocngBlock γ spkSigPtr 64) ⊢
      RustBoxSliceOwn (MallocngBlock γ) (spF + 0x1b8#64) .full spkSig)]
  -- 2. Open `spkPub` (`spF + 0x23b0`) and `spkPriv` (`spF + 0x1750`) and move into `spF + 0x2a0`
  sep_rw [rustVecU8Own_open_slice (MallocngBlock γ) (spF + 0x23b0#64) .full spkPub]
  sym_open_inv as ⟨pkCap, pkPtr, _, hpk_le, hpk_63, hpk_ne, hpk_bnd⟩; rw [hpub_len] at hpk_le ⊢
  sep_rw [rustVecU8Own_open_slice (MallocngBlock γ) (spF + 0x1750#64) .full spkPriv]
  sym_open_inv as ⟨skCap, skPtr, _, hsk_le, hsk_63, hsk_ne, hsk_bnd⟩; rw [hpriv_len] at hsk_le ⊢
  sep_rw [(by rw [ptsToU128_append64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl :
    (ptsToU64 (spF + 0x23b0#64) .full (BitVec.ofNat 64 pkCap) ∗ ptsToU64 (spF + 0x23b8#64) .full pkPtr) ⊢ ptsToU128 (spF + 0x23b0#64) .full (pkPtr ++ BitVec.ofNat 64 pkCap))]
  sep_rw [(by rw [ptsToU128_append64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl :
    (ptsToU64 (spF + 0x1750#64) .full (BitVec.ofNat 64 skCap) ∗ ptsToU64 (spF + 0x1758#64) .full skPtr) ⊢ ptsToU128 (spF + 0x1750#64) .full (skPtr ++ BitVec.ofNat 64 skCap))]
  split_u spF + 0x4d0#64, [8, 8, 8, 16, 8, 16]; split_u spF + 0x2a0#64, [32, 16, 8, 8, 8, 8, 4, 4]
  sym_steps to 0x58
  sep_rw [(by rw [ptsToU128_append64 (spF + 0x4e8#64), ptsToU128_append64 (spF + 0x4e0#64), ptsToU128_append64 (spF + 0x4f0#64)]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel :
    (ptsToU64 (spF + 0x4e0#64) .full 33#64 ∗ ptsToU128 (spF + 0x4e8#64) .full (skPtr ++ BitVec.ofNat 64 skCap) ∗ ptsToU64 (spF + 0x4f8#64) .full 32#64) ⊢
      (ptsToU128 (spF + 0x4e0#64) .full (BitVec.ofNat 64 skCap ++ 33#64) ∗ ptsToU128 (spF + 0x4f0#64) .full (32#64 ++ skPtr)))]
  sym_steps to 0x80
  forget_p spF + 0x4e0#64, 16, rfl; forget_p spF + 0x4f0#64, 16, rfl
  split_u spF + 0x4e0#64, [8, 8]; merge_u spF + 0x4e8#64, 8, 16; merge_u spF + 0x4e8#64, 24, 16
  sym_steps to 0x88
  -- 3. `do_reserve_fresh_u8(sp + 0x4d0, 0, 1, 1, 1)` -> `"1"` String
  let rp1 := remPhys - poolAllocPhys 64; let rs1 := remSlots - poolAllocSlots6400 64
  have hp2_le : poolAllocPhys (Nat.max 8 (0 + 1)) ≤ rp1 := hp2_le'
  have hs2_le : poolAllocSlots6400 (Nat.max 8 (0 + 1)) ≤ rs1 := hs2_le'
  have h4d0_16 : (spF + 0x4d0#64).toNat + 16 ≤ 2 ^ 64 := by fast_bv
  sym_call (liftRunAtomOk cliRunSub1018Atom 0x1018 (deps.pool.do_reserve_fresh_u8_ok (spF + 0x4d0#64) 1#64 gid0 ma0 m0 paFloor saFloor 0 1 rp1 rs1))
  step_simd_r; sym_open_inv as ⟨oneBuf, hone_ne, _, _, hone_bnd⟩
  simp only [show Nat.max 8 1 = 8 from rfl] at hone_bnd ⊢
  split_u oneBuf, [1, 7]
  forget_p spF + 0x1750#64, 16, rfl; forget_u64 spF + 0x1760#64, 32#64
  forget_p spF + 0x23b0#64, 16, rfl; forget_u64 spF + 0x23c0#64, 33#64; merge_u spF + 0x23b0#64, 16, 8
  sym_steps to 0xa0
  sep_rw [(by rw [ptsToU128_append64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl :
    (ptsToU64 (spF + 0x4d0#64) .full 8#64 ∗ ptsToU64 (spF + 0x4d8#64) .full oneBuf) ⊢ ptsToU128 (spF + 0x4d0#64) .full (oneBuf ++ 8#64))]
  sym_steps to 0xac
  sep_rw [(by rw [ptsToU128_append64, show decimalBytes 1 = [0x31#8] by unfold decimalBytes; decide]
              unfold RustVecU8Own; refine Entails.trans ?_ (sepExists_intro _ 8); refine Entails.trans ?_ (sepExists_intro _ oneBuf)
              refine pure_sepConj_intro_left ⟨by fast_bv, by decide, by decide, hone_ne, hone_bnd⟩ ?_
              simp only [List.length_singleton, show (8 : Nat) ≠ 0 by decide, ↓reduceIte, show 8 - 1 = 7 from rfl, BitVec.add_assoc, BitVec.reduceAdd]
              dsimp only [ptsToU8]; sep_cancel :
    (ptsToU128 (spF + 0x1750#64) .full (oneBuf ++ 8#64) ∗ ptsToU64 (spF + 0x1760#64) .full 1#64 ∗
      ptsToU8 oneBuf .full 0x31#8 ∗ ptsToUninit (oneBuf + 1#64) 7 ∗ MallocngBlock γ oneBuf 8) ⊢
      RustVecU8Own (MallocngBlock γ) (spF + 0x1750#64) .full (decimalBytes 1))]
  forget_p spF + 0x4d0#64, 16, rfl; forget_u64 spF + 0x4e0#64, 0#64; merge_u spF + 0x4d0#64, 16, 8
  -- 4. Borrow `spkRec` `.own Qp.half` across `cliSpkEncodeToVecAtom`
  sep_rw [(by rw [ptsTo_append (by simp [Arm64.leBytes128])]; simp only [AtomSep.length_leBytes128, sepConj_assoc]
              change (ptsToU128 (spF + 0x2a0#64) .full (pkPtr ++ BitVec.ofNat 64 pkCap) ∗
                ptsToU128 ((spF + 0x2a0#64) + 16#64) .full (BitVec.ofNat 64 skCap ++ 33#64) ∗
                ptsToU128 (spF + 0x2c0#64) .full (32#64 ++ skPtr)) ⊢ _
              rw [ptsToU128_append64 (spF + 0x2a0#64), ptsToU128_append64 ((spF + 0x2a0#64) + 16#64), ptsToU128_append64 (spF + 0x2c0#64)]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel :
    (ptsTo (spF + 0x2a0#64) .full (Arm64.leBytes128 (pkPtr ++ BitVec.ofNat 64 pkCap) ++ Arm64.leBytes128 (BitVec.ofNat 64 skCap ++ 33#64)) ∗
      ptsToU128 (spF + 0x2c0#64) .full (32#64 ++ skPtr)) ⊢
      (ptsToU64 (spF + 0x2a0#64) .full (BitVec.ofNat 64 pkCap) ∗ ptsToU64 (spF + 0x2a8#64) .full pkPtr ∗ ptsToU64 (spF + 0x2b0#64) .full 33#64 ∗
       ptsToU64 (spF + 0x2b8#64) .full (BitVec.ofNat 64 skCap) ∗ ptsToU64 (spF + 0x2c0#64) .full skPtr ∗ ptsToU64 (spF + 0x2c8#64) .full 32#64))]
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) (Reaches.materialize_uninit (spF + 0x2f4#64) 4 fun pad4 hpad4 => ?_)
  have hpk_b := rustVecU8_borrow_half (MallocngBlock γ) (hdrPtr := spF + 0x2a0#64) (bufPtr := pkPtr) (cap := pkCap) (bs := spkPub) (by fast_bv) (by rw [hpub_len]; exact hpk_le) hpk_63 hpk_ne hpk_bnd
  have hsk_b := rustVecU8_borrow_half (MallocngBlock γ) (hdrPtr := spF + 0x2b8#64) (bufPtr := skPtr) (cap := skCap) (bs := spkPriv) (by fast_bv) (by rw [hpriv_len]; exact hsk_le) hsk_63 hsk_ne hsk_bnd
  have hsig_b := rustVecU8_borrow_half (MallocngBlock γ) (hdrPtr := spF + 0x2d0#64) (bufPtr := spkSigCopy1) (cap := 64) (bs := spkSig) (by fast_bv) (by rw [hsig_len]) (by decide) hsig1_ne hsig1_bnd64
  simp only [BitVec.add_assoc, BitVec.reduceAdd, hpub_len, hpriv_len, hsig_len] at hpk_b hsk_b hsig_b
  sep_rw [hpk_b]; sep_rw [hsk_b]
  sep_rw [(by unfold VecU8Tail; rw [hsig_len]; simp only [show (64 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]; sep_cancel :
    MallocngBlock γ spkSigCopy1 64 ⊢ VecU8Tail (MallocngBlock γ) 64 spkSigCopy1 .full spkSig)]
  sep_rw [hsig_b]
  sep_rw [Entails.of_eq (ptsTo_half_split (spF + 0x2e8#64) (Arm64.leBytes64 0#64))]
  sep_rw [Entails.of_eq (ptsTo_half_split (spF + 0x2f0#64) (Arm64.leBytes32 1#32))]
  sep_rw [Entails.of_eq (ptsTo_half_split (spF + 0x2f4#64) pad4)]
  sep_rw [(by unfold SignedPreKeyRecordStructureOwn; refine Entails.trans ?_ (sepExists_intro _ pad4)
              refine pure_sepConj_intro_left ⟨by fast_bv, hpad4⟩ ?_; simp only [spkRec, BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel :
    (RustVecU8Own (MallocngBlock γ) (spF + 0x2a0#64) (.own Qp.half) spkPub ∗ RustVecU8Own (MallocngBlock γ) (spF + 0x2b8#64) (.own Qp.half) spkPriv ∗
      RustVecU8Own (MallocngBlock γ) (spF + 0x2d0#64) (.own Qp.half) spkSig ∗ ptsToU64 (spF + 0x2e8#64) (.own Qp.half) 0#64 ∗
      ptsToU32 (spF + 0x2f0#64) (.own Qp.half) 1#32 ∗ ptsTo (spF + 0x2f4#64) (.own Qp.half) pad4) ⊢
      SignedPreKeyRecordStructureOwn (MallocngBlock γ) (spF + 0x2a0#64) (.own Qp.half) spkRec)]
  let rp2 := rp1 - poolAllocPhys 8; let rs2 := rs1 - poolAllocSlots6400 8
  have hspk_p : spkEncodeToVecPoolPhys spkRec = poolAllocPhys 137 + 1024 := by unfold spkEncodeToVecPoolPhys; rw [henc_len]
  have hspk_s : spkEncodeToVecPoolSlots6400 spkRec = poolAllocSlots6400 137 + 1024 := by unfold spkEncodeToVecPoolSlots6400; rw [henc_len]
  have hp3_le : spkEncodeToVecPoolPhys spkRec ≤ rp2 := by rw [hspk_p]; exact hp3_le'
  have hs3_le : spkEncodeToVecPoolSlots6400 spkRec ≤ rs2 := by rw [hspk_s]; exact hs3_le'
  have henc_le30 : (SignedPreKeyRecordStructure.encode spkRec).length ≤ 2 ^ 30 := by rw [henc_len]; decide
  have h4d0_24 : (spF + 0x4d0#64).toNat + 24 ≤ 2 ^ 64 := by fast_bv
  sym_call (liftRunAtomOk cliRunSub1018Atom 0x1018
    (deps.cli.spk_encode_to_vec_ok (spF + 0x4d0#64) (spF + 0x2a0#64) (.own Qp.half) spkRec gid0 ma0 m0 paFloor saFloor rp2 rs2))
  step_simd_r
  -- Unborrow `spkRec` back to `.full`
  sep_rw [(by unfold SignedPreKeyRecordStructureOwn; refine sepExists_mono fun p4 => pure_sepConj_elim_left fun ⟨_, hp4⟩ => ?_
              refine pure_sepConj_intro_left hp4 ?_; simp only [spkRec, BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel :
    SignedPreKeyRecordStructureOwn (MallocngBlock γ) (spF + 0x2a0#64) (.own Qp.half) spkRec ⊢
      ∃ₛ pad4' : List (BitVec 8), ⌜pad4'.length = 4⌝ ∗ RustVecU8Own (MallocngBlock γ) (spF + 0x2a0#64) (.own Qp.half) spkPub ∗
        RustVecU8Own (MallocngBlock γ) (spF + 0x2b8#64) (.own Qp.half) spkPriv ∗ RustVecU8Own (MallocngBlock γ) (spF + 0x2d0#64) (.own Qp.half) spkSig ∗
        ptsToU64 (spF + 0x2e8#64) (.own Qp.half) 0#64 ∗ ptsToU32 (spF + 0x2f0#64) (.own Qp.half) 1#32 ∗ ptsTo (spF + 0x2f4#64) (.own Qp.half) pad4')]
  sym_open_inv as ⟨pad4', hpad4'⟩
  refine reaches_vec_unborrow_full (MallocngBlock γ) (spF + 0x2a0#64) pkCap pkPtr spkPub (by sep_frame; exact Entails.rfl) ?_
  refine reaches_vec_unborrow_full (MallocngBlock γ) (spF + 0x2b8#64) skCap skPtr spkPriv (by sep_frame; exact Entails.rfl) ?_
  refine reaches_vec_unborrow_full (MallocngBlock γ) (spF + 0x2d0#64) 64 spkSigCopy1 spkSig (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq (ptsTo_half_split (spF + 0x2e8#64) (Arm64.leBytes64 0#64)).symm]
  sep_rw [Entails.of_eq (ptsTo_half_split (spF + 0x2f0#64) (Arm64.leBytes32 1#32)).symm]
  sep_rw [(Entails.trans (ptsTo_half_merge_agree (by pm_omega)) (pure_sepConj_elim_left fun _ => Entails.rfl) :
    (ptsTo (spF + 0x2f4#64) (.own Qp.half) pad4' ∗ ptsTo (spF + 0x2f4#64) (.own Qp.half) pad4) ⊢ ptsTo (spF + 0x2f4#64) .full pad4)]
  have hsk_c := rustVecU8Own_close_slice (MallocngBlock γ) (hdrPtr := spF + 0x2b8#64) (bufPtr := skPtr) (cap := skCap) (dq := .full) (bs := spkPriv) (by fast_bv) (by rw [hpriv_len]; exact hsk_le) hsk_63 hsk_ne hsk_bnd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsk_c; sep_rw [hsk_c]
  sep_rw [(by unfold VecU8Tail; rw [hsig_len]; simp only [show (64 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]; sep_cancel :
    VecU8Tail (MallocngBlock γ) 64 spkSigCopy1 .full spkSig ⊢ MallocngBlock γ spkSigCopy1 64)]
  -- 5. `Dir::put::<String>(storesPtr + 80, "1", spkRec.encode)`
  sym_steps to 0xc0
  let rp3 := rp2 - spkEncodeToVecPoolPhys spkRec; let rs3 := rs2 - spkEncodeToVecPoolSlots6400 spkRec
  have hp4_le : dirPutStringPoolPhys 0 ≤ rp3 := by dsimp only [rp3, rp2, rp1]; rw [hspk_p]; exact hp4_le'
  have hs4_le : dirPutStringPoolSlots6400 0 ≤ rs3 := by dsimp only [rs3, rs2, rs1]; rw [hspk_s]; exact hs4_le'
  sym_call (liftRunAtomOk cliRunSub1018Atom 0x1018
    (deps.pool.dir_put_string_ok (storesPtr + 80#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id)
      (spF + 0x1750#64) (spF + 0x4d0#64) 15 [] (decimalBytes 1) (SignedPreKeyRecordStructure.encode spkRec) gid0 ma0 m0 paFloor saFloor rp3 rs3))
  step_simd_r
  refine reaches_exit_cliRunSub cliRunSub1018Atom 0x1018 0xc4 0x10dc (by decide) (by sep_frame; exact Entails.rfl) ?_
  merge_u spF + 0x1750#64, 24, 8; merge_u spF + 0x4d0#64, 24, 40
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
  refine Entails.trans ?_ (sepExists_intro _ pkCap); refine Entails.trans ?_ (sepExists_intro _ pkPtr)
  refine Entails.trans ?_ (sepExists_intro _ spkSigCopy1); refine Entails.trans ?_ (sepExists_intro _ pad4)
  rw [show dirUpsert [] (decimalBytes 1) (SignedPreKeyRecordStructure.encode spkRec) = [(decimalBytes 1, SignedPreKeyRecordStructure.encode spkRec)] from rfl,
      show rp3 - dirPutStringPoolPhys 0 = remPhys - stage3Phys by dsimp only [rp3, rp2, rp1]; rw [hspk_p]; exact hp_end,
      show rs3 - dirPutStringPoolSlots6400 0 = remSlots - stage3Slots by dsimp only [rs3, rs2, rs1]; rw [hspk_s]; exact hs_end,
      hpub_len, hsig_len]
  refine pure_sepConj_intro_left ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩, rfl, rfl, rfl, rfl, rfl, hpk_le, hpk_63, hpk_ne, hpk_bnd, hsig1_ne, hsig1_bnd64, hpad4⟩ ?_
  sep_cancel

set_option maxHeartbeats 600000 in
private theorem run_prelude_10dc_at
    (pkCap : Nat) (pkPtr spkSigCopy1 : BitVec 64) (pad4 : List (BitVec 8))
    (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hphys : stage4aPhys ≤ remPhys) (hslots : stage4aSlots ≤ remSlots)
    (hbase : SpkBaseRegsNo24 rb0 rb spF fp sretPtr storesPtr cap23 x28Val)
    (hx22 : rb.x22 = 1#64) (hx24 : rb.x24 = spF + 0x4d0#64) (hx25 : rb.x25 = spkSigCopy1)
    (hx26 : rb.x26 = 64#64) (hx27 : rb.x27 = spF + 0x1750#64)
    (hpk_le : 33 ≤ pkCap) (hpk_63 : pkCap < 2 ^ 63) (hpk_ne : pkPtr ≠ 0#64) (hpk_bnd : pkPtr.toNat + pkCap ≤ 2 ^ 64)
    (hsig1_ne : spkSigCopy1 ≠ 0#64) (hsig1_bnd : spkSigCopy1.toNat + 64 ≤ 2 ^ 64) (hpad4 : pad4.length = 4) :
    let idKp := keygenCurveKeyPair tape 0; let spkKp := keygenCurveKeyPair tape 36
    let spkPub := spkKp.publicKey.serialize; let spkPriv := spkKp.privateKey.bytes.toList
    let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
    let spkRec : SignedPreKeyRecordStructure := { id := 1#32, publicKey := spkPub, privateKey := spkPriv, signature := spkSig, timestamp := 0#64 }
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x10dc#64) (pl.atomAddr cliRunAtom.id + 0x140c#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x050#64) 8 ∗ ptsToUninit (spF + 0x1a0#64) 8 ∗ ptsToU64 (spF + 0x1b0#64) .full ptr23 ∗
        ptsToU64 (spF + 0x2a0#64) .full (BitVec.ofNat 64 pkCap) ∗ ptsToU64 (spF + 0x2a8#64) .full pkPtr ∗
        ptsToU64 (spF + 0x2b0#64) .full 33#64 ∗ ptsTo pkPtr .full spkPub ∗ VecU8Tail (MallocngBlock γ) pkCap pkPtr .full spkPub ∗
        RustVecU8Own (MallocngBlock γ) (spF + 0x2b8#64) .full spkPriv ∗
        ptsToU64 (spF + 0x2d0#64) .full 64#64 ∗ ptsToU64 (spF + 0x2d8#64) .full spkSigCopy1 ∗
        ptsToU64 (spF + 0x2e0#64) .full 64#64 ∗ ptsTo spkSigCopy1 .full spkSig ∗ MallocngBlock γ spkSigCopy1 64 ∗
        ptsToU64 (spF + 0x2e8#64) .full 0#64 ∗ ptsToU32 (spF + 0x2f0#64) .full 1#32 ∗ ptsTo (spF + 0x2f4#64) .full pad4 ∗
        ptsToUninit (spF + 0x320#64) 16 ∗ ptsToUninit (spF + 0x380#64) 8 ∗ ptsToUninit (spF + 0x4d0#64) 64 ∗
        ptsToUninit (spF + 0x1750#64) 32 ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
      (∃ₛ (rb1 : MachineRegs) (pkBoxPtr2 spkSigCopy2 : BitVec 64),
        ⌜SpkBaseRegs rb0 rb1 spF fp sretPtr storesPtr cap23 ptr23 x28Val ∧
          rb1.x8 = 1#64 ∧ rb1.x22 = spkSigCopy2 ∧ rb1.x25 = pkBoxPtr2 ∧ rb1.x26 = 64#64 ∧ rb1.x27 = 33#64 ∧
          pkBoxPtr2 ≠ 0#64 ∧ pkBoxPtr2.toNat + 33 ≤ 2 ^ 64 ∧ spkSigCopy2 ≠ 0#64 ∧ spkSigCopy2.toNat + 64 ≤ 2 ^ 64⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x050#64) 8 ∗ ptsToU64 (spF + 0x1a0#64) .full spkSigCopy1 ∗ ptsToU64 (spF + 0x1b0#64) .full ptr23 ∗
        SignedPreKeyRecordStructureOwn (MallocngBlock γ) (spF + 0x2a0#64) .full spkRec ∗
        ptsToUninit (spF + 0x320#64) 16 ∗ ptsToUninit (spF + 0x380#64) 8 ∗ ptsToUninit (spF + 0x4d0#64) 64 ∗
        ptsToUninit (spF + 0x1750#64) 32 ∗ ptsTo pkBoxPtr2 .full spkPub ∗ MallocngBlock γ pkBoxPtr2 33 ∗
        ptsTo spkSigCopy2 .full spkSig ∗ MallocngBlock γ spkSigCopy2 64 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - stage4aPhys) (remSlots - stage4aSlots)) := by
  dsimp only; unfold ReachesAt
  rcases hbase with ⟨hsp, hfp, hx19, hx20, hx21, hx23, hx28, hsimd⟩
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub10dcAtom.id) (startOff := 0x10dc) hpl.hrm.no_veneers
  have v10 := hnv cliRunSub10dcAtom.id 0x10; have v94 := hnv cliRunSub10dcAtom.id 0x94
  have va8 := hnv cliRunSub10dcAtom.id 0xa8; have vb4 := hnv cliRunSub10dcAtom.id 0xb4; have vcc := hnv cliRunSub10dcAtom.id 0xcc
  let idKp := keygenCurveKeyPair tape 0; let spkKp := keygenCurveKeyPair tape 36
  let spkPub := spkKp.publicKey.serialize; let spkPriv := spkKp.privateKey.bytes.toList
  let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
  let spkRec : SignedPreKeyRecordStructure := { id := 1#32, publicKey := spkPub, privateKey := spkPriv, signature := spkSig, timestamp := 0#64 }
  have hpub_len : spkPub.length = 33 := by simp [spkPub, PublicKey.serialize]
  have hsig_len : spkSig.length = 64 := List.Vector.toList_length _
  have hpk_bytes_len : spkKp.publicKey.bytes.toList.length = 32 := List.Vector.toList_length _
  have hrb : rb = { rb with sp := spF, x29 := fp, x19 := storesPtr, x20 := sretPtr, x21 := 0xffffffffffffffff#64, x22 := 1#64, x23 := BitVec.ofNat 64 cap23, x24 := spF + 0x4d0#64, x25 := spkSigCopy1, x26 := 64#64, x27 := spF + 0x1750#64, x28 := x28Val } := by
    cases rb; dsimp only at hsp hfp hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28; rw [hsp, hfp, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28]
  rw [hrb]
  refine reaches_enter_cliRunSub cliRunSub10dcAtom 0x10dc 0x00 cliRunSub10dcAtom_ok rfl (by sep_frame; exact Entails.rfl) ?_
  -- 1. `PublicKey::deserialize(sp + 0x4d0, pkPtr, 33)`
  split_u spF + 0x4d0#64, [40, 24]; sym_steps to 0x10
  have hpub_len_bv : (33#64 : BitVec 64) = BitVec.ofNat 64 spkPub.length := by rw [hpub_len]
  have hpub_len63 : spkPub.length < 2 ^ 63 := by rw [hpub_len]; decide
  have h4d0_40 : (spF + 0x4d0#64).toNat + 40 ≤ 2 ^ 64 := by fast_bv
  have hpk_bnd33 : pkPtr.toNat + spkPub.length ≤ 2 ^ 64 := by rw [hpub_len]; pm_omega
  sym_call (liftRunSymOk cliRunSub10dcAtom 0x10dc (deps.crypto.public_key_deserialize_ok (spF + 0x4d0#64) pkPtr .full spkPub))
  step_simd_r; rw [show PublicKey.deserialize spkPub = .ok spkKp.publicKey from publicKey_deserialize_serialize spkKp.publicKey]
  sep_rw [(by unfold CurvePubKeyResultOwn PublicKeyAt
              refine sepExists_mono fun p7 => pure_sepConj_elim_left fun ⟨_, hp7⟩ => ?_
              refine Entails.trans (by sep_perm : _ ⊢ ⌜((spF + 0x4d0#64) + 1#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ _) (pure_sepConj_elim_left fun _ => ?_)
              refine pure_sepConj_intro_left hp7 ?_; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel :
    CurvePubKeyResultOwn (spF + 0x4d0#64) .full (.ok spkKp.publicKey) ⊢
      ∃ₛ pad7 : List (BitVec 8), ⌜pad7.length = 7⌝ ∗ ptsToU8 (spF + 0x4d0#64) .full 0#8 ∗ ptsTo (spF + 0x4d1#64) .full spkKp.publicKey.bytes.toList ∗ ptsTo (spF + 0x4f1#64) .full pad7)]
  sym_open_inv as ⟨pad7, hpad7⟩
  -- 2. 7-chunk unaligned copy `spF + 0x4d1` -> `spF + 0x1750`
  have h4d1_sp := ptsTo_32_split_7chunks (spF + 0x4d1#64) .full hpk_bytes_len; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h4d1_sp
  sep_rw [Entails.of_eq h4d1_sp]; sym_steps to 0x20; sym_branch hne_err
  split_u spF + 0x1750#64, [8, 1, 4, 2, 8, 8, 1]; split_u spF + 0x380#64, [4, 2, 2]; split_u spF + 0x320#64, [8, 1, 7]
  sym_steps to 0x94; rw [trunc8_zext64, trunc8_zext64, trunc16_zext64]
  have h1750_sp := ptsTo_32_split_7chunks (spF + 0x1750#64) .full hpk_bytes_len; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1750_sp
  sep_rw [Entails.of_eq h1750_sp.symm]; sep_rw [Entails.of_eq h4d1_sp.symm]
  forget_u64 spF + 0x050#64, pkPtr
  forget_p spF + 0x380#64, 4, rfl; forget_p spF + 0x384#64, 2, rfl; merge_u spF + 0x380#64, 4, 2; merge_u spF + 0x380#64, 6, 2
  forget_p spF + 0x320#64, 8, rfl; forget_p spF + 0x328#64, 1, rfl; merge_u spF + 0x320#64, 8, 1; merge_u spF + 0x320#64, 9, 7
  forget_p spF + 0x4d0#64, 1, rfl; forget_p spF + 0x4d1#64, 32, hpk_bytes_len; forget_p spF + 0x4f1#64, 7, hpad7
  merge_u spF + 0x4d0#64, 1, 32; merge_u spF + 0x4d0#64, 33, 7; merge_u spF + 0x4d0#64, 40, 24
  -- 3. `PublicKey::serialize(sp + 0x1750)` -> `pkBoxPtr2`, forget `spF + 0x1750`
  have hp1_le : poolAllocPhys 33 ≤ remPhys := by unfold stage4aPhys at hphys; pm_omega
  have hs1_le : poolAllocSlots6400 33 ≤ remSlots := by unfold stage4aSlots at hslots; pm_omega
  have hpk_wrap : ptsTo (spF + 0x1750#64) .full spkKp.publicKey.bytes.toList ⊢ PublicKeyAt (spF + 0x1750#64) .full spkKp.publicKey := by
    unfold PublicKeyAt; exact pure_sepConj_intro_left (by fast_bv) Entails.rfl
  sep_rw [hpk_wrap]
  sym_call (liftRunSymOk cliRunSub10dcAtom 0x10dc (deps.proto.public_key_serialize_ok (spF + 0x1750#64) .full spkKp.publicKey gid0 ma0 m0 paFloor saFloor remPhys remSlots))
  step_simd_r; dsimp only [BoxSliceRegsOwn]; sym_open_inv as ⟨hpk2_63, hpk2_ne, hpk2_bnd, hpk2_len⟩
  have hpub_len' : spkKp.publicKey.serialize.length = 33 := hpub_len
  simp only [hpub_len', show (33 : Nat) ≠ 0 by decide, ↓reduceIte] at hpk2_63 hpk2_bnd hpk2_len ⊢
  have hname : ∀ {x : BitVec 64}, x ≠ 0#64 → ∃ b : BitVec 64, x = b := fun _ => ⟨_, rfl⟩
  obtain ⟨pkBoxPtr2, hpk2_eq⟩ := hname hpk2_ne; rw [hpk2_eq] at hpk2_ne hpk2_bnd ⊢
  sep_rw [(by unfold PublicKeyAt; exact pure_sepConj_elim_left fun _ => Entails.rfl : PublicKeyAt (spF + 0x1750#64) .full spkKp.publicKey ⊢ ptsTo (spF + 0x1750#64) .full spkKp.publicKey.bytes.toList)]
  forget_p spF + 0x1750#64, 32, hpk_bytes_len
  -- 4. `shim`, `alloc(64)` -> `spkSigCopy2`, `memcpy(spkSigCopy2, spkSigCopy1, 64)`
  sym_steps to 0xa8; rw [hpk2_len]
  sym_call (liftRunSymOk cliRunSub10dcAtom 0x10dc (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt))
  step_simd_r; sym_steps to 0xb4
  let rp1 := remPhys - poolAllocPhys 33; let rs1 := remSlots - poolAllocSlots6400 33
  have h64_le : 1 ≤ (64 : Nat) ∧ (64 : Nat) ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧ (1 : Nat) ≤ 16 ∧ (1 : Nat) ≤ (64 : Nat) := by decide
  have hp2_le : poolAllocPhys 64 ≤ rp1 := by dsimp only [rp1]; unfold stage4aPhys at hphys; pm_omega
  have hs2_le : poolAllocSlots6400 64 ≤ rs1 := by dsimp only [rs1]; unfold stage4aSlots at hslots; pm_omega
  sym_call (liftRunSymOk cliRunSub10dcAtom 0x10dc (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 64 rp1 rs1))
  step_simd_r; sym_open_inv as ⟨hsig2_ne, _, _, hsig2_bnd⟩
  obtain ⟨spkSigCopy2, hsig2_eq⟩ := hname hsig2_ne; rw [hsig2_eq] at hsig2_ne hsig2_bnd ⊢
  sym_steps to 0xbc; sym_branch hoom2; · exfalso; exact hsig2_ne (by simpa using hoom2)
  sym_steps to 0xcc
  have hsig_len_bv : (64#64 : BitVec 64) = BitVec.ofNat 64 spkSig.length := by rw [hsig_len]
  have hsig1_bnd' : spkSigCopy1.toNat + spkSig.length ≤ 2 ^ 64 := by rw [hsig_len]; exact hsig1_bnd
  have hsig2_bnd64 : spkSigCopy2.toNat + 64 ≤ 2 ^ 64 := by pm_omega
  have hsig2_bnd' : spkSigCopy2.toNat + spkSig.length ≤ 2 ^ 64 := by rw [hsig_len]; exact hsig2_bnd64
  rw [show ptsToUninit spkSigCopy2 64 = ptsToUninit spkSigCopy2 spkSig.length by rw [hsig_len]]
  sym_call (liftRunSymOk cliRunSub10dcAtom 0x10dc (AbiCallOk.mono_ctx (hrm_to_memcpy hctx) (memcpy_uninit_sym_ok .full spkSig hpl.hrm.sym_memcpy)))
  step_simd_r
  have hpk_c := rustVecU8Own_close_slice (MallocngBlock γ) (hdrPtr := spF + 0x2a0#64) (bufPtr := pkPtr) (cap := pkCap) (dq := .full) (bs := spkPub) (by fast_bv) (by rw [hpub_len]; exact hpk_le) hpk_63 hpk_ne hpk_bnd
  have hsig_c := pack_rustVecU8_exact (γ := γ) (spF + 0x2d0#64) spkSigCopy1 spkSig (by fast_bv) (by rw [hsig_len]; decide) (by pm_omega) hsig1_ne (by rw [hsig_len]; exact hsig1_bnd)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, hpub_len, hsig_len] at hpk_c hsig_c
  sep_rw [hpk_c]; sep_rw [hsig_c]
  sep_rw [(by unfold SignedPreKeyRecordStructureOwn; refine Entails.trans ?_ (sepExists_intro _ pad4)
              refine pure_sepConj_intro_left ⟨by fast_bv, hpad4⟩ ?_; simp only [spkRec, BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel :
    (RustVecU8Own (MallocngBlock γ) (spF + 0x2a0#64) .full spkPub ∗ RustVecU8Own (MallocngBlock γ) (spF + 0x2b8#64) .full spkPriv ∗
      RustVecU8Own (MallocngBlock γ) (spF + 0x2d0#64) .full spkSig ∗ ptsToU64 (spF + 0x2e8#64) .full 0#64 ∗
      ptsToU32 (spF + 0x2f0#64) .full 1#32 ∗ ptsTo (spF + 0x2f4#64) .full pad4) ⊢
      SignedPreKeyRecordStructureOwn (MallocngBlock γ) (spF + 0x2a0#64) .full spkRec)]
  sym_steps to 0xd4; sym_step
  refine reaches_exit_cliRunSub_bv cliRunSub10dcAtom 0x10dc 0x330#64 0x140c#64 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
  refine Entails.trans ?_ (sepExists_intro _ pkBoxPtr2); refine Entails.trans ?_ (sepExists_intro _ spkSigCopy2)
  rw [show rp1 - poolAllocPhys 64 = remPhys - stage4aPhys by dsimp only [rp1]; unfold stage4aPhys; pm_omega,
      show rs1 - poolAllocSlots6400 64 = remSlots - stage4aSlots by dsimp only [rs1]; unfold stage4aSlots; pm_omega]
  refine pure_sepConj_intro_left ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩, rfl⟩, rfl, rfl, rfl, rfl, rfl, hpk2_ne, hpk2_bnd, hsig2_ne, hsig2_bnd64⟩ ?_
  sep_cancel

set_option maxHeartbeats 600000 in
private theorem run_prelude_140c_at
    (pkBoxPtr2 spkSigCopy2 : BitVec 64)
    (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hphys : stage4bPhys ≤ remPhys) (hslots : stage4bSlots ≤ remSlots)
    (hbase : SpkBaseRegs rb0 rb spF fp sretPtr storesPtr cap23 ptr23 x28Val)
    (hx8 : rb.x8 = 1#64) (hx22 : rb.x22 = spkSigCopy2) (hx25 : rb.x25 = pkBoxPtr2)
    (hx26 : rb.x26 = 64#64) (hx27 : rb.x27 = 33#64)
    (hpk2_ne : pkBoxPtr2 ≠ 0#64) (hpk2_bnd : pkBoxPtr2.toNat + 33 ≤ 2 ^ 64)
    (hsig2_ne : spkSigCopy2 ≠ 0#64) (hsig2_bnd : spkSigCopy2.toNat + 64 ≤ 2 ^ 64) :
    let idKp := keygenCurveKeyPair tape 0; let regId := keygenRegId tape
    let spkKp := keygenCurveKeyPair tape 36; let spkPub := spkKp.publicKey.serialize
    let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x140c#64) (pl.atomAddr cliRunAtom.id + 0x14c8#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        DirOwn (MallocngBlock γ) (storesPtr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full
          [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize), (regIdFileBytes, le32 regId)] ∗
        ptsToUninit (spF + 0x320#64) 16 ∗ ptsToUninit (spF + 0x4d0#64) 64 ∗
        ptsToUninit (spF + 0x1750#64) 32 ∗ ptsToUninit (spF + 0x23b0#64) 24 ∗
        ptsTo pkBoxPtr2 .full spkPub ∗ MallocngBlock γ pkBoxPtr2 33 ∗
        ptsTo spkSigCopy2 .full spkSig ∗ MallocngBlock γ spkSigCopy2 64 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
      (∃ₛ rb1 : MachineRegs, ⌜SpkBaseRegs rb0 rb1 spF fp sretPtr storesPtr cap23 ptr23 x28Val⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        DirOwn (MallocngBlock γ) (storesPtr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full
          [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize), (regIdFileBytes, le32 regId),
           (pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1), le32 1#32 ++ spkPub ++ spkSig)] ∗
        ptsToUninit (spF + 0x320#64) 16 ∗ ptsToUninit (spF + 0x4d0#64) 64 ∗
        ptsToUninit (spF + 0x1750#64) 32 ∗ ptsToUninit (spF + 0x23b0#64) 24 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - stage4bPhys) (remSlots - stage4bSlots)) := by
  dsimp only; unfold ReachesAt
  rcases hbase with ⟨⟨hsp, hfp, hx19, hx20, hx21, hx23, hx28, hsimd⟩, hx24⟩
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub140cAtom.id) (startOff := 0x140c) hpl.hrm.no_veneers
  have v34 := hnv cliRunSub140cAtom.id 0x34; have v48 := hnv cliRunSub140cAtom.id 0x48
  have v5c := hnv cliRunSub140cAtom.id 0x5c; have v68 := hnv cliRunSub140cAtom.id 0x68
  have v8c := hnv cliRunSub140cAtom.id 0x8c; have va4 := hnv cliRunSub140cAtom.id 0xa4; have vb8 := hnv cliRunSub140cAtom.id 0xb8
  have hro46_ne : (shiftAtomPl pl cliRunAtom.id cliRunSub140cAtom.id 0x140c).atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_46AtomId =
      pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id :=
    shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub140cAtom.id lanon_003f00a79e91920624d59726495b7b90_46Atom.id 0x140c (by decide)
  sep_rw [ctx_add_ro (hrm_ro_46 hctx) ro46_bytes_eq]; sym_open_inv as ⟨hro46_bnd⟩
  let idKp := keygenCurveKeyPair tape 0; let regId := keygenRegId tape
  let spkKp := keygenCurveKeyPair tape 36; let spkPub := spkKp.publicKey.serialize
  let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
  have hpub_len : spkPub.length = 33 := by simp [spkPub, PublicKey.serialize]
  have hsig_len : spkSig.length = 64 := List.Vector.toList_length _
  have hrb : rb = { rb with sp := spF, x29 := fp, x8 := 1#64, x19 := storesPtr, x20 := sretPtr, x21 := 0xffffffffffffffff#64, x22 := spkSigCopy2, x23 := BitVec.ofNat 64 cap23, x24 := ptr23, x25 := pkBoxPtr2, x26 := 64#64, x27 := 33#64, x28 := x28Val } := by
    cases rb; dsimp only at hsp hfp hx8 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28; rw [hsp, hfp, hx8, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28]
  rw [hrb]
  refine reaches_enter_cliRunSub cliRunSub140cAtom 0x140c 0x00 cliRunSub140cAtom_ok rfl (by sep_frame; exact Entails.rfl) ?_
  -- 1. Build 3-slice array at `spF + 0x4d0` and call `cli_slice_concat3_deser_atom_ok`
  split_u spF + 0x320#64, [4, 12]; split_u spF + 0x4d0#64, [8, 8, 8, 8, 8, 8, 16]
  sym_steps to 0x34
  sep_rw [(Entails.rfl : ptsToU32 (spF + 0x320#64) .full 1#32 ⊢ ptsTo (spF + 0x320#64) .full (le32 1#32))]
  have hp1_le : poolAllocPhys 101 ≤ remPhys := by unfold stage4bPhys at hphys; pm_omega
  have hs1_le : poolAllocSlots6400 101 ≤ remSlots := by unfold stage4bSlots at hslots; pm_omega
  have h23b0_24 : (spF + 0x23b0#64).toNat + 24 ≤ 2 ^ 64 := by fast_bv
  have h4d0_48 : (spF + 0x4d0#64).toNat + 48 ≤ 2 ^ 64 := by fast_bv
  have h320_4 : (spF + 0x320#64).toNat + 4 ≤ 2 ^ 64 := by fast_bv
  sym_call (liftRunAtomOk cliRunSub140cAtom 0x140c
    (cli_slice_concat3_deser_atom_ok deps (spF + 0x23b0#64) (spF + 0x4d0#64) (spF + 0x320#64)
      pkBoxPtr2 spkSigCopy2 .full .full .full .full (le32 1#32) spkPub spkSig gid0 ma0 m0 paFloor saFloor remPhys remSlots hpl hctx hrt))
  step_simd_r
  -- 2. Dealloc `spkSigCopy2` (64 B) and `pkBoxPtr2` (33 B)
  let rp1 := remPhys - poolAllocPhys 101; let rs1 := remSlots - poolAllocSlots6400 101
  sym_steps to 0x48; forget_p spkSigCopy2, 64, hsig_len
  sym_call (liftRunSymOk cliRunSub140cAtom 0x140c (deps.pool.rust_dealloc_ok spkSigCopy2 64 gid0 ma0 m0 paFloor saFloor rp1 rs1))
  step_simd_r; sym_steps to 0x5c; forget_p pkBoxPtr2, 33, hpub_len
  sym_call (liftRunSymOk cliRunSub140cAtom 0x140c (deps.pool.rust_dealloc_ok pkBoxPtr2 33 gid0 ma0 m0 paFloor saFloor rp1 rs1))
  step_simd_r
  forget_p spF + 0x320#64, 4, rfl; merge_u spF + 0x320#64, 4, 12
  forget_u64 spF + 0x4d0#64, spF + 0x320#64; forget_u64 spF + 0x4d8#64, 4#64
  forget_u64 spF + 0x4e0#64, pkBoxPtr2; forget_u64 spF + 0x4e8#64, 33#64
  forget_u64 spF + 0x4f0#64, spkSigCopy2; forget_u64 spF + 0x4f8#64, 64#64
  merge_u spF + 0x4d0#64, 8, 8; merge_u spF + 0x4d0#64, 16, 8
  merge_u spF + 0x4e8#64, 8, 8; merge_u spF + 0x4e8#64, 16, 8; merge_u spF + 0x4e8#64, 24, 16
  -- 3. `decimal(sp + 0x4d0, 1)` -> `path(sp + 0x1750, "signed-pre-keys", "1")` -> `Dir::put(pubDir)`
  sym_steps to 0x68
  have hp2_le : DECIMAL_POOL_PHYS ≤ rp1 := by dsimp only [rp1]; unfold stage4bPhys at hphys; pm_omega
  have hs2_le : DECIMAL_POOL_SLOTS6400 ≤ rs1 := by dsimp only [rs1]; unfold stage4bSlots at hslots; pm_omega
  have h4d0_24 : (spF + 0x4d0#64).toNat + 24 ≤ 2 ^ 64 := by fast_bv
  sym_call (liftRunAtomOk cliRunSub140cAtom 0x140c (deps.pool.decimal_ok (spF + 0x4d0#64) 1#32 gid0 ma0 m0 paFloor saFloor rp1 rs1))
  step_simd_r
  have hdec1_len : (decimalBytes 1).length = 1 := by unfold decimalBytes; decide
  sep_rw [rustVecU8Own_open_slice (MallocngBlock γ) (spF + 0x4d0#64) .full (decimalBytes 1)]
  sym_open_inv as ⟨decCap, decPtr, _, hdec_le, hdec_63, hdec_ne, hdec_bnd⟩; rw [hdec1_len] at hdec_le ⊢
  have hdecCap_ne0 : decCap ≠ 0 := by pm_omega
  have hdecCap_bv_ne : BitVec.ofNat 64 decCap ≠ 0#64 := fun h => by
    have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega : decCap < 2 ^ 64)] at ht; pm_omega
  split_u spF + 0x1750#64, [24, 8]; sym_steps to 0x8c; rw [hro46_ne]
  let rp2 := rp1 - DECIMAL_POOL_PHYS; let rs2 := rs1 - DECIMAL_POOL_SLOTS6400
  have hro46_len : keygenSignedPreKeysSubdirBytes.length = 15 := rfl
  have hp3_le : pathPoolPhys keygenSignedPreKeysSubdirBytes.length (decimalBytes 1).length ≤ rp2 := by
    dsimp only [rp2, rp1]; rw [hro46_len, hdec1_len]; unfold stage4bPhys at hphys; pm_omega
  have hs3_le : pathPoolSlots6400 keygenSignedPreKeysSubdirBytes.length (decimalBytes 1).length ≤ rs2 := by
    dsimp only [rs2, rs1]; rw [hro46_len, hdec1_len]; unfold stage4bSlots at hslots; pm_omega
  have h1750_24 : (spF + 0x1750#64).toNat + 24 ≤ 2 ^ 64 := by fast_bv
  have hdec_bnd1 : decPtr.toNat + (decimalBytes 1).length ≤ 2 ^ 64 := by rw [hdec1_len]; pm_omega
  sym_call (liftRunAtomOk cliRunSub140cAtom 0x140c
    (deps.pool.path_ok (spF + 0x1750#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) decPtr
      .discarded .full keygenSignedPreKeysSubdirBytes (decimalBytes 1) gid0 ma0 m0 paFloor saFloor rp2 rs2))
  step_simd_r; sym_steps to 0xa4
  let rp3 := rp2 - pathPoolPhys keygenSignedPreKeysSubdirBytes.length (decimalBytes 1).length
  let rs3 := rs2 - pathPoolSlots6400 keygenSignedPreKeysSubdirBytes.length (decimalBytes 1).length
  have hp4_le : dirPutStringPoolPhys 2 ≤ rp3 := by dsimp only [rp3, rp2, rp1]; rw [hro46_len, hdec1_len]; unfold stage4bPhys at hphys; pm_omega
  have hs4_le : dirPutStringPoolSlots6400 2 ≤ rs3 := by dsimp only [rs3, rs2, rs1]; rw [hro46_len, hdec1_len]; unfold stage4bSlots at hslots; pm_omega
  sym_call (liftRunAtomOk cliRunSub140cAtom 0x140c
    (deps.pool.dir_put_string_ok (storesPtr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id)
      (spF + 0x1750#64) (spF + 0x23b0#64) 6
      [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize), (regIdFileBytes, le32 regId)]
      (pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1)) (le32 1#32 ++ spkPub ++ spkSig) gid0 ma0 m0 paFloor saFloor rp3 rs3))
  step_simd_r
  -- 4. Dealloc `decPtr`, reclaim `spF + 0x4d0` and `spF + 0x1750`, exit to `+0x14c8`
  sym_steps to 0xac; sym_branch hdec_cbz; · exfalso; exact hdecCap_bv_ne (by simpa using hdec_cbz)
  sym_steps to 0xb8
  sep_rw [(by unfold VecU8Tail; simp only [hdecCap_ne0, ↓reduceIte, hdec1_len]; exact Entails.rfl :
    VecU8Tail (MallocngBlock γ) decCap decPtr .full (decimalBytes 1) ⊢ ptsToUninit (decPtr + 1#64) (decCap - 1) ∗ MallocngBlock γ decPtr decCap)]
  forget_p decPtr, 1, hdec1_len
  refine reaches_merge_uninit decPtr 1 (decCap - 1) (by pm_omega) (by sep_frame; exact Entails.rfl) ?_
  rw [show 1 + (decCap - 1) = decCap by pm_omega]
  let rp4 := rp3 - dirPutStringPoolPhys 2; let rs4 := rs3 - dirPutStringPoolSlots6400 2
  sym_call (liftRunSymOk cliRunSub140cAtom 0x140c (deps.pool.rust_dealloc_ok decPtr decCap gid0 ma0 m0 paFloor saFloor rp4 rs4))
  step_simd_r
  refine reaches_exit_cliRunSub cliRunSub140cAtom 0x140c 0xbc 0x14c8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_drop_ro (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) .discarded keygenSignedPreKeysSubdirBytes) (by sep_frame; exact Entails.rfl) ?_
  forget_u64 spF + 0x4d0#64, BitVec.ofNat 64 decCap; forget_u64 spF + 0x4d8#64, decPtr; forget_u64 spF + 0x4e0#64, 1#64
  merge_u spF + 0x4d0#64, 8, 8; merge_u spF + 0x4d0#64, 16, 8; merge_u spF + 0x4d0#64, 24, 40; merge_u spF + 0x1750#64, 24, 8
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
  rw [show dirUpsert [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize), (regIdFileBytes, le32 regId)]
        (pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1)) (le32 1#32 ++ spkPub ++ spkSig) =
      [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize), (regIdFileBytes, le32 regId),
       (pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1), le32 1#32 ++ spkPub ++ spkSig)] by
        simp [dirUpsert, keygenPubIdentityKeyFileBytes, regIdFileBytes, pathBytes, keygenSignedPreKeysSubdirBytes, decimalBytes],
      show rp4 = remPhys - stage4bPhys by dsimp only [rp4, rp3, rp2, rp1]; rw [hro46_len, hdec1_len]; unfold stage4bPhys; pm_omega,
      show rs4 = remSlots - stage4bSlots by dsimp only [rs4, rs3, rs2, rs1]; rw [hro46_len, hdec1_len]; unfold stage4bSlots; pm_omega]
  refine pure_sepConj_intro_left ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩, rfl⟩ ?_
  sep_cancel

end SpkStages

/-! ## 5. Public Assembly: Stages 1b–4 (`+0x0354 → +0x14c8`) -/

/-- Composed Stages 1b–4 (`cliRunAtom + 0x0354 → +0x14c8`) of the `Call::Keygen` prelude
(minimal `signed` + `pubDir` `DirOwn` footprint): writes public `identity-key` and
`registration-id`, generates and XEdDSA-signs X25519 SPK `1`, assembles `spkRec` at
`spF + 0x2a0`, writes `signed/1` and `public/signed-pre-keys/1`, and advances `CoinsState`
from tape offset `36` to `132` over `DeserHeap0`. -/
theorem run_prelude_spk_0354_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (rb0 rb : MachineRegs)
    (spF fp sretPtr storesPtr nextPtr : BitVec 64)
    (dqTape : Dfrac) (tape : List (BitVec 8))
    (cap23 : Nat) (ptr23 x28Val : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hphys : spkStagePhys ≤ remPhys) (hslots : spkStageSlots ≤ remSlots)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hstack : 16384 ≤ remCap)
    (hsp : rb.sp = spF) (hfp : rb.x29 = fp) (hx19 : rb.x19 = storesPtr)
    (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = 0xffffffffffffffff#64)
    (hx23 : rb.x23 = BitVec.ofNat 64 cap23) (hx24 : rb.x24 = ptr23)
    (hx26 : rb.x26.truncate 32 = keygenRegId tape)
    (hx27 : rb.x27 = spF + 0x1750#64) (hx28 : rb.x28 = x28Val)
    (hsimd : RunSimdSaved rb0 rb) :
    let idKp := keygenCurveKeyPair tape 0
    let regId := keygenRegId tape
    let spkKp := keygenCurveKeyPair tape 36
    let spkPub := spkKp.publicKey.serialize
    let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
    let spkRec : SignedPreKeyRecordStructure :=
      { id := 1#32, publicKey := spkPub, privateKey := spkKp.privateKey.bytes.toList,
        signature := spkSig, timestamp := 0#64 }
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x0354#64)
      (pl.atomAddr cliRunAtom.id + 0x14c8#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        DirOwn (MallocngBlock γ) (storesPtr + 80#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full [] ∗
        DirOwn (MallocngBlock γ) (storesPtr + 280#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full [] ∗
        ptsToUninit (spF + 0x050#64) 8 ∗ ptsToUninit (spF + 0x1a0#64) 8 ∗
        ptsToUninit (spF + 0x1b0#64) 8 ∗ ptsToUninit (spF + 0x1b8#64) 16 ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        ptsToUninit (spF + 0x260#64) 64 ∗ ptsToUninit (spF + 0x2a0#64) 88 ∗
        ptsToUninit (spF + 0x320#64) 16 ∗ ptsToUninit (spF + 0x380#64) 8 ∗
        ptsToUninit (spF + 0x4d0#64) 64 ∗ ptsToUninit (spF + 0x1750#64) 32 ∗
        ptsToUninit (spF + 0x23b0#64) 24 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 36 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 36 tape.length)) (tape.drop 36) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
      (∃ₛ (rb1 : MachineRegs) (spkSigCopy1 : BitVec 64),
        ⌜rb1.sp = spF ∧ rb1.x29 = fp ∧ rb1.x19 = storesPtr ∧
          rb1.x20 = sretPtr ∧ rb1.x21 = 0xffffffffffffffff#64 ∧
          rb1.x23 = BitVec.ofNat 64 cap23 ∧ rb1.x24 = ptr23 ∧ rb1.x28 = x28Val ∧
          RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        DirOwn (MallocngBlock γ) (storesPtr + 80#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full
          [(decimalBytes 1, SignedPreKeyRecordStructure.encode spkRec)] ∗
        DirOwn (MallocngBlock γ) (storesPtr + 280#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full
          [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize),
           (regIdFileBytes, le32 regId),
           (pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1),
             le32 1#32 ++ spkPub ++ spkSig)] ∗
        ptsToUninit (spF + 0x050#64) 8 ∗ ptsToU64 (spF + 0x1a0#64) .full spkSigCopy1 ∗
        ptsToU64 (spF + 0x1b0#64) .full ptr23 ∗
        RustBoxSliceOwn (MallocngBlock γ) (spF + 0x1b8#64) .full spkSig ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        ptsToUninit (spF + 0x260#64) 64 ∗
        SignedPreKeyRecordStructureOwn (MallocngBlock γ) (spF + 0x2a0#64) .full spkRec ∗
        ptsToUninit (spF + 0x320#64) 16 ∗ ptsToUninit (spF + 0x380#64) 8 ∗
        ptsToUninit (spF + 0x4d0#64) 64 ∗ ptsToUninit (spF + 0x1750#64) 32 ∗
        ptsToUninit (spF + 0x23b0#64) 24 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 132 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 132 tape.length)) (tape.drop 132) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - spkStagePhys) (remSlots - spkStageSlots)) := by
  dsimp only; unfold ReachesAt
  have hst_p : spkStagePhys = stage1bPhys + stage2Phys + stage3Phys + stage4aPhys + stage4bPhys := rfl
  have hst_s : spkStageSlots = stage1bSlots + stage2Slots + stage3Slots + stage4aSlots + stage4bSlots := rfl
  rw [hst_p] at hphys; rw [hst_s] at hslots
  have hdup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (AtomSep.pers_dup ctx)
  sep_rw [hdup]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_prelude_0354_at deps rb0 rb spF fp sretPtr storesPtr tape cap23 ptr23 x28Val
      gid0 ma0 m0 paFloor saFloor remPhys remSlots remCap hpl hsp_al hsp_bnd hstack
      nextPtr dqTape hctx hrt (by pm_omega) (by pm_omega) ⟨⟨hsp, hfp, hx19, hx20, hx21, hx23, hx28, hsimd⟩, hx24⟩ hx26 hx27) ?_
  sym_open_inv as ⟨rb1, spkPubPtr, h1b, h1x22, h1x25, h1x26, h1x27, hspk_ne⟩
  sep_rw [hdup]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_prelude_0e54_at deps rb0 rb1 spF fp sretPtr storesPtr tape cap23 ptr23 x28Val
      gid0 ma0 m0 paFloor saFloor (remPhys - stage1bPhys) (remSlots - stage1bSlots) remCap hpl hsp_al hsp_bnd hstack
      spkPubPtr (by pm_omega) (by pm_omega) h1b h1x22 h1x25 h1x26 h1x27 hspk_ne) ?_
  sym_open_inv as ⟨rb2, spkSigPtr, h2b, h2x22, h2x26, h2x27, hsig_ne, hsig_bnd⟩
  sep_rw [hdup]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_prelude_1018_at deps rb0 rb2 spF fp sretPtr storesPtr tape cap23 ptr23 x28Val
      gid0 ma0 m0 paFloor saFloor (remPhys - stage1bPhys - stage2Phys) (remSlots - stage1bSlots - stage2Slots) remCap
      hpl hsp_al hsp_bnd hstack spkSigPtr hctx hrt (by pm_omega) (by pm_omega) h2b h2x22 h2x26 h2x27 hsig_ne hsig_bnd) ?_
  sym_open_inv as ⟨rb3, pkCap, pkPtr, spkSigCopy1, pad4, h3b, h3x22, h3x24, h3x25, h3x26, h3x27,
    hpk_le, hpk_63, hpk_ne, hpk_bnd, hsig1_ne, hsig1_bnd, hpad4⟩
  sep_rw [hdup]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_prelude_10dc_at deps rb0 rb3 spF fp sretPtr storesPtr tape cap23 ptr23 x28Val
      gid0 ma0 m0 paFloor saFloor (remPhys - stage1bPhys - stage2Phys - stage3Phys)
      (remSlots - stage1bSlots - stage2Slots - stage3Slots) remCap hpl hsp_al hsp_bnd hstack
      pkCap pkPtr spkSigCopy1 pad4 hctx hrt (by pm_omega) (by pm_omega) h3b h3x22 h3x24 h3x25 h3x26 h3x27
      hpk_le hpk_63 hpk_ne hpk_bnd hsig1_ne hsig1_bnd hpad4) ?_
  sym_open_inv as ⟨rb4, pkBoxPtr2, spkSigCopy2, h4b, h4x8, h4x22, h4x25, h4x26, h4x27, hpk2_ne, hpk2_bnd, hsig2_ne, hsig2_bnd⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_prelude_140c_at deps rb0 rb4 spF fp sretPtr storesPtr tape cap23 ptr23 x28Val
      gid0 ma0 m0 paFloor saFloor (remPhys - stage1bPhys - stage2Phys - stage3Phys - stage4aPhys)
      (remSlots - stage1bSlots - stage2Slots - stage3Slots - stage4aSlots) remCap hpl hsp_al hsp_bnd hstack
      pkBoxPtr2 spkSigCopy2 hctx hrt (by pm_omega) (by pm_omega) h4b h4x8 h4x22 h4x25 h4x26 h4x27
      hpk2_ne hpk2_bnd hsig2_ne hsig2_bnd) ?_
  sym_open_inv as ⟨rb5, h5b⟩
  rcases h5b with ⟨⟨h5sp, h5fp, h5x19, h5x20, h5x21, h5x23, h5x28, h5simd⟩, h5x24⟩
  refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb5))
  refine Entails.trans ?_ (sepExists_intro _ spkSigCopy1)
  rw [hst_p, hst_s, show remPhys - stage1bPhys - stage2Phys - stage3Phys - stage4aPhys - stage4bPhys =
        remPhys - (stage1bPhys + stage2Phys + stage3Phys + stage4aPhys + stage4bPhys) by pm_omega,
      show remSlots - stage1bSlots - stage2Slots - stage3Slots - stage4aSlots - stage4bSlots =
        remSlots - (stage1bSlots + stage2Slots + stage3Slots + stage4aSlots + stage4bSlots) by pm_omega]
  refine pure_sepConj_intro_left ⟨h5sp, h5fp, h5x19, h5x20, h5x21, h5x23, h5x24, h5x28, h5simd⟩ ?_
  sep_cancel

/-- `StoresOwn` wrapper around `run_prelude_spk_0354_at` for callers that hold the full
`320`-byte `StoresOwn` predicate at `storesPtr` (with `st.signed = []` and `st.pubDir = []`). -/
theorem run_prelude_spk_stores_0354_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (rb0 rb : MachineRegs)
    (spF fp sretPtr storesPtr nextPtr : BitVec 64)
    (dqTape : Dfrac) (tape : List (BitVec 8))
    (st : StoresState) (hst_s : st.signed = []) (hst_p : st.pubDir = [])
    (cap23 : Nat) (ptr23 x28Val : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hphys : spkStagePhys ≤ remPhys) (hslots : spkStageSlots ≤ remSlots)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hstack : 16384 ≤ remCap)
    (hsp : rb.sp = spF) (hfp : rb.x29 = fp) (hx19 : rb.x19 = storesPtr)
    (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = 0xffffffffffffffff#64)
    (hx23 : rb.x23 = BitVec.ofNat 64 cap23) (hx24 : rb.x24 = ptr23)
    (hx26 : rb.x26.truncate 32 = keygenRegId tape)
    (hx27 : rb.x27 = spF + 0x1750#64) (hx28 : rb.x28 = x28Val)
    (hsimd : RunSimdSaved rb0 rb) :
    let idKp := keygenCurveKeyPair tape 0
    let regId := keygenRegId tape
    let spkKp := keygenCurveKeyPair tape 36
    let spkPub := spkKp.publicKey.serialize
    let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
    let spkRec : SignedPreKeyRecordStructure :=
      { id := 1#32, publicKey := spkPub, privateKey := spkKp.privateKey.bytes.toList,
        signature := spkSig, timestamp := 0#64 }
    let st' : StoresState :=
      { st with
        signed := [(decimalBytes 1, SignedPreKeyRecordStructure.encode spkRec)]
        pubDir :=
          [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize),
           (regIdFileBytes, le32 regId),
           (pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1),
             le32 1#32 ++ spkPub ++ spkSig)] }
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x0354#64)
      (pl.atomAddr cliRunAtom.id + 0x14c8#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        StoresOwn pl (MallocngBlock γ) storesPtr .full st ∗
        ptsToUninit (spF + 0x050#64) 8 ∗ ptsToUninit (spF + 0x1a0#64) 8 ∗
        ptsToUninit (spF + 0x1b0#64) 8 ∗ ptsToUninit (spF + 0x1b8#64) 16 ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        ptsToUninit (spF + 0x260#64) 64 ∗ ptsToUninit (spF + 0x2a0#64) 88 ∗
        ptsToUninit (spF + 0x320#64) 16 ∗ ptsToUninit (spF + 0x380#64) 8 ∗
        ptsToUninit (spF + 0x4d0#64) 64 ∗ ptsToUninit (spF + 0x1750#64) 32 ∗
        ptsToUninit (spF + 0x23b0#64) 24 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 36 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 36 tape.length)) (tape.drop 36) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
      (∃ₛ (rb1 : MachineRegs) (spkSigCopy1 : BitVec 64),
        ⌜rb1.sp = spF ∧ rb1.x29 = fp ∧ rb1.x19 = storesPtr ∧
          rb1.x20 = sretPtr ∧ rb1.x21 = 0xffffffffffffffff#64 ∧
          rb1.x23 = BitVec.ofNat 64 cap23 ∧ rb1.x24 = ptr23 ∧ rb1.x28 = x28Val ∧
          RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        StoresOwn pl (MallocngBlock γ) storesPtr .full st' ∗
        ptsToUninit (spF + 0x050#64) 8 ∗ ptsToU64 (spF + 0x1a0#64) .full spkSigCopy1 ∗
        ptsToU64 (spF + 0x1b0#64) .full ptr23 ∗
        RustBoxSliceOwn (MallocngBlock γ) (spF + 0x1b8#64) .full spkSig ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        ptsToUninit (spF + 0x260#64) 64 ∗
        SignedPreKeyRecordStructureOwn (MallocngBlock γ) (spF + 0x2a0#64) .full spkRec ∗
        ptsToUninit (spF + 0x320#64) 16 ∗ ptsToUninit (spF + 0x380#64) 8 ∗
        ptsToUninit (spF + 0x4d0#64) 64 ∗ ptsToUninit (spF + 0x1750#64) 32 ∗
        ptsToUninit (spF + 0x23b0#64) 24 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 132 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 132 tape.length)) (tape.drop 132) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - spkStagePhys) (remSlots - spkStageSlots)) := by
  dsimp only; unfold ReachesAt StoresOwn; sym_open_inv as ⟨hstores⟩; rw [hst_s, hst_p]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_prelude_spk_0354_at deps rb0 rb spF fp sretPtr storesPtr nextPtr dqTape tape
      cap23 ptr23 x28Val gid0 ma0 m0 paFloor saFloor remPhys remSlots remCap
      hpl hctx hrt hphys hslots hsp_al hsp_bnd hstack hsp hfp hx19 hx20 hx21 hx23 hx24 hx26 hx27 hx28 hsimd) ?_
  sym_open_inv as ⟨rb1, spkSigCopy1, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
  refine Entails.trans ?_ (sepExists_intro _ spkSigCopy1)
  refine pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ (Entails.trans (pure_sepConj_intro_left hstores Entails.rfl) ?_)
  sep_cancel

end LibsignalBinary.Proofs.Cli.MainRunKeygenPreludeSpk
