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
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase -- proof-setup: allow-public-import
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
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5d
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Cli.AutoCliEngine
import LibsignalBinary.Proofs.Cli.StoresDropRec
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves
import LibsignalBinary.Proofs.Cli.MainRunInit1
import LibsignalBinary.Proofs.Cli.MainRunInit2
import LibsignalBinary.Proofs.Cli.KeygenPlacement
import GeneratedLean.CliAtoms

/-!
# `libsignal_cli::run` `Call::Keygen` Loop Body — Kyber Half & Drops (`Cli.MainRunKeygenLoopKyber`)

Proves the second half of the `for i in 1..=n` loop body (`cliRunAtom + 0x1cd8..+0x1c70` /
`+0x233c`): `64 × Coins::next_u32` stride-4 seed assembly → `mlkem1024::kyber::generate_key_pair`
(excused via `SampleNttExcuseCtxKeygen` on divergence) → boxing `KemKeyPairOwn` → XEdDSA
signature → `<KyberPreKeyRecord as GenericSignedPreKey>::new` → `KyberPreKeyFiles::save_one_time`
→ `PublicFiles::kyber_pre_key` → dropping `KyberPreKeyRecord`, `sig`, `kem::KeyPair`, and the live
`PreKeyRecordOwn` at `spF + 0x380` → branching back to `+0x1c70` (`k + 1 < n`) or exiting to
`+0x233c` (`k + 1 = n`).

Carves `cliRunAtom + 0x1cd8..+0x233c` into 10 contiguous sub-atoms (`4 × 16` `Coins::next_u32`
draws on disjoint stack regions, 4 seed-assembly windows into `spF + 0x1750`, Kyber keygen +
boxing + `kem::Key<Public>::serialize`, and XEdDSA sign + record construction + store/public
writes + 4 `DeserHeap0` drops + loop back-edge/exit).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunKeygenLoopKyber

open scoped LibsignalBinary.Proofs.Common.RflKernel

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails GName MachineRegs CalleeSavedPreserved
  AbiSpec AbiCallOk Reaches ReachesAt CodeAtomLoaded RODataAtomLoaded regsOwn StackBelow emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  sepExists_intro sepExists_elim sepExists_mono sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left bupd_frame_r
)
open AtomSep.ObjLink (CodeAtom LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.Mallocng (MallocngBlock)
open VerifiedLibraries.RustStd (
  rustAllocSym rustDeallocSym rustNoAllocShimSym rustNoAllocShimSpec
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
)
open CryptoGames.MLKEM (Kyber1024KeyGenTerminates kyber1024KeyPair toByteVec)
open CryptoGames.XEdDSA (realXeddsaSignVec)
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure)
open CryptoVerification.SignalSession (stride4Bytes64 le32)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (Sha512HwStorageInv)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (SampleNttExcuseCtxKeygen)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word RustBoxSliceOwn RustVecU8Own ResultNeg2AnyErrOwn
  PrivateKeyAt IdentityKeyAt IdentityKeyPairAt KemKeyPairOwn PreKeyRecordOwn
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserHeap0_mono)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments listNatSum ptsToUninit_eq_segments)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (
  ptsToU32_pair_eq readSlice8_leBytes32_pair word32_leBytes32_pair_0 word32_leBytes32_pair_4
  zeroExtend64_truncate8 zeroExtend64_truncate32 uninitRepeat ptsToUninit_eq_repeat
  uninitBytes ptsToUninit_eq_uninitBytes ptsToU8List ptsToU8List_eq_ptsTo reaches_forget_u32_pair
)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsCodeCtx CoinsState coinsDraw coinsDrawU32 coinsDw coinsDw_truncate8 coinsTb reaches_coins_merge
  ratchetCoinsNextU32Spec_frameX16 ratchetCoinsNextU32Spec_frameX30 ratchet_coins_next_u32_sym_ok
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliMainCoreLoadedCtx CliMainDataCtxPart1)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  decimalBytes pathBytes SignedPreKeyRecordStructureOwn DirOwn StoresOwn
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  BoxSliceRegsOwn dirUpsert dirUpsert_length_le oneTimeKyberDirBytes
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  CliStoresDropPlacement CliStoresDropLoadedCtx
  cliDropGlueKemKeyPairAtom cliDropGluePreKeyRecordAtom cliDropGlueKyberPreKeyRecordAtom
  reaches_bind_framed reaches_forget_ptsTo reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.StoresDropRec (
  dropGlueKemKeyPairSpec dropGlueKemKeyPairSpec_frameX16 dropGlueKemKeyPairSpec_frameX30
  cli_drop_glue_kem_key_pair_gen_ok
  dropGluePreKeyRecordSpec dropGluePreKeyRecordSpec_frameX16 dropGluePreKeyRecordSpec_frameX30
  cli_drop_glue_pre_key_record_gen_ok
  dropGlueKyberPreKeyRecordSpec dropGlueKyberPreKeyRecordSpec_frameX16 dropGlueKyberPreKeyRecordSpec_frameX30
  cli_drop_glue_kyber_pre_key_record_gen_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  checkSubCodeAtom shiftAtomPl shiftAtomPl_no_veneers shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (mainCore_memcpy_uninit_ok)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_mainCore cliAllLoadedCtx_to_storesDrop cliRunAtom
)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (RunSimdSaved runSimdSaved_step)
open LibsignalBinary.Proofs.Cli.MainRunInit1 (
  hrm_to_main_data1 extract_ro_pts_bnd liftRunSymOk liftRunAtomOk
  reaches_enter_cliRunSub reaches_exit_cliRunSub
)
open LibsignalBinary.Proofs.Cli.MainRunInit2 (ptsToU64_eq_u32_pair)
open LibsignalBinary.Proofs.Cli.KeygenPlacement (
  CliKeygenPlacement CliKeygenLoadedCtx
  cliKyberPreKeyNewAtom cliKyberPreKeyFilesSaveOneTimeAtom cliPublicFilesKyberPreKeyAtom
)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (
  ITER_POOL_PHYS ITER_POOL_SLOTS6400 cliKemPubSerializeAtom
  rustDeallocDeserSpec rustDeallocDeserSpec_frameX16 rustDeallocDeserSpec_frameX30
  kemPublicKeySerializeDeserSpec_frameX16 kemPublicKeySerializeDeserSpec_frameX30
  dirPutStringPoolPhys dirPutStringPoolSlots6400 pathPoolPhys pathPoolSlots6400
  DECIMAL_POOL_PHYS DECIMAL_POOL_SLOTS6400 KeygenPoolContracts
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenBase (
  CLI_RUN_KEYGEN_LOOP_HDR_OFF CLI_RUN_KEYGEN_MID_LOOP_OFF CLI_RUN_KEYGEN_LOOP_EXIT_OFF
  keygenCoinsOff tapeSliceVec tapeSliceVec_drop keygenCurveKeyPair keygenKyberPair keygenKyberRecord
  keygenStoresAfterPrelude keygenStepOpkStores keygenStepKyberStores keygenStoresPrefix keygenStoresFinal
  spkEncodeToVecPoolPhys spkEncodeToVecPoolSlots6400
  kyberPreKeyNewPoolPhys kyberPreKeyNewPoolSlots6400 kpkSaveOtPoolPhys kpkSaveOtPoolSlots6400
  pubKyberPoolPhys pubKyberPoolSlots6400
  cliKyberPreKeyNewDeserSpec_frameX16 cliKyberPreKeyNewDeserSpec_frameX30
  cliKyberPreKeyFilesSaveOneTimeDeserSpec_frameX16 cliKyberPreKeyFilesSaveOneTimeDeserSpec_frameX30
  cliPublicFilesKyberPreKeyDeserSpec_frameX16 cliPublicFilesKyberPreKeyDeserSpec_frameX30
  xeddsaSignDeserSpec_frameX16 xeddsaSignDeserSpec_frameX30
  kyberGenerateKeyPairUncondSpec_frameX16 kyberGenerateKeyPairUncondSpec_frameX30
  KeygenRunDeps KeygenEpilogueFrame KeygenPreludeLiveFrame KeygenLoopInv KeygenMidLoopInv
  reaches_open_resUnit reaches_forget_resUnit
)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_53Atom
  rINvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB6_10PrivateKey41calculate_signature_for_multipart_messageNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom
)

private abbrev xeddsaSignMultipartCoinsAtom : CodeAtom :=
  rINvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB6_10PrivateKey41calculate_signature_for_multipart_messageNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
  rustDeallocDeserSpec_frameX16 rustDeallocDeserSpec_frameX30
  ratchetCoinsNextU32Spec_frameX16 ratchetCoinsNextU32Spec_frameX30
  kemPublicKeySerializeDeserSpec_frameX16 kemPublicKeySerializeDeserSpec_frameX30
  kyberGenerateKeyPairUncondSpec_frameX16 kyberGenerateKeyPairUncondSpec_frameX30
  xeddsaSignDeserSpec_frameX16 xeddsaSignDeserSpec_frameX30
  cliKyberPreKeyNewDeserSpec_frameX16 cliKyberPreKeyNewDeserSpec_frameX30
  cliKyberPreKeyFilesSaveOneTimeDeserSpec_frameX16 cliKyberPreKeyFilesSaveOneTimeDeserSpec_frameX30
  cliPublicFilesKyberPreKeyDeserSpec_frameX16 cliPublicFilesKyberPreKeyDeserSpec_frameX30
  dropGlueKemKeyPairSpec_frameX16 dropGlueKemKeyPairSpec_frameX30
  dropGluePreKeyRecordSpec_frameX16 dropGluePreKeyRecordSpec_frameX30
  dropGlueKyberPreKeyRecordSpec_frameX16 dropGlueKyberPreKeyRecordSpec_frameX30
  readSlice8_leBytes32_pair word32_leBytes32_pair_0 word32_leBytes32_pair_4
  zeroExtend64_truncate8 zeroExtend64_truncate32 coinsDw_truncate8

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

/-! ## 1. Macros, Carved Sub-Atoms, & Pure Helpers -/

set_option hygiene false in
local macro "split_u" p:term "," segs:term : tactic => `(tactic| (
  have hseg := ptsToUninit_eq_segments $segs $p (by decide)
  simp only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd] at hseg
  sep_rw [Entails.of_eq hseg]; clear hseg))

local macro "forget_p" p:term "," sz:term "," hl:term : tactic => `(tactic|
  refine reaches_forget_ptsTo $p $sz (by sep_frame; exact Entails.rfl) $hl ?_)

local macro "merge_u" p:term "," m:term "," n:term : tactic => `(tactic|
  refine reaches_merge_uninit $p $m $n (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)

set_option hygiene false in
local macro "step_simd_r" : tactic => `(tactic|
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd)

private abbrev coinsNextU32Sym : String :=
  "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32"

private def cliRunSub1cd8Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x1cd8 }, align := 4,
  bytes := [0xd4#8, 0x06#8, 0x00#8, 0x31#8, 0xf5#8, 0x3f#8, 0x00#8, 0xb9#8, 0x22#8, 0x86#8, 0x00#8, 0x54#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0xf5#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x8b#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x83#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x7b#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x73#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x6b#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x67#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x5b#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x53#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x4b#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x43#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x3b#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x33#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x2b#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x23#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x1f#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x13#8, 0x01#8, 0xb9#8],
  relocs := [
    { offset := 20, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 32, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 },
    { offset := 44, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 56, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 },
    { offset := 68, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 80, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 },
    { offset := 92, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 104, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 },
    { offset := 116, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 128, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 },
    { offset := 140, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 152, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 },
    { offset := 164, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 176, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 },
    { offset := 188, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 200, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }] }

private def cliRunSub1da8Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x1da8 }, align := 4,
  bytes := [0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x0b#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xfb#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xf3#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xeb#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xe7#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xe3#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xdf#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xdb#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xd7#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xd3#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xcf#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xcb#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xc7#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xc3#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xbf#8, 0x00#8, 0xb9#8],
  relocs := [
    { offset := 4, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 16, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 },
    { offset := 28, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 40, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 },
    { offset := 52, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 64, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 },
    { offset := 76, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 88, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 },
    { offset := 100, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 112, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 },
    { offset := 124, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 136, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 },
    { offset := 148, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 160, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 },
    { offset := 172, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 184, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }] }

private def cliRunSub1e68Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x1e68 }, align := 4,
  bytes := [0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xbb#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xb7#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xb3#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xaf#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xab#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xa7#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xa3#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x9f#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x9b#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x97#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x93#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x8f#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x8b#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x87#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x83#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x7f#8, 0x00#8, 0xb9#8],
  relocs := [
    { offset := 4, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 16, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 },
    { offset := 28, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 40, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 },
    { offset := 52, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 64, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 },
    { offset := 76, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 88, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 },
    { offset := 100, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 112, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 },
    { offset := 124, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 136, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 },
    { offset := 148, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 160, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 },
    { offset := 172, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 184, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }] }

private def cliRunSub1f28Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x1f28 }, align := 4,
  bytes := [0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x7b#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x77#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x73#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x6f#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x6b#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf8#8, 0x03#8, 0x00#8, 0x2a#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x67#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x63#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x5f#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x4f#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x4b#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x47#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x43#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf9#8, 0x03#8, 0x00#8, 0x2a#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf6#8, 0x03#8, 0x00#8, 0x2a#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8],
  relocs := [
    { offset := 4, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 16, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 },
    { offset := 28, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 40, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 },
    { offset := 52, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 64, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 },
    { offset := 76, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 88, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 },
    { offset := 100, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 112, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 },
    { offset := 124, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 136, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 },
    { offset := 148, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 160, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 },
    { offset := 172, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }, { offset := 184, kind := .call26, target := .sym coinsNextU32Sym false, addend := 0 }] }

private def cliRunSub1fe4Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x1fe4 }, align := 4,
  bytes := [0xe8#8, 0x07#8, 0x40#8, 0x91#8, 0xe9#8, 0x8b#8, 0x41#8, 0xb9#8, 0x08#8, 0x41#8, 0x1d#8, 0x91#8, 0x09#8, 0x01#8, 0x00#8, 0x39#8, 0xe9#8, 0x83#8, 0x41#8, 0xb9#8, 0x00#8, 0xfd#8, 0x00#8, 0x39#8, 0xe0#8, 0x07#8, 0x40#8, 0x91#8, 0x09#8, 0x05#8, 0x00#8, 0x39#8, 0xe9#8, 0x7b#8, 0x41#8, 0xb9#8, 0x00#8, 0x40#8, 0x1d#8, 0x91#8, 0x18#8, 0xd5#8, 0x00#8, 0x39#8, 0x09#8, 0x09#8, 0x00#8, 0x39#8, 0xe9#8, 0x73#8, 0x41#8, 0xb9#8, 0x19#8, 0xf5#8, 0x00#8, 0x39#8, 0x09#8, 0x0d#8, 0x00#8, 0x39#8, 0xe9#8, 0x6b#8, 0x41#8, 0xb9#8, 0x16#8, 0xf9#8, 0x00#8, 0x39#8, 0x09#8, 0x11#8, 0x00#8, 0x39#8, 0xe9#8, 0x67#8, 0x41#8, 0xb9#8, 0x09#8, 0x15#8, 0x00#8, 0x39#8, 0xe9#8, 0x5b#8, 0x41#8, 0xb9#8, 0x09#8, 0x19#8, 0x00#8, 0x39#8, 0xe9#8, 0x53#8, 0x41#8, 0xb9#8, 0x09#8, 0x1d#8, 0x00#8, 0x39#8, 0xe9#8, 0x4b#8, 0x41#8, 0xb9#8, 0x09#8, 0x21#8, 0x00#8, 0x39#8, 0xe9#8, 0x43#8, 0x41#8, 0xb9#8, 0x09#8, 0x25#8, 0x00#8, 0x39#8, 0xe9#8, 0x3b#8, 0x41#8, 0xb9#8, 0x09#8, 0x29#8, 0x00#8, 0x39#8, 0xe9#8, 0x33#8, 0x41#8, 0xb9#8, 0x09#8, 0x2d#8, 0x00#8, 0x39#8, 0xe9#8, 0x2b#8, 0x41#8, 0xb9#8, 0x09#8, 0x31#8, 0x00#8, 0x39#8, 0xe9#8, 0x23#8, 0x41#8, 0xb9#8, 0x09#8, 0x35#8, 0x00#8, 0x39#8, 0xe9#8, 0x1f#8, 0x41#8, 0xb9#8, 0x09#8, 0x39#8, 0x00#8, 0x39#8, 0xe9#8, 0x13#8, 0x41#8, 0xb9#8, 0x09#8, 0x3d#8, 0x00#8, 0x39#8, 0xe9#8, 0x0b#8, 0x41#8, 0xb9#8, 0x09#8, 0x41#8, 0x00#8, 0x39#8, 0xe9#8, 0x03#8, 0x41#8, 0xb9#8, 0x09#8, 0x45#8, 0x00#8, 0x39#8, 0xe9#8, 0xfb#8, 0x40#8, 0xb9#8, 0x09#8, 0x49#8, 0x00#8, 0x39#8, 0xe9#8, 0xf3#8, 0x40#8, 0xb9#8, 0x09#8, 0x4d#8, 0x00#8, 0x39#8],
  relocs := [] }

private def cliRunSub20a4Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x20a4 }, align := 4,
  bytes := [0xe9#8, 0xab#8, 0x5c#8, 0x29#8, 0x0a#8, 0x51#8, 0x00#8, 0x39#8, 0x09#8, 0x55#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x5b#8, 0x29#8, 0x0a#8, 0x59#8, 0x00#8, 0x39#8, 0x09#8, 0x5d#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x5a#8, 0x29#8, 0x0a#8, 0x61#8, 0x00#8, 0x39#8, 0x09#8, 0x65#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x59#8, 0x29#8, 0x0a#8, 0x69#8, 0x00#8, 0x39#8, 0x09#8, 0x6d#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x58#8, 0x29#8, 0x0a#8, 0x71#8, 0x00#8, 0x39#8, 0x09#8, 0x75#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x57#8, 0x29#8, 0x0a#8, 0x79#8, 0x00#8, 0x39#8, 0x09#8, 0x7d#8, 0x00#8, 0x39#8],
  relocs := [] }

private def cliRunSub20ecAtom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x20ec }, align := 4,
  bytes := [0xe9#8, 0xab#8, 0x56#8, 0x29#8, 0x0a#8, 0x81#8, 0x00#8, 0x39#8, 0x09#8, 0x85#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x55#8, 0x29#8, 0x0a#8, 0x89#8, 0x00#8, 0x39#8, 0x09#8, 0x8d#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x54#8, 0x29#8, 0x0a#8, 0x91#8, 0x00#8, 0x39#8, 0x09#8, 0x95#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x53#8, 0x29#8, 0x0a#8, 0x99#8, 0x00#8, 0x39#8, 0x09#8, 0x9d#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x52#8, 0x29#8, 0x0a#8, 0xa1#8, 0x00#8, 0x39#8, 0x09#8, 0xa5#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x51#8, 0x29#8, 0x0a#8, 0xa9#8, 0x00#8, 0x39#8, 0x09#8, 0xad#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x50#8, 0x29#8, 0x0a#8, 0xb1#8, 0x00#8, 0x39#8, 0x09#8, 0xb5#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x4f#8, 0x29#8, 0x0a#8, 0xb9#8, 0x00#8, 0x39#8, 0x09#8, 0xbd#8, 0x00#8, 0x39#8],
  relocs := [] }

private def cliRunSub214cAtom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x214c }, align := 4,
  bytes := [0xe9#8, 0xab#8, 0x4e#8, 0x29#8, 0x0a#8, 0xc1#8, 0x00#8, 0x39#8, 0x09#8, 0xc5#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x4d#8, 0x29#8, 0x0a#8, 0xc9#8, 0x00#8, 0x39#8, 0x09#8, 0xcd#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x4c#8, 0x29#8, 0x0a#8, 0xd1#8, 0x00#8, 0x39#8, 0x09#8, 0xd9#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x4b#8, 0x29#8, 0x0a#8, 0xdd#8, 0x00#8, 0x39#8, 0x09#8, 0xe1#8, 0x00#8, 0x39#8, 0xe9#8, 0x2b#8, 0x49#8, 0x29#8, 0x0a#8, 0xe5#8, 0x00#8, 0x39#8, 0x09#8, 0xe9#8, 0x00#8, 0x39#8, 0xe9#8, 0x2b#8, 0x48#8, 0x29#8, 0x0a#8, 0xed#8, 0x00#8, 0x39#8, 0x09#8, 0xf1#8, 0x00#8, 0x39#8],
  relocs := [] }

private def cliRunSub2194Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x2194 }, align := 4,
  bytes := [0xe8#8, 0x43#8, 0x13#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x07#8, 0x40#8, 0x91#8, 0xe1#8, 0x43#8, 0x13#8, 0x91#8, 0x02#8, 0x8c#8, 0x81#8, 0x52#8, 0x00#8, 0x40#8, 0x1d#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x0b#8, 0x40#8, 0x91#8, 0xe8#8, 0x43#8, 0x13#8, 0x91#8, 0x02#8, 0xc4#8, 0x80#8, 0x52#8, 0x00#8, 0xc0#8, 0x0e#8, 0x91#8, 0x01#8, 0x81#8, 0x31#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0xc4#8, 0x80#8, 0x52#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x40#8, 0x5d#8, 0x00#8, 0xb4#8, 0xe1#8, 0x0b#8, 0x40#8, 0x91#8, 0x02#8, 0xc4#8, 0x80#8, 0x52#8, 0xf6#8, 0x03#8, 0x00#8, 0xaa#8, 0x21#8, 0xc0#8, 0x0e#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x8c#8, 0x81#8, 0x52#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x60#8, 0x5c#8, 0x00#8, 0xb4#8, 0xe1#8, 0x07#8, 0x40#8, 0x91#8, 0x02#8, 0x8c#8, 0x81#8, 0x52#8, 0xf9#8, 0x03#8, 0x00#8, 0xaa#8, 0x21#8, 0x40#8, 0x1d#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x08#8, 0xc4#8, 0x80#8, 0x52#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0x01#8, 0xc4#8, 0x80#8, 0x52#8, 0xe8#8, 0xe3#8, 0x01#8, 0xf9#8, 0x08#8, 0x8c#8, 0x81#8, 0x52#8, 0xf6#8, 0xdf#8, 0x01#8, 0xf9#8, 0xf9#8, 0xe7#8, 0x01#8, 0xf9#8, 0xe8#8, 0xeb#8, 0x01#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8],
  relocs := [
    { offset := 4, kind := .call26, target := .sym "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber17generate_key_pair" false, addend := 0 },
    { offset := 24, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 48, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 52, kind := .call26, target := .sym rustNoAllocShimSym false, addend := 0 },
    { offset := 64, kind := .call26, target := .sym rustAllocSym false, addend := 0 },
    { offset := 88, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 92, kind := .call26, target := .sym rustNoAllocShimSym false, addend := 0 },
    { offset := 104, kind := .call26, target := .sym rustAllocSym false, addend := 0 },
    { offset := 128, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 164, kind := .call26, target := .atom cliKemPubSerializeAtom.id 0, addend := 0 }] }

private def cliRunSub223cAtom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x223c }, align := 4,
  bytes := [0xf9#8, 0x03#8, 0x00#8, 0xaa#8, 0xf6#8, 0x03#8, 0x01#8, 0xaa#8, 0xe8#8, 0x83#8, 0x08#8, 0x91#8, 0xe0#8, 0x43#8, 0x13#8, 0x91#8, 0x01#8, 0x81#8, 0x00#8, 0x91#8, 0xa4#8, 0x47#8, 0x00#8, 0xd1#8, 0xe2#8, 0x03#8, 0x19#8, 0xaa#8, 0xe3#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xd3#8, 0x44#8, 0xb9#8, 0x08#8, 0x54#8, 0x00#8, 0x37#8, 0xe8#8, 0x6f#8, 0x42#8, 0xf9#8, 0xf8#8, 0x73#8, 0x42#8, 0xf9#8, 0xe8#8, 0xc7#8, 0x00#8, 0xf9#8, 0xb6#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x19#8, 0xaa#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe3#8, 0xc7#8, 0x40#8, 0xf9#8, 0xe0#8, 0x43#8, 0x13#8, 0x91#8, 0xe2#8, 0xe3#8, 0x0e#8, 0x91#8, 0xe1#8, 0x03#8, 0x14#8, 0x2a#8, 0xe4#8, 0x03#8, 0x18#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x0b#8, 0x40#8, 0x91#8, 0x61#8, 0xe2#8, 0x01#8, 0x91#8, 0xe3#8, 0x43#8, 0x13#8, 0x91#8, 0x00#8, 0xc0#8, 0x0e#8, 0x91#8, 0xe2#8, 0x03#8, 0x14#8, 0x2a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xdb#8, 0x51#8, 0xf9#8, 0x1f#8, 0x09#8, 0x00#8, 0xb1#8, 0x41#8, 0x4f#8, 0x00#8, 0x54#8, 0xe0#8, 0x0b#8, 0x40#8, 0x91#8, 0x61#8, 0x62#8, 0x04#8, 0x91#8, 0xe4#8, 0x43#8, 0x13#8, 0x91#8, 0x00#8, 0xc0#8, 0x0e#8, 0x91#8, 0x02#8, 0x00#8, 0x00#8, 0x90#8, 0x42#8, 0x00#8, 0x00#8, 0x91#8, 0xe3#8, 0x02#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xdb#8, 0x51#8, 0xf9#8, 0x1f#8, 0x09#8, 0x00#8, 0xb1#8, 0xe1#8, 0x4d#8, 0x00#8, 0x54#8, 0xe0#8, 0x43#8, 0x13#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xb8#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0xc7#8, 0x40#8, 0xf9#8, 0xe1#8, 0x03#8, 0x18#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xe3#8, 0x0e#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x0e#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xcb#8, 0x41#8, 0xb9#8, 0xf3#8, 0x1b#8, 0x40#8, 0xf9#8, 0xbf#8, 0x02#8, 0x08#8, 0x6b#8, 0xa2#8, 0x00#8, 0x00#8, 0x54#8, 0xf5#8, 0x3f#8, 0x40#8, 0xb9#8, 0xbf#8, 0x02#8, 0x08#8, 0x6b#8, 0xf6#8, 0x03#8, 0x15#8, 0x2a#8, 0xc9#8, 0xc9#8, 0xff#8, 0x54#8],
  relocs := [
    { offset := 32, kind := .call26, target := .atom xeddsaSignMultipartCoinsAtom.id 0, addend := 0 },
    { offset := 72, kind := .call26, target := .sym rustDeallocSym false, addend := 0 },
    { offset := 96, kind := .call26, target := .atom cliKyberPreKeyNewAtom.id 0, addend := 0 },
    { offset := 120, kind := .call26, target := .atom cliKyberPreKeyFilesSaveOneTimeAtom.id 0, addend := 0 },
    { offset := 152, kind := .adrpHi21, target := .atom lanon_003f00a79e91920624d59726495b7b90_48Atom.id 0, addend := 0 },
    { offset := 156, kind := .addLo12, target := .atom lanon_003f00a79e91920624d59726495b7b90_48Atom.id 0, addend := 0 },
    { offset := 164, kind := .call26, target := .atom cliPublicFilesKyberPreKeyAtom.id 0, addend := 0 },
    { offset := 184, kind := .call26, target := .atom cliDropGlueKyberPreKeyRecordAtom.id 0, addend := 0 },
    { offset := 204, kind := .call26, target := .sym rustDeallocSym false, addend := 0 },
    { offset := 212, kind := .call26, target := .atom cliDropGlueKemKeyPairAtom.id 0, addend := 0 },
    { offset := 220, kind := .call26, target := .atom cliDropGluePreKeyRecordAtom.id 0, addend := 0 }] }

private #derive_code_word_tree cliRunSub1cd8Atom
private #derive_code_word_tree cliRunSub1da8Atom
private #derive_code_word_tree cliRunSub1e68Atom
private #derive_code_word_tree cliRunSub1f28Atom
private #derive_code_word_tree cliRunSub1fe4Atom
private #derive_code_word_tree cliRunSub20a4Atom
private #derive_code_word_tree cliRunSub20ecAtom
private #derive_code_word_tree cliRunSub214cAtom
private #derive_code_word_tree cliRunSub2194Atom
private #derive_code_word_tree cliRunSub223cAtom


private def shiftRelocs (base : Nat) (rs : List AtomSep.ObjLink.RelocSite) : List AtomSep.ObjLink.RelocSite :=
  rs.map fun r => { r with offset := r.offset + base }

private def cliRunRelocs1cd4 : List AtomSep.ObjLink.RelocSite :=
  shiftRelocs 0x1cd8 cliRunSub1cd8Atom.relocs ++
  shiftRelocs 0x1da8 cliRunSub1da8Atom.relocs ++
  shiftRelocs 0x1e68 cliRunSub1e68Atom.relocs ++
  shiftRelocs 0x1f28 cliRunSub1f28Atom.relocs ++
  shiftRelocs 0x2194 cliRunSub2194Atom.relocs ++
  shiftRelocs 0x223c cliRunSub223cAtom.relocs

private theorem cliRun_align : cliRunAtom.align = 4 := rfl

private theorem cliRun_relocs_win :
    cliRunAtom.relocs.filter (fun r => Nat.ble 0x1cd4 r.offset && Nat.blt r.offset 0x233c) = cliRunRelocs1cd4 := by
  rfl_kernel

private theorem findRelocAt_filter {lo hi off : Nat} {rs : List AtomSep.ObjLink.RelocSite}
    (hlo : lo ≤ off) (hhi : off < hi) :
    LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.findRelocAt off
      (rs.filter fun r => Nat.ble lo r.offset && Nat.blt r.offset hi) =
    LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.findRelocAt off rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.filter_cons]
    by_cases hp : (Nat.ble lo r.offset && Nat.blt r.offset hi) = true
    · simp only [hp, ↓reduceIte, LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.findRelocAt]
      split <;> [rfl; exact ih]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      have hne : Nat.beq r.offset off = false := by
        cases hb : Nat.beq r.offset off with
        | false => rfl
        | true =>
          have heq : r.offset = off := Nat.eq_of_beq_eq_true hb
          exfalso; apply hp; rw [heq]
          simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
          exact ⟨hlo, hhi⟩
      simp only [LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.findRelocAt, hne, Bool.false_eq_true, ↓reduceIte]
      exact ih

private theorem matchWindowRelocs_filter {lo hi startOff endOff : Nat}
    {rs sub : List AtomSep.ObjLink.RelocSite} (hlo : lo ≤ startOff) (hhi : endOff ≤ hi) :
    LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.matchWindowRelocs startOff endOff
      (rs.filter fun r => Nat.ble lo r.offset && Nat.blt r.offset hi) sub =
    LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.matchWindowRelocs startOff endOff rs sub := by
  induction rs generalizing sub with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.filter_cons]
    by_cases hp : (Nat.ble lo r.offset && Nat.blt r.offset hi) = true
    · simp only [hp, ↓reduceIte, LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.matchWindowRelocs]
      split
      · cases sub with
        | nil => rfl
        | cons s ss => simp only [ih]
      · exact ih
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      have hout : (Nat.ble startOff r.offset && Nat.blt r.offset endOff) = false := by
        cases hb : (Nat.ble startOff r.offset && Nat.blt r.offset endOff) with
        | false => rfl
        | true =>
          exfalso; apply hp
          simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hb ⊢
          exact ⟨Nat.le_trans hlo hb.1, Nat.lt_of_lt_of_le hb.2 hhi⟩
      simp only [LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.matchWindowRelocs, hout, Bool.false_eq_true, ↓reduceIte]
      exact ih

private theorem noRelaxablePairAtFast_of_reloc_win {lo hi off : Nat} {rs win : List AtomSep.ObjLink.RelocSite}
    (getWords : Unit → BitVec 32 × BitVec 32)
    (hwin : rs.filter (fun r => Nat.ble lo r.offset && Nat.blt r.offset hi) = win)
    (hlo : lo ≤ off) (hhi : off < hi)
    (h : (match LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.findRelocAt off win with
      | none => true
      | some r1 => !LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.isRelaxablePairFirstKind r1.kind) = true) :
    LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.noRelaxablePairAtFast rs off getWords = true := by
  unfold LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.noRelaxablePairAtFast
  rw [← findRelocAt_filter hlo hhi, hwin]
  cases hf : LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.findRelocAt off win with
  | none => rfl
  | some r1 =>
    rw [hf] at h
    simp only [h, ↓reduceIte]

private theorem checkSubCodeAtom_of_drop4 (atom sub : CodeAtom) (lo hi startOff len : Nat)
    (win : List AtomSep.ObjLink.RelocSite) (b0 b1 b2 b3 : BitVec 8) (rem : List (BitVec 8))
    (ha_al : atom.align = 4) (hs_al : sub.align = 4)
    (halign : (Nat.beq (startOff % 4) 0 && Nat.beq (len % 4) 0) = true)
    (hsne : Nat.beq startOff 0 = false) (hlne : Nat.beq len 0 = false)
    (hlo1 : lo ≤ startOff - 4) (hhi1 : startOff - 4 < hi)
    (hlo : lo ≤ startOff) (hhi : startOff + len ≤ hi)
    (hlo2 : lo ≤ startOff + len - 4) (hhi2 : startOff + len - 4 < hi)
    (hlen : sub.bytes.length = len)
    (hwf : LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.checkSubRelocsWf sub.id len sub.relocs = true)
    (hwin : atom.relocs.filter (fun r => Nat.ble lo r.offset && Nat.blt r.offset hi) = win)
    (hrel : LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.matchWindowRelocs startOff (startOff + len) win sub.relocs = true)
    (hdrop : atom.bytes.drop (startOff - 4) = b0 :: b1 :: b2 :: b3 :: (sub.bytes ++ rem))
    (hr1 : (match LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.findRelocAt (startOff - 4) win with
      | none => true
      | some r1 => !LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.isRelaxablePairFirstKind r1.kind) = true)
    (hr2 : (match LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.findRelocAt (startOff + len - 4) win with
      | none => true
      | some r1 => !LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.isRelaxablePairFirstKind r1.kind) = true) :
    checkSubCodeAtom atom sub startOff = true := by
  have hrel' : LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.relocsWindowAgree startOff (startOff + len) atom.relocs sub.relocs = true := by
    unfold LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.relocsWindowAgree
    rw [← matchWindowRelocs_filter hlo hhi, hwin, hrel]; rfl
  unfold checkSubCodeAtom
  rw [AtomSep.Process.withNat_eq, AtomSep.Process.fastLenBytes_eq_length, hlen, ha_al, hs_al]
  simp only [show (Nat.beq (Nat.max 4 4 % 4) 0 && Nat.beq 4 4) = true from rfl, Bool.true_and,
    halign, Bool.not_true, Bool.false_eq_true, ↓reduceIte, AtomSep.Process.withNat_eq,
    hwf, hrel', hsne, AtomSep.Process.fastDropBytes_eq_drop, hdrop]
  simp only [noRelaxablePairAtFast_of_reloc_win _ hwin hlo1 hhi1 hr1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.checkSubBytesAndEnd
  rw [FastElfCore.fastMatchBytes_of_prefix]
  simp only [hlne, Bool.false_eq_true, ↓reduceIte]
  exact noRelaxablePairAtFast_of_reloc_win _ hwin hlo2 hhi2 hr2

private theorem cliRun_drop_1cd4 :
    ∃ rem, cliRunAtom.bytes.drop 0x1cd4 =
      [0x41#8, 0x6b#8, 0x00#8, 0x54#8] ++
      cliRunSub1cd8Atom.bytes ++ cliRunSub1da8Atom.bytes ++ cliRunSub1e68Atom.bytes ++
      cliRunSub1f28Atom.bytes ++ cliRunSub1fe4Atom.bytes ++ cliRunSub20a4Atom.bytes ++
      cliRunSub20ecAtom.bytes ++ cliRunSub214cAtom.bytes ++ cliRunSub2194Atom.bytes ++
      cliRunSub223cAtom.bytes ++ rem := by
  have hm : (FastElfCore.fastMatchBytes
      ([0x41#8, 0x6b#8, 0x00#8, 0x54#8] ++
       cliRunSub1cd8Atom.bytes ++ cliRunSub1da8Atom.bytes ++ cliRunSub1e68Atom.bytes ++
       cliRunSub1f28Atom.bytes ++ cliRunSub1fe4Atom.bytes ++ cliRunSub20a4Atom.bytes ++
       cliRunSub20ecAtom.bytes ++ cliRunSub214cAtom.bytes ++ cliRunSub2194Atom.bytes ++
       cliRunSub223cAtom.bytes)
      (AtomSep.Process.fastDropBytes 0x1cd4 cliRunAtom.bytes)).isSome = true := by rfl_kernel
  rcases Option.isSome_iff_exists.mp hm with ⟨rem, hrem⟩
  rw [AtomSep.Process.fastDropBytes_eq_drop] at hrem
  exact ⟨rem, by simpa only [List.append_assoc] using FastElfCore.fastMatchBytes_sound _ hrem⟩

private theorem drop_step (len : Nat) {bs cur rest : List (BitVec 8)} {off : Nat} {a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 8}
    (h : bs.drop off = a0 :: a1 :: a2 :: a3 :: (cur ++ rest))
    (hlen : cur.length = len) (hl4 : 4 ≤ len)
    (hlast : cur.drop (len - 4) = [b0, b1, b2, b3]) :
    bs.drop (off + len) = b0 :: b1 :: b2 :: b3 :: rest := by
  have h1 : bs.drop (off + len) = (bs.drop off).drop len := by rw [List.drop_drop, Nat.add_comm]
  rw [h1, h]
  have h2 : (a0 :: a1 :: a2 :: a3 :: (cur ++ rest)).drop len = (cur ++ rest).drop (len - 4) := by
    cases len with
    | zero => omega
    | succ n1 => cases n1 with | zero => omega | succ n2 => cases n2 with | zero => omega | succ n3 => cases n3 with | zero => omega | succ n4 => simp
  rw [h2, List.drop_append_of_le_length (by omega), hlast]; rfl

private theorem cliRunSub1cd8Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub1cd8Atom 0x1cd8 = true := by
  rcases cliRun_drop_1cd4 with ⟨rem, h⟩
  exact checkSubCodeAtom_of_drop4 cliRunAtom cliRunSub1cd8Atom 0x1cd4 0x233c 0x1cd8 0xd0 cliRunRelocs1cd4 0x41#8 0x6b#8 0x00#8 0x54#8 _
    cliRun_align rfl (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rfl_kernel) (by rfl_kernel) cliRun_relocs_win (by rfl_kernel)
    (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using h) (by rfl_kernel) (by rfl_kernel)

private theorem cliRun_drop_1da4 :
    ∃ rem, cliRunAtom.bytes.drop 0x1da4 =
      0xe0#8 :: 0x13#8 :: 0x01#8 :: 0xb9#8 :: (cliRunSub1da8Atom.bytes ++
        (cliRunSub1e68Atom.bytes ++ (cliRunSub1f28Atom.bytes ++ (cliRunSub1fe4Atom.bytes ++
         (cliRunSub20a4Atom.bytes ++ (cliRunSub20ecAtom.bytes ++ (cliRunSub214cAtom.bytes ++
          (cliRunSub2194Atom.bytes ++ (cliRunSub223cAtom.bytes ++ rem))))))))) := by
  rcases cliRun_drop_1cd4 with ⟨rem, h⟩
  exact ⟨rem, drop_step 0xd0 (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using h) (by rfl_kernel) (by decide) (by rfl_kernel)⟩

private theorem cliRunSub1da8Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub1da8Atom 0x1da8 = true := by
  rcases cliRun_drop_1da4 with ⟨rem, h⟩
  exact checkSubCodeAtom_of_drop4 cliRunAtom cliRunSub1da8Atom 0x1cd4 0x233c 0x1da8 0xc0 cliRunRelocs1cd4 _ _ _ _ _
    cliRun_align rfl (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rfl_kernel) (by rfl_kernel) cliRun_relocs_win (by rfl_kernel) h (by rfl_kernel) (by rfl_kernel)

private theorem cliRun_drop_1e64 :
    ∃ rem, cliRunAtom.bytes.drop 0x1e64 =
      0xe0#8 :: 0xbf#8 :: 0x00#8 :: 0xb9#8 :: (cliRunSub1e68Atom.bytes ++
        (cliRunSub1f28Atom.bytes ++ (cliRunSub1fe4Atom.bytes ++
         (cliRunSub20a4Atom.bytes ++ (cliRunSub20ecAtom.bytes ++ (cliRunSub214cAtom.bytes ++
          (cliRunSub2194Atom.bytes ++ (cliRunSub223cAtom.bytes ++ rem)))))))) := by
  rcases cliRun_drop_1da4 with ⟨rem, h⟩
  exact ⟨rem, drop_step 0xc0 h (by rfl_kernel) (by decide) (by rfl_kernel)⟩

private theorem cliRunSub1e68Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub1e68Atom 0x1e68 = true := by
  rcases cliRun_drop_1e64 with ⟨rem, h⟩
  exact checkSubCodeAtom_of_drop4 cliRunAtom cliRunSub1e68Atom 0x1cd4 0x233c 0x1e68 0xc0 cliRunRelocs1cd4 _ _ _ _ _
    cliRun_align rfl (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rfl_kernel) (by rfl_kernel) cliRun_relocs_win (by rfl_kernel) h (by rfl_kernel) (by rfl_kernel)

private theorem cliRun_drop_1f24 :
    ∃ rem, cliRunAtom.bytes.drop 0x1f24 =
      0xe0#8 :: 0x7f#8 :: 0x00#8 :: 0xb9#8 :: (cliRunSub1f28Atom.bytes ++
        (cliRunSub1fe4Atom.bytes ++
         (cliRunSub20a4Atom.bytes ++ (cliRunSub20ecAtom.bytes ++ (cliRunSub214cAtom.bytes ++
          (cliRunSub2194Atom.bytes ++ (cliRunSub223cAtom.bytes ++ rem))))))) := by
  rcases cliRun_drop_1e64 with ⟨rem, h⟩
  exact ⟨rem, drop_step 0xc0 h (by rfl_kernel) (by decide) (by rfl_kernel)⟩

private theorem cliRunSub1f28Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub1f28Atom 0x1f28 = true := by
  rcases cliRun_drop_1f24 with ⟨rem, h⟩
  exact checkSubCodeAtom_of_drop4 cliRunAtom cliRunSub1f28Atom 0x1cd4 0x233c 0x1f28 0xbc cliRunRelocs1cd4 _ _ _ _ _
    cliRun_align rfl (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rfl_kernel) (by rfl_kernel) cliRun_relocs_win (by rfl_kernel) h (by rfl_kernel) (by rfl_kernel)

private theorem cliRun_drop_1fe0 :
    ∃ rem, cliRunAtom.bytes.drop 0x1fe0 =
      0x00#8 :: 0x00#8 :: 0x00#8 :: 0x94#8 :: (cliRunSub1fe4Atom.bytes ++
        (cliRunSub20a4Atom.bytes ++ (cliRunSub20ecAtom.bytes ++ (cliRunSub214cAtom.bytes ++
         (cliRunSub2194Atom.bytes ++ (cliRunSub223cAtom.bytes ++ rem)))))) := by
  rcases cliRun_drop_1f24 with ⟨rem, h⟩
  exact ⟨rem, drop_step 0xbc h (by rfl_kernel) (by decide) (by rfl_kernel)⟩

private theorem cliRunSub1fe4Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub1fe4Atom 0x1fe4 = true := by
  rcases cliRun_drop_1fe0 with ⟨rem, h⟩
  exact checkSubCodeAtom_of_drop4 cliRunAtom cliRunSub1fe4Atom 0x1cd4 0x233c 0x1fe4 0xc0 cliRunRelocs1cd4 _ _ _ _ _
    cliRun_align rfl (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rfl_kernel) (by rfl_kernel) cliRun_relocs_win (by rfl_kernel) h (by rfl_kernel) (by rfl_kernel)

private theorem cliRun_drop_20a0 :
    ∃ rem, cliRunAtom.bytes.drop 0x20a0 =
      0x09#8 :: 0x4d#8 :: 0x00#8 :: 0x39#8 :: (cliRunSub20a4Atom.bytes ++
        (cliRunSub20ecAtom.bytes ++ (cliRunSub214cAtom.bytes ++
         (cliRunSub2194Atom.bytes ++ (cliRunSub223cAtom.bytes ++ rem))))) := by
  rcases cliRun_drop_1fe0 with ⟨rem, h⟩
  exact ⟨rem, drop_step 0xc0 h (by rfl_kernel) (by decide) (by rfl_kernel)⟩

private theorem cliRunSub20a4Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub20a4Atom 0x20a4 = true := by
  rcases cliRun_drop_20a0 with ⟨rem, h⟩
  exact checkSubCodeAtom_of_drop4 cliRunAtom cliRunSub20a4Atom 0x1cd4 0x233c 0x20a4 0x48 cliRunRelocs1cd4 _ _ _ _ _
    cliRun_align rfl (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rfl_kernel) (by rfl_kernel) cliRun_relocs_win (by rfl_kernel) h (by rfl_kernel) (by rfl_kernel)

private theorem cliRun_drop_20e8 :
    ∃ rem, cliRunAtom.bytes.drop 0x20e8 =
      0x09#8 :: 0x7d#8 :: 0x00#8 :: 0x39#8 :: (cliRunSub20ecAtom.bytes ++
        (cliRunSub214cAtom.bytes ++ (cliRunSub2194Atom.bytes ++ (cliRunSub223cAtom.bytes ++ rem)))) := by
  rcases cliRun_drop_20a0 with ⟨rem, h⟩
  exact ⟨rem, drop_step 0x48 h (by rfl_kernel) (by decide) (by rfl_kernel)⟩

private theorem cliRunSub20ecAtom_ok : checkSubCodeAtom cliRunAtom cliRunSub20ecAtom 0x20ec = true := by
  rcases cliRun_drop_20e8 with ⟨rem, h⟩
  exact checkSubCodeAtom_of_drop4 cliRunAtom cliRunSub20ecAtom 0x1cd4 0x233c 0x20ec 0x60 cliRunRelocs1cd4 _ _ _ _ _
    cliRun_align rfl (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rfl_kernel) (by rfl_kernel) cliRun_relocs_win (by rfl_kernel) h (by rfl_kernel) (by rfl_kernel)

private theorem cliRun_drop_2148 :
    ∃ rem, cliRunAtom.bytes.drop 0x2148 =
      0x09#8 :: 0xbd#8 :: 0x00#8 :: 0x39#8 :: (cliRunSub214cAtom.bytes ++
        (cliRunSub2194Atom.bytes ++ (cliRunSub223cAtom.bytes ++ rem))) := by
  rcases cliRun_drop_20e8 with ⟨rem, h⟩
  exact ⟨rem, drop_step 0x60 h (by rfl_kernel) (by decide) (by rfl_kernel)⟩

private theorem cliRunSub214cAtom_ok : checkSubCodeAtom cliRunAtom cliRunSub214cAtom 0x214c = true := by
  rcases cliRun_drop_2148 with ⟨rem, h⟩
  exact checkSubCodeAtom_of_drop4 cliRunAtom cliRunSub214cAtom 0x1cd4 0x233c 0x214c 0x48 cliRunRelocs1cd4 _ _ _ _ _
    cliRun_align rfl (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rfl_kernel) (by rfl_kernel) cliRun_relocs_win (by rfl_kernel) h (by rfl_kernel) (by rfl_kernel)

private theorem cliRun_drop_2190 :
    ∃ rem, cliRunAtom.bytes.drop 0x2190 =
      0x09#8 :: 0xf1#8 :: 0x00#8 :: 0x39#8 :: (cliRunSub2194Atom.bytes ++ (cliRunSub223cAtom.bytes ++ rem)) := by
  rcases cliRun_drop_2148 with ⟨rem, h⟩
  exact ⟨rem, drop_step 0x48 h (by rfl_kernel) (by decide) (by rfl_kernel)⟩

private theorem cliRunSub2194Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub2194Atom 0x2194 = true := by
  rcases cliRun_drop_2190 with ⟨rem, h⟩
  exact checkSubCodeAtom_of_drop4 cliRunAtom cliRunSub2194Atom 0x1cd4 0x233c 0x2194 0xa8 cliRunRelocs1cd4 _ _ _ _ _
    cliRun_align rfl (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rfl_kernel) (by rfl_kernel) cliRun_relocs_win (by rfl_kernel) h (by rfl_kernel) (by rfl_kernel)

private theorem cliRun_drop_2238 :
    ∃ rem, cliRunAtom.bytes.drop 0x2238 =
      0x00#8 :: 0x00#8 :: 0x00#8 :: 0x94#8 :: (cliRunSub223cAtom.bytes ++ rem) := by
  rcases cliRun_drop_2190 with ⟨rem, h⟩
  exact ⟨rem, drop_step 0xa8 h (by rfl_kernel) (by decide) (by rfl_kernel)⟩

private theorem cliRunSub223cAtom_ok : checkSubCodeAtom cliRunAtom cliRunSub223cAtom 0x223c = true := by
  rcases cliRun_drop_2238 with ⟨rem, h⟩
  exact checkSubCodeAtom_of_drop4 cliRunAtom cliRunSub223cAtom 0x1cd4 0x233c 0x223c 0x100 cliRunRelocs1cd4 _ _ _ _ _
    cliRun_align rfl (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rfl_kernel) (by rfl_kernel) cliRun_relocs_win (by rfl_kernel) h (by rfl_kernel) (by rfl_kernel)

private theorem hrm_to_coins {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ CoinsCodeCtx pl := Entails.trans (cliAllLoadedCtx_to_mainCore h) (by unfold CliMainCoreLoadedCtx; sep_cancel)

private theorem ctx_add_ro48 {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ ctx ∗ (⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id).toNat + oneTimeKyberDirBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) .discarded oneTimeKyberDirBytes) := by
  have hro : ctx ⊢ RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_48Atom pl :=
    Entails.trans (hrm_to_main_data1 hctx) (by unfold CliMainDataCtxPart1; sep_cancel)
  have h := extract_ro_pts_bnd hro rfl (by decide)
  rw [show lanon_003f00a79e91920624d59726495b7b90_48Atom.bytes = oneTimeKyberDirBytes by decide] at h
  exact Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right _ h)

private theorem kyber1024KeyPair_lengths (seed : List (BitVec 8)) :
    (kyber1024KeyPair seed).1.length = 1568 ∧ (kyber1024KeyPair seed).2.length = 3168 := by
  dsimp only [kyber1024KeyPair]
  exact ⟨List.Vector.toList_length _, List.Vector.toList_length _⟩

private theorem keygenKyberPair_eq (tape : List (BitVec 8)) (off : Nat) :
    keygenKyberPair tape off = kyber1024KeyPair (stride4Bytes64 tape off).toList := by
  have htv : ∀ {n : Nat} {bs : List (BitVec 8)}, bs.length = n → (toByteVec n bs).toList = bs := fun h =>
    List.ext_getElem (by simp [toByteVec, h]) fun i _ hi₂ => by
      simp [toByteVec, List.Vector.toList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂]
  dsimp only [keygenKyberPair]
  have ⟨h1, h2⟩ := kyber1024KeyPair_lengths (stride4Bytes64 tape off).toList
  generalize kyber1024KeyPair (stride4Bytes64 tape off).toList = kp at h1 h2 ⊢
  rcases kp with ⟨ek, dk⟩; dsimp only at h1 h2 ⊢; rw [htv h1, htv h2]

private theorem dirPutStringPoolPhys_le (len : Nat) :
    dirPutStringPoolPhys len ≤ 2 * (48 * Nat.max (2 * len) 4) + 24576 := by
  unfold dirPutStringPoolPhys LibsignalBinary.Proofs.Cli.ParseAlloc.rawVecGrowOneCap
  have hge : 192 ≤ 48 * Nat.max (2 * len) 4 := by have : 4 ≤ Nat.max (2 * len) 4 := Nat.le_max_right _ _; pm_omega
  have hg : poolAllocPhys (48 * Nat.max (2 * len) 4) = 2 * (48 * Nat.max (2 * len) 4) + 24576 := by
    unfold poolAllocPhys; rw [ite_eq_right fun h => by pm_omega, ite_eq_right fun h => by pm_omega]
  dsimp only; rw [show poolAllocPhys 192 = 24960 by decide, hg]; exact Nat.max_le.mpr ⟨by pm_omega, Nat.le_refl _⟩

private theorem dirPutStringPoolSlots6400_eq (len : Nat) : dirPutStringPoolSlots6400 len = 25600 := by
  unfold dirPutStringPoolSlots6400 LibsignalBinary.Proofs.Cli.ParseAlloc.rawVecGrowOneCap
  have hge : 192 ≤ 48 * Nat.max (2 * len) 4 := by have : 4 ≤ Nat.max (2 * len) 4 := Nat.le_max_right _ _; pm_omega
  have hg : poolAllocSlots6400 (48 * Nat.max (2 * len) 4) = 25600 := by
    unfold poolAllocSlots6400; repeat rw [ite_eq_right fun h => by pm_omega]
  dsimp only; rw [show poolAllocSlots6400 192 = 25600 by decide, hg]; rfl

private theorem keygenStoresPrefix_kyber_lens (meName : List (BitVec 8)) (meDev : BitVec 8) (tape : List (BitVec 8)) :
    ∀ k : Nat, (keygenStoresPrefix meName meDev tape k).kyberOneTime.length ≤ k ∧
      (keygenStoresPrefix meName meDev tape k).pubDir.length ≤ 4 + 2 * k
  | 0 => by simp [keygenStoresPrefix, keygenStoresAfterPrelude]
  | k + 1 => by
    have ⟨h1, h2⟩ := keygenStoresPrefix_kyber_lens meName meDev tape k
    simp only [keygenStoresPrefix, keygenStepKyberStores, keygenStepOpkStores]
    exact ⟨Nat.le_trans (dirUpsert_length_le _ _ _) (by pm_omega),
      Nat.le_trans (dirUpsert_length_le _ _ _) (Nat.le_trans (Nat.add_le_add_right (dirUpsert_length_le _ _ _) 1) (by pm_omega))⟩

private theorem kotRec_encode_len {k : Nat} (hk : k < 100) (rec : SignedPreKeyRecordStructure)
    (hid : rec.id = BitVec.ofNat 32 (k + 2)) (hpub : rec.publicKey.length = 1569)
    (hpriv : rec.privateKey.length = 3169) (hsig : rec.signature.length = 64) (hts : rec.timestamp = 0#64) :
    (SignedPreKeyRecordStructure.encode rec).length = 4812 := by
  have hbf : ∀ (tag : Nat) (bs : List (BitVec 8)) (n : Nat), bs.length = n → 0 < n →
      (CryptoVerification.RecordCodecs.encodeProto3BytesField tag bs).length =
        (CryptoVerification.LibsignalProtoCodec.encodeKey tag .lengthDelimited).length +
        (CryptoVerification.LibsignalProtoCodec.encodeVarint (BitVec.ofNat 64 n)).length + n := fun tag bs n hn hpos => by
    have hne : bs ≠ [] := fun h => by simp [h] at hn; pm_omega
    unfold CryptoVerification.RecordCodecs.encodeProto3BytesField CryptoVerification.LibsignalProtoCodec.encodeBytesField
    simp [hne, hn, Nat.add_assoc]
  have hid_ne : BitVec.ofNat 32 (k + 2) ≠ 0 := fun h => by have := congrArg BitVec.toNat h; simp at this; pm_omega
  have hvid : (CryptoVerification.LibsignalProtoCodec.encodeVarint ((BitVec.ofNat 32 (k + 2)).zeroExtend 64)).length = 1 := by
    unfold CryptoVerification.LibsignalProtoCodec.encodeVarint CryptoVerification.LibsignalProtoCodec.encodeVarintAux
    have hlt : ((BitVec.ofNat 32 (k + 2)).zeroExtend 64).toNat < 0x80 := by simp [BitVec.zeroExtend]; pm_omega
    simp only [hlt, ↓reduceIte]; rfl
  unfold SignedPreKeyRecordStructure.encode; rw [hid, hts]
  simp only [List.length_append, hbf 2 _ 1569 hpub (by decide), hbf 3 _ 3169 hpriv (by decide), hbf 4 _ 64 hsig (by decide),
    show (CryptoVerification.RecordCodecs.encodeProto3Fixed64Field 5 0#64).length = 0 by decide]
  unfold CryptoVerification.RecordCodecs.encodeProto3Uint32Field CryptoVerification.LibsignalProtoCodec.encodeUint32Field
  simp only [hid_ne, ↓reduceIte, List.length_append, hvid]; decide

private theorem c14_pool_phys_budget {rec : SignedPreKeyRecordStructure} {c1 c2 : Nat}
    (hrec : (SignedPreKeyRecordStructure.encode rec).length = 4812) (hc1 : c1 ≤ 99) (hc2 : c2 ≤ 203) :
    poolAllocPhys 1568 + poolAllocPhys 3168 + poolAllocPhys 1569 + poolAllocPhys 64 +
      kyberPreKeyNewPoolPhys 1568 3168 64 + kpkSaveOtPoolPhys rec c1 + pubKyberPoolPhys oneTimeKyberDirBytes.length c2 ≤ 470000 := by
  unfold kyberPreKeyNewPoolPhys kpkSaveOtPoolPhys spkEncodeToVecPoolPhys pubKyberPoolPhys DECIMAL_POOL_PHYS
  rw [hrec, show oneTimeKyberDirBytes.length = 23 from rfl, show (1 + 1568 : Nat) = 1569 from rfl, show (1 + 3168 : Nat) = 3169 from rfl]
  have hd1 := dirPutStringPoolPhys_le c1; have hd2 := dirPutStringPoolPhys_le c2
  have hm1 : Nat.max (2 * c1) 4 ≤ 198 := Nat.max_le.mpr ⟨by pm_omega, by pm_omega⟩
  have hm2 : Nat.max (2 * c2) 4 ≤ 406 := Nat.max_le.mpr ⟨by pm_omega, by pm_omega⟩
  have hpp : pathPoolPhys 23 10 ≤ 2048 := by decide
  dsimp only
  rw [show poolAllocPhys 64 = 384 by decide, show poolAllocPhys 1568 = 27712 by decide, show poolAllocPhys 1569 = 27714 by decide,
      show poolAllocPhys 1637 = 27850 by decide, show poolAllocPhys 3168 = 30912 by decide, show poolAllocPhys 3169 = 30914 by decide,
      show poolAllocPhys 4812 = 34200 by decide]; pm_omega

private theorem c14_pool_slots_budget {rec : SignedPreKeyRecordStructure} (c1 c2 : Nat)
    (hrec : (SignedPreKeyRecordStructure.encode rec).length = 4812) :
    poolAllocSlots6400 1568 + poolAllocSlots6400 3168 + poolAllocSlots6400 1569 + poolAllocSlots6400 64 +
      kyberPreKeyNewPoolSlots6400 1568 3168 64 + kpkSaveOtPoolSlots6400 rec c1 + pubKyberPoolSlots6400 oneTimeKyberDirBytes.length c2 ≤ 355000 := by
  unfold kyberPreKeyNewPoolSlots6400 kpkSaveOtPoolSlots6400 spkEncodeToVecPoolSlots6400 pubKyberPoolSlots6400 DECIMAL_POOL_SLOTS6400
  rw [hrec, show oneTimeKyberDirBytes.length = 23 from rfl, show (1 + 1568 : Nat) = 1569 from rfl, show (1 + 3168 : Nat) = 3169 from rfl,
      dirPutStringPoolSlots6400_eq c1, dirPutStringPoolSlots6400_eq c2]
  have hps : pathPoolSlots6400 23 10 ≤ 2048 := by decide
  dsimp only
  rw [show poolAllocSlots6400 64 = 375 by decide, show poolAllocSlots6400 1568 = 25600 by decide, show poolAllocSlots6400 1569 = 25600 by decide,
      show poolAllocSlots6400 1637 = 25600 by decide, show poolAllocSlots6400 3168 = 25600 by decide, show poolAllocSlots6400 3169 = 25600 by decide,
      show poolAllocSlots6400 4812 = 25600 by decide]; generalize pathPoolSlots6400 23 10 = p at hps ⊢; pm_omega

private theorem pack_rustBoxSlice_full {γ : GName} (hdrPtr bufPtr : BitVec 64)
    (bs : List (BitVec 8)) (hlen_pos : 0 < bs.length) (hlen_lt : bs.length < 2 ^ 63)
    (hhdr_bnd : hdrPtr.toNat + 16 ≤ 2 ^ 64) (hbuf_ne : bufPtr ≠ 0#64) (hbuf_bnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full bufPtr ∗ ptsToU64 (hdrPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗ MallocngBlock γ bufPtr bs.length) ⊢ RustBoxSliceOwn (MallocngBlock γ) hdrPtr .full bs := by
  unfold RustBoxSliceOwn; refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hhdr_bnd, hlen_lt, hbuf_ne, hbuf_bnd⟩ ?_
  simp only [show bs.length ≠ 0 by pm_omega, ↓reduceIte]; exact Entails.rfl

private theorem uninit_of_u32 (p : BitVec 64) (v : BitVec 32) : ptsToU32 p .full v ⊢ |==> ptsToUninit p 4 := by
  have h := ptsTo_uninit_of_full p (leBytes32 v); rwa [show (leBytes32 v).length = 4 by simp] at h

private theorem uninit_of_u32_pair (p : BitVec 64) (v0 v1 : BitVec 32) :
    ptsTo p .full (leBytes32 v0 ++ leBytes32 v1) ⊢ |==> ptsToUninit p 8 := by
  have h := ptsTo_uninit_of_full p (leBytes32 v0 ++ leBytes32 v1); rwa [show (leBytes32 v0 ++ leBytes32 v1).length = 8 by simp] at h

/-! ## 2. 64× `Coins::next_u32` Draws & Stride-4 Seed Assembly (`+0x1cd8..+0x2194`) -/

private abbrev dw := coinsDw
private abbrev tb := coinsTb

private abbrev KyberSeedRegs (rb0 rb rb1 : MachineRegs) (spF : BitVec 64) : Prop :=
  rb1.sp = spF ∧ rb1.x29 = rb.x29 ∧ rb1.x19 = rb.x19 ∧
  rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x23 = rb.x23 ∧ rb1.x28 = rb.x28 ∧ RunSimdSaved rb0 rb1

private def SeedSlotsA (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) : SepProp :=
  ptsToU32 (spF + 0x110#64) .full (dw tape bOff 15) ∗ ptsToUninit (spF + 0x114#64) 8 ∗
  ptsToU32 (spF + 0x11c#64) .full (dw tape bOff 14) ∗ ptsToU32 (spF + 0x120#64) .full (dw tape bOff 13) ∗
  ptsToUninit (spF + 0x124#64) 4 ∗ ptsToU32 (spF + 0x128#64) .full (dw tape bOff 12) ∗
  ptsToUninit (spF + 0x12c#64) 4 ∗ ptsToU32 (spF + 0x130#64) .full (dw tape bOff 11) ∗
  ptsToUninit (spF + 0x134#64) 4 ∗ ptsToU32 (spF + 0x138#64) .full (dw tape bOff 10) ∗
  ptsToUninit (spF + 0x13c#64) 4 ∗ ptsToU32 (spF + 0x140#64) .full (dw tape bOff 9) ∗
  ptsToUninit (spF + 0x144#64) 4 ∗ ptsToU32 (spF + 0x148#64) .full (dw tape bOff 8) ∗
  ptsToUninit (spF + 0x14c#64) 4 ∗ ptsToU32 (spF + 0x150#64) .full (dw tape bOff 7) ∗
  ptsToUninit (spF + 0x154#64) 4 ∗ ptsToU32 (spF + 0x158#64) .full (dw tape bOff 6) ∗
  ptsToUninit (spF + 0x15c#64) 8 ∗ ptsToU32 (spF + 0x164#64) .full (dw tape bOff 5) ∗
  ptsToU32 (spF + 0x168#64) .full (dw tape bOff 4) ∗ ptsToUninit (spF + 0x16c#64) 4 ∗
  ptsToU32 (spF + 0x170#64) .full (dw tape bOff 3) ∗ ptsToUninit (spF + 0x174#64) 4 ∗
  ptsToU32 (spF + 0x178#64) .full (dw tape bOff 2) ∗ ptsToUninit (spF + 0x17c#64) 4 ∗
  ptsToU32 (spF + 0x180#64) .full (dw tape bOff 1) ∗ ptsToUninit (spF + 0x184#64) 4 ∗
  ptsToU32 (spF + 0x188#64) .full (dw tape bOff 0) ∗ ptsToUninit (spF + 0x18c#64) 4

private def SeedSlotsBHi (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) : SepProp :=
  ptsToUninit (spF + 0xec#64) 4 ∗ ptsToU32 (spF + 0xf0#64) .full (dw tape bOff 19) ∗
  ptsToUninit (spF + 0xf4#64) 4 ∗ ptsToU32 (spF + 0xf8#64) .full (dw tape bOff 18) ∗
  ptsToUninit (spF + 0xfc#64) 4 ∗ ptsToU32 (spF + 0x100#64) .full (dw tape bOff 17) ∗
  ptsToUninit (spF + 0x104#64) 4 ∗ ptsToU32 (spF + 0x108#64) .full (dw tape bOff 16) ∗ ptsToUninit (spF + 0x10c#64) 4

private def SeedSlotsBLo (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) : SepProp :=
  ptsTo (spF + 0xbc#64) .full (leBytes32 (dw tape bOff 31) ++ leBytes32 (dw tape bOff 30)) ∗
  ptsTo (spF + 0xc4#64) .full (leBytes32 (dw tape bOff 29) ++ leBytes32 (dw tape bOff 28)) ∗
  ptsTo (spF + 0xcc#64) .full (leBytes32 (dw tape bOff 27) ++ leBytes32 (dw tape bOff 26)) ∗
  ptsTo (spF + 0xd4#64) .full (leBytes32 (dw tape bOff 25) ++ leBytes32 (dw tape bOff 24)) ∗
  ptsTo (spF + 0xdc#64) .full (leBytes32 (dw tape bOff 23) ++ leBytes32 (dw tape bOff 22)) ∗
  ptsTo (spF + 0xe4#64) .full (leBytes32 (dw tape bOff 21) ++ leBytes32 (dw tape bOff 20))

private def SeedSlotsC (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) : SepProp :=
  ptsTo (spF + 0x7c#64) .full (leBytes32 (dw tape bOff 47) ++ leBytes32 (dw tape bOff 46)) ∗
  ptsTo (spF + 0x84#64) .full (leBytes32 (dw tape bOff 45) ++ leBytes32 (dw tape bOff 44)) ∗
  ptsTo (spF + 0x8c#64) .full (leBytes32 (dw tape bOff 43) ++ leBytes32 (dw tape bOff 42)) ∗
  ptsTo (spF + 0x94#64) .full (leBytes32 (dw tape bOff 41) ++ leBytes32 (dw tape bOff 40)) ∗
  ptsTo (spF + 0x9c#64) .full (leBytes32 (dw tape bOff 39) ++ leBytes32 (dw tape bOff 38)) ∗
  ptsTo (spF + 0xa4#64) .full (leBytes32 (dw tape bOff 37) ++ leBytes32 (dw tape bOff 36)) ∗
  ptsTo (spF + 0xac#64) .full (leBytes32 (dw tape bOff 35) ++ leBytes32 (dw tape bOff 34)) ∗
  ptsTo (spF + 0xb4#64) .full (leBytes32 (dw tape bOff 33) ++ leBytes32 (dw tape bOff 32))

private def SeedSlotsD (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) : SepProp :=
  ptsTo (spF + 0x40#64) .full (leBytes32 (dw tape bOff 60) ++ leBytes32 (dw tape bOff 59)) ∗
  ptsTo (spF + 0x48#64) .full (leBytes32 (dw tape bOff 58) ++ leBytes32 (dw tape bOff 57)) ∗
  ptsToUninit (spF + 0x50#64) 12 ∗
  ptsTo (spF + 0x5c#64) .full (leBytes32 (dw tape bOff 56) ++ leBytes32 (dw tape bOff 55)) ∗
  ptsTo (spF + 0x64#64) .full (leBytes32 (dw tape bOff 54) ++ leBytes32 (dw tape bOff 52)) ∗
  ptsTo (spF + 0x6c#64) .full (leBytes32 (dw tape bOff 51) ++ leBytes32 (dw tape bOff 50)) ∗
  ptsTo (spF + 0x74#64) .full (leBytes32 (dw tape bOff 49) ++ leBytes32 (dw tape bOff 48))

set_option hygiene false in
local macro "step_draw_coins" m:term "," m':term "," nextOff:num : tactic => `(tactic| (
  sym_call (hcall $m); step_simd_r; sym_bind_regs rCur
  refine AtomSep.Reaches.assert_pure (φ := rCur.x0 = (coinsDrawU32 (List.drop $m tape)).1.zeroExtend 64)
    (by dsimp only [rCur]; sep_cancel) fun hx0_ret => ?_
  dsimp only [rCur] at hx0_ret
  refine reaches_coins_merge pl nextPtr dqTape tape $m 4 $m' (by pm_omega) (by pm_omega) (by sep_frame; exact Entails.rfl) ?_
  sym_steps to $nextOff; try simp only [hx0_ret, zeroExtend64_truncate32]))

set_option hygiene false in
local macro "run_draw15_from_04" atom:ident "," ok:ident "," startOff:num "," base:term : tactic => `(tactic| (
  have hcoins := hrm_to_coins hctx
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := ($atom).id) (startOff := $startOff) hpl.hrm.no_veneers
  have v04 := hnv ($atom).id 0x04; have v10 := hnv ($atom).id 0x10; have v1c := hnv ($atom).id 0x1c; have v28 := hnv ($atom).id 0x28
  have v34 := hnv ($atom).id 0x34; have v40 := hnv ($atom).id 0x40; have v4c := hnv ($atom).id 0x4c; have v58 := hnv ($atom).id 0x58
  have v64 := hnv ($atom).id 0x64; have v70 := hnv ($atom).id 0x70; have v7c := hnv ($atom).id 0x7c; have v88 := hnv ($atom).id 0x88
  have v94 := hnv ($atom).id 0x94; have va0 := hnv ($atom).id 0xa0; have vac := hnv ($atom).id 0xac; have vb8 := hnv ($atom).id 0xb8
  have hcall := fun off : Nat => liftRunSymOk $atom $startOff
    (ratchet_coins_next_u32_sym_ok (onExit := onExit) dqTape (nextPtr + BitVec.ofNat 64 (Nat.min off tape.length)) (tape.drop off) hpl.coins hcoins)
  have hrb : rb = { rb with sp := spF } := by cases rb; dsimp only at hsp; rw [hsp]
  rw [hrb]
  refine reaches_enter_cliRunSub $atom $startOff 0x00 $ok rfl (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x04
  step_draw_coins $base, $base + 4, 0x10; step_draw_coins $base + 4, $base + 8, 0x1c
  step_draw_coins $base + 8, $base + 12, 0x28; step_draw_coins $base + 12, $base + 16, 0x34
  step_draw_coins $base + 16, $base + 20, 0x40; step_draw_coins $base + 20, $base + 24, 0x4c
  step_draw_coins $base + 24, $base + 28, 0x58; step_draw_coins $base + 28, $base + 32, 0x64
  step_draw_coins $base + 32, $base + 36, 0x70; step_draw_coins $base + 36, $base + 40, 0x7c
  step_draw_coins $base + 40, $base + 44, 0x88; step_draw_coins $base + 44, $base + 48, 0x94
  step_draw_coins $base + 48, $base + 52, 0xa0; step_draw_coins $base + 52, $base + 56, 0xac
  step_draw_coins $base + 56, $base + 60, 0xb8))

section SeedDraw

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
variable (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
variable (rb0 rb : MachineRegs) (spF nextPtr : BitVec 64) (dqTape : Dfrac) (tape : List (BitVec 8)) (bOff remCap : Nat)
variable (hbOff : bOff + 256 ≤ 2 ^ 64) (hsp_al : spF.toNat % 16 = 0)
variable (hstack : 1024 ≤ remCap) (hsp : rb.sp = spF) (hsimd : RunSimdSaved rb0 rb)

include hpl hctx rb0 rb spF nextPtr dqTape tape bOff remCap hbOff hsp_al hstack hsp hsimd

private theorem run_draw_1cd8 (k : Nat) (w21Init : BitVec 32) (hk : k < 100)
    (hx22 : rb.x22.truncate 32 = BitVec.ofNat 32 (k + 1)) (hx21 : rb.x21.truncate 32 = w21Init) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x1cd8#64) (pl.atomAddr cliRunAtom.id + 0x1da8#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x3c#64) 4 ∗ ptsToUninit (spF + 0x110#64) 0x80 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min bOff tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min bOff tape.length)) (tape.drop bOff))
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = rb.x29 ∧ rb1.x19 = rb.x19 ∧ rb1.x23 = rb.x23 ∧ rb1.x28 = rb.x28 ∧
          rb1.x20.truncate 32 = BitVec.ofNat 32 (k + 2) ∧ rb1.x21.truncate 32 = BitVec.ofNat 32 (k + 1) ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToU32 (spF + 0x3c#64) .full w21Init ∗ SeedSlotsA spF tape bOff ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 64) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 64) tape.length)) (tape.drop (bOff + 64))) := by
  unfold ReachesAt; have hcoins := hrm_to_coins hctx
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub1cd8Atom.id) (startOff := 0x1cd8) hpl.hrm.no_veneers
  have v14 := hnv cliRunSub1cd8Atom.id 0x14; have v20 := hnv cliRunSub1cd8Atom.id 0x20; have v2c := hnv cliRunSub1cd8Atom.id 0x2c
  have v38 := hnv cliRunSub1cd8Atom.id 0x38; have v44 := hnv cliRunSub1cd8Atom.id 0x44; have v50 := hnv cliRunSub1cd8Atom.id 0x50
  have v5c := hnv cliRunSub1cd8Atom.id 0x5c; have v68 := hnv cliRunSub1cd8Atom.id 0x68; have v74 := hnv cliRunSub1cd8Atom.id 0x74
  have v80 := hnv cliRunSub1cd8Atom.id 0x80; have v8c := hnv cliRunSub1cd8Atom.id 0x8c; have v98 := hnv cliRunSub1cd8Atom.id 0x98
  have va4 := hnv cliRunSub1cd8Atom.id 0xa4; have vb0 := hnv cliRunSub1cd8Atom.id 0xb0; have vbc := hnv cliRunSub1cd8Atom.id 0xbc
  have vc8 := hnv cliRunSub1cd8Atom.id 0xc8
  have hcall := fun off : Nat => liftRunSymOk cliRunSub1cd8Atom 0x1cd8
    (ratchet_coins_next_u32_sym_ok (onExit := onExit) dqTape (nextPtr + BitVec.ofNat 64 (Nat.min off tape.length)) (tape.drop off) hpl.coins hcoins)
  have hrb : rb = { rb with sp := spF } := by cases rb; dsimp only at hsp; rw [hsp]
  rw [hrb, show (0x80 : Nat) = 0x18 + 0x68 from rfl, ptsToUninit_add (addr := spF + 0x110#64) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [show (0x18 : Nat) = listNatSum [4,8,4,4,4] from rfl, ptsToUninit_eq_segments _ _ (by decide),
      show (0x68 : Nat) = listNatSum [4,4,4,4,4,4,4,4,4,4,4,4,4,8,4,4,4,4,4,4,4,4,4,4,4] from rfl, ptsToUninit_eq_segments _ _ (by decide)]
  dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_enter_cliRunSub cliRunSub1cd8Atom 0x1cd8 0x00 cliRunSub1cd8Atom_ok rfl (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x08; sym_branch hbr_ovf
  · exfalso; have hge := of_decide_eq_true hbr_ovf; rw [hx22] at hge; simp only [BitVec.toNat_ofNat] at hge
    change 4294967296 ≤ (k + 1) % 2 ^ 32 + (BitVec.truncate 32 1#64).toNat at hge
    have h1 : (BitVec.truncate 32 1#64).toNat = 1 := by decide
    pm_omega
  · sym_steps to 0x14
    step_draw_coins bOff, bOff + 4, 0x20; step_draw_coins bOff + 4, bOff + 8, 0x2c
    step_draw_coins bOff + 8, bOff + 12, 0x38; step_draw_coins bOff + 12, bOff + 16, 0x44
    step_draw_coins bOff + 16, bOff + 20, 0x50; step_draw_coins bOff + 20, bOff + 24, 0x5c
    step_draw_coins bOff + 24, bOff + 28, 0x68; step_draw_coins bOff + 28, bOff + 32, 0x74
    step_draw_coins bOff + 32, bOff + 36, 0x80; step_draw_coins bOff + 36, bOff + 40, 0x8c
    step_draw_coins bOff + 40, bOff + 44, 0x98; step_draw_coins bOff + 44, bOff + 48, 0xa4
    step_draw_coins bOff + 48, bOff + 52, 0xb0; step_draw_coins bOff + 52, bOff + 56, 0xbc
    step_draw_coins bOff + 56, bOff + 60, 0xc8; step_draw_coins bOff + 60, bOff + 64, 0xd0
    refine reaches_exit_cliRunSub cliRunSub1cd8Atom 0x1cd8 0xd0 0x1da8#64 rfl (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rb1; refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
    refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
    refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, ?_, hx22, hsimd⟩ ?_
    · rw [zeroExtend64_truncate32, hx22]; apply BitVec.eq_of_toNat_eq
      have h1 : (BitVec.truncate 32 1#64).toNat = 1 := by decide
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; pm_omega
    · dsimp only [SeedSlotsA, dw, coinsDw, Nat.mul_zero, Nat.add_zero, Nat.reduceMul]; rw [hx21]; sep_frame

private theorem run_draw_1da8 :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x1da8#64) (pl.atomAddr cliRunAtom.id + 0x1e68#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗ ptsToUninit (spF + 0xbc#64) 0x54 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 64) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 64) tape.length)) (tape.drop (bOff + 64)))
      (∃ₛ rb1 : MachineRegs, ⌜KyberSeedRegs rb0 rb rb1 spF⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        SeedSlotsBLo spF tape bOff ∗ SeedSlotsBHi spF tape bOff ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 128) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 128) tape.length)) (tape.drop (bOff + 128))) := by
  unfold ReachesAt
  rw [show ptsToUninit (spF + 0xbc#64) 0x54 = uninitRepeat 4 (spF + 0xbc#64) 21 from ptsToUninit_eq_repeat 4 _ 21 (by decide)]
  dsimp only [uninitRepeat]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  run_draw15_from_04 cliRunSub1da8Atom, cliRunSub1da8Atom_ok, 0x1da8, (bOff + 64)
  step_draw_coins (bOff + 64) + 60, bOff + 128, 0xc0
  refine reaches_exit_cliRunSub cliRunSub1da8Atom 0x1da8 0xc0 0x1e68#64 rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1; refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
  refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩ ?_
  dsimp only [SeedSlotsBLo, SeedSlotsBHi, dw, coinsDw, Nat.reduceMul]
  rw [← ptsToU32_pair_eq (spF + 0xbc#64), ← ptsToU32_pair_eq (spF + 0xc4#64), ← ptsToU32_pair_eq (spF + 0xcc#64),
      ← ptsToU32_pair_eq (spF + 0xd4#64), ← ptsToU32_pair_eq (spF + 0xdc#64), ← ptsToU32_pair_eq (spF + 0xe4#64)]
  simp only [Nat.add_assoc, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; sep_frame

private theorem run_draw_1e68 :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x1e68#64) (pl.atomAddr cliRunAtom.id + 0x1f28#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗ ptsToUninit (spF + 0x7c#64) 0x40 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 128) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 128) tape.length)) (tape.drop (bOff + 128)))
      (∃ₛ rb1 : MachineRegs, ⌜KyberSeedRegs rb0 rb rb1 spF⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗ SeedSlotsC spF tape bOff ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 192) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 192) tape.length)) (tape.drop (bOff + 192))) := by
  unfold ReachesAt
  rw [show ptsToUninit (spF + 0x7c#64) 0x40 = uninitRepeat 4 (spF + 0x7c#64) 16 from ptsToUninit_eq_repeat 4 _ 16 (by decide)]
  dsimp only [uninitRepeat]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  run_draw15_from_04 cliRunSub1e68Atom, cliRunSub1e68Atom_ok, 0x1e68, (bOff + 128)
  step_draw_coins (bOff + 128) + 60, bOff + 192, 0xc0
  refine reaches_exit_cliRunSub cliRunSub1e68Atom 0x1e68 0xc0 0x1f28#64 rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1; refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
  refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩ ?_
  dsimp only [SeedSlotsC, dw, coinsDw, Nat.reduceMul]
  rw [← ptsToU32_pair_eq (spF + 0x7c#64), ← ptsToU32_pair_eq (spF + 0x84#64), ← ptsToU32_pair_eq (spF + 0x8c#64),
      ← ptsToU32_pair_eq (spF + 0x94#64), ← ptsToU32_pair_eq (spF + 0x9c#64), ← ptsToU32_pair_eq (spF + 0xa4#64),
      ← ptsToU32_pair_eq (spF + 0xac#64), ← ptsToU32_pair_eq (spF + 0xb4#64)]
  simp only [Nat.add_assoc, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; sep_frame

private theorem run_draw_1f28 :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x1f28#64) (pl.atomAddr cliRunAtom.id + 0x1fe4#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗ ptsToUninit (spF + 0x40#64) 0x3c ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 192) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 192) tape.length)) (tape.drop (bOff + 192)))
      (∃ₛ rb1 : MachineRegs,
        ⌜KyberSeedRegs rb0 rb rb1 spF ∧ rb1.x24 = (dw tape bOff 53).zeroExtend 64 ∧ rb1.x25 = (dw tape bOff 61).zeroExtend 64 ∧
          rb1.x22 = (dw tape bOff 62).zeroExtend 64 ∧ rb1.x0 = (dw tape bOff 63).zeroExtend 64⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗ SeedSlotsD spF tape bOff ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 256) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 256) tape.length)) (tape.drop (bOff + 256))) := by
  unfold ReachesAt
  rw [show ptsToUninit (spF + 0x40#64) 0x3c = UninitSegments (spF + 0x40#64) [4,4,4,4,12,4,4,4,4,4,4,4,4] from ptsToUninit_eq_segments [4,4,4,4,12,4,4,4,4,4,4,4,4] _ (by decide)]
  dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  run_draw15_from_04 cliRunSub1f28Atom, cliRunSub1f28Atom_ok, 0x1f28, (bOff + 192)
  sym_call (hcall ((bOff + 192) + 60)); step_simd_r; sym_bind_regs rLast
  refine AtomSep.Reaches.assert_pure (φ := rLast.x0 = (coinsDrawU32 (List.drop ((bOff + 192) + 60) tape)).1.zeroExtend 64)
    (by dsimp only [rLast]; sep_cancel) fun hx0_last => ?_
  dsimp only [rLast] at hx0_last
  refine reaches_coins_merge pl nextPtr dqTape tape ((bOff + 192) + 60) 4 (bOff + 256) (by pm_omega) (by pm_omega) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_exit_cliRunSub cliRunSub1f28Atom 0x1f28 0xbc 0x1fe4#64 rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1; refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
  refine pure_sepConj_intro_left ?_ ?_
  · simp only [KyberSeedRegs, rb1, dw, coinsDw, Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or, zeroExtend64_truncate32, true_and]
    exact ⟨hsimd, hx0_last⟩
  · dsimp only [SeedSlotsD, dw, coinsDw, Nat.reduceMul]
    rw [← ptsToU32_pair_eq (spF + 0x40#64), ← ptsToU32_pair_eq (spF + 0x48#64), ← ptsToU32_pair_eq (spF + 0x5c#64),
        ← ptsToU32_pair_eq (spF + 0x64#64), ← ptsToU32_pair_eq (spF + 0x6c#64), ← ptsToU32_pair_eq (spF + 0x74#64)]
    simp only [Nat.add_assoc, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; sep_frame

end SeedDraw

private theorem run_pack_1fe4
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (rb0 rb : MachineRegs) (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat)
    (hsp_al : spF.toNat % 16 = 0) (hsp : rb.sp = spF)
    (hx24 : rb.x24 = (dw tape bOff 53).zeroExtend 64) (hx25 : rb.x25 = (dw tape bOff 61).zeroExtend 64)
    (hx22 : rb.x22 = (dw tape bOff 62).zeroExtend 64) (hx0 : rb.x0 = (dw tape bOff 63).zeroExtend 64)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x1fe4#64) (pl.atomAddr cliRunAtom.id + 0x20a4#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ SeedSlotsBHi spF tape bOff ∗ SeedSlotsA spF tape bOff ∗
        ptsToUninit (spF + 0x1750#64) 20 ∗ ptsToUninit (spF + 0x1785#64) 1 ∗ ptsToUninit (spF + 0x178d#64) 3)
      (∃ₛ rb1 : MachineRegs, ⌜KyberSeedRegs rb0 rb rb1 spF ∧ rb1.x0 = spF + 0x1750#64 ∧ rb1.x8 = spF + 0x1750#64⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ ptsToUninit (spF + 0xec#64) 0xa4 ∗
        ptsTo (spF + 0x1750#64) .full ((List.range 20).map (tb tape bOff)) ∗
        ptsTo (spF + 0x1785#64) .full [tb tape bOff 53] ∗
        ptsTo (spF + 0x178d#64) .full [tb tape bOff 61, tb tape bOff 62, tb tape bOff 63]) := by
  unfold ReachesAt
  have hrb : rb = { rb with sp := spF, x24 := (dw tape bOff 53).zeroExtend 64, x25 := (dw tape bOff 61).zeroExtend 64, x22 := (dw tape bOff 62).zeroExtend 64, x0 := (dw tape bOff 63).zeroExtend 64 } := by
    cases rb; dsimp only at hsp hx24 hx25 hx22 hx0; rw [hsp, hx24, hx25, hx22, hx0]
  rw [hrb]; dsimp only [SeedSlotsBHi, SeedSlotsA]
  rw [ptsToUninit_eq_uninitBytes (spF + 0x1750#64) 20 (by decide), ptsToUninit_eq_uninitBytes (spF + 0x178d#64) 3 (by decide)]
  dsimp only [uninitBytes, uninitRepeat]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_enter_cliRunSub cliRunSub1fe4Atom 0x1fe4 0x00 cliRunSub1fe4Atom_ok rfl (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0xc0
  refine reaches_exit_cliRunSub cliRunSub1fe4Atom 0x1fe4 0xc0 0x20a4#64 rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.bupd_left ?_ (AtomSep.Reaches.refl_post onExit _ _)
  apply Entails.trans
  · repeat (first | apply LibsignalBinary.Proofs.Common.AtomSepHoareBase.bupd_sepConj_mono
                  | exact uninit_of_u32 _ _ | exact AtomSep.bupd_intro _)
  · apply AtomSep.bupd_mono
    refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
    refine pure_sepConj_intro_left ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩, rfl, rfl⟩ ?_
    rw [show (0xa4 : Nat) = 0x3c + 0x68 from rfl, ptsToUninit_add (addr := spF + 0xec#64) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [show (0x3c : Nat) = listNatSum [4,4,4,4,4,4,4,4,4,4,8,4,4,4] from rfl, ptsToUninit_eq_segments _ _ (by decide),
        show (0x68 : Nat) = listNatSum [4,4,4,4,4,4,4,4,4,4,4,4,4,8,4,4,4,4,4,4,4,4,4,4,4] from rfl, ptsToUninit_eq_segments _ _ (by decide)]
    conv_rhs => rw [← ptsToU8List_eq_ptsTo (spF + 0x1750#64) _ (by simp), ← ptsToU8List_eq_ptsTo (spF + 0x1785#64) _ (by simp), ← ptsToU8List_eq_ptsTo (spF + 0x178d#64) _ (by simp)]
    dsimp only [UninitSegments, List.range, List.range.loop, List.map, ptsToU8List, ptsToU8, tb, coinsTb]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, zeroExtend64_truncate8, coinsDw_truncate8]; sep_cancel

set_option hygiene false in
local macro "mk_pack_ldp" name:ident "," atom:ident "," ok:ident "," startOff:num "," lenOff:num "," endOff:num ","
    slotPred:ident "," slotBase:num "," slotSz:num "," nPairs:num "," outOff:num "," nBytes:num "," idx0:num : command => `(
  private theorem $name
      {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
      (rb0 rb : MachineRegs) (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat)
      (hsp_al : spF.toNat % 16 = 0) (hsp : rb.sp = spF) (hx8 : rb.x8 = spF + 0x1750#64) (hsimd : RunSimdSaved rb0 rb) :
      ReachesAt onExit (pl.atomAddr cliRunAtom.id + BitVec.ofNat 64 $startOff) (pl.atomAddr cliRunAtom.id + BitVec.ofNat 64 $endOff)
        (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ $slotPred spF tape bOff ∗ ptsToUninit (spF + BitVec.ofNat 64 $outOff) $nBytes)
        (∃ₛ rb1 : MachineRegs, ⌜KyberSeedRegs rb0 rb rb1 spF ∧ rb1.x0 = rb.x0 ∧ rb1.x8 = spF + 0x1750#64⌝ ∗
          CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ ptsToUninit (spF + BitVec.ofNat 64 $slotBase) $slotSz ∗
          ptsTo (spF + BitVec.ofNat 64 $outOff) .full ((List.range $nBytes).map fun j => tb tape bOff ($idx0 + j))) := by
    unfold ReachesAt
    have hrb : rb = { rb with sp := spF, x8 := spF + 0x1750#64 } := by cases rb; dsimp only at hsp hx8; rw [hsp, hx8]
    rw [hrb]; dsimp only [SeedSlotsBLo, SeedSlotsC]
    rw [ptsToUninit_eq_uninitBytes (spF + BitVec.ofNat 64 $outOff) $nBytes (by decide)]
    dsimp only [uninitBytes, uninitRepeat]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_enter_cliRunSub $atom $startOff 0x00 $ok rfl (by sep_frame; exact Entails.rfl) ?_
    sym_steps to $lenOff
    refine reaches_exit_cliRunSub $atom $startOff $lenOff (BitVec.ofNat 64 $endOff) rfl (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rb1; refine Reaches.bupd_left ?_ (AtomSep.Reaches.refl_post onExit _ _)
    apply Entails.trans
    · repeat (first | apply LibsignalBinary.Proofs.Common.AtomSepHoareBase.bupd_sepConj_mono
                    | exact uninit_of_u32_pair _ _ _ | exact AtomSep.bupd_intro _)
    · apply AtomSep.bupd_mono
      refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
      refine pure_sepConj_intro_left ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩, rfl, rfl⟩ ?_
      rw [show ptsToUninit (spF + BitVec.ofNat 64 $slotBase) $slotSz = uninitRepeat 8 _ $nPairs from ptsToUninit_eq_repeat 8 _ $nPairs (by decide)]
      dsimp only [uninitRepeat]
      conv_rhs => rw [← ptsToU8List_eq_ptsTo (spF + BitVec.ofNat 64 $outOff) _ (by simp)]
      dsimp only [List.range, List.range.loop, List.map, ptsToU8List, ptsToU8, tb, coinsTb]
      simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, zeroExtend64_truncate8, coinsDw_truncate8]; sep_cancel)

mk_pack_ldp run_pack_20a4, cliRunSub20a4Atom, cliRunSub20a4Atom_ok, 0x20a4, 0x48, 0x20ec, SeedSlotsBLo, 0xbc, 0x30, 6, 0x1764, 12, 20
mk_pack_ldp run_pack_20ec, cliRunSub20ecAtom, cliRunSub20ecAtom_ok, 0x20ec, 0x60, 0x214c, SeedSlotsC, 0x7c, 0x40, 8, 0x1770, 16, 32

private theorem run_pack_214c
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (rb0 rb : MachineRegs) (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat)
    (hsp_al : spF.toNat % 16 = 0) (hsp : rb.sp = spF) (hx8 : rb.x8 = spF + 0x1750#64) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x214c#64) (pl.atomAddr cliRunAtom.id + 0x2194#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ SeedSlotsD spF tape bOff ∗
        ptsToUninit (spF + 0x1780#64) 5 ∗ ptsToUninit (spF + 0x1786#64) 7)
      (∃ₛ rb1 : MachineRegs, ⌜KyberSeedRegs rb0 rb rb1 spF ∧ rb1.x0 = rb.x0⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ ptsToUninit (spF + 0x40#64) 0x3c ∗
        ptsTo (spF + 0x1780#64) .full ((List.range 5).map fun j => tb tape bOff (48 + j)) ∗
        ptsTo (spF + 0x1786#64) .full ((List.range 7).map fun j => tb tape bOff (54 + j))) := by
  unfold ReachesAt
  have hrb : rb = { rb with sp := spF, x8 := spF + 0x1750#64 } := by cases rb; dsimp only at hsp hx8; rw [hsp, hx8]
  rw [hrb]; dsimp only [SeedSlotsD]
  rw [ptsToUninit_eq_uninitBytes (spF + 0x1780#64) 5 (by decide), ptsToUninit_eq_uninitBytes (spF + 0x1786#64) 7 (by decide)]
  dsimp only [uninitBytes, uninitRepeat]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_enter_cliRunSub cliRunSub214cAtom 0x214c 0x00 cliRunSub214cAtom_ok rfl (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x48
  refine reaches_exit_cliRunSub cliRunSub214cAtom 0x214c 0x48 0x2194#64 rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1; refine Reaches.bupd_left ?_ (AtomSep.Reaches.refl_post onExit _ _)
  apply Entails.trans
  · repeat (first | apply LibsignalBinary.Proofs.Common.AtomSepHoareBase.bupd_sepConj_mono
                  | exact uninit_of_u32_pair _ _ _ | exact AtomSep.bupd_intro _)
  · apply AtomSep.bupd_mono
    refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
    refine pure_sepConj_intro_left ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩, rfl⟩ ?_
    rw [show ptsToUninit (spF + 0x40#64) 0x3c = UninitSegments (spF + 0x40#64) [8,8,12,8,8,8,8] from ptsToUninit_eq_segments [8,8,12,8,8,8,8] _ (by decide)]
    dsimp only [UninitSegments]
    conv_rhs => rw [← ptsToU8List_eq_ptsTo (spF + 0x1780#64) _ (by simp), ← ptsToU8List_eq_ptsTo (spF + 0x1786#64) _ (by simp)]
    dsimp only [List.range, List.range.loop, List.map, ptsToU8List, ptsToU8, tb, coinsTb]
    simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, zeroExtend64_truncate8, coinsDw_truncate8]; sep_cancel

private theorem run_keygen_draw_seed_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (rb0 rb : MachineRegs) (spF nextPtr : BitVec 64) (dqTape : Dfrac) (tape : List (BitVec 8))
    (k bOff remCap : Nat) (w21Init : BitVec 32) (hk : k < 100) (hbOff : bOff + 256 ≤ 2 ^ 64)
    (hsp_al : spF.toNat % 16 = 0) (_hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hstack : 1024 ≤ remCap)
    (hsp : rb.sp = spF) (hx22 : rb.x22.truncate 32 = BitVec.ofNat 32 (k + 1))
    (hx21 : rb.x21.truncate 32 = w21Init) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x1cd8#64) (pl.atomAddr cliRunAtom.id + 0x2194#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x3c#64) 4 ∗ ptsToUninit (spF + 0x40#64) 0x150 ∗ ptsToUninit (spF + 0x1750#64) 64 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min bOff tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min bOff tape.length)) (tape.drop bOff))
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = rb.x29 ∧ rb1.x19 = rb.x19 ∧ rb1.x23 = rb.x23 ∧ rb1.x28 = rb.x28 ∧
          rb1.x20.truncate 32 = BitVec.ofNat 32 (k + 2) ∧ rb1.x21.truncate 32 = BitVec.ofNat 32 (k + 1) ∧
          rb1.x0 = spF + 0x1750#64 ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToU32 (spF + 0x3c#64) .full w21Init ∗ ptsToUninit (spF + 0x40#64) 0x150 ∗
        ptsTo (spF + 0x1750#64) .full (stride4Bytes64 tape bOff).toList ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 256) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 256) tape.length)) (tape.drop (bOff + 256))) := by
  unfold ReachesAt
  split_u spF + 0x40#64, [0x3c, 0x40, 0x54, 0x80]; split_u spF + 0x1750#64, [20, 12, 16, 5, 1, 7, 3]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) (run_draw_1cd8 hpl hctx rb0 rb spF nextPtr dqTape tape bOff remCap hbOff hsp_al hstack hsp hsimd k w21Init hk hx22 hx21) ?_
  sym_open_inv as ⟨rb1, h1_sp, h1_fp, h1_x19, h1_x23, h1_x28, h1_x20, h1_x21, h1_simd⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) (run_draw_1da8 hpl hctx rb0 rb1 spF nextPtr dqTape tape bOff remCap hbOff hsp_al hstack h1_sp h1_simd) ?_
  sym_open_inv as ⟨rb2, h2⟩; rcases h2 with ⟨h2_sp, h2_fp, h2_x19, h2_x20, h2_x21, h2_x23, h2_x28, h2_simd⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) (run_draw_1e68 hpl hctx rb0 rb2 spF nextPtr dqTape tape bOff remCap hbOff hsp_al hstack h2_sp h2_simd) ?_
  sym_open_inv as ⟨rb3, h3⟩; rcases h3 with ⟨h3_sp, h3_fp, h3_x19, h3_x20, h3_x21, h3_x23, h3_x28, h3_simd⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) (run_draw_1f28 hpl hctx rb0 rb3 spF nextPtr dqTape tape bOff remCap hbOff hsp_al hstack h3_sp h3_simd) ?_
  sym_open_inv as ⟨rb4, h4, h4_x24, h4_x25, h4_x22, h4_x0⟩; rcases h4 with ⟨h4_sp, h4_fp, h4_x19, h4_x20, h4_x21, h4_x23, h4_x28, h4_simd⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) (run_pack_1fe4 (ctx := ctx) rb0 rb4 spF tape bOff hsp_al h4_sp h4_x24 h4_x25 h4_x22 h4_x0 h4_simd) ?_
  sym_open_inv as ⟨rb5, h5, h5_x0, h5_x8⟩; rcases h5 with ⟨h5_sp, h5_fp, h5_x19, h5_x20, h5_x21, h5_x23, h5_x28, h5_simd⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) (run_pack_20a4 (ctx := ctx) rb0 rb5 spF tape bOff hsp_al h5_sp h5_x8 h5_simd) ?_
  sym_open_inv as ⟨rb6, h6, h6_x0, h6_x8⟩; rcases h6 with ⟨h6_sp, h6_fp, h6_x19, h6_x20, h6_x21, h6_x23, h6_x28, h6_simd⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) (run_pack_20ec (ctx := ctx) rb0 rb6 spF tape bOff hsp_al h6_sp h6_x8 h6_simd) ?_
  sym_open_inv as ⟨rb7, h7, h7_x0, h7_x8⟩; rcases h7 with ⟨h7_sp, h7_fp, h7_x19, h7_x20, h7_x21, h7_x23, h7_x28, h7_simd⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) (run_pack_214c (ctx := ctx) rb0 rb7 spF tape bOff hsp_al h7_sp h7_x8 h7_simd) ?_
  sym_open_inv as ⟨rb8, h8, h8_x0⟩; rcases h8 with ⟨h8_sp, h8_fp, h8_x19, h8_x20, h8_x21, h8_x23, h8_x28, h8_simd⟩
  refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb8))
  refine pure_sepConj_intro_left ⟨h8_sp, by rw [h8_fp, h7_fp, h6_fp, h5_fp, h4_fp, h3_fp, h2_fp, h1_fp],
    by rw [h8_x19, h7_x19, h6_x19, h5_x19, h4_x19, h3_x19, h2_x19, h1_x19],
    by rw [h8_x23, h7_x23, h6_x23, h5_x23, h4_x23, h3_x23, h2_x23, h1_x23],
    by rw [h8_x28, h7_x28, h6_x28, h5_x28, h4_x28, h3_x28, h2_x28, h1_x28],
    by rw [h8_x20, h7_x20, h6_x20, h5_x20, h4_x20, h3_x20, h2_x20, h1_x20],
    by rw [h8_x21, h7_x21, h6_x21, h5_x21, h4_x21, h3_x21, h2_x21, h1_x21],
    by rw [h8_x0, h7_x0, h6_x0, h5_x0], h8_simd⟩ ?_
  have hst : (stride4Bytes64 tape bOff).toList = (List.range 20).map (tb tape bOff) ++ ((List.range 12).map fun j => tb tape bOff (20 + j)) ++
      ((List.range 16).map fun j => tb tape bOff (32 + j)) ++ ((List.range 5).map fun j => tb tape bOff (48 + j)) ++
      [tb tape bOff 53] ++ ((List.range 7).map fun j => tb tape bOff (54 + j)) ++ [tb tape bOff 61, tb tape bOff 62, tb tape bOff 63] := rfl
  rw [hst, ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp),
      show ptsToUninit (spF + 0x40#64) 0x150 = UninitSegments (spF + 0x40#64) [0x3c, 0x40, 0x30, 0xa4] from ptsToUninit_eq_segments [0x3c, 0x40, 0x30, 0xa4] _ (by decide)]
  dsimp only [UninitSegments]
  simp only [List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  sep_cancel

/-! ## 3. Kyber-1024 Keygen, Boxing `KemKeyPairOwn`, & `kem::Key<Public>::serialize` (`+0x2194..+0x223c`) -/

private theorem run_keygen_kyber_box_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ) (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hntt : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    (rb0 rb : MachineRegs) (spF : BitVec 64) (seed : List.Vector (BitVec 8) 64)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots remCap : Nat)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hstack : 65536 ≤ remCap)
    (hphys : poolAllocPhys 1568 + poolAllocPhys 3168 + poolAllocPhys 1569 ≤ remPhys)
    (hslots : poolAllocSlots6400 1568 + poolAllocSlots6400 3168 + poolAllocSlots6400 1569 ≤ remSlots)
    (hsp : rb.sp = spF) (hx0 : rb.x0 = spF + 0x1750#64) (hsimd : RunSimdSaved rb0 rb) :
    let (ek, dk) := kyber1024KeyPair seed.toList
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x2194#64) (pl.atomAddr cliRunAtom.id + 0x223c#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x3b8#64) 32 ∗ ptsToUninit (spF + 0x4d0#64) 4736 ∗
        ptsTo (spF + 0x1750#64) .full seed.toList ∗ ptsToUninit (spF + 0x1790#64) 3104 ∗ ptsToUninit (spF + 0x23b0#64) 1568 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
      (∃ₛ rb1 : MachineRegs, ⌜KyberSeedRegs rb0 rb rb1 spF⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        KemKeyPairOwn (MallocngBlock γ) (spF + 0x3b8#64) .full ek dk ∗
        BoxSliceRegsOwn (MallocngBlock γ) rb1.x0 rb1.x1 (0x08#8 :: ek) ∗
        ptsToUninit (spF + 0x4d0#64) 4736 ∗ ptsToUninit (spF + 0x1750#64) 3168 ∗ ptsToUninit (spF + 0x23b0#64) 1568 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys 1568 - poolAllocPhys 3168 - poolAllocPhys 1569)
          (remSlots - poolAllocSlots6400 1568 - poolAllocSlots6400 3168 - poolAllocSlots6400 1569)) := by
  dsimp only; unfold ReachesAt
  have hhrm := cliAllLoadedCtx_to_mainCore hctx
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub2194Atom.id) (startOff := 0x2194) hpl.hrm.no_veneers
  have v04 := hnv cliRunSub2194Atom.id 0x04; have v18 := hnv cliRunSub2194Atom.id 0x18; have v30 := hnv cliRunSub2194Atom.id 0x30
  have v34 := hnv cliRunSub2194Atom.id 0x34; have v40 := hnv cliRunSub2194Atom.id 0x40; have v58 := hnv cliRunSub2194Atom.id 0x58
  have v5c := hnv cliRunSub2194Atom.id 0x5c; have v68 := hnv cliRunSub2194Atom.id 0x68; have v80 := hnv cliRunSub2194Atom.id 0x80
  have va4 := hnv cliRunSub2194Atom.id 0xa4
  have hkp_lens := kyber1024KeyPair_lengths seed.toList
  set ek := (kyber1024KeyPair seed.toList).1; set dk := (kyber1024KeyPair seed.toList).2
  have hek_len : ek.length = 1568 := hkp_lens.1; have hdk_len : dk.length = 3168 := hkp_lens.2
  have h4d0_bnd : (spF + 0x4d0#64).toNat + 4736 ≤ 2 ^ 64 := by fast_bv
  have h1130_bnd : (spF + 0x1130#64).toNat + 1568 ≤ 2 ^ 64 := by fast_bv
  have h1750_bnd : (spF + 0x1750#64).toNat + 3168 ≤ 2 ^ 64 := by fast_bv
  have h23b0_bnd : (spF + 0x23b0#64).toNat + 1568 ≤ 2 ^ 64 := by fast_bv
  have hrb : rb = { rb with sp := spF, x0 := spF + 0x1750#64 } := by cases rb; dsimp only at hsp hx0; rw [hsp, hx0]
  rw [hrb]; split_u spF + 0x3b8#64, [8, 8, 8, 8]
  refine reaches_enter_cliRunSub cliRunSub2194Atom 0x2194 0x00 cliRunSub2194Atom_ok rfl (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x04
  sym_call (liftRunSymOk cliRunSub2194Atom 0x2194 (deps.crypto.kyber_generate_keypair_uncond_ok (spF + 0x4d0#64) (spF + 0x1750#64) .full seed hntt))
  step_simd_r
  rw [ptsTo_append (addr := spF + 0x4d0#64) (dq := .full) (bs1 := dk) (bs2 := ek) (by pm_omega), hdk_len]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  forget_p spF + 0x1750#64, 64, (by simp); merge_u spF + 0x1750#64, 64, 3104
  sym_steps to 0x18; sym_call (liftRunSymOk cliRunSub2194Atom 0x2194 (mainCore_memcpy_uninit_ok .full dk hpl.hrm hhrm)); step_simd_r
  forget_p spF + 0x4d0#64, 3168, hdk_len
  sym_steps to 0x30; sym_call (liftRunSymOk cliRunSub2194Atom 0x2194 (mainCore_memcpy_uninit_ok .full ek hpl.hrm hhrm)); step_simd_r
  forget_p spF + 0x1130#64, 1568, hek_len; merge_u spF + 0x4d0#64, 3168, 1568
  sym_call (liftRunSymOk cliRunSub2194Atom 0x2194 (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt)); step_simd_r
  sym_steps to 0x40
  sym_call (liftRunSymOk cliRunSub2194Atom 0x2194 (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 1568 remPhys remSlots))
  step_simd_r; sym_bind_regs rEk; sym_open_inv as ⟨hek_ne, _, _, hek_bnd⟩
  sym_steps to 0x44; sym_branch hcbz1; · exfalso; exact hek_ne (beq_iff_eq.mp hcbz1)
  sym_steps to 0x58; sym_call (liftRunSymOk cliRunSub2194Atom 0x2194 (mainCore_memcpy_uninit_ok .full ek hpl.hrm hhrm)); step_simd_r
  forget_p spF + 0x23b0#64, 1568, hek_len
  sym_call (liftRunSymOk cliRunSub2194Atom 0x2194 (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt)); step_simd_r
  sym_steps to 0x68
  sym_call (liftRunSymOk cliRunSub2194Atom 0x2194 (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 3168 (remPhys - poolAllocPhys 1568) (remSlots - poolAllocSlots6400 1568)))
  step_simd_r; sym_bind_regs rDk; sym_open_inv as ⟨hdk_ne, _, _, hdk_bnd⟩
  sym_steps to 0x6c; sym_branch hcbz2; · exfalso; exact hdk_ne (beq_iff_eq.mp hcbz2)
  sym_steps to 0x80; sym_call (liftRunSymOk cliRunSub2194Atom 0x2194 (mainCore_memcpy_uninit_ok .full dk hpl.hrm hhrm)); step_simd_r
  forget_p spF + 0x1750#64, 3168, hdk_len; sym_steps to 0xa4
  have hek_bv : BitVec.zeroExtend 64 (BitVec.truncate 32 1568#64) = BitVec.ofNat 64 ek.length := by rw [hek_len]; decide
  have hser_phys : poolAllocPhys (1 + ek.length) ≤ remPhys - poolAllocPhys 1568 - poolAllocPhys 3168 := by rw [hek_len, show 1 + 1568 = 1569 from rfl]; pm_omega
  have hser_slots : poolAllocSlots6400 (1 + ek.length) ≤ remSlots - poolAllocSlots6400 1568 - poolAllocSlots6400 3168 := by rw [hek_len, show 1 + 1568 = 1569 from rfl]; pm_omega
  sym_call (liftRunAtomOk cliRunSub2194Atom 0x2194
    (deps.pool.kem_pub_serialize_ok rEk.x0 .full ek gid0 ma0 m0 paFloor saFloor (remPhys - poolAllocPhys 1568 - poolAllocPhys 3168) (remSlots - poolAllocSlots6400 1568 - poolAllocSlots6400 3168)))
  step_simd_r
  refine reaches_exit_cliRunSub cliRunSub2194Atom 0x2194 0xa8 0x223c#64 rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1; refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
  refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩ ?_
  have hbox_ek := pack_rustBoxSlice_full (γ := γ) (spF + 0x3b8#64) rEk.x0 ek (by pm_omega) (by pm_omega) (by fast_bv) hek_ne (by dsimp only [rEk] at *; pm_omega)
  have hbox_dk := pack_rustBoxSlice_full (γ := γ) (spF + 0x3c8#64) rDk.x0 dk (by pm_omega) (by pm_omega) (by fast_bv) hdk_ne (by dsimp only [rDk] at *; pm_omega)
  have hkem : (ptsToU64 (spF + 0x3b8#64) .full rEk.x0 ∗ ptsToU64 (spF + 0x3c0#64) .full 1568#64 ∗ ptsTo rEk.x0 .full ek ∗ MallocngBlock γ rEk.x0 1568 ∗
      ptsToU64 (spF + 0x3c8#64) .full rDk.x0 ∗ ptsToU64 (spF + 0x3d0#64) .full 3168#64 ∗ ptsTo rDk.x0 .full dk ∗ MallocngBlock γ rDk.x0 3168) ⊢
      KemKeyPairOwn (MallocngBlock γ) (spF + 0x3b8#64) .full ek dk := by
    unfold KemKeyPairOwn; refine pure_sepConj_intro_left ⟨by fast_bv, hek_len, hdk_len⟩ ?_
    rw [show (spF + 0x3b8#64) + 16#64 = spF + 0x3c8#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
    rw [hek_len] at hbox_ek; rw [hdk_len] at hbox_dk
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbox_ek hbox_dk; sep_rw [hbox_ek, hbox_dk]; sep_cancel
  rw [show 1 + ek.length = 1569 by pm_omega]; dsimp only [rEk, rDk] at hkem; sep_rw [hkem]; sep_cancel

/-! ## 4. XEdDSA Sign, Record Construction, Store/Public Writes, 4 Drops, & Loop Tail (`+0x223c..+0x1c70` / `+0x233c`) -/

private theorem keygenCoinsOff_succ_le {k : Nat} (hk : k < 100) : keygenCoinsOff (k + 1) ≤ 2 ^ 64 := by
  unfold keygenCoinsOff; pm_omega

private theorem reaches_exit_cliRunSub_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {P rest : SepProp} {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff : Nat) (targetOff : BitVec 64)
    (hpc : pc = pl.atomAddr cliRunAtom.id + targetOff)
    (hperm : P ⊢ CodeAtomLoaded subAtom (shiftAtomPl pl cliRunAtom.id subAtom.id startOff) ∗ rest)
    (hk : Reaches onExit (pl.atomAddr cliRunAtom.id + targetOff) rest post) : Reaches onExit pc P post := by
  rw [hpc]; exact Reaches.mono_pre (Entails.trans hperm (AtomSep.sepConj_elim_right _ _)) hk

private theorem bud4_b {x1 x2 x3 a b c d total rem out : Nat}
    (h1 : x1 + x2 + x3 + a + b + c + d ≤ total) (h2 : out + (total - x1 - x2 - x3) ≤ rem) :
    b ≤ rem - a := by pm_omega
private theorem bud4_c {x1 x2 x3 a b c d total rem out : Nat}
    (h1 : x1 + x2 + x3 + a + b + c + d ≤ total) (h2 : out + (total - x1 - x2 - x3) ≤ rem) :
    c ≤ rem - a - b := by pm_omega
private theorem bud4_d {x1 x2 x3 a b c d total rem out : Nat}
    (h1 : x1 + x2 + x3 + a + b + c + d ≤ total) (h2 : out + (total - x1 - x2 - x3) ≤ rem) :
    d ≤ rem - a - b - c := by pm_omega
private theorem bud4_out {x1 x2 x3 a b c d total rem out : Nat}
    (h1 : x1 + x2 + x3 + a + b + c + d ≤ total) (h2 : out + (total - x1 - x2 - x3) ≤ rem) :
    out ≤ rem - a - b - c - d := by pm_omega

set_option maxHeartbeats 600000 in
private theorem run_keygen_sign_save_drop_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hxeddsa_atom : ∀ sretPtr skPtr msgPtr rngPtr nextPtr dqSk dqMsg dqTape sk msg tape gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr xeddsaSignMultipartCoinsAtom.id) ctx
        (LibsignalBinary.Proofs.Cli.MainRunKeygenBase.xeddsaSignDeserSpec γ pl sretPtr skPtr msgPtr rngPtr nextPtr dqSk dqMsg dqTape sk msg tape gid0 ma0 m0 paF saF rp rs))
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (rb0 rb : MachineRegs) (spF fp storesPtr nextPtr : BitVec 64) (dqTape : Dfrac)
    (idKp : CryptoGames.LibsignalSession.KeyPair) (ek dk opkPub opkPriv : List (BitVec 8)) (opkId : BitVec 32)
    (tape : List (BitVec 8)) (stMid : LibsignalBinary.Proofs.Cli.ExtDepsTypes.StoresState)
    (k n gid0 ma0 m0 paFloor saFloor remPhys remSlots remPhysOut remSlotsOut remCap : Nat)
    (hk_lt : k < n) (hn_le : n ≤ 100) (hek_len : ek.length = 1568) (hdk_len : dk.length = 3168)
    (hch_kot : stMid.kyberOneTime.length ≤ 99) (hch_pub : stMid.pubDir.length ≤ 203)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hstack : 65536 ≤ remCap)
    (hphys_rem : remPhysOut + (470000 - poolAllocPhys 1568 - poolAllocPhys 3168 - poolAllocPhys 1569) ≤ remPhys)
    (hslots_rem : remSlotsOut + (355000 - poolAllocSlots6400 1568 - poolAllocSlots6400 3168 - poolAllocSlots6400 1569) ≤ remSlots)
    (hsp : rb.sp = spF) (hfp : rb.x29 = fp) (hx19 : rb.x19 = storesPtr)
    (hx20 : rb.x20.truncate 32 = BitVec.ofNat 32 (k + 2)) (hx21 : rb.x21.truncate 32 = BitVec.ofNat 32 (k + 1))
    (hsimd : RunSimdSaved rb0 rb) :
    let off := keygenCoinsOff k; let kotId := BitVec.ofNat 32 (k + 2); let pubSer := 0x08#8 :: ek
    let sig := (realXeddsaSignVec idKp.privateKey.bytes pubSer (tapeSliceVec tape (off + 288) 64)).toList
    let kotRec : SignedPreKeyRecordStructure := { id := kotId, publicKey := pubSer, privateKey := 0x08#8 :: dk, signature := sig, timestamp := 0#64 }
    let w21Init := BitVec.ofNat 32 (if k + 1 < n then k + 2 else k + 1)
    let stNext : LibsignalBinary.Proofs.Cli.ExtDepsTypes.StoresState :=
      { stMid with kyberOneTime := dirUpsert stMid.kyberOneTime (decimalBytes kotId.toNat) (SignedPreKeyRecordStructure.encode kotRec)
                   pubDir := dirUpsert stMid.pubDir (pathBytes oneTimeKyberDirBytes (decimalBytes kotId.toNat)) (le32 kotId ++ pubSer ++ sig) }
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x223c#64)
      (pl.atomAddr cliRunAtom.id + if k + 1 < n then CLI_RUN_KEYGEN_LOOP_HDR_OFF else CLI_RUN_KEYGEN_LOOP_EXIT_OFF)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToU64 (spF + 0x30#64) .full storesPtr ∗ ptsToU32 (spF + 0x3c#64) .full w21Init ∗ ptsToUninit (spF + 0x40#64) 0x150 ∗
        ptsToU32 (spF + 0x1c8#64) .full (BitVec.ofNat 32 n) ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        PreKeyRecordOwn (MallocngBlock γ) (spF + 0x380#64) .full opkPub opkPriv opkId ∗
        KemKeyPairOwn (MallocngBlock γ) (spF + 0x3b8#64) .full ek dk ∗ BoxSliceRegsOwn (MallocngBlock γ) rb.x0 rb.x1 pubSer ∗
        ptsToUninit (spF + 0x4d0#64) 4736 ∗ ptsToUninit (spF + 0x23b0#64) 1568 ∗
        StoresOwn pl (MallocngBlock γ) storesPtr .full stMid ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (off + 288) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (off + 288) tape.length)) (tape.drop (off + 288)) ∗
        Sha512HwStorageInv pl ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = fp ∧ rb1.x19 = storesPtr ∧ rb1.x23 = rb.x23 ∧ rb1.x28 = rb.x28 ∧ RunSimdSaved rb0 rb1 ∧
          (k + 1 < n → rb1.x8.truncate 32 = BitVec.ofNat 32 n ∧ rb1.x22.truncate 32 = BitVec.ofNat 32 (k + 2))⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToU64 (spF + 0x30#64) .full storesPtr ∗ ptsToUninit (spF + 0x3c#64) 4 ∗ ptsToUninit (spF + 0x40#64) 0x150 ∗
        ptsToU32 (spF + 0x1c8#64) .full (BitVec.ofNat 32 n) ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        ptsToUninit (spF + 0x380#64) 56 ∗ ptsToUninit (spF + 0x3b8#64) 32 ∗
        ptsToUninit (spF + 0x4d0#64) 4736 ∗ ptsToUninit (spF + 0x23b0#64) 1568 ∗
        StoresOwn pl (MallocngBlock γ) storesPtr .full stNext ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff (k + 1)) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff (k + 1)) tape.length)) (tape.drop (keygenCoinsOff (k + 1))) ∗
        Sha512HwStorageInv pl ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut) := by
  dsimp only; unfold ReachesAt
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub223cAtom.id) (startOff := 0x223c) hpl.hrm.no_veneers
  have v20 := hnv cliRunSub223cAtom.id 0x20; have v48 := hnv cliRunSub223cAtom.id 0x48; have v60 := hnv cliRunSub223cAtom.id 0x60
  have v78 := hnv cliRunSub223cAtom.id 0x78; have va4 := hnv cliRunSub223cAtom.id 0xa4; have vb8 := hnv cliRunSub223cAtom.id 0xb8
  have vcc := hnv cliRunSub223cAtom.id 0xcc; have vd4 := hnv cliRunSub223cAtom.id 0xd4; have vdc := hnv cliRunSub223cAtom.id 0xdc
  set off := keygenCoinsOff k; set kotId := BitVec.ofNat 32 (k + 2); set pubSer := (0x08#8 : BitVec 8) :: ek
  set sig := (realXeddsaSignVec idKp.privateKey.bytes pubSer (tapeSliceVec tape (off + 288) 64)).toList
  set kotRec : SignedPreKeyRecordStructure := { id := kotId, publicKey := pubSer, privateKey := 0x08#8 :: dk, signature := sig, timestamp := 0#64 }
  have hpubSer_len : pubSer.length = 1569 := by simp [pubSer, hek_len]
  have hpubSer_bv : (1569#64 : BitVec 64) = BitVec.ofNat 64 pubSer.length := by rw [hpubSer_len]
  have hsig_len : sig.length = 64 := List.Vector.toList_length _
  have hsig_bv : (64#64 : BitVec 64) = BitVec.ofNat 64 sig.length := by rw [hsig_len]
  have hro48_bv : BitVec.zeroExtend 64 (BitVec.truncate 32 0x17#64) = BitVec.ofNat 64 oneTimeKyberDirBytes.length := by decide
  have hkot_pub_ex : ∃ ekRaw, kotRec.publicKey = 8#8 :: ekRaw ∧ ekRaw.length = 1568 := ⟨ek, rfl, hek_len⟩
  have hkot_enc : (SignedPreKeyRecordStructure.encode kotRec).length = 4812 :=
    kotRec_encode_len (by pm_omega) kotRec rfl hpubSer_len (by dsimp only [kotRec]; simp only [List.length_cons, hdk_len]) hsig_len rfl
  have hbud_phys := c14_pool_phys_budget hkot_enc hch_kot hch_pub
  have hbud_slots := c14_pool_slots_budget stMid.kyberOneTime.length stMid.pubDir.length hkot_enc
  have h4d0_bnd : (spF + 0x4d0#64).toNat + 88 ≤ 2 ^ 64 := by fast_bv
  have h23b0_bnd : (spF + 0x23b0#64).toNat + 48 ≤ 2 ^ 64 := by fast_bv
  have h23b0_al : (spF + 0x23b0#64).toNat % 8 = 0 := by fast_bv
  dsimp only [BoxSliceRegsOwn, IdentityKeyPairAt]
  sym_open_inv as ⟨hid_bnd, _, hser_ne, hser_bnd, hx1_ser⟩
  simp only [hpubSer_len, show (1569 : Nat) ≠ 0 by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at hx1_ser hser_bnd ⊢
  have hrb : rb = { rb with sp := spF, x29 := fp, x19 := storesPtr, x1 := 1569#64 } := by
    cases rb; dsimp only at hsp hfp hx19 hx1_ser; rw [hsp, hfp, hx19, hx1_ser]
  set serPtr := rb.x0 with hserPtr_def; rw [hrb]
  split_u spF + 0x40#64, [0x148, 8]; split_u spF + 0x4d0#64, [24, 64, 4648]; split_u spF + 0x23b0#64, [48, 1520]
  refine reaches_enter_cliRunSub cliRunSub223cAtom 0x223c 0x00 cliRunSub223cAtom_ok rfl (by sep_frame; exact Entails.rfl) ?_
  -- 1. XEdDSA sign & dealloc `serPtr`
  sym_steps to 0x20
  sym_call (liftRunAtomOk cliRunSub223cAtom 0x223c
    (hxeddsa_atom (spF + 0x4d0#64) (spF + 0x240#64) serPtr (fp - 17#64) (nextPtr + BitVec.ofNat 64 (Nat.min (off + 288) tape.length))
      .full .full dqTape idKp.privateKey pubSer (tape.drop (off + 288)) gid0 ma0 m0 paFloor saFloor remPhys remSlots))
  step_simd_r; rw [tapeSliceVec_drop]
  refine reaches_coins_merge pl nextPtr dqTape tape (off + 288) 64 (keygenCoinsOff (k + 1))
    (by dsimp only [off, keygenCoinsOff]; pm_omega) (keygenCoinsOff_succ_le (by pm_omega)) (by sep_frame; exact Entails.rfl) ?_
  rw [ptsToU64_eq_u32_pair (spF + 0x4d0#64) .full 0#64]
  dsimp only [RustBoxSliceOwn]; sym_open_inv as ⟨sigPtr, _, _, hsig_ne, hsig_bnd⟩
  have hsig_len' : (realXeddsaSignVec idKp.privateKey.bytes pubSer (tapeSliceVec tape (off + 288) 64)).toList.length = 64 := hsig_len
  simp only [hsig_len', show (64 : Nat) ≠ 0 by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at hsig_bnd ⊢
  sym_steps to 0x48; forget_p serPtr, 1569, hpubSer_len
  sym_call (liftRunSymOk cliRunSub223cAtom 0x223c (deps.pool.rust_dealloc_ok serPtr 1569 gid0 ma0 m0 paFloor saFloor (remPhys - poolAllocPhys 64) (remSlots - poolAllocSlots6400 64)))
  step_simd_r
  forget_p spF + 0x4d0#64, 4, (by simp); forget_p spF + 0x4d4#64, 4, (by simp)
  forget_p spF + 0x4d8#64, 8, (by simp); forget_p spF + 0x4e0#64, 8, (by simp)
  merge_u spF + 0x4d0#64, 4, 4; merge_u spF + 0x4d0#64, 8, 8; merge_u spF + 0x4d0#64, 16, 8; merge_u spF + 0x4d0#64, 24, 64
  -- 2. `KyberPreKeyRecord::new`, `save_one_time`, `PublicFiles::kyber_pre_key`
  have hnew_phys : kyberPreKeyNewPoolPhys ek.length dk.length sig.length ≤ remPhys - poolAllocPhys 64 := by
    rw [hek_len, hdk_len, hsig_len]; exact bud4_b hbud_phys hphys_rem
  have hnew_slots : kyberPreKeyNewPoolSlots6400 ek.length dk.length sig.length ≤ remSlots - poolAllocSlots6400 64 := by
    rw [hek_len, hdk_len, hsig_len]; exact bud4_b hbud_slots hslots_rem
  sym_steps to 0x60
  sym_call (liftRunAtomOk cliRunSub223cAtom 0x223c
    (deps.cli.kyber_pre_key_new_ok (spF + 0x4d0#64) (spF + 0x3b8#64) sigPtr .full .full kotId ek dk sig gid0 ma0 m0 paFloor saFloor (remPhys - poolAllocPhys 64) (remSlots - poolAllocSlots6400 64)))
  step_simd_r; dsimp only [StoresOwn]; sym_open_inv as ⟨hstores_bnd⟩
  let rp1 := remPhys - poolAllocPhys 64 - kyberPreKeyNewPoolPhys ek.length dk.length sig.length
  let rs1 := remSlots - poolAllocSlots6400 64 - kyberPreKeyNewPoolSlots6400 ek.length dk.length sig.length
  have hsave_phys : kpkSaveOtPoolPhys kotRec stMid.kyberOneTime.length ≤ rp1 := by
    dsimp only [rp1]; rw [hek_len, hdk_len, hsig_len]; exact bud4_c hbud_phys hphys_rem
  have hsave_slots : kpkSaveOtPoolSlots6400 kotRec stMid.kyberOneTime.length ≤ rs1 := by
    dsimp only [rs1]; rw [hek_len, hdk_len, hsig_len]; exact bud4_c hbud_slots hslots_rem
  sym_steps to 0x78
  sym_call (liftRunAtomOk cliRunSub223cAtom 0x223c
    (deps.cli.kpk_save_one_time_ok (spF + 0x23b0#64) (storesPtr + 120#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id)
      (spF + 0x4d0#64) 23 .full stMid.kyberOneTime kotId kotRec gid0 ma0 m0 paFloor saFloor rp1 rs1))
  step_simd_r
  refine reaches_open_resUnit (MallocngBlock γ) (spF + 0x23b0#64) (by sep_frame; exact Entails.rfl) fun pad1 hpad1 => ?_
  sym_steps to 0x88; refine reaches_forget_resUnit (spF + 0x23b0#64) hpad1 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sep_rw [ctx_add_ro48 hctx]; sym_open_inv as ⟨hro48_bnd⟩
  let rp2 := rp1 - kpkSaveOtPoolPhys kotRec stMid.kyberOneTime.length
  let rs2 := rs1 - kpkSaveOtPoolSlots6400 kotRec stMid.kyberOneTime.length
  have hpub_phys : pubKyberPoolPhys oneTimeKyberDirBytes.length stMid.pubDir.length ≤ rp2 := by
    dsimp only [rp2, rp1]; rw [hek_len, hdk_len, hsig_len]; exact bud4_d hbud_phys hphys_rem
  have hpub_slots : pubKyberPoolSlots6400 oneTimeKyberDirBytes.length stMid.pubDir.length ≤ rs2 := by
    dsimp only [rs2, rs1]; rw [hek_len, hdk_len, hsig_len]; exact bud4_d hbud_slots hslots_rem
  have hro48_shift := shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub223cAtom.id lanon_003f00a79e91920624d59726495b7b90_48Atom.id 0x223c
  sym_steps to 0xa4
  sym_call (liftRunAtomOk cliRunSub223cAtom 0x223c
    (deps.cli.pub_kyber_pre_key_ok (spF + 0x23b0#64) (storesPtr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) (spF + 0x4d0#64) 6 .discarded .full stMid.pubDir oneTimeKyberDirBytes kotRec gid0 ma0 m0 paFloor saFloor rp2 rs2))
  step_simd_r
  refine reaches_open_resUnit (MallocngBlock γ) (spF + 0x23b0#64) (by sep_frame; exact Entails.rfl) fun pad2 hpad2 => ?_
  sym_steps to 0xb4; refine reaches_forget_resUnit (spF + 0x23b0#64) hpad2 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  merge_u spF + 0x23b0#64, 48, 1520
  sep_rw [deserHeap0_mono γ pl (remPhys := rp2 - pubKyberPoolPhys oneTimeKyberDirBytes.length stMid.pubDir.length) (remPhys' := remPhysOut)
    (remSlots6400 := rs2 - pubKyberPoolSlots6400 oneTimeKyberDirBytes.length stMid.pubDir.length) (remSlots6400' := remSlotsOut)
    (by dsimp only [rp2, rp1]; rw [hek_len, hdk_len, hsig_len]; exact bud4_out hbud_phys hphys_rem)
    (by dsimp only [rs2, rs1]; rw [hek_len, hdk_len, hsig_len]; exact bud4_out hbud_slots hslots_rem)]
  -- 3. 4 zero-loss drops (`kotRec`, `sigPtr`, `kem::KeyPair`, `PreKeyRecord`) + loop back-edge/exit
  have hsd_ctx := cliAllLoadedCtx_to_storesDrop hctx
  rw [show SignedPreKeyRecordStructureOwn = LibsignalBinary.Proofs.Cli.ParseDefs.SignedPreKeyRecordStructureOwn from rfl]
  sym_steps to 0xb8
  sym_call (liftRunAtomOk cliRunSub223cAtom 0x223c
    (cli_drop_glue_kyber_pre_key_record_gen_ok (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ) 1680 (spF + 0x4d0#64) kotRec remPhysOut remSlotsOut hpl.storesDrop hsd_ctx (fun p req => deps.pool.rust_dealloc_ok p req gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut)))
  step_simd_r; merge_u spF + 0x4d0#64, 88, 4648
  sym_steps to 0xcc; forget_p sigPtr, 64, hsig_len
  sym_call (liftRunSymOk cliRunSub223cAtom 0x223c (deps.pool.rust_dealloc_ok sigPtr 64 gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut))
  step_simd_r; forget_p spF + 0x188#64, 8, (by simp); merge_u spF + 0x40#64, 0x148, 8
  sym_steps to 0xd4
  sym_call (liftRunAtomOk cliRunSub223cAtom 0x223c
    (cli_drop_glue_kem_key_pair_gen_ok (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ) 1680 (spF + 0x3b8#64) ek dk remPhysOut remSlotsOut hpl.storesDrop hsd_ctx (fun p req => deps.pool.rust_dealloc_ok p req gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut)))
  step_simd_r; sym_steps to 0xdc
  sym_call (liftRunAtomOk cliRunSub223cAtom 0x223c
    (cli_drop_glue_pre_key_record_gen_ok (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ) 1680 (spF + 0x380#64) opkPub opkPriv opkId remPhysOut remSlotsOut hpl.storesDrop hsd_ctx (fun p req => deps.pool.rust_dealloc_ok p req gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut)))
  step_simd_r; sym_steps to 0xec; sym_branch hbhs
  · have hge : ¬ (k + 1 < n) := by have h1 := of_decide_eq_true hbhs; rw [hx21] at h1; simp only [BitVec.le_def, BitVec.toNat_ofNat] at h1; pm_omega
    simp only [hge, ↓reduceIte]; forget_p spF + 0x3c#64, 4, (by simp)
    refine reaches_exit_cliRunSub cliRunSub223cAtom 0x223c 0x100 CLI_RUN_KEYGEN_LOOP_EXIT_OFF rfl (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rb1; refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
    refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
    refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, hsimd, fun hlt => hlt.elim⟩ ?_
    refine Entails.trans (pure_sepConj_intro_left hid_bnd Entails.rfl) (Entails.trans (pure_sepConj_intro_left hstores_bnd Entails.rfl) ?_)
    dsimp only [IdentityKeyPairAt, StoresOwn, ptsToU32, ptsToU64]; simp only [Nat.reduceAdd]; sep_cancel
  · have hlt : k + 1 < n := by
      have hnot : ¬ (BitVec.ofNat 32 n ≤ BitVec.ofNat 32 (k + 1)) := fun hle => by rw [hx21] at hbhs; exact Bool.false_ne_true (hbhs.symm.trans (decide_eq_true hle))
      simp only [BitVec.le_def, BitVec.toNat_ofNat] at hnot; pm_omega
    simp only [hlt, ↓reduceIte]; sym_steps to 0xfc; sym_branch hbls
    · forget_p spF + 0x3c#64, 4, (by simp)
      refine reaches_exit_cliRunSub_eq (pl := pl) cliRunSub223cAtom 0x223c CLI_RUN_KEYGEN_LOOP_HDR_OFF
        (by rw [shiftAtomPl_atomAddr_self, BitVec.sub_eq_add_neg, BitVec.add_assoc]; congr 1) (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rb1; refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
      refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
      refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, hsimd, fun _ => by
        simp only [rb1, kotId, show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or, zeroExtend64_truncate32, and_self]⟩ ?_
      refine Entails.trans (pure_sepConj_intro_left hid_bnd Entails.rfl) (Entails.trans (pure_sepConj_intro_left hstores_bnd Entails.rfl) ?_)
      dsimp only [IdentityKeyPairAt, StoresOwn, ptsToU32, ptsToU64]; simp only [Nat.reduceAdd]; sep_cancel
    · exfalso; exact Bool.false_ne_true (hbls.symm.trans (decide_eq_true (by simp only [BitVec.le_def, BitVec.toNat_ofNat]; pm_omega)))

private theorem split_uninit_38 (spF : BitVec 64) :
    ptsToUninit (spF + 0x38#64) 0x158 =
      (ptsToUninit (spF + 0x38#64) 4 ∗ ptsToUninit (spF + 0x3c#64) 4 ∗ ptsToUninit (spF + 0x40#64) 0x150) := by
  have h := ptsToUninit_eq_segments [4, 4, 0x150] (spF + 0x38#64) (by decide)
  simpa only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using h

/-! ## 5. Public Entrypoint (`run_keygen_loop_kyber_at`) -/

/-- Second half of one `Call::Keygen` loop iteration (`cliRunAtom + 0x1cd8`, `C14`):
branches back to `+0x1c70` with `k + 1` when `k + 1 < n`, or exits to `+0x233c` when `k + 1 = n`. -/
theorem run_keygen_loop_kyber_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (mid : KeygenMidLoopInv pl γ) (rb0 rb : MachineRegs) (remCap : Nat)
    (hpl : CliAllPlacement pl) (hplK : CliKeygenPlacement pl)
    (hctx : ctx ⊢ CliAllLoadedCtx pl) (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hntt : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    (hsp_al : mid.base.spF.toNat % 16 = 0) (hsp_bnd : mid.base.spF.toNat + 10736 ≤ 2 ^ 64)
    (hstack : 65536 ≤ remCap)
    (hregs : mid.regsOk rb) (hsimd : RunSimdSaved rb0 rb) :
    let inv := mid.base
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + CLI_RUN_KEYGEN_MID_LOOP_OFF)
      (pl.atomAddr cliRunAtom.id +
        if inv.k + 1 < inv.n then CLI_RUN_KEYGEN_LOOP_HDR_OFF else CLI_RUN_KEYGEN_LOOP_EXIT_OFF)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow inv.spF remCap ∗ mid.sepProp)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = inv.spF ∧ rb1.x29 = inv.fp ∧ rb1.x19 = inv.storesPtr ∧
          rb1.x23 = inv.x23Val ∧ rb1.x28 = inv.x28Val ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow inv.spF remCap ∗
        (if hlt : inv.k + 1 < inv.n then
          let invNext : KeygenLoopInv pl γ := { inv with k := inv.k + 1, hk_lt := hlt }
          ⌜invNext.regsOk rb1⌝ ∗ invNext.sepProp
        else
          KeygenEpilogueFrame γ inv.spF inv.sretPtr inv.storesPtr inv.n inv.tape inv.x23Val inv.x28Val ∗
          StoresOwn pl (MallocngBlock γ) inv.storesPtr .full
            (keygenStoresFinal inv.meName inv.meDev inv.n inv.tape) ∗
          ptsTo inv.nextPtr inv.dqTape
            (inv.tape.take (Nat.min (keygenCoinsOff inv.n) inv.tape.length)) ∗
          CoinsState pl inv.dqTape
            (inv.nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff inv.n) inv.tape.length))
            (inv.tape.drop (keygenCoinsOff inv.n)) ∗
          Sha512HwStorageInv pl ∗
          DeserHeap0 γ pl inv.gid0 inv.ma0 inv.m0 inv.paFloor inv.saFloor
            (inv.remPhys0 - inv.n * ITER_POOL_PHYS)
            (inv.remSlots0 - inv.n * ITER_POOL_SLOTS6400))) := by
  have _ := hplK; have _ := hctxK; dsimp only; unfold ReachesAt
  set inv := mid.base; rcases hregs with ⟨hsp, hfp, hx19, hx23, hx28, hx22, hx21⟩
  set off := keygenCoinsOff inv.k; set bOff := off + 32; set seed := stride4Bytes64 inv.tape bOff
  set idKp := keygenCurveKeyPair inv.tape 0; set opkId := BitVec.ofNat 32 (inv.k + 1); set opkKp := keygenCurveKeyPair inv.tape off
  set stMid := keygenStepOpkStores inv.tape inv.k (keygenStoresPrefix inv.meName inv.meDev inv.tape inv.k)
  set w21Init := BitVec.ofNat 32 (if inv.k + 1 < inv.n then inv.k + 2 else inv.k + 1)
  have hk_lt := inv.hk_lt; have hn_le := inv.hn_le; have hk_100 : inv.k < 100 := by pm_omega
  have hbOff_le : bOff + 256 ≤ 2 ^ 64 := by dsimp only [bOff, off, keygenCoinsOff]; pm_omega
  have hst_lens : stMid.kyberOneTime.length ≤ 99 ∧ stMid.pubDir.length ≤ 203 := by
    have ⟨h1, h2⟩ := keygenStoresPrefix_kyber_lens inv.meName inv.meDev inv.tape inv.k
    dsimp only [stMid, keygenStepOpkStores]; exact ⟨by pm_omega, Nat.le_trans (dirUpsert_length_le _ _ _) (by pm_omega)⟩
  have hkp_lens := kyber1024KeyPair_lengths seed.toList
  have hbox_phys_le : poolAllocPhys 1568 + poolAllocPhys 3168 + poolAllocPhys 1569 ≤ 470000 := by decide
  have hbox_slots_le : poolAllocSlots6400 1568 + poolAllocSlots6400 3168 + poolAllocSlots6400 1569 ≤ 355000 := by decide
  have hphys_mid := mid.hphys_mid; have hslots_mid := mid.hslots_mid
  have hxeddsa_atom := fun sretPtr skPtr msgPtr rngPtr nextPtr dqSk dqMsg dqTape sk msg tape gid0 ma0 m0 paF saF rp rs => by
    have h := deps.crypto.xeddsa_sign_ok sretPtr skPtr msgPtr rngPtr nextPtr dqSk dqMsg dqTape sk msg tape gid0 ma0 m0 paF saF rp rs
    rw [deps.crypto.sym_xeddsa_sign] at h; exact h
  change Reaches onExit (pl.atomAddr cliRunAtom.id + 0x1cd8#64) _ _
  refine Reaches.mono_pre (by
    dsimp only [KeygenMidLoopInv.sepProp, KeygenPreludeLiveFrame]
    rw [split_uninit_38 inv.spF, ptsToUninit_add (addr := inv.spF + 0x1750#64) (m := 64) (n := 3104) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl) ?_
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_keygen_draw_seed_at hpl hctx rb0 rb inv.spF inv.nextPtr inv.dqTape inv.tape inv.k bOff remCap w21Init hk_100 hbOff_le hsp_al hsp_bnd (by pm_omega) hsp hx22 hx21 hsimd) ?_
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb1
  rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨h1_sp, h1_fp, h1_x19, h1_x23, h1_x28, h1_x20, h1_x21, h1_x0, h1_simd⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_keygen_kyber_box_at deps hpl hctx hrt hntt rb0 rb1 inv.spF seed inv.gid0 inv.ma0 inv.m0 inv.paFloor inv.saFloor mid.remPhysMid mid.remSlotsMid remCap hsp_al hsp_bnd hstack (by pm_omega) (by pm_omega) h1_sp h1_x0 h1_simd) ?_
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb2
  rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨h2_sp, h2_fp, h2_x19, h2_x20, h2_x21, h2_x23, h2_x28, h2_simd⟩
  have hbOff256 : bOff + 256 = off + 288 := rfl
  refine reaches_bind_framed (by rw [hbOff256]; sep_frame; exact Entails.rfl)
    (run_keygen_sign_save_drop_at deps hxeddsa_atom hpl hctx rb0 rb2 inv.spF inv.fp inv.storesPtr inv.nextPtr inv.dqTape idKp
      (kyber1024KeyPair seed.toList).1 (kyber1024KeyPair seed.toList).2 opkKp.publicKey.serialize opkKp.privateKey.bytes.toList opkId inv.tape stMid
      inv.k inv.n inv.gid0 inv.ma0 inv.m0 inv.paFloor inv.saFloor
      (mid.remPhysMid - poolAllocPhys 1568 - poolAllocPhys 3168 - poolAllocPhys 1569)
      (mid.remSlotsMid - poolAllocSlots6400 1568 - poolAllocSlots6400 3168 - poolAllocSlots6400 1569)
      (inv.remPhys0 - (inv.k + 1) * ITER_POOL_PHYS) (inv.remSlots0 - (inv.k + 1) * ITER_POOL_SLOTS6400)
      remCap hk_lt hn_le hkp_lens.1 hkp_lens.2 hst_lens.1 hst_lens.2 hsp_al hsp_bnd hstack
      (by dsimp only [inv] at *; pm_omega) (by dsimp only [inv] at *; pm_omega)
      h2_sp (by rw [h2_fp, h1_fp, hfp]) (by rw [h2_x19, h1_x19, hx19]) (by rw [h2_x20, h1_x20]) (by rw [h2_x21, h1_x21]) h2_simd) ?_
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb3
  rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨h3_sp, h3_fp, h3_x19, h3_x23, h3_x28, h3_simd, h3_loop⟩
  have h3_x23' : rb3.x23 = inv.x23Val := by rw [h3_x23, h2_x23, h1_x23, hx23]
  have h3_x28' : rb3.x28 = inv.x28Val := by rw [h3_x28, h2_x28, h1_x28, hx28]
  have hst_eq : ({ stMid with
        kyberOneTime := dirUpsert stMid.kyberOneTime (decimalBytes (BitVec.ofNat 32 (inv.k + 2)).toNat)
          (SignedPreKeyRecordStructure.encode
            { id := BitVec.ofNat 32 (inv.k + 2), publicKey := 0x08#8 :: (kyber1024KeyPair seed.toList).1,
              privateKey := 0x08#8 :: (kyber1024KeyPair seed.toList).2,
              signature := (realXeddsaSignVec idKp.privateKey.bytes (0x08#8 :: (kyber1024KeyPair seed.toList).1) (tapeSliceVec inv.tape (off + 288) 64)).toList,
              timestamp := 0#64 })
        pubDir := dirUpsert stMid.pubDir (pathBytes oneTimeKyberDirBytes (decimalBytes (BitVec.ofNat 32 (inv.k + 2)).toNat))
          (le32 (BitVec.ofNat 32 (inv.k + 2)) ++ (0x08#8 :: (kyber1024KeyPair seed.toList).1) ++
            (realXeddsaSignVec idKp.privateKey.bytes (0x08#8 :: (kyber1024KeyPair seed.toList).1) (tapeSliceVec inv.tape (off + 288) 64)).toList) } :
      LibsignalBinary.Proofs.Cli.ExtDepsTypes.StoresState) = keygenStoresPrefix inv.meName inv.meDev inv.tape (inv.k + 1) := by
    dsimp only [keygenStoresPrefix, keygenStepKyberStores, keygenKyberRecord, stMid, idKp, off, seed, bOff]
    rw [keygenKyberPair_eq inv.tape (keygenCoinsOff inv.k + 32)]
  refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb3))
  refine pure_sepConj_intro_left ⟨h3_sp, h3_fp, h3_x19, h3_x23', h3_x28', h3_simd⟩ ?_
  have hn_ne0 : inv.n ≠ 0 := by pm_omega
  by_cases hlt : inv.k + 1 < inv.n
  · simp only [hlt, ↓reduceDIte]; have ⟨h3_x8, h3_x22⟩ := h3_loop hlt
    refine Entails.trans (pure_sepConj_intro_left (⟨h3_sp, h3_fp, h3_x19, h3_x23', h3_x28', h3_x8, h3_x22⟩ : ({ inv with k := inv.k + 1, hk_lt := hlt } : KeygenLoopInv pl γ).regsOk rb3) Entails.rfl) ?_
    dsimp only [KeygenLoopInv.sepProp, KeygenEpilogueFrame, KeygenPreludeLiveFrame]
    simp only [hn_ne0, ↓reduceIte]; rw [split_uninit_38 inv.spF, ← hst_eq]; sep_cancel
  · simp only [hlt, ↓reduceDIte]; have hkn : inv.k + 1 = inv.n := by pm_omega
    dsimp only [KeygenEpilogueFrame, KeygenPreludeLiveFrame, keygenStoresFinal]
    simp only [hn_ne0, ↓reduceIte]; rw [split_uninit_38 inv.spF, ← hkn, ← hst_eq]; sep_cancel

end LibsignalBinary.Proofs.Cli.MainRunKeygenLoopKyber
