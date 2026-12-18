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
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.PlacementExtra
import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5d
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresDropRec
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.AutoCliEngine
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.MainRunDefs
import LibsignalBinary.Proofs.Cli.MainRunReloc
import LibsignalBinary.Proofs.Cli.MainRunReloc2
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves
import LibsignalBinary.Proofs.Cli.MainRunInit1
import LibsignalBinary.Proofs.Cli.MainRunInit2
import LibsignalBinary.Proofs.Cli.MainRunInit5
import LibsignalBinary.Proofs.Cli.KeygenPlacement
import LibsignalBinary.Proofs.Cli.MainRunKeygenPreludeSpk
import LibsignalBinary.Proofs.Cli.MainRunKeygenPreludeSeed
import GeneratedLean.CliAtoms

/-!
# `libsignal_cli::run` `Call::Keygen` Prelude & Post-Loop Epilogue (`Cli.MainRunKeygenPrelude`)

Proves the straight-line `Call::Keygen` prelude (`cliRunAtom + 0x0220..+0x1c70` / `+0x233c`)
and the post-loop cleanup & `Ok((stores, Vec::new()))` return epilogue (`cliRunAtom + 0x233c..+0x2c84`)
over full-range `.gib2` `DeserHeap0` (`C12`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunKeygenPrelude

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Qp Entails GName MachineRegs AbiSpec AbiCallOk Reaches ReachesAt
  CalleeSavedPreserved CodeAtomLoaded RODataAtomLoaded regsOwn StackBelow emp
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append ptsToUninit_add ptsToUninit_zero ptsTo_uninit_of_full bupd_intro
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc
  sepExists_intro sepExists_mono pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtom AtomId)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memcpy_uninit_sym_ok
)
open VerifiedLibraries.Mallocng (MallocngBlock)
open VerifiedLibraries.RustStd (
  rustAllocSym rustDeallocSym rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
)
open CryptoGames.LibsignalSession (PublicKey IdentityKey PrivateKey KeyPair)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.RFC7748 (x25519Pubkey x25519PubFromSecretRef)
open CryptoGames.MLKEM (Kyber1024KeyGenTerminates kyber1024KeyPair toByteVec)
open CryptoGames.XEdDSA (realXeddsaSignVec)
open CryptoVerification.RecordCodecs (
  IdentityKeyPairStructure SignedPreKeyRecordStructure
)
open CryptoVerification.SignalSession (le32 le32Val realPEParams realCrypto stride4Bytes64)
open CryptoVerification.E2E (keyPairOf)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (Sha512HwStorageInv)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (SampleNttExcuseCtxKeygen)
open LibsignalBinary.Proofs.Protocol.Placement (x25519StaticSecretDropSym)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (derivePublicKeyBytesSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord resultOkNeg2Word RustVecU8Own RustBoxSliceOwn ResultNeg2AnyErrOwn KemKeyPairOwn
  IdentityKeyPairAt IdentityKeyAt PublicKeyAt PrivateKeyAt KeyPairAt
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  x25519PublicFromStaticCallSpec x25519PublicFromStaticCallSpec_frameX16 x25519PublicFromStaticCallSpec_frameX30
  x25519Drop32CallSpec x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (
  identityKeyPairSerializeSym ID_KP_SER_POOL_PHYS ID_KP_SER_POOL_SLOTS6400
  identityKeyPairSerializeDeserSpec_frameX16 identityKeyPairSerializeDeserSpec_frameX30
  publicKeySerializeDeserSpec_frameX16 publicKeySerializeDeserSpec_frameX30
  privateKeySerializeDeserSpec_frameX16 privateKeySerializeDeserSpec_frameX30
  curvePubKeySerdeDeserSpec_frameX16 curvePubKeySerdeDeserSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserHeap0_mono)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsCodeCtx CoinsState coinsDraw coinsDrawU32 coinsDraw_fst_length
  coins_advance_merge reaches_coins_merge
  ratchetCoinsFillBytesUninitSpec_frameX16 ratchetCoinsFillBytesUninitSpec_frameX30
  ratchet_coins_fill_bytes_uninit_sym_ok
  ratchetCoinsNextU32Spec_frameX16 ratchetCoinsNextU32Spec_frameX30
  ratchet_coins_next_u32_sym_ok
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliMainCoreLoadedCtx CliMainDataCtxPart1)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  decimalBytes pathBytes addressTextBytes CliAddressRef CliAddressOwn DirOwn
  StoresState StoresOwn CliCallOwn CliRunResultOwn SignedPreKeyRecordStructureOwn
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  BoxSliceRegsOwn dirUpsert idKeyPairFileBytes regIdFileBytes lastResortKyberDirBytes
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  CliStoresDropLoadedCtx cliDropGlueKemKeyPairAtom cliDropGlueKyberPreKeyRecordAtom
  pure_eq_true reaches_bind_framed reaches_forget_ptsTo reaches_merge_uninit reaches_forget_vecHdr24
  reaches_forget_pair16 reaches_forget_vec_data reaches_forget_u32_pad4
  ofNat64_eq_zero_iff CsAboveX19
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  carveSubAtom checkSubCodeAtom shiftAtomPl shiftAtomPl_no_veneers shiftAtomPl_atomAddr_ne
)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (ptsToUninit_eq_segments listNatSum UninitSegments)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (
  leBytes128_pair_of_len32 ptsTo_split_1_30_1 clamp_bfxil_u8 clamp_and_f8_u8
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliAllPlacement CliAllLoadedCtx cliRunAtom
  cliAllLoadedCtx_to_mainCore cliAllLoadedCtx_to_storesDrop
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (VecU8Tail)
open LibsignalBinary.Proofs.Cli.MainRunReloc (StoresDetached storesOwn_detach storesOwn_reattach)
open LibsignalBinary.Proofs.Cli.MainRunReloc2 (
  ptsTo_half_split ptsTo_half_merge_agree VecHalfWitness rustVecU8_borrow_half reaches_vec_unborrow_raw
)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (
  ptsToU64_pair_eq len_leBytes64 readSlice_leBytes64_pair reaches_drop_ro
)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (RunSimdSaved runSimdSaved_step RawHeapBuf)
open LibsignalBinary.Proofs.Cli.MainRunInit1 (
  hrm_to_memcpy hrm_to_main_data1 extract_ro_pts_bnd hrm_ro_54 hrm_ro_13 hrm_ro_50
  reaches_forget_u64 reaches_forget_u32 reaches_forget_u64_2
  liftRunSymOk liftRunAtomOk reaches_enter_cliRunSub reaches_exit_cliRunSub
)
open LibsignalBinary.Proofs.Cli.MainRunInit5 (reaches_exit_cliRunSub_bv)
open LibsignalBinary.Proofs.Cli.KeygenPlacement (
  CliKeygenPlacement CliKeygenLoadedCtx
  cliKyberPreKeyNewAtom cliKyberPreKeyFilesSaveLastResortAtom cliPublicFilesKyberPreKeyAtom
)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (
  PRELUDE_POOL_PHYS PRELUDE_POOL_SLOTS6400 ITER_POOL_PHYS ITER_POOL_SLOTS6400
  addressTextPoolPhys addressTextPoolSlots6400
  dirPutStrPoolPhys dirPutStrPoolSlots6400
  addressTextDeserSpec_frameX16 addressTextDeserSpec_frameX30
  dirPutStrDeserSpec_frameX16 dirPutStrDeserSpec_frameX30
  rustDeallocDeserSpec rustDeallocDeserSpec_frameX16 rustDeallocDeserSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenBase (
  CLI_RUN_KEYGEN_ENTRY_OFF CLI_RUN_KEYGEN_LOOP_HDR_OFF CLI_RUN_KEYGEN_LOOP_EXIT_OFF
  tapeSliceVec keygenCurveKeyPair keygenRegId keygenAddressFileBytes
  keygenPubIdentityKeyFileBytes keygenSignedPreKeysSubdirBytes
  keygenKyberPair keygenKyberRecord keygenStoresAfterPrelude keygenStoresPrefix
  kyberPreKeyNewPoolPhys kyberPreKeyNewPoolSlots6400
  kpkSaveLrPoolPhys kpkSaveLrPoolSlots6400
  pubKyberPoolPhys pubKyberPoolSlots6400
  kyberGenerateKeyPairUncondSpec_frameX16 kyberGenerateKeyPairUncondSpec_frameX30
  xeddsaSignDeserSpec_frameX16 xeddsaSignDeserSpec_frameX30
  cliKyberPreKeyNewDeserSpec_frameX16 cliKyberPreKeyNewDeserSpec_frameX30
  cliKyberPreKeyFilesSaveLastResortDeserSpec_frameX16 cliKyberPreKeyFilesSaveLastResortDeserSpec_frameX30
  cliPublicFilesKyberPreKeyDeserSpec_frameX16 cliPublicFilesKyberPreKeyDeserSpec_frameX30
  keygenCoinsOff keygenStoresFinal KeygenRunDeps KeygenPreludeLiveFrame KeygenEpilogueFrame KeygenLoopInv
  clamp_split32 clampScalar_idem coinsDraw_eq_tapeSliceVec tapeSliceVec_drop
  keygenCurveKeyPair_pub_eq keygenCurveKeyPair_priv_eq ptsTo_32_split_u128 pack_rustVecU8_exact
  reaches_open_resUnit reaches_forget_resUnit
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenPreludeSpk (
  spkStagePhys spkStageSlots spkStagePhys_le spkStageSlots_le run_prelude_spk_stores_0354_at
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenPreludeSeed (run_keygen_prelude_seed_at)
open LibsignalBinary.Generated.Cli (
  cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_13Atom
  lanon_003f00a79e91920624d59726495b7b90_17Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_003f00a79e91920624d59726495b7b90_53Atom
  lanon_003f00a79e91920624d59726495b7b90_54Atom
  rINvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB6_10PrivateKey41calculate_signature_for_multipart_messageNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
  rustDeallocDeserSpec_frameX16 rustDeallocDeserSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  kyberGenerateKeyPairUncondSpec_frameX16 kyberGenerateKeyPairUncondSpec_frameX30
  xeddsaSignDeserSpec_frameX16 xeddsaSignDeserSpec_frameX30
  cliKyberPreKeyNewDeserSpec_frameX16 cliKyberPreKeyNewDeserSpec_frameX30
  cliKyberPreKeyFilesSaveLastResortDeserSpec_frameX16 cliKyberPreKeyFilesSaveLastResortDeserSpec_frameX30
  cliPublicFilesKyberPreKeyDeserSpec_frameX16 cliPublicFilesKyberPreKeyDeserSpec_frameX30
  ratchetCoinsFillBytesUninitSpec_frameX16 ratchetCoinsFillBytesUninitSpec_frameX30
  ratchetCoinsNextU32Spec_frameX16 ratchetCoinsNextU32Spec_frameX30
  x25519PublicFromStaticCallSpec_frameX16 x25519PublicFromStaticCallSpec_frameX30
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
  addressTextDeserSpec_frameX16 addressTextDeserSpec_frameX30
  dirPutStrDeserSpec_frameX16 dirPutStrDeserSpec_frameX30
  identityKeyPairSerializeDeserSpec_frameX16 identityKeyPairSerializeDeserSpec_frameX30
  publicKeySerializeDeserSpec_frameX16 publicKeySerializeDeserSpec_frameX30
  privateKeySerializeDeserSpec_frameX16 privateKeySerializeDeserSpec_frameX30
  curvePubKeySerdeDeserSpec_frameX16 curvePubKeySerdeDeserSpec_frameX30
  StoresDropRec.dropGlueKemKeyPairSpec_frameX16 StoresDropRec.dropGlueKemKeyPairSpec_frameX30
  StoresDropRec.dropGlueKyberPreKeyRecordSpec_frameX16 StoresDropRec.dropGlueKyberPreKeyRecordSpec_frameX30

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

/-! ## 1. Local Macros, Budget Arithmetic, & Pure / Separation-Logic Helpers -/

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
    (by (try simp only [BitVec.add_assoc, BitVec.reduceAdd]); sep_frame; exact Entails.rfl) ?_)

set_option hygiene false in
local macro "step_simd_r" : tactic => `(tactic|
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd)

private theorem budget3 {a b c r0 r : Nat} (h : r0 + (a + b + c) ≤ r) :
    a ≤ r ∧ b ≤ r - a ∧ c ≤ r - a - b ∧ r0 ≤ r - a - b - c := by pm_omega

private theorem budget4 {a b c d r : Nat} (h : a + b + c + d ≤ r) :
    a ≤ r ∧ b ≤ r - a ∧ c ≤ r - a - b ∧ d ≤ r - a - b - c ∧
      r - a - b - c - d = r - (a + b + c + d) := by pm_omega

private theorem budget6 {a b c d e f r : Nat} (h : a + b + c + d + e + f ≤ r) :
    a ≤ r ∧ b ≤ r - a ∧ c ≤ r - a - b ∧ d ≤ r - a - b - c ∧
      e ≤ r - a - b - c - d ∧ f ≤ r - a - b - c - d - e ∧
      r - a - b - c - d - e - f = r - (a + b + c + d + e + f) := by pm_omega

private abbrev xeddsaSignMultipartCoinsAtom : CodeAtom :=
  rINvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB6_10PrivateKey41calculate_signature_for_multipart_messageNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom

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

private def cliRunSub0220Atom : CodeAtom := carveSubAtom cliRunAtom "__cli_run_sub" 0x0220 0x134
private theorem cliRunSub0220Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub0220Atom 0x0220 = true :=
  checkSubCodeAtom_carve cliRunAtom "__cli_run_sub" 0x0220 0x134 (by decide) (by decide) (by decide) (by decide) (by decide)
    (Nat.le_trans (by decide) cliRunAtom_bytes_ge) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel)
private def cliRunSub197cAtom : CodeAtom := carveSubAtom cliRunAtom "__cli_run_sub" 0x197c 0xf0
private theorem cliRunSub197cAtom_ok : checkSubCodeAtom cliRunAtom cliRunSub197cAtom 0x197c = true :=
  checkSubCodeAtom_carve cliRunAtom "__cli_run_sub" 0x197c 0xf0 (by decide) (by decide) (by decide) (by decide) (by decide)
    (Nat.le_trans (by decide) cliRunAtom_bytes_ge) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel)
private def cliRunSub1bdcAtom : CodeAtom := carveSubAtom cliRunAtom "__cli_run_sub" 0x1bdc 0x94
private theorem cliRunSub1bdcAtom_ok : checkSubCodeAtom cliRunAtom cliRunSub1bdcAtom 0x1bdc = true :=
  checkSubCodeAtom_carve cliRunAtom "__cli_run_sub" 0x1bdc 0x94 (by decide) (by decide) (by decide) (by decide) (by decide)
    (Nat.le_trans (by decide) cliRunAtom_bytes_ge) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel)
private def cliRunSub233cAtom : CodeAtom := carveSubAtom cliRunAtom "__cli_run_sub" 0x233c 0xb8
private theorem cliRunSub233cAtom_ok : checkSubCodeAtom cliRunAtom cliRunSub233cAtom 0x233c = true :=
  checkSubCodeAtom_carve cliRunAtom "__cli_run_sub" 0x233c 0xb8 (by decide) (by decide) (by decide) (by decide) (by decide)
    (Nat.le_trans (by decide) cliRunAtom_bytes_ge) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel)

private def stage1aPhys (nameLen : Nat) : Nat :=
  addressTextPoolPhys nameLen + dirPutStrPoolPhys 7 0 +
  ID_KP_SER_POOL_PHYS + dirPutStrPoolPhys 17 1 +
  poolAllocPhys 4 + dirPutStrPoolPhys 15 2
private def stage1aSlots (nameLen : Nat) : Nat :=
  addressTextPoolSlots6400 nameLen + dirPutStrPoolSlots6400 7 0 +
  ID_KP_SER_POOL_SLOTS6400 + dirPutStrPoolSlots6400 17 1 +
  poolAllocSlots6400 4 + dirPutStrPoolSlots6400 15 2
private def stage6Phys : Nat :=
  poolAllocPhys 1568 + poolAllocPhys 3168 + poolAllocPhys 1569 + poolAllocPhys 64
private def stage6Slots : Nat :=
  poolAllocSlots6400 1568 + poolAllocSlots6400 3168 + poolAllocSlots6400 1569 + poolAllocSlots6400 64
private def stage7Phys (lrRec : SignedPreKeyRecordStructure) : Nat :=
  kyberPreKeyNewPoolPhys 1568 3168 64 + kpkSaveLrPoolPhys lrRec 0 + pubKyberPoolPhys 26 3
private def stage7Slots (lrRec : SignedPreKeyRecordStructure) : Nat :=
  kyberPreKeyNewPoolSlots6400 1568 3168 64 + kpkSaveLrPoolSlots6400 lrRec 0 + pubKyberPoolSlots6400 26 3

private theorem hrm_to_coins {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ CoinsCodeCtx pl :=
  Entails.trans (cliAllLoadedCtx_to_mainCore h) (by unfold CliMainCoreLoadedCtx; sep_cancel)

private theorem hrm_ro_17 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_17Atom pl :=
  Entails.trans (hrm_to_main_data1 h) (by unfold CliMainDataCtxPart1; sep_cancel)

private theorem hrm_ro_49 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_49Atom pl :=
  Entails.trans (hrm_to_main_data1 h) (by unfold CliMainDataCtxPart1; sep_cancel)

private theorem ro54_bytes_eq : lanon_003f00a79e91920624d59726495b7b90_54Atom.bytes = keygenAddressFileBytes := by decide
private theorem ro17_bytes_eq : lanon_003f00a79e91920624d59726495b7b90_17Atom.bytes = idKeyPairFileBytes := by decide
private theorem ro13_bytes_eq : lanon_003f00a79e91920624d59726495b7b90_13Atom.bytes = regIdFileBytes := by decide
private theorem ro49_bytes_eq : lanon_003f00a79e91920624d59726495b7b90_49Atom.bytes = lastResortKyberDirBytes := by decide

private theorem ctx_add_ro {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : AtomSep.ObjLink.ObjDataAtom} {bs : List (BitVec 8)}
    (hro : ctx ⊢ RODataAtomLoaded atom pl) (heq : atom.bytes = bs)
    (hnorel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by decide) :
    ctx ⊢ ctx ∗ (⌜(pl.atomAddr atom.id).toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr atom.id) .discarded bs) := by
  have h := extract_ro_pts_bnd hro hnorel hlen; rw [heq] at h
  exact Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right _ h)

private theorem open_boxSlice64 {γ : GName} (p : BitVec 64) {bs : List (BitVec 8)} (hbs : bs.length = 64) :
    RustBoxSliceOwn (MallocngBlock γ) p .full bs ⊢
      ∃ₛ ptr : BitVec 64, ⌜p.toNat + 16 ≤ 2 ^ 64 ∧ 64 < 2 ^ 63 ∧ ptr ≠ 0#64 ∧ ptr.toNat + 64 ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full ptr ∗ ptsToU64 (p + 8#64) .full 64#64 ∗ ptsTo ptr .full bs ∗ MallocngBlock γ ptr 64 := by
  unfold RustBoxSliceOwn; rw [hbs]; simp only [show (64 : Nat) ≠ 0 by decide, ↓reduceIte]; exact Entails.rfl

private theorem pack_rustBoxSlice_full {γ : GName} (hdrPtr bufPtr : BitVec 64)
    (bs : List (BitVec 8)) (hlen_pos : 0 < bs.length) (hlen_lt : bs.length < 2 ^ 63)
    (hhdr_bnd : hdrPtr.toNat + 16 ≤ 2 ^ 64) (hbuf_ne : bufPtr ≠ 0#64)
    (hbuf_bnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full bufPtr ∗ ptsToU64 (hdrPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗ MallocngBlock γ bufPtr bs.length) ⊢
      RustBoxSliceOwn (MallocngBlock γ) hdrPtr .full bs := by
  unfold RustBoxSliceOwn
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hhdr_bnd, hlen_lt, hbuf_ne, hbuf_bnd⟩ ?_
  simp only [show bs.length ≠ 0 by pm_omega, ↓reduceIte]; exact Entails.rfl

private theorem keygen_frame_uninit_eq (spF : BitVec 64) :
    ptsToUninit spF 10736 =
      (ptsToUninit spF 0x28 ∗ ptsToUninit (spF + 0x28#64) 8 ∗ ptsToUninit (spF + 0x30#64) 8 ∗
       ptsToUninit (spF + 0x38#64) 0x158 ∗ ptsToUninit (spF + 0x190#64) 16 ∗
       ptsToUninit (spF + 0x1a0#64) 8 ∗ ptsToUninit (spF + 0x1a8#64) 8 ∗
       ptsToUninit (spF + 0x1b0#64) 8 ∗ ptsToUninit (spF + 0x1b8#64) 16 ∗
       ptsToUninit (spF + 0x1c8#64) 4 ∗ ptsToUninit (spF + 0x1cc#64) 0x54 ∗
       ptsToUninit (spF + 0x220#64) 64 ∗ ptsToUninit (spF + 0x260#64) 0x40 ∗
       ptsToUninit (spF + 0x2a0#64) 88 ∗ ptsToUninit (spF + 0x2f8#64) 8 ∗
       ptsToUninit (spF + 0x300#64) 32 ∗ ptsToUninit (spF + 0x320#64) 88 ∗
       ptsToUninit (spF + 0x378#64) 8 ∗ ptsToUninit (spF + 0x380#64) 56 ∗
       ptsToUninit (spF + 0x3b8#64) 32 ∗ ptsToUninit (spF + 0x3d8#64) 0xf8 ∗
       ptsToUninit (spF + 0x4d0#64) 4736 ∗ ptsToUninit (spF + 0x1750#64) 3168 ∗
       ptsToUninit (spF + 0x23b0#64) 1568 ∗ ptsToUninit (spF + 0x29d0#64) 0x20) := by
  have h1 := ptsToUninit_eq_segments
    [0x28, 8, 8, 0x158, 16, 8, 8, 8, 16, 4, 0x54, 64, 0x40, 88, 8, 32, 88, 8, 56, 32, 0xf8, 4736, 3168, 1568, 0x20]
    spF (by decide)
  simpa only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using h1

private theorem coinsDrawU32_eq_keygenRegId (tape : List (BitVec 8)) :
    (coinsDrawU32 (tape.drop 32)).1 = keygenRegId tape := by
  dsimp only [coinsDrawU32, keygenRegId, le32Val]; rw [coinsDraw_eq_tapeSliceVec tape 32 4]
  dsimp only [tapeSliceVec, toByteVec, List.Vector.toList, Arm64.word32OfBytesLE]
  have hget : ∀ k < 4, ((List.range 4).map fun i => ((tape.drop 32).take 4).getD i 0#8).getD k 0#8 =
      ((tape.drop 32).take 4).getD k 0#8 := fun k hk => by simp [List.getD_eq_getElem?_getD, hk]
  simp only [hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), hget 3 (by decide)]
  generalize ((tape.drop 32).take 4).getD 0 0#8 = b0; generalize ((tape.drop 32).take 4).getD 1 0#8 = b1
  generalize ((tape.drop 32).take 4).getD 2 0#8 = b2; generalize ((tape.drop 32).take 4).getD 3 0#8 = b3
  have hge : ∀ (b : BitVec 8) (k : Nat), 8 ≤ k → b.getLsbD k = false := fun b k hk => by
    have hlt : b.toNat < 2 ^ k := Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hk)
    simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
  ext i hi; simp only [BitVec.getElem_append, BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.zeroExtend, BitVec.getElem_setWidth]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by pm_omega, show i < 24 by pm_omega]
  · by_cases h16 : i < 16
    · rw [hge b0 i (by pm_omega)]; simp [h8, h16, show i - 8 < 8 by pm_omega, show i < 24 by pm_omega]
    · by_cases h24 : i < 24
      · rw [hge b0 i (by pm_omega), hge b1 (i - 8) (by pm_omega)]; simp [h8, h16, h24, show ¬ i - 8 < 8 by pm_omega, show i - 8 - 8 = i - 16 by pm_omega, show i - 16 < 8 by pm_omega]
      · rw [hge b0 i (by pm_omega), hge b1 (i - 8) (by pm_omega), hge b2 (i - 16) (by pm_omega)]
        simp [h8, h16, h24, show ¬ i - 8 < 8 by pm_omega, show ¬ i - 8 - 8 < 8 by pm_omega, show i - 8 - 8 - 8 = i - 24 by pm_omega]; rfl

private theorem idKpSer_len_ne_zero (pk : PublicKey) (sk : PrivateKey) :
    (IdentityKeyPairStructure.encode ⟨pk.serialize, sk.bytes.toList⟩).length ≠ 0 := by
  have hpk : pk.serialize ≠ [] := fun h => by have := congrArg List.length h; simp [PublicKey.serialize] at this
  have hsk : sk.bytes.toList ≠ [] := fun h => by have := congrArg List.length h; simp at this
  unfold IdentityKeyPairStructure.encode CryptoVerification.RecordCodecs.encodeProto3BytesField
  simp [hpk, hsk, CryptoVerification.LibsignalProtoCodec.encodeBytesField]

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

private theorem lrRec_encode_len_of_tape (idSk : PrivateKey) (tape : List (BitVec 8)) :
    (SignedPreKeyRecordStructure.encode (keygenKyberRecord idSk tape 1#32 132 388)).length = 4812 := by
  have hbf : ∀ (tag : Nat) (bs : List (BitVec 8)) (n : Nat), bs.length = n → 0 < n →
      (CryptoVerification.RecordCodecs.encodeProto3BytesField tag bs).length =
        (CryptoVerification.LibsignalProtoCodec.encodeKey tag .lengthDelimited).length +
        (CryptoVerification.LibsignalProtoCodec.encodeVarint (BitVec.ofNat 64 n)).length + n := by
    intro tag bs n hn hpos
    have hne : bs ≠ [] := fun h => by simp [h] at hn; pm_omega
    unfold CryptoVerification.RecordCodecs.encodeProto3BytesField CryptoVerification.LibsignalProtoCodec.encodeBytesField
    simp [hne, hn, Nat.add_assoc]
  have hkp_eq := keygenKyberPair_eq tape 132
  have hkp_lens := kyber1024KeyPair_lengths (stride4Bytes64 tape 132).toList
  rcases hkp : keygenKyberPair tape 132 with ⟨lrEk, lrDk⟩
  rw [hkp] at hkp_eq; rw [← hkp_eq] at hkp_lens
  dsimp only [keygenKyberRecord]; rw [hkp]
  unfold SignedPreKeyRecordStructure.encode
  simp only [List.length_append,
    show (CryptoVerification.RecordCodecs.encodeProto3Uint32Field 1 1#32).length = 2 by decide,
    show (CryptoVerification.RecordCodecs.encodeProto3Fixed64Field 5 0#64).length = 0 by decide,
    hbf 2 (8#8 :: lrEk) 1569 (by simp [hkp_lens.1]) (by decide),
    hbf 3 (8#8 :: lrDk) 3169 (by simp [hkp_lens.2]) (by decide),
    hbf 4 (realXeddsaSignVec idSk.bytes (8#8 :: lrEk) (tapeSliceVec tape 388 64)).toList 64
      (List.Vector.toList_length _) (by decide)]
  decide

private theorem poolAllocPhys_le (req : Nat) : poolAllocPhys req ≤ 2 * req + 24576 := by
  unfold poolAllocPhys; split_ifs <;> pm_omega

private theorem poolAllocSlots6400_le (req : Nat) : poolAllocSlots6400 req ≤ 25600 := by
  unfold poolAllocSlots6400; repeat (first | split | pm_omega)

private theorem stage1aPhys_le {len : Nat} (hlen : len ≤ 8180) : stage1aPhys len ≤ 200000 := by
  unfold stage1aPhys addressTextPoolPhys
  have h1 := poolAllocPhys_le len; have h2 := poolAllocPhys_le (Nat.max 8 (2 * len))
  have hmax : Nat.max 8 (2 * len) ≤ 16360 := Nat.max_le.mpr ⟨by pm_omega, by pm_omega⟩
  rw [show LibsignalBinary.Proofs.Cli.KeygenPoolDefs.DECIMAL_POOL_PHYS = 1024 from rfl,
      show dirPutStrPoolPhys 7 0 = 25344 by decide, show dirPutStrPoolPhys 17 1 = 25344 by decide,
      show dirPutStrPoolPhys 15 2 = 25344 by decide, show ID_KP_SER_POOL_PHYS = 2048 from rfl,
      show poolAllocPhys 4 = 384 by decide]; pm_omega

private theorem stage1aSlots_le (len : Nat) : stage1aSlots len ≤ 200000 := by
  unfold stage1aSlots addressTextPoolSlots6400
  have h1 := poolAllocSlots6400_le len; have h2 := poolAllocSlots6400_le (Nat.max 8 (2 * len))
  rw [show LibsignalBinary.Proofs.Cli.KeygenPoolDefs.DECIMAL_POOL_SLOTS6400 = 1024 from rfl,
      show dirPutStrPoolSlots6400 7 0 = 25975 by decide, show dirPutStrPoolSlots6400 17 1 = 25975 by decide,
      show dirPutStrPoolSlots6400 15 2 = 25975 by decide, show ID_KP_SER_POOL_SLOTS6400 = 2048 from rfl,
      show poolAllocSlots6400 4 = 375 by decide]; pm_omega

private theorem stage6Phys_le : stage6Phys ≤ 200000 := by decide
private theorem stage6Slots_le : stage6Slots ≤ 200000 := by decide

private theorem stage7Phys_le (idSk : PrivateKey) (tape : List (BitVec 8)) :
    stage7Phys (keygenKyberRecord idSk tape 1#32 132 388) ≤ 500000 := by
  unfold stage7Phys kpkSaveLrPoolPhys LibsignalBinary.Proofs.Cli.MainRunKeygenBase.spkEncodeToVecPoolPhys
  rw [lrRec_encode_len_of_tape]; decide

private theorem stage7Slots_le (idSk : PrivateKey) (tape : List (BitVec 8)) :
    stage7Slots (keygenKyberRecord idSk tape 1#32 132 388) ≤ 500000 := by
  unfold stage7Slots kpkSaveLrPoolSlots6400 LibsignalBinary.Proofs.Cli.MainRunKeygenBase.spkEncodeToVecPoolSlots6400
  rw [lrRec_encode_len_of_tape]; decide

/-! ## 2. Private Prelude Stages (`0x0220`, `0x197c`, `0x1bdc`, `0x14c8..0x1bdc`) -/

section PreludeStages

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
variable (deps : KeygenRunDeps onExit pl ctx γ)
variable (rb0 rb : MachineRegs) (spF fp sretPtr storesPtr nextPtr : BitVec 64)
variable (dqTape : Dfrac) (tape : List (BitVec 8))
variable (gid0 ma0 m0 paFloor saFloor remPhys remSlots remCap : Nat)
variable (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
variable (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)

include deps rb0 rb spF fp sretPtr storesPtr nextPtr dqTape tape gid0 ma0 m0 paFloor saFloor remPhys remSlots remCap hpl hctx hsp_al hsp_bnd

private theorem run_prelude_0220_at
    (callPtr : BitVec 64) (meName : List (BitVec 8)) (meDev : BitVec 8) (n : Nat)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hname : meName.length ≤ 8180)
    (hphys : stage1aPhys meName.length ≤ remPhys) (hslots : stage1aSlots meName.length ≤ remSlots)
    (hstack : 16384 ≤ remCap)
    (hsp : rb.sp = spF) (hfp : rb.x29 = fp) (hx19 : rb.x19 = storesPtr)
    (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = 0xffffffffffffffff#64)
    (hx25 : rb.x25 = callPtr) (hx27 : rb.x27 = spF + 0x1750#64) (hsimd : RunSimdSaved rb0 rb) :
    let idKp := keygenCurveKeyPair tape 0; let regId := keygenRegId tape
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0220#64) (pl.atomAddr cliRunAtom.id + 0x0354#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        CliCallOwn (MallocngBlock γ) callPtr .full (.keygen meName meDev (BitVec.ofNat 32 n)) ∗
        DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full [] ∗
        ptsToUninit (spF + 0x1c8#64) 4 ∗ ptsToUninit (spF + 0x220#64) 64 ∗
        ptsToUninit (spF + 0x4d0#64) 64 ∗ ptsToUninit (spF + 0x1750#64) 32 ∗
        CoinsState pl dqTape nextPtr tape ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
      (∃ₛ (rb1 : MachineRegs) (cap23 : Nat) (ptr23 : BitVec 64),
        ⌜rb1.sp = spF ∧ rb1.x29 = fp ∧ rb1.x19 = storesPtr ∧ rb1.x20 = sretPtr ∧ rb1.x21 = 0xffffffffffffffff#64 ∧
          rb1.x23 = BitVec.ofNat 64 cap23 ∧ rb1.x24 = ptr23 ∧ rb1.x26.truncate 32 = regId ∧
          rb1.x27 = spF + 0x1750#64 ∧ rb1.x28 = rb.x28 ∧ cap23 < 2 ^ 63 ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗ ptsToUninit callPtr 56 ∗
        (if cap23 = 0 then emp else ⌜ptr23 ≠ 0#64⌝ ∗ ptsToUninit ptr23 cap23 ∗ MallocngBlock γ ptr23 cap23) ∗
        DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full
          [(keygenAddressFileBytes, addressTextBytes meName meDev),
           (idKeyPairFileBytes, IdentityKeyPairStructure.encode ⟨idKp.publicKey.serialize, idKp.privateKey.bytes.toList⟩),
           (regIdFileBytes, le32 regId)] ∗
        ptsToU32 (spF + 0x1c8#64) .full (BitVec.ofNat 32 n) ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        ptsToUninit (spF + 0x4d0#64) 64 ∗ ptsToUninit (spF + 0x1750#64) 32 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 36 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 36 tape.length)) (tape.drop 36) ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - stage1aPhys meName.length) (remSlots - stage1aSlots meName.length)) := by
  dsimp only; unfold ReachesAt
  have hcoins := hrm_to_coins hctx
  obtain ⟨hp1_le, hp2_le, hp3_le, hp4_le, hp5_le, hp6_le, hp_end⟩ := budget6 hphys
  obtain ⟨hs1_le, hs2_le, hs3_le, hs4_le, hs5_le, hs6_le, hs_end⟩ := budget6 hslots
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub0220Atom.id) (startOff := 0x0220) hpl.hrm.no_veneers
  have v20 := hnv cliRunSub0220Atom.id 0x20; have v5c := hnv cliRunSub0220Atom.id 0x5c
  have v78 := hnv cliRunSub0220Atom.id 0x78; have v98 := hnv cliRunSub0220Atom.id 0x98
  have va8 := hnv cliRunSub0220Atom.id 0xa8; have vc0 := hnv cliRunSub0220Atom.id 0xc0
  have vc8 := hnv cliRunSub0220Atom.id 0xc8; have vec := hnv cliRunSub0220Atom.id 0xec
  have vf0 := hnv cliRunSub0220Atom.id 0xf0; have vfc := hnv cliRunSub0220Atom.id 0xfc
  have v130 := hnv cliRunSub0220Atom.id 0x130
  have hro54_ne : (shiftAtomPl pl cliRunAtom.id cliRunSub0220Atom.id 0x0220).atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_54AtomId = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id :=
    shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub0220Atom.id lanon_003f00a79e91920624d59726495b7b90_54Atom.id 0x0220 (by decide)
  have hro17_ne : (shiftAtomPl pl cliRunAtom.id cliRunSub0220Atom.id 0x0220).atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_17AtomId = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_17Atom.id :=
    shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub0220Atom.id lanon_003f00a79e91920624d59726495b7b90_17Atom.id 0x0220 (by decide)
  have hro13_ne : (shiftAtomPl pl cliRunAtom.id cliRunSub0220Atom.id 0x0220).atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_13AtomId = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id :=
    shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub0220Atom.id lanon_003f00a79e91920624d59726495b7b90_13Atom.id 0x0220 (by decide)
  sep_rw [ctx_add_ro (hrm_ro_54 hctx) ro54_bytes_eq]; sym_open_inv as ⟨hro54_bnd⟩
  sep_rw [ctx_add_ro (hrm_ro_17 hctx) ro17_bytes_eq]; sym_open_inv as ⟨hro17_bnd⟩
  sep_rw [ctx_add_ro (hrm_ro_13 hctx) ro13_bytes_eq]; sym_open_inv as ⟨hro13_bnd⟩
  dsimp only [CliCallOwn, CliAddressOwn]; sym_open_inv as ⟨tail12, pad7, hcall56, htail12, haddr32, hpad7⟩
  sep_rw [(by unfold RustVecU8Own; simp only [↓reduceIte]; exact Entails.rfl :
    RustVecU8Own (MallocngBlock γ) (callPtr + 8#64) .full meName ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64, ⌜(callPtr + 8#64).toNat + 24 ≤ 2 ^ 64 ∧ meName.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 (callPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 ((callPtr + 8#64) + 8#64) .full bufPtr ∗ ptsToU64 ((callPtr + 8#64) + 16#64) .full (BitVec.ofNat 64 meName.length) ∗
        (if cap = 0 then emp else ptsTo bufPtr .full meName ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 meName.length) (cap - meName.length) ∗ MallocngBlock γ bufPtr cap))]
  sym_open_inv as ⟨cap23, ptr23, hvec24, hme_le, hcap23_63, hptr23_ne, hptr23_bnd⟩
  have hrb : rb = { rb with sp := spF, x29 := fp, x19 := storesPtr, x20 := sretPtr, x21 := 0xffffffffffffffff#64, x25 := callPtr, x27 := spF + 0x1750#64 } := by
    cases rb; dsimp only at hsp hfp hx19 hx20 hx21 hx25 hx27; rw [hsp, hfp, hx19, hx20, hx21, hx25, hx27]
  rw [hrb]
  have hpair_call := ptsToU64_pair_eq (callPtr + 8#64) (BitVec.ofNat 64 cap23) ptr23; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpair_call
  split_u spF + 0x4d0#64, [16, 16, 16, 16]; sep_rw [Entails.of_eq hpair_call]
  refine reaches_enter_cliRunSub cliRunSub0220Atom 0x0220 0x00 cliRunSub0220Atom_ok rfl (by sep_frame; exact Entails.rfl) ?_
  -- 1. `ldp x23, x24`, `ldr w22`, zero `[sp+0x4d0..0x4f0)`, `Coins::fill_bytes(32)`
  sym_steps to 0x20
  forget_p spF + 0x4d0#64, 16, rfl; forget_p spF + 0x4e0#64, 16, rfl; merge_u spF + 0x4d0#64, 16, 16
  have h4d0_32 : (spF + 0x4d0#64).toNat + 32 ≤ 2 ^ 64 := by fast_bv
  have h1750_32 : (spF + 0x1750#64).toNat + 32 ≤ 2 ^ 64 := by fast_bv
  sym_call (liftRunSymOk cliRunSub0220Atom 0x0220 (ratchet_coins_fill_bytes_uninit_sym_ok (onExit := onExit) dqTape (spF + 0x4d0#64) nextPtr 32 tape hpl.coins hcoins))
  step_simd_r
  -- 2. Clamp 32 B, copy to `sp + 0x1750`, `derive_public_key_bytes`, `StaticSecret::drop`, pack `IdentityKeyPairAt`
  let raw0 := (coinsDraw tape 32).1
  have hraw0_32 : raw0.length = 32 := coinsDraw_fst_length tape 32
  have hraw0_sub : (⟨raw0, hraw0_32⟩ : List.Vector (BitVec 8) 32) = tapeSliceVec tape 0 32 :=
    Subtype.ext (show raw0 = (tapeSliceVec tape 0 32).toList from coinsDraw_eq_tapeSliceVec tape 0 32)
  let cl0Vec := clampScalar (tapeSliceVec tape 0 32); let cl0 := cl0Vec.toList
  have hcl0_32 : cl0.length = 32 := cl0Vec.2
  rcases clamp_split32 hraw0_32 with ⟨b0, mid30, b31, hmid30, hraw_sp, hcl_sp⟩; rw [hraw0_sub] at hcl_sp
  sep_rw [(by rw [hraw_sp, ptsTo_split_1_30_1 _ b0 mid30 b31 hmid30]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl :
    ptsTo (spF + 0x4d0#64) .full raw0 ⊢ ptsToU8 (spF + 0x4d0#64) .full b0 ∗ ptsTo (spF + 0x4d1#64) .full mid30 ∗ ptsToU8 (spF + 0x4ef#64) .full b31)]
  sym_steps to 0x4c; rw [clamp_bfxil_u8 b31, clamp_and_f8_u8 b0]
  sep_rw [(by dsimp only [cl0, cl0Vec]; rw [hcl_sp, ptsTo_split_1_30_1 _ _ mid30 _ hmid30]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl :
    (ptsToU8 (spF + 0x4d0#64) .full (b0 &&& 0xf8#8) ∗ ptsTo (spF + 0x4d1#64) .full mid30 ∗ ptsToU8 (spF + 0x4ef#64) .full ((b31 &&& 0x7f#8) ||| 0x40#8)) ⊢ ptsTo (spF + 0x4d0#64) .full cl0)]
  have h4d0_cl := ptsTo_32_split_u128 (spF + 0x4d0#64) .full hcl0_32; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h4d0_cl
  have h1750_cl := ptsTo_32_split_u128 (spF + 0x1750#64) .full hcl0_32; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1750_cl
  sep_rw [Entails.of_eq h4d0_cl]; split_u spF + 0x1750#64, [16, 16]
  sym_steps to 0x5c; sep_rw [Entails.of_eq h1750_cl.symm]
  forget_p spF + 0x4d0#64, 16, rfl; forget_p spF + 0x4e0#64, 16, rfl; merge_u spF + 0x4d0#64, 16, 16
  sym_call (liftRunSymOk cliRunSub0220Atom 0x0220 (deps.crypto.derive_public_key_bytes_ok (spF + 0x4d0#64) (spF + 0x1750#64) .full cl0))
  step_simd_r; sep_rw [Entails.of_eq h1750_cl]; sym_steps to 0x78; sep_rw [Entails.of_eq h1750_cl.symm]
  sym_call (liftRunSymOk cliRunSub0220Atom 0x0220 (deps.crypto.static_secret_drop_ok (spF + 0x1750#64) cl0))
  step_simd_r
  have hpub0_eq : x25519Pubkey cl0 = (keygenCurveKeyPair tape 0).publicKey.bytes.toList := keygenCurveKeyPair_pub_eq tape 0
  have hpub0_32 : (x25519Pubkey cl0).length = 32 := by rw [hpub0_eq]; exact (keygenCurveKeyPair tape 0).publicKey.bytes.2
  have hpub_sp := ptsTo_32_split_u128 (spF + 0x4d0#64) .full hpub0_32; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpub_sp
  sep_rw [Entails.of_eq hpub_sp]; split_u spF + 0x220#64, [32, 32]
  sym_steps to 0x98; rw [leBytes128_pair_of_len32 hpub0_32, leBytes128_pair_of_len32 hcl0_32]
  sep_rw [(by dsimp only [cl0, cl0Vec]; rw [hpub0_eq, keygenCurveKeyPair_priv_eq tape 0]
              unfold IdentityKeyPairAt IdentityKeyAt PublicKeyAt PrivateKeyAt; simp only [BitVec.add_assoc, BitVec.reduceAdd]
              exact pure_sepConj_intro_left (by fast_bv) (sepConj_mono (pure_sepConj_intro_left (by fast_bv) Entails.rfl) (pure_sepConj_intro_left (by fast_bv) Entails.rfl)) :
    (ptsTo (spF + 0x220#64) .full (x25519Pubkey cl0) ∗ ptsTo (spF + 0x240#64) .full cl0) ⊢
      IdentityKeyPairAt (spF + 0x220#64) .full ⟨(keygenCurveKeyPair tape 0).publicKey⟩ (keygenCurveKeyPair tape 0).privateKey)]
  forget_p spF + 0x4d0#64, 16, rfl; forget_p spF + 0x4e0#64, 16, rfl
  forget_p spF + 0x4f0#64, 16, rfl; forget_p spF + 0x500#64, 16, rfl
  merge_u spF + 0x4d0#64, 16, 16; merge_u spF + 0x4d0#64, 32, 16; merge_u spF + 0x4d0#64, 48, 16
  -- 3. `Coins::next_u32`, `address_text` via `Qp.half` borrow, reclaim `callPtr`, `Dir::put("address")`
  rw [Nat.min_comm tape.length 32, show tape.drop (Nat.min 32 tape.length) = tape.drop 32 by
    simp only [Nat.min_def]; split_ifs with h
    · rfl
    · rw [List.drop_of_length_le (Nat.le_refl _), List.drop_of_length_le (Nat.le_of_not_ge h)]]
  sym_call (liftRunSymOk cliRunSub0220Atom 0x0220 (ratchet_coins_next_u32_sym_ok (onExit := onExit) dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 32 tape.length)) (tape.drop 32) hpl.coins hcoins))
  step_simd_r; sym_open_inv as ⟨hx0_reg⟩; rw [hx0_reg]
  refine reaches_coins_merge pl nextPtr dqTape tape 32 4 36 (by decide) (by decide) (by sep_frame; exact Entails.rfl) ?_
  split_u spF + 0x4d0#64, [24, 40]; sep_rw [Entails.of_eq hpair_call.symm]
  sep_rw [(by have hsplit_tail : (if cap23 = 0 then emp else ptsTo ptr23 .full meName ∗ ptsToUninit (ptr23 + BitVec.ofNat 64 meName.length) (cap23 - meName.length) ∗ MallocngBlock γ ptr23 cap23) ⊢
                  ptsTo ptr23 .full meName ∗ VecU8Tail (MallocngBlock γ) cap23 ptr23 .full meName := by
                unfold VecU8Tail; by_cases hc0 : cap23 = 0
                · subst hc0; have hnil : meName = [] := List.eq_nil_of_length_eq_zero (by pm_omega); subst hnil; simp [AtomSep.ptsTo_nil]; exact Entails.rfl
                · simp only [hc0, ↓reduceIte]; sep_cancel
              have hbv := rustVecU8_borrow_half (MallocngBlock γ) (hdrPtr := callPtr + 8#64) (bufPtr := ptr23) (cap := cap23) (bs := meName) hvec24 hme_le hcap23_63 hptr23_ne hptr23_bnd
              simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbv
              sep_rw [hsplit_tail]; sep_rw [hbv]; dsimp only [ptsToU8]; rw [ptsTo_half_split (callPtr + 32#64) [meDev]]
              unfold CliAddressRef; simp only [BitVec.add_assoc, BitVec.reduceAdd]
              exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left haddr32 Entails.rfl)) :
    (ptsToU64 (callPtr + 8#64) .full (BitVec.ofNat 64 cap23) ∗ ptsToU64 (callPtr + 16#64) .full ptr23 ∗ ptsToU64 (callPtr + 24#64) .full (BitVec.ofNat 64 meName.length) ∗
      (if cap23 = 0 then emp else ptsTo ptr23 .full meName ∗ ptsToUninit (ptr23 + BitVec.ofNat 64 meName.length) (cap23 - meName.length) ∗ MallocngBlock γ ptr23 cap23) ∗
      ptsToU8 (callPtr + 32#64) .full meDev) ⊢
      CliAddressRef (MallocngBlock γ) (callPtr + 8#64) (.own Qp.half) meName meDev ∗ VecHalfWitness (MallocngBlock γ) (callPtr + 8#64) cap23 ptr23 meName ∗ ptsToU8 (callPtr + 32#64) (.own Qp.half) meDev)]
  sym_steps to 0xa8
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (coinsDrawU32 (tape.drop 32)).1)) = (keygenRegId tape).zeroExtend 64 by
    rw [coinsDrawU32_eq_keygenRegId tape]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]]
  have h4d0_24 : (spF + 0x4d0#64).toNat + 24 ≤ 2 ^ 64 := by fast_bv
  sym_call (liftRunAtomOk cliRunSub0220Atom 0x0220 (deps.pool.address_text_ok (spF + 0x4d0#64) (callPtr + 8#64) (.own Qp.half) meName meDev gid0 ma0 m0 paFloor saFloor remPhys remSlots))
  step_simd_r
  sep_rw [(by unfold CliAddressRef; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact pure_sepConj_elim_left fun _ => Entails.rfl :
    CliAddressRef (MallocngBlock γ) (callPtr + 8#64) (.own Qp.half) meName meDev ⊢ RustVecU8Own (MallocngBlock γ) (callPtr + 8#64) (.own Qp.half) meName ∗ ptsToU8 (callPtr + 32#64) (.own Qp.half) meDev)]
  refine reaches_vec_unborrow_raw (MallocngBlock γ) (callPtr + 8#64) cap23 ptr23 meName (by sep_frame; exact Entails.rfl) ?_
  sep_rw [(by dsimp only [ptsToU8]; rw [← ptsTo_half_split]; exact Entails.rfl : (ptsToU8 (callPtr + 32#64) (.own Qp.half) meDev ∗ ptsToU8 (callPtr + 32#64) (.own Qp.half) meDev) ⊢ ptsTo (callPtr + 32#64) .full [meDev])]
  forget_u64 callPtr, speTagBaseWord; forget_p callPtr + 32#64, 1, rfl; forget_p callPtr + 33#64, 7, hpad7
  refine reaches_forget_u32 (callPtr + 40#64) (BitVec.ofNat 32 n) (by sep_frame; exact Entails.rfl) ?_
  forget_p callPtr + 44#64, 12, htail12
  merge_u callPtr, 8, 24; merge_u callPtr, 32, 1; merge_u callPtr, 33, 7; merge_u callPtr, 40, 4; merge_u callPtr, 44, 12
  sym_steps to 0xc0; rw [hro54_ne]
  sym_call (liftRunAtomOk cliRunSub0220Atom 0x0220
    (deps.pool.dir_put_str_ok storesPtr 1#64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id)
      (spF + 0x4d0#64) 0 .discarded [] keygenAddressFileBytes (addressTextBytes meName meDev) gid0 ma0 m0 paFloor saFloor
      (remPhys - addressTextPoolPhys meName.length) (remSlots - addressTextPoolSlots6400 meName.length)))
  step_simd_r
  -- 4. `IdentityKeyPair::serialize` -> `Dir::put("identity-key-pair")`, `alloc(4)` -> `Dir::put("registration-id")`
  sym_steps to 0xc8
  let rp2 := remPhys - addressTextPoolPhys meName.length - dirPutStrPoolPhys 7 0
  let rs2 := remSlots - addressTextPoolSlots6400 meName.length - dirPutStrPoolSlots6400 7 0
  sym_call (liftRunSymOk cliRunSub0220Atom 0x0220
    (deps.proto.identity_key_pair_serialize_ok (spF + 0x220#64) .full ⟨(keygenCurveKeyPair tape 0).publicKey⟩ (keygenCurveKeyPair tape 0).privateKey gid0 ma0 m0 paFloor saFloor rp2 rs2))
  step_simd_r
  let idKpSer := IdentityKeyPairStructure.encode ⟨(keygenCurveKeyPair tape 0).publicKey.serialize, (keygenCurveKeyPair tape 0).privateKey.bytes.toList⟩
  have hidKpSer_ne : idKpSer.length ≠ 0 := idKpSer_len_ne_zero (keygenCurveKeyPair tape 0).publicKey (keygenCurveKeyPair tape 0).privateKey
  dsimp only [LibsignalBinary.Proofs.Protocol.CoreCurve.BoxSliceRegsOwn, IdentityKey.publicKey]
  sym_open_inv as ⟨hid_63, hid_ptr_ne, hid_ptr_bnd, hid_len⟩
  dsimp only [idKpSer] at hidKpSer_ne; simp only [hidKpSer_ne, ↓reduceIte]
  split_u spF + 0x4d0#64, [8, 8, 8]; sym_steps to 0xec; rw [hro17_ne, hid_len]
  have hpack_idvec := pack_rustVecU8_exact (γ := γ) (spF + 0x4d0#64) _ idKpSer h4d0_24 hidKpSer_ne hid_63 hid_ptr_ne hid_ptr_bnd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_idvec; sep_rw [hpack_idvec]
  let rp3 := rp2 - ID_KP_SER_POOL_PHYS; let rs3 := rs2 - ID_KP_SER_POOL_SLOTS6400
  rw [show dirUpsert [] keygenAddressFileBytes (addressTextBytes meName meDev) = [(keygenAddressFileBytes, addressTextBytes meName meDev)] from rfl]
  sym_call (liftRunAtomOk cliRunSub0220Atom 0x0220
    (deps.pool.dir_put_str_ok storesPtr 1#64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_17Atom.id)
      (spF + 0x4d0#64) 0 .discarded [(keygenAddressFileBytes, addressTextBytes meName meDev)] idKeyPairFileBytes idKpSer gid0 ma0 m0 paFloor saFloor rp3 rs3))
  step_simd_r
  sym_call (liftRunSymOk cliRunSub0220Atom 0x0220 (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.hrm.runtime hrt))
  step_simd_r; sym_steps to 0xfc
  let rp4 := rp3 - dirPutStrPoolPhys 17 1; let rs4 := rs3 - dirPutStrPoolSlots6400 17 1
  have h4_le : 1 ≤ (4 : Nat) ∧ (4 : Nat) ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧ (1 : Nat) ≤ 16 ∧ (1 : Nat) ≤ (4 : Nat) := by decide
  sym_call (liftRunSymOk cliRunSub0220Atom 0x0220 (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 4 rp4 rs4))
  step_simd_r; sym_bind_regs rBuf4; sym_open_inv as ⟨hbuf4_ne, _, _, hbuf4_bnd⟩
  split_u spF + 0x4d0#64, [8, 8, 8]; sym_branch hoom4; · exfalso; exact hbuf4_ne (beq_iff_eq.mp hoom4)
  sym_steps to 0x130; rw [hro13_ne]; try rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 4#64) = 4#64 by decide]
  sep_rw [(by have h4 := pack_rustVecU8_exact (γ := γ) (spF + 0x4d0#64) rBuf4.x0 (le32 (keygenRegId tape)) h4d0_24 (by simp [le32]) (by simp [le32]) hbuf4_ne (by dsimp only [rBuf4] at hbuf4_bnd ⊢; simpa [le32] using hbuf4_bnd)
              simp only [BitVec.add_assoc, BitVec.reduceAdd, show (le32 (keygenRegId tape)).length = 4 from rfl] at h4; dsimp only [rBuf4] at h4; exact h4 :
    (ptsToU64 (spF + 0x4d0#64) .full 4#64 ∗ ptsToU64 (spF + 0x4d8#64) .full rBuf4.x0 ∗ ptsToU64 (spF + 0x4e0#64) .full 4#64 ∗ ptsTo rBuf4.x0 .full (Arm64.leBytes32 (keygenRegId tape)) ∗ MallocngBlock γ rBuf4.x0 4) ⊢
      RustVecU8Own (MallocngBlock γ) (spF + 0x4d0#64) .full (le32 (keygenRegId tape)))]
  let rp5 := rp4 - poolAllocPhys 4; let rs5 := rs4 - poolAllocSlots6400 4
  rw [show dirUpsert [(keygenAddressFileBytes, addressTextBytes meName meDev)] idKeyPairFileBytes idKpSer =
      [(keygenAddressFileBytes, addressTextBytes meName meDev), (idKeyPairFileBytes, idKpSer)] by simp [dirUpsert, keygenAddressFileBytes, idKeyPairFileBytes]]
  sym_call (liftRunAtomOk cliRunSub0220Atom 0x0220
    (deps.pool.dir_put_str_ok storesPtr 1#64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id)
      (spF + 0x4d0#64) 0 .discarded [(keygenAddressFileBytes, addressTextBytes meName meDev), (idKeyPairFileBytes, idKpSer)]
      regIdFileBytes (le32 (keygenRegId tape)) gid0 ma0 m0 paFloor saFloor rp5 rs5))
  step_simd_r; merge_u spF + 0x4d0#64, 24, 40
  refine reaches_drop_ro (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id) .discarded keygenAddressFileBytes) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_drop_ro (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_17Atom.id) .discarded idKeyPairFileBytes) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_drop_ro (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) .discarded regIdFileBytes) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_exit_cliRunSub cliRunSub0220Atom 0x0220 0x134 0x0354#64 rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
  refine Entails.trans ?_ (sepExists_intro _ cap23); refine Entails.trans ?_ (sepExists_intro _ ptr23)
  rw [show dirUpsert [(keygenAddressFileBytes, addressTextBytes meName meDev), (idKeyPairFileBytes, idKpSer)] regIdFileBytes (le32 (keygenRegId tape)) =
        [(keygenAddressFileBytes, addressTextBytes meName meDev), (idKeyPairFileBytes, idKpSer), (regIdFileBytes, le32 (keygenRegId tape))] by
        simp [dirUpsert, keygenAddressFileBytes, idKeyPairFileBytes, regIdFileBytes],
      show rp5 - dirPutStrPoolPhys regIdFileBytes.length 2 = remPhys - stage1aPhys meName.length from hp_end,
      show rs5 - dirPutStrPoolSlots6400 regIdFileBytes.length 2 = remSlots - stage1aSlots meName.length from hs_end]
  refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by dsimp only [rb1]; fast_bv, rfl, rfl, hcap23_63, hsimd⟩ ?_
  dsimp only [ptsToU32, RawHeapBuf, idKpSer]; sep_cancel

private theorem run_prelude_197c_at
    (spkSigCopy1 : BitVec 64)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hntt : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    (hphys : stage6Phys ≤ remPhys) (hslots : stage6Slots ≤ remSlots) (hstack : 65536 ≤ remCap)
    (hsp : rb.sp = spF) (hfp : rb.x29 = fp) (hx19 : rb.x19 = storesPtr)
    (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = 0xffffffffffffffff#64)
    (hx0 : rb.x0 = spF + 0x1750#64) (hx8 : rb.x8 = spF + 0x4d0#64) (hsimd : RunSimdSaved rb0 rb) :
    let idKp := keygenCurveKeyPair tape 0; let (lrEk, lrDk) := keygenKyberPair tape 132
    let lrRec := keygenKyberRecord idKp.privateKey tape 1#32 132 388
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x197c#64) (pl.atomAddr cliRunAtom.id + 0x1bdc#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToU64 (spF + 0x1a0#64) .full spkSigCopy1 ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        ptsToUninit (spF + 0x300#64) 32 ∗ ptsToUninit (spF + 0x4d0#64) 4736 ∗
        ptsTo (spF + 0x1750#64) .full (stride4Bytes64 tape 132).toList ∗
        ptsToUninit (spF + 0x1790#64) 3104 ∗ ptsToUninit (spF + 0x23b0#64) 1568 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 388 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 388 tape.length)) (tape.drop 388) ∗
        Sha512HwStorageInv pl ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
      (∃ₛ (rb1 : MachineRegs) (msgPtr : BitVec 64),
        ⌜rb1.sp = spF ∧ rb1.x29 = fp ∧ rb1.x19 = storesPtr ∧ rb1.x20 = sretPtr ∧ rb1.x21 = 0xffffffffffffffff#64 ∧
          rb1.x22 = msgPtr ∧ rb1.x23 = rb.x23 ∧ rb1.x28 = rb.x28 ∧ msgPtr ≠ 0#64 ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x1a0#64) 8 ∗ IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        KemKeyPairOwn (MallocngBlock γ) (spF + 0x300#64) .full lrEk lrDk ∗
        ptsToUninit (spF + 0x4d0#64) 8 ∗ RustBoxSliceOwn (MallocngBlock γ) (spF + 0x4d8#64) .full lrRec.signature ∗
        ptsToUninit (spF + 0x4e8#64) 4712 ∗ ptsToUninit (spF + 0x1750#64) 3168 ∗ ptsToUninit (spF + 0x23b0#64) 1568 ∗
        ptsToUninit msgPtr 1569 ∗ MallocngBlock γ msgPtr 1569 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff 0) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff 0) tape.length)) (tape.drop (keygenCoinsOff 0)) ∗
        Sha512HwStorageInv pl ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - stage6Phys) (remSlots - stage6Slots)) := by
  dsimp only; unfold ReachesAt
  obtain ⟨hp1, hp2, hp3, hp4, hp_end⟩ := budget4 hphys
  obtain ⟨hs1, hs2, hs3, hs4, hs_end⟩ := budget4 hslots
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub197cAtom.id) (startOff := 0x197c) hpl.hrm.no_veneers
  have v00 := hnv cliRunSub197cAtom.id 0x00; have v14 := hnv cliRunSub197cAtom.id 0x14
  have v2c := hnv cliRunSub197cAtom.id 0x2c; have v30 := hnv cliRunSub197cAtom.id 0x30
  have v3c := hnv cliRunSub197cAtom.id 0x3c; have v54 := hnv cliRunSub197cAtom.id 0x54
  have v58 := hnv cliRunSub197cAtom.id 0x58; have v64 := hnv cliRunSub197cAtom.id 0x64
  have v84 := hnv cliRunSub197cAtom.id 0x84; have v9c := hnv cliRunSub197cAtom.id 0x9c
  have va8 := hnv cliRunSub197cAtom.id 0xa8; have vc4 := hnv cliRunSub197cAtom.id 0xc4; have ve0 := hnv cliRunSub197cAtom.id 0xe0
  have hmc_ctx := hrm_to_memcpy hctx
  have hmc : ∀ bs, AbiCallOk onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub197cAtom.id 0x197c).symAddr "memcpy") ctx (memcpyUninitSpec .full bs) := fun bs =>
    liftRunSymOk cliRunSub197cAtom 0x197c (AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok .full bs hpl.hrm.sym_memcpy))
  have hxeddsa_atom := fun sretP skP msgP rngP nextP dqSk dqMsg dqT sk msg tp g ma m paF saF rp rs => by
    have h := deps.crypto.xeddsa_sign_ok sretP skP msgP rngP nextP dqSk dqMsg dqT sk msg tp g ma m paF saF rp rs
    rw [deps.crypto.sym_xeddsa_sign] at h; exact h
  let idKp := keygenCurveKeyPair tape 0; let seed := stride4Bytes64 tape 132
  have hkp_eq := keygenKyberPair_eq tape 132; have hkp_lens := kyber1024KeyPair_lengths seed.toList
  rcases hkp : kyber1024KeyPair seed.toList with ⟨lrEk, lrDk⟩; rw [hkp] at hkp_lens hkp_eq
  have hek_len : lrEk.length = 1568 := hkp_lens.1; have hdk_len : lrDk.length = 3168 := hkp_lens.2
  rw [hkp_eq]; dsimp only
  have hrb : rb = { rb with sp := spF, x29 := fp, x19 := storesPtr, x20 := sretPtr, x21 := 0xffffffffffffffff#64, x0 := spF + 0x1750#64, x8 := spF + 0x4d0#64 } := by
    cases rb; dsimp only at hsp hfp hx19 hx20 hx21 hx0 hx8; rw [hsp, hfp, hx19, hx20, hx21, hx0, hx8]
  rw [hrb]; split_u spF + 0x300#64, [8, 8, 8, 8]
  refine reaches_enter_cliRunSub cliRunSub197cAtom 0x197c 0x00 cliRunSub197cAtom_ok rfl (by sep_frame; exact Entails.rfl) ?_
  have h4d0_bnd : (spF + 0x4d0#64).toNat + 4736 ≤ 2 ^ 64 := by fast_bv
  have h1750_bnd : (spF + 0x1750#64).toNat + 3168 ≤ 2 ^ 64 := by fast_bv
  have h23b0_bnd : (spF + 0x23b0#64).toNat + 1568 ≤ 2 ^ 64 := by fast_bv
  have h1130_bnd : (spF + 0x1130#64).toNat + 1568 ≤ 2 ^ 64 := by fast_bv
  -- 1. `mlkem1024::kyber::generate_key_pair` + copy `lrDk`, `lrEk` to stack
  sym_call (liftRunSymOk cliRunSub197cAtom 0x197c (deps.crypto.kyber_generate_keypair_uncond_ok (spF + 0x4d0#64) (spF + 0x1750#64) .full seed hntt))
  step_simd_r; rw [hkp]; dsimp only; sym_open_inv as ⟨_⟩
  rw [ptsTo_append (addr := spF + 0x4d0#64) (dq := .full) (bs1 := lrDk) (bs2 := lrEk) (by pm_omega), hdk_len]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  forget_p spF + 0x1750#64, 64, (by simp [seed]); merge_u spF + 0x1750#64, 64, 3104
  sym_steps to 0x14; sym_call (hmc lrDk); step_simd_r; forget_p spF + 0x4d0#64, 3168, hdk_len
  sym_steps to 0x2c; sym_call (hmc lrEk); step_simd_r; forget_p spF + 0x1130#64, 1568, hek_len
  merge_u spF + 0x4d0#64, 3168, 1568
  -- 2. Box `lrEk` (`1568` B) & `lrDk` (`3168` B), alloc `msgPtr` (`1569` B) with `0x08 :: lrEk`
  have hname1 : ∀ {x : BitVec 64}, x ≠ 0#64 → ∃ b : BitVec 64, x = b := fun _ => ⟨_, rfl⟩
  sym_call (liftRunSymOk cliRunSub197cAtom 0x197c (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt)); step_simd_r
  sym_steps to 0x3c; sym_call (liftRunSymOk cliRunSub197cAtom 0x197c (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 1568 remPhys remSlots))
  step_simd_r; sym_open_inv as ⟨hek_ne, _, _, hek_bnd⟩; obtain ⟨ekPtr, hek_eq⟩ := hname1 hek_ne; rw [hek_eq] at hek_ne hek_bnd ⊢
  sym_branch hcbz1; · exfalso; exact hek_ne (beq_iff_eq.mp hcbz1)
  sym_steps to 0x54; sym_call (hmc lrEk); step_simd_r; forget_p spF + 0x23b0#64, 1568, hek_len
  sym_call (liftRunSymOk cliRunSub197cAtom 0x197c (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt)); step_simd_r
  sym_steps to 0x64; let rp1 := remPhys - poolAllocPhys 1568; let rs1 := remSlots - poolAllocSlots6400 1568
  sym_call (liftRunSymOk cliRunSub197cAtom 0x197c (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 3168 rp1 rs1))
  step_simd_r; sym_open_inv as ⟨hdk_ne, _, _, hdk_bnd⟩; obtain ⟨dkPtr, hdk_eq⟩ := hname1 hdk_ne; rw [hdk_eq] at hdk_ne hdk_bnd ⊢
  sym_steps to 0x6c; sym_branch hcbz2; · exfalso; exact hdk_ne (beq_iff_eq.mp hcbz2)
  forget_u64 spF + 0x1a0#64, spkSigCopy1; sym_steps to 0x84; sym_call (hmc lrDk); step_simd_r; forget_p spF + 0x1750#64, 3168, hdk_len
  sym_steps to 0x9c; sym_call (liftRunSymOk cliRunSub197cAtom 0x197c (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt)); step_simd_r
  sym_steps to 0xa8; let rp2 := rp1 - poolAllocPhys 3168; let rs2 := rs1 - poolAllocSlots6400 3168
  sym_call (liftRunSymOk cliRunSub197cAtom 0x197c (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 1569 rp2 rs2))
  step_simd_r; sym_open_inv as ⟨hmsg_ne, _, _, hmsg_bnd⟩; obtain ⟨msgPtr, hmsg_eq⟩ := hname1 hmsg_ne; rw [hmsg_eq] at hmsg_ne hmsg_bnd ⊢
  sym_branch hcbz3; · exfalso; exact hmsg_ne (beq_iff_eq.mp hcbz3)
  split_u msgPtr, [1, 1568]; have hmsg1_bnd : (msgPtr + 1#64).toNat + 1568 ≤ 2 ^ 64 := by fast_bv
  sym_steps to 0xc4; sym_call (hmc lrEk); step_simd_r
  sep_rw [(by rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)) = 8#8 by decide]
              exact Entails.of_eq (ptsTo_append (addr := msgPtr) (dq := .full) (bs1 := [8#8]) (bs2 := lrEk) (by simp [hek_len])).symm :
    (ptsTo msgPtr .full [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64))] ∗ ptsTo (msgPtr + 1#64) .full lrEk) ⊢ ptsTo msgPtr .full (8#8 :: lrEk))]
  sep_rw [(by rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 1568#64) = 1568#64 by decide, show BitVec.zeroExtend 64 (BitVec.truncate 32 3168#64) = 3168#64 by decide]
              have hbox_ek := pack_rustBoxSlice_full (γ := γ) (spF + 0x300#64) ekPtr lrEk (by pm_omega) (by pm_omega) (by fast_bv) hek_ne (by pm_omega)
              have hbox_dk := pack_rustBoxSlice_full (γ := γ) (spF + 0x310#64) dkPtr lrDk (by pm_omega) (by pm_omega) (by fast_bv) hdk_ne (by pm_omega)
              unfold KemKeyPairOwn; refine pure_sepConj_intro_left ⟨by fast_bv, hek_len, hdk_len⟩ ?_
              rw [show (spF + 0x300#64) + 16#64 = spF + 0x310#64 by fast_bv]; rw [hek_len] at hbox_ek; rw [hdk_len] at hbox_dk
              simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbox_ek hbox_dk; sep_rw [hbox_ek, hbox_dk]; sep_cancel :
    (ptsToU64 (spF + 0x300#64) .full ekPtr ∗ ptsToU64 (spF + 0x308#64) .full (BitVec.zeroExtend 64 (BitVec.truncate 32 1568#64)) ∗
      ptsTo ekPtr .full lrEk ∗ MallocngBlock γ ekPtr 1568 ∗ ptsToU64 (spF + 0x310#64) .full dkPtr ∗
      ptsToU64 (spF + 0x318#64) .full (BitVec.zeroExtend 64 (BitVec.truncate 32 3168#64)) ∗ ptsTo dkPtr .full lrDk ∗ MallocngBlock γ dkPtr 3168) ⊢
      KemKeyPairOwn (MallocngBlock γ) (spF + 0x300#64) .full lrEk lrDk)]
  -- 3. `xeddsa_sign_ok` & exit to `+0x1bdc`
  split_u spF + 0x4d0#64, [24, 4712]
  sep_rw [(by unfold IdentityKeyPairAt; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl :
    IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ⊢
      ⌜(spF + 0x220#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ IdentityKeyAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ ∗ PrivateKeyAt (spF + 0x240#64) .full idKp.privateKey)]
  sym_open_inv as ⟨hid64_bnd⟩; sym_steps to 0xe0
  let rp3 := rp2 - poolAllocPhys 1569; let rs3 := rs2 - poolAllocSlots6400 1569
  have hpubSer_len : ((8#8 : BitVec 8) :: lrEk).length = 1569 := by simp [hek_len]
  have hpubSer_bv : BitVec.zeroExtend 64 (BitVec.truncate 32 1569#64) = BitVec.ofNat 64 ((8#8 : BitVec 8) :: lrEk).length := by rw [hpubSer_len]; decide
  sym_call (liftRunAtomOk cliRunSub197cAtom 0x197c
    (hxeddsa_atom (spF + 0x4d0#64) (spF + 0x240#64) msgPtr (fp - 0x11#64) (nextPtr + BitVec.ofNat 64 (Nat.min 388 tape.length))
      .full .full dqTape idKp.privateKey (8#8 :: lrEk) (tape.drop 388) gid0 ma0 m0 paFloor saFloor rp3 rs3))
  step_simd_r; rw [tapeSliceVec_drop]
  refine reaches_coins_merge pl nextPtr dqTape tape 388 64 (keygenCoinsOff 0) (by decide) (by decide) (by sep_frame; exact Entails.rfl) ?_
  sep_rw [(by unfold IdentityKeyPairAt; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact pure_sepConj_intro_left hid64_bnd Entails.rfl :
    (IdentityKeyAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ ∗ PrivateKeyAt (spF + 0x240#64) .full idKp.privateKey) ⊢
      IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey)]
  sym_steps to 0x260; forget_u64 spF + 0x4d0#64, 0#64; forget_p msgPtr, 1569, hpubSer_len
  refine reaches_exit_cliRunSub_bv cliRunSub197cAtom 0x197c 0x260#64 0x1bdc#64 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
  refine Entails.trans ?_ (sepExists_intro _ msgPtr)
  rw [show (realXeddsaSignVec idKp.privateKey.bytes (8#8 :: lrEk) (tapeSliceVec tape 388 64)).toList =
        (keygenKyberRecord idKp.privateKey tape 1#32 132 388).signature by dsimp only [keygenKyberRecord]; rw [hkp_eq],
      show rp3 - poolAllocPhys 64 = remPhys - stage6Phys from hp_end,
      show rs3 - poolAllocSlots6400 64 = remSlots - stage6Slots from hs_end]
  refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmsg_ne, hsimd⟩ ?_; sep_cancel

private theorem run_prelude_1bdc_at
    (msgPtr ptr23 x28Val : BitVec 64) (meName : List (BitVec 8)) (meDev : BitVec 8) (n cap23 remPhysOut remSlotsOut : Nat)
    (hn_le : n ≤ 100) (hcap23_63 : cap23 < 2 ^ 63) (hmsg_ne : msgPtr ≠ 0#64)
    (hphys_out : remPhysOut + stage7Phys (keygenKyberRecord (keygenCurveKeyPair tape 0).privateKey tape 1#32 132 388) ≤ remPhys)
    (hslots_out : remSlotsOut + stage7Slots (keygenKyberRecord (keygenCurveKeyPair tape 0).privateKey tape 1#32 132 388) ≤ remSlots)
    (hphys_loop : n * ITER_POOL_PHYS ≤ remPhysOut) (hslots_loop : n * ITER_POOL_SLOTS6400 ≤ remSlotsOut)
    (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64) (hstack : 16384 ≤ remCap)
    (hsp : rb.sp = spF) (hfp : rb.x29 = fp) (hx19 : rb.x19 = storesPtr)
    (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = 0xffffffffffffffff#64)
    (hx22 : rb.x22 = msgPtr) (hx23 : rb.x23 = BitVec.ofNat 64 cap23) (hx28 : rb.x28 = x28Val)
    (hsimd : RunSimdSaved rb0 rb) :
    let idKp := keygenCurveKeyPair tape 0; let regId := keygenRegId tape
    let spkKp := keygenCurveKeyPair tape 36; let spkPub := spkKp.publicKey.serialize
    let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
    let spkRec : SignedPreKeyRecordStructure := { id := 1#32, publicKey := spkPub, privateKey := spkKp.privateKey.bytes.toList, signature := spkSig, timestamp := 0#64 }
    let (lrEk, lrDk) := keygenKyberPair tape 132; let lrRec := keygenKyberRecord idKp.privateKey tape 1#32 132 388
    let stPre : StoresState :=
      { identityOwn := [(keygenAddressFileBytes, addressTextBytes meName meDev),
          (idKeyPairFileBytes, IdentityKeyPairStructure.encode ⟨idKp.publicKey.serialize, idKp.privateKey.bytes.toList⟩), (regIdFileBytes, le32 regId)]
        signed := [(decimalBytes 1, SignedPreKeyRecordStructure.encode spkRec)]
        pubDir := [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize), (regIdFileBytes, le32 regId),
          (pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1), le32 1#32 ++ spkPub ++ spkSig)] }
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x1bdc#64)
      (pl.atomAddr cliRunAtom.id + if n = 0 then CLI_RUN_KEYGEN_LOOP_EXIT_OFF else CLI_RUN_KEYGEN_LOOP_HDR_OFF)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit spF 0x28 ∗ ptsToUninit (spF + 0x28#64) 8 ∗ ptsToUninit (spF + 0x30#64) 8 ∗ ptsToUninit (spF + 0x38#64) 0x158 ∗
        ptsToUninit (spF + 0x190#64) 16 ∗ ptsToUninit (spF + 0x1a0#64) 8 ∗ ptsToUninit (spF + 0x1a8#64) 8 ∗
        ptsToU64 (spF + 0x1b0#64) .full ptr23 ∗
        (if cap23 = 0 then emp else ⌜ptr23 ≠ 0#64⌝ ∗ ptsToUninit ptr23 cap23 ∗ MallocngBlock γ ptr23 cap23) ∗
        RustBoxSliceOwn (MallocngBlock γ) (spF + 0x1b8#64) .full spkSig ∗
        ptsToU32 (spF + 0x1c8#64) .full (BitVec.ofNat 32 n) ∗ ptsToUninit (spF + 0x1cc#64) 0x54 ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗ ptsToUninit (spF + 0x260#64) 0x40 ∗
        SignedPreKeyRecordStructureOwn (MallocngBlock γ) (spF + 0x2a0#64) .full spkRec ∗ ptsToUninit (spF + 0x2f8#64) 8 ∗
        KemKeyPairOwn (MallocngBlock γ) (spF + 0x300#64) .full lrEk lrDk ∗ ptsToUninit (spF + 0x320#64) 88 ∗
        ptsToUninit (spF + 0x378#64) 8 ∗ ptsToUninit (spF + 0x380#64) 56 ∗ ptsToUninit (spF + 0x3b8#64) 32 ∗
        ptsToUninit (spF + 0x3d8#64) 0xf8 ∗ ptsToUninit (spF + 0x4d0#64) 8 ∗
        RustBoxSliceOwn (MallocngBlock γ) (spF + 0x4d8#64) .full lrRec.signature ∗ ptsToUninit (spF + 0x4e8#64) 4712 ∗
        ptsToUninit (spF + 0x1750#64) 3168 ∗ ptsToUninit (spF + 0x23b0#64) 1568 ∗ ptsToUninit (spF + 0x29d0#64) 0x20 ∗
        ptsToUninit msgPtr 1569 ∗ MallocngBlock γ msgPtr 1569 ∗
        StoresOwn pl (MallocngBlock γ) storesPtr .full stPre ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff 0) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff 0) tape.length)) (tape.drop (keygenCoinsOff 0)) ∗
        Sha512HwStorageInv pl ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = fp ∧ rb1.x19 = storesPtr ∧ rb1.x23 = BitVec.ofNat 64 cap23 ∧ rb1.x28 = x28Val ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        (if hn0 : n = 0 then
          KeygenEpilogueFrame γ spF sretPtr storesPtr 0 tape (BitVec.ofNat 64 cap23) x28Val ∗
          StoresOwn pl (MallocngBlock γ) storesPtr .full (keygenStoresFinal meName meDev 0 tape) ∗
          ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff 0) tape.length)) ∗
          CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff 0) tape.length)) (tape.drop (keygenCoinsOff 0)) ∗
          Sha512HwStorageInv pl ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut
        else
          let inv : KeygenLoopInv pl γ :=
            { k := 0, n := n, hk_lt := Nat.pos_of_ne_zero hn0, hn_le := hn_le, spF := spF, fp := fp,
              storesPtr := storesPtr, sretPtr := sretPtr, x23Val := BitVec.ofNat 64 cap23, x28Val := x28Val,
              meName := meName, meDev := meDev, tape := tape, nextPtr := nextPtr, dqTape := dqTape,
              gid0 := gid0, ma0 := ma0, m0 := m0, paFloor := paFloor, saFloor := saFloor,
              remPhys0 := remPhysOut, remSlots0 := remSlotsOut, hphys_rem := hphys_loop, hslots_rem := hslots_loop }
          ⌜inv.regsOk rb1⌝ ∗ inv.sepProp)) := by
  dsimp only; unfold ReachesAt
  obtain ⟨hp1', hp2', hp3', hp_out⟩ := budget3 hphys_out
  obtain ⟨hs1', hs2', hs3', hs_out⟩ := budget3 hslots_out
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub1bdcAtom.id) (startOff := 0x1bdc) hpl.hrm.no_veneers
  have v18 := hnv cliRunSub1bdcAtom.id 0x18; have v2c := hnv cliRunSub1bdcAtom.id 0x2c
  have v40 := hnv cliRunSub1bdcAtom.id 0x40; have v74 := hnv cliRunSub1bdcAtom.id 0x74
  have hro49_ne : (shiftAtomPl pl cliRunAtom.id cliRunSub1bdcAtom.id 0x1bdc).atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_49AtomId =
      pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id :=
    shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub1bdcAtom.id lanon_003f00a79e91920624d59726495b7b90_49Atom.id 0x1bdc (by decide)
  let idKp := keygenCurveKeyPair tape 0; let lrRec := keygenKyberRecord idKp.privateKey tape 1#32 132 388
  have hkp_eq := keygenKyberPair_eq tape 132; have hkp_lens := kyber1024KeyPair_lengths (stride4Bytes64 tape 132).toList
  rcases hkp : keygenKyberPair tape 132 with ⟨lrEk, lrDk⟩; rw [hkp] at hkp_eq; rw [← hkp_eq] at hkp_lens
  have hek_len : lrEk.length = 1568 := hkp_lens.1; have hdk_len : lrDk.length = 3168 := hkp_lens.2
  have hlrRec_eq : lrRec = ({ id := 1#32, publicKey := 8#8 :: lrEk, privateKey := 8#8 :: lrDk, signature := lrRec.signature, timestamp := 0#64 } : SignedPreKeyRecordStructure) := by
    dsimp only [lrRec, keygenKyberRecord]; rw [hkp]
  have hlrSig_len : lrRec.signature.length = 64 := by dsimp only [lrRec, keygenKyberRecord]; exact List.Vector.toList_length _
  have hlrEnc_len : (SignedPreKeyRecordStructure.encode lrRec).length = 4812 := lrRec_encode_len_of_tape idKp.privateKey tape
  have hlrPub_ex : ∃ ekRaw, lrRec.publicKey = 8#8 :: ekRaw ∧ ekRaw.length = 1568 := ⟨lrEk, by rw [hlrRec_eq], hek_len⟩
  dsimp only
  have hbox_lr := open_boxSlice64 (γ := γ) (spF + 0x4d8#64) hlrSig_len; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbox_lr
  sep_rw [hbox_lr]; sym_open_inv as ⟨lrSigPtr, _, _, hlrSig_ne, hlrSig_bnd⟩
  have hrb : rb = { rb with sp := spF, x29 := fp, x19 := storesPtr, x20 := sretPtr, x21 := 0xffffffffffffffff#64, x22 := msgPtr, x23 := BitVec.ofNat 64 cap23, x28 := x28Val } := by
    cases rb; dsimp only at hsp hfp hx19 hx20 hx21 hx22 hx23 hx28; rw [hsp, hfp, hx19, hx20, hx21, hx22, hx23, hx28]
  rw [hrb]
  refine reaches_enter_cliRunSub cliRunSub1bdcAtom 0x1bdc 0x00 cliRunSub1bdcAtom_ok rfl (by sep_frame; exact Entails.rfl) ?_
  -- 1. Move `lrSig`, `dealloc(msgPtr, 1569)`, `KyberPreKeyRecord::new`
  sym_steps to 0x18
  sym_call (liftRunSymOk cliRunSub1bdcAtom 0x1bdc (deps.pool.rust_dealloc_ok msgPtr 1569 gid0 ma0 m0 paFloor saFloor remPhys remSlots))
  step_simd_r; forget_u64 spF + 0x4d8#64, lrSigPtr; forget_u64 spF + 0x4e0#64, 64#64
  merge_u spF + 0x4d0#64, 8, 8; merge_u spF + 0x4d0#64, 16, 8; merge_u spF + 0x4d0#64, 24, 4712
  sym_steps to 0x2c
  have hsig_bv : (64#64 : BitVec 64) = BitVec.ofNat 64 lrRec.signature.length := by rw [hlrSig_len]
  have hp1 : kyberPreKeyNewPoolPhys lrEk.length lrDk.length lrRec.signature.length ≤ remPhys := by rw [hek_len, hdk_len, hlrSig_len]; exact hp1'
  have hs1 : kyberPreKeyNewPoolSlots6400 lrEk.length lrDk.length lrRec.signature.length ≤ remSlots := by rw [hek_len, hdk_len, hlrSig_len]; exact hs1'
  sym_call (liftRunAtomOk cliRunSub1bdcAtom 0x1bdc
    (deps.cli.kyber_pre_key_new_ok (spF + 0x320#64) (spF + 0x300#64) lrSigPtr .full .full 1#32 lrEk lrDk lrRec.signature gid0 ma0 m0 paFloor saFloor remPhys remSlots))
  step_simd_r; rw [← hlrRec_eq]
  sep_rw [(by rw [← ptsToU64_pair_eq (spF + 0x190#64) lrSigPtr 64#64, sepConj_assoc]
              have h := pack_rustBoxSlice_full (γ := γ) (spF + 0x190#64) lrSigPtr lrRec.signature (by pm_omega) (by pm_omega) (by fast_bv) hlrSig_ne (by pm_omega)
              rw [hlrSig_len] at h; exact h :
    (ptsTo (spF + 0x190#64) .full (Arm64.leBytes64 lrSigPtr ++ Arm64.leBytes64 64#64) ∗ ptsTo lrSigPtr .full lrRec.signature ∗ MallocngBlock γ lrSigPtr 64) ⊢
      RustBoxSliceOwn (MallocngBlock γ) (spF + 0x190#64) .full lrRec.signature)]
  -- 2. `save_last_resort` + `PublicFiles::kyber_pre_key`
  split_u spF + 0x1750#64, [48, 3120]; conv => arg 3; dsimp only [StoresOwn]
  sym_open_inv as ⟨_⟩
  have h78_80 : (storesPtr + 0x78#64).toNat + 80 ≤ 2 ^ 64 := by fast_bv
  sym_steps to 0x40
  let rp1 := remPhys - kyberPreKeyNewPoolPhys lrEk.length lrDk.length lrRec.signature.length
  let rs1 := remSlots - kyberPreKeyNewPoolSlots6400 lrEk.length lrDk.length lrRec.signature.length
  have hp2 : kpkSaveLrPoolPhys lrRec 0 ≤ rp1 := by dsimp only [rp1]; rw [hek_len, hdk_len, hlrSig_len]; exact hp2'
  have hs2 : kpkSaveLrPoolSlots6400 lrRec 0 ≤ rs1 := by dsimp only [rs1]; rw [hek_len, hdk_len, hlrSig_len]; exact hs2'
  sym_call (liftRunAtomOk cliRunSub1bdcAtom 0x1bdc
    (deps.cli.kpk_save_last_resort_ok (spF + 0x1750#64) (storesPtr + 0x78#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id)
      (spF + 0x320#64) 26 .full [] lrRec gid0 ma0 m0 paFloor saFloor rp1 rs1))
  step_simd_r
  refine reaches_open_resUnit (MallocngBlock γ) (spF + 0x1750#64) (by sep_frame; exact Entails.rfl) fun pad1 hpad1 => ?_
  sym_steps to 0x50
  refine reaches_forget_resUnit (spF + 0x1750#64) hpad1 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sep_rw [ctx_add_ro (hrm_ro_49 hctx) ro49_bytes_eq]; sym_open_inv as ⟨hro49_bnd⟩
  sym_steps to 0x74; rw [hro49_ne]
  let rp2 := rp1 - kpkSaveLrPoolPhys lrRec 0; let rs2 := rs1 - kpkSaveLrPoolSlots6400 lrRec 0
  have hp3 : pubKyberPoolPhys lastResortKyberDirBytes.length 3 ≤ rp2 := by dsimp only [rp2, rp1]; rw [hek_len, hdk_len, hlrSig_len]; exact hp3'
  have hs3 : pubKyberPoolSlots6400 lastResortKyberDirBytes.length 3 ≤ rs2 := by dsimp only [rs2, rs1]; rw [hek_len, hdk_len, hlrSig_len]; exact hs3'
  have hro49_bv : BitVec.zeroExtend 64 (BitVec.truncate 32 0x1a#64) = BitVec.ofNat 64 lastResortKyberDirBytes.length := by decide
  sym_call (liftRunAtomOk cliRunSub1bdcAtom 0x1bdc
    (deps.cli.pub_kyber_pre_key_ok (spF + 0x1750#64) (storesPtr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) (spF + 0x320#64) 6 .discarded .full
      [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize), (regIdFileBytes, le32 (keygenRegId tape)),
       (pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1), le32 1#32 ++ (keygenCurveKeyPair tape 36).publicKey.serialize ++
         (realXeddsaSignVec idKp.privateKey.bytes (keygenCurveKeyPair tape 36).publicKey.serialize (tapeSliceVec tape 68 64)).toList)]
      lastResortKyberDirBytes lrRec gid0 ma0 m0 paFloor saFloor rp2 rs2))
  step_simd_r
  refine reaches_open_resUnit (MallocngBlock γ) (spF + 0x1750#64) (by sep_frame; exact Entails.rfl) fun pad2 hpad2 => ?_
  sym_steps to 0x84
  refine reaches_forget_resUnit (spF + 0x1750#64) hpad2 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  merge_u spF + 0x1750#64, 48, 3120
  refine reaches_drop_ro (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) .discarded lastResortKyberDirBytes) (by sep_frame; exact Entails.rfl) ?_
  sep_rw [deserHeap0_mono γ pl
    (remPhys := rp2 - pubKyberPoolPhys lastResortKyberDirBytes.length 3) (remPhys' := remPhysOut)
    (remSlots6400 := rs2 - pubKyberPoolSlots6400 lastResortKyberDirBytes.length 3) (remSlots6400' := remSlotsOut)
    (by dsimp only [rp2, rp1]; rw [hek_len, hdk_len, hlrSig_len]; exact hp_out)
    (by dsimp only [rs2, rs1]; rw [hek_len, hdk_len, hlrSig_len]; exact hs_out)]
  rw [show dirUpsert [] (decimalBytes 1) (SignedPreKeyRecordStructure.encode lrRec) = [(decimalBytes 1, SignedPreKeyRecordStructure.encode lrRec)] from rfl,
      show dirUpsert [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize), (regIdFileBytes, le32 (keygenRegId tape)),
            (pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1), le32 1#32 ++ (keygenCurveKeyPair tape 36).publicKey.serialize ++
              (realXeddsaSignVec idKp.privateKey.bytes (keygenCurveKeyPair tape 36).publicKey.serialize (tapeSliceVec tape 68 64)).toList)]
          (pathBytes lastResortKyberDirBytes (decimalBytes lrRec.id.toNat)) (le32 lrRec.id ++ lrRec.publicKey ++ lrRec.signature) =
          (keygenStoresAfterPrelude meName meDev tape).pubDir by
        rw [show lrRec.id = 1#32 by rw [hlrRec_eq]]
        simp [dirUpsert, keygenStoresAfterPrelude, keygenPubIdentityKeyFileBytes, regIdFileBytes, pathBytes,
          keygenSignedPreKeysSubdirBytes, lastResortKyberDirBytes, decimalBytes, lrRec, idKp]]
  -- Pack `KeygenPreludeLiveFrame` and `StoresOwn`
  sep_rw [(by unfold KeygenPreludeLiveFrame; rw [hkp]; dsimp only [idKp, lrRec]
              have hw28 : ptsToU64 (spF + 0x1a8#64) .full 0xffffffffffffffff#64 ⊢ ∃ₛ w28 : BitVec 64, ptsToU64 (spF + 0x1a8#64) .full w28 ∗
                  (if BitVec.slt w28 1#64 then emp else ⌜x28Val ≠ 0#64⌝ ∗ ptsToUninit x28Val w28.toNat ∗ MallocngBlock γ x28Val w28.toNat) := by
                refine Entails.trans ?_ (sepExists_intro _ 0xffffffffffffffff#64)
                simp only [show BitVec.slt 0xffffffffffffffff#64 1#64 = true by decide, ↓reduceIte, AtomSep.sepConj_emp]; exact Entails.rfl
              have hcap : (ptsToU64 (spF + 0x1b0#64) .full ptr23 ∗ (if cap23 = 0 then emp else ⌜ptr23 ≠ 0#64⌝ ∗ ptsToUninit ptr23 cap23 ∗ MallocngBlock γ ptr23 cap23)) ⊢
                  ∃ₛ (c : Nat) (p : BitVec 64), ⌜BitVec.ofNat 64 cap23 = BitVec.ofNat 64 c ∧ c < 2 ^ 63⌝ ∗ ptsToU64 (spF + 0x1b0#64) .full p ∗
                    (if c = 0 then emp else ⌜p ≠ 0#64⌝ ∗ ptsToUninit p c ∗ MallocngBlock γ p c) := by
                refine Entails.trans ?_ (sepExists_intro _ cap23)
                refine Entails.trans ?_ (sepExists_intro _ ptr23)
                exact pure_sepConj_intro_left ⟨rfl, hcap23_63⟩ Entails.rfl
              sep_rw [hw28, hcap]; sep_cancel :
    (ptsToUninit spF 0x28 ∗ ptsToU64 (spF + 0x28#64) .full sretPtr ∗ ptsToUninit (spF + 0x38#64) 0x158 ∗
      RustBoxSliceOwn (MallocngBlock γ) (spF + 0x190#64) .full lrRec.signature ∗ ptsToUninit (spF + 0x1a0#64) 8 ∗
      ptsToU64 (spF + 0x1a8#64) .full 0xffffffffffffffff#64 ∗ ptsToU64 (spF + 0x1b0#64) .full ptr23 ∗
      (if cap23 = 0 then emp else ⌜ptr23 ≠ 0#64⌝ ∗ ptsToUninit ptr23 cap23 ∗ MallocngBlock γ ptr23 cap23) ∗
      RustBoxSliceOwn (MallocngBlock γ) (spF + 0x1b8#64) .full (realXeddsaSignVec idKp.privateKey.bytes (keygenCurveKeyPair tape 36).publicKey.serialize (tapeSliceVec tape 68 64)).toList ∗
      ptsToUninit (spF + 0x1cc#64) 0x54 ∗ ptsToUninit (spF + 0x260#64) 0x40 ∗
      SignedPreKeyRecordStructureOwn (MallocngBlock γ) (spF + 0x2a0#64) .full { id := 1#32, publicKey := (keygenCurveKeyPair tape 36).publicKey.serialize, privateKey := (keygenCurveKeyPair tape 36).privateKey.bytes.toList, signature := (realXeddsaSignVec idKp.privateKey.bytes (keygenCurveKeyPair tape 36).publicKey.serialize (tapeSliceVec tape 68 64)).toList, timestamp := 0#64 } ∗
      ptsToUninit (spF + 0x2f8#64) 8 ∗ KemKeyPairOwn (MallocngBlock γ) (spF + 0x300#64) .full lrEk lrDk ∗
      SignedPreKeyRecordStructureOwn (MallocngBlock γ) (spF + 0x320#64) .full lrRec ∗ ptsToUninit (spF + 0x378#64) 8 ∗
      ptsToUninit (spF + 0x3d8#64) 0xf8 ∗ ptsToUninit (spF + 0x29d0#64) 0x20) ⊢ KeygenPreludeLiveFrame γ spF sretPtr tape (BitVec.ofNat 64 cap23) x28Val)]
  sep_rw [(by unfold StoresOwn; refine pure_sepConj_intro_left hstores ?_; dsimp only [keygenStoresAfterPrelude, idKp, lrRec]; sep_cancel :
    (DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full [(keygenAddressFileBytes, addressTextBytes meName meDev), (idKeyPairFileBytes, IdentityKeyPairStructure.encode ⟨idKp.publicKey.serialize, idKp.privateKey.bytes.toList⟩), (regIdFileBytes, le32 (keygenRegId tape))] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full [] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 80#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full [(decimalBytes 1, SignedPreKeyRecordStructure.encode { id := 1#32, publicKey := (keygenCurveKeyPair tape 36).publicKey.serialize, privateKey := (keygenCurveKeyPair tape 36).privateKey.bytes.toList, signature := (realXeddsaSignVec idKp.privateKey.bytes (keygenCurveKeyPair tape 36).publicKey.serialize (tapeSliceVec tape 68 64)).toList, timestamp := 0#64 })] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 120#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full [] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 160#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full [(decimalBytes 1, SignedPreKeyRecordStructure.encode lrRec)] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 200#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full [] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 240#64) (pl.atomAddr cst8Atom.id) 8 .full [] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full (keygenStoresAfterPrelude meName meDev tape).pubDir) ⊢
      StoresOwn pl (MallocngBlock γ) storesPtr .full (keygenStoresAfterPrelude meName meDev tape))]
  -- 3. `cbz w8, +0x233c` (n = 0) else enter loop header (`+0x1c70`)
  sym_steps to 0x88; sym_branch hcbz_n
  · have hn0 : n = 0 := by have h0 := congrArg BitVec.toNat (beq_iff_eq.mp hcbz_n); simp at h0; pm_omega
    subst hn0; simp only [↓reduceIte, ↓reduceDIte]
    refine reaches_exit_cliRunSub_bv cliRunSub1bdcAtom 0x1bdc 0x760#64 CLI_RUN_KEYGEN_LOOP_EXIT_OFF (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rb1; refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
    refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
    refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, hsimd⟩ ?_
    unfold KeygenEpilogueFrame; simp only [↓reduceIte]
    rw [show keygenStoresFinal meName meDev 0 tape = keygenStoresAfterPrelude meName meDev tape from rfl]
    sep_cancel
  · have hn_ne : n ≠ 0 := fun h0 => by subst h0; simp at hcbz_n
    simp only [hn_ne, ↓reduceIte, ↓reduceDIte]; sym_steps to 0x94
    refine reaches_exit_cliRunSub cliRunSub1bdcAtom 0x1bdc 0x94 CLI_RUN_KEYGEN_LOOP_HDR_OFF rfl (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rb1; refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
    refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
    refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, hsimd⟩ ?_
    unfold KeygenLoopInv.regsOk KeygenLoopInv.sepProp KeygenEpilogueFrame
    simp only [hn_ne, ↓reduceIte, Nat.zero_mul, Nat.sub_zero]; dsimp only [keygenStoresPrefix, idKp]
    have hregOk : rb1.sp = spF ∧ rb1.x29 = fp ∧ rb1.x19 = storesPtr ∧ rb1.x23 = BitVec.ofNat 64 cap23 ∧ rb1.x28 = x28Val ∧
        rb1.x8.truncate 32 = BitVec.ofNat 32 n ∧ rb1.x22.truncate 32 = 1#32 :=
      ⟨rfl, rfl, rfl, rfl, rfl, by dsimp only [rb1]; fast_bv, by dsimp only [rb1]; decide⟩
    exact Entails.trans (pure_sepConj_intro_left hregOk Entails.rfl) (by sep_cancel)

private theorem run_prelude_14c8_to_1bdc
    (spkSigCopy1 : BitVec 64)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hntt : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    (hphys : stage6Phys ≤ remPhys) (hslots : stage6Slots ≤ remSlots) (hstack : 65536 ≤ remCap)
    (hsp : rb.sp = spF) (hfp : rb.x29 = fp) (hx19 : rb.x19 = storesPtr)
    (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = 0xffffffffffffffff#64) (hsimd : RunSimdSaved rb0 rb) :
    let idKp := keygenCurveKeyPair tape 0; let (lrEk, lrDk) := keygenKyberPair tape 132
    let lrRec := keygenKyberRecord idKp.privateKey tape 1#32 132 388
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x14c8#64) (pl.atomAddr cliRunAtom.id + 0x1bdc#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x38#64) 0x158 ∗ ptsToUninit (spF + 0x190#64) 16 ∗
        ptsToU64 (spF + 0x1a0#64) .full spkSigCopy1 ∗ ptsToUninit (spF + 0x1a8#64) 8 ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        ptsToUninit (spF + 0x300#64) 32 ∗ ptsToUninit (spF + 0x4d0#64) 4736 ∗
        ptsToUninit (spF + 0x1750#64) 3168 ∗ ptsToUninit (spF + 0x23b0#64) 1568 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 132 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 132 tape.length)) (tape.drop 132) ∗
        Sha512HwStorageInv pl ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
      (∃ₛ (rb1 : MachineRegs) (msgPtr : BitVec 64),
        ⌜rb1.sp = spF ∧ rb1.x29 = fp ∧ rb1.x19 = storesPtr ∧ rb1.x20 = sretPtr ∧ rb1.x21 = 0xffffffffffffffff#64 ∧
          rb1.x22 = msgPtr ∧ rb1.x23 = rb.x23 ∧ rb1.x28 = rb.x28 ∧ msgPtr ≠ 0#64 ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x38#64) 0x158 ∗ ptsToUninit (spF + 0x190#64) 16 ∗
        ptsToUninit (spF + 0x1a0#64) 8 ∗ ptsToUninit (spF + 0x1a8#64) 8 ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        KemKeyPairOwn (MallocngBlock γ) (spF + 0x300#64) .full lrEk lrDk ∗
        ptsToUninit (spF + 0x4d0#64) 8 ∗ RustBoxSliceOwn (MallocngBlock γ) (spF + 0x4d8#64) .full lrRec.signature ∗
        ptsToUninit (spF + 0x4e8#64) 4712 ∗ ptsToUninit (spF + 0x1750#64) 3168 ∗ ptsToUninit (spF + 0x23b0#64) 1568 ∗
        ptsToUninit msgPtr 1569 ∗ MallocngBlock γ msgPtr 1569 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff 0) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff 0) tape.length)) (tape.drop (keygenCoinsOff 0)) ∗
        Sha512HwStorageInv pl ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - stage6Phys) (remSlots - stage6Slots)) := by
  rcases hkp : keygenKyberPair tape 132 with ⟨lrEk, lrDk⟩; dsimp only; unfold ReachesAt
  split_u spF + 0x38#64, [0x24, 0x134]; split_u spF + 0x190#64, [0xc, 4]
  split_u spF + 0x1a8#64, [4, 4]; split_u spF + 0x1750#64, [64, 3104]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_keygen_prelude_seed_at hpl hctx rb0 rb spF nextPtr dqTape tape remCap hsp_al hsp_bnd (by pm_omega) hsp hsimd) ?_
  sym_open_inv as ⟨rb5, h5_sp, h5_fp, h5_x19, h5_x20, h5_x21, h5_x23, _, h5_x28, h5_x0, h5_x8, h5_simd⟩
  rw [hfp] at h5_fp; rw [hx19] at h5_x19; rw [hx20] at h5_x20; rw [hx21] at h5_x21
  merge_u spF + 0x38#64, 0x24, 0x134; merge_u spF + 0x190#64, 0xc, 4; merge_u spF + 0x1a8#64, 4, 4
  have hst6 := run_prelude_197c_at deps rb0 rb5 spF fp sretPtr storesPtr nextPtr dqTape tape gid0 ma0 m0 paFloor saFloor
    remPhys remSlots remCap hpl hctx hsp_al hsp_bnd spkSigCopy1 hrt hntt hphys hslots hstack h5_sp h5_fp h5_x19 h5_x20 h5_x21 h5_x0 h5_x8 h5_simd
  dsimp only at hst6; rw [hkp] at hst6; dsimp only at hst6; unfold ReachesAt at hst6
  refine Reaches.mono_pre (by sep_cancel) (Reaches.mono_post ?_ (Reaches.frame (R := ptsToUninit (spF + 0x38#64) 0x158 ∗ ptsToUninit (spF + 0x190#64) 16 ∗ ptsToUninit (spF + 0x1a8#64) 8) hst6))
  intro pc_end; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hpc => pure_sepConj_intro_left hpc ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_mono fun rb6 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_mono fun msgPtr => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun h6 => ?_
  refine pure_sepConj_intro_left ⟨h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, h6.2.2.2.2.2.1,
    h6.2.2.2.2.2.2.1.trans h5_x23, h6.2.2.2.2.2.2.2.1.trans h5_x28, h6.2.2.2.2.2.2.2.2.1, h6.2.2.2.2.2.2.2.2.2⟩ (by sep_cancel)

end PreludeStages

/-! ## 4. Public Entrypoints (`run_keygen_prelude_at`, `run_keygen_epilogue_at`) -/

/-- `Call::Keygen` prelude (`cliRunAtom + 0x0220`) reaching either the loop header (`+0x1c70`,
when `n > 0`) or directly the post-loop exit (`+0x233c`, when `n = 0`) under `DeserHeap0` and
`SampleNttExcuseCtxKeygen` (`C12`). -/
theorem run_keygen_prelude_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (rb0 rb : MachineRegs) (spF fp sretPtr callPtr storesPtr nextPtr : BitVec 64)
    (dqTape : Dfrac) (meName : List (BitVec 8)) (meDev : BitVec 8) (n : Nat)
    (tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remCap : Nat)
    (hpl : CliAllPlacement pl) (hplK : CliKeygenPlacement pl)
    (hctx : ctx ⊢ CliAllLoadedCtx pl) (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hntt : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    (hname : meName.length ≤ 8180)
    (hn_le : n ≤ 100)
    (hphys : PRELUDE_POOL_PHYS + n * ITER_POOL_PHYS ≤ remPhys)
    (hslots : PRELUDE_POOL_SLOTS6400 + n * ITER_POOL_SLOTS6400 ≤ remSlots6400)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hstack : 65536 ≤ remCap)
    (hsp : rb.sp = spF) (hfp : rb.x29 = fp) (hx19 : rb.x19 = storesPtr)
    (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = 0xffffffffffffffff#64)
    (hx25 : rb.x25 = callPtr) (hx27 : rb.x27 = spF + 0x1750#64)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + CLI_RUN_KEYGEN_ENTRY_OFF)
      (pl.atomAddr cliRunAtom.id +
        if n = 0 then CLI_RUN_KEYGEN_LOOP_EXIT_OFF else CLI_RUN_KEYGEN_LOOP_HDR_OFF)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit spF 10736 ∗ ptsToUninit sretPtr 344 ∗
        CliCallOwn (MallocngBlock γ) callPtr .full (.keygen meName meDev (BitVec.ofNat 32 n)) ∗
        StoresOwn pl (MallocngBlock γ) storesPtr .full {} ∗
        CoinsState pl dqTape nextPtr tape ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (∃ₛ (rb1 : MachineRegs) (x23Val x28Val : BitVec 64),
        ⌜rb1.sp = spF ∧ rb1.x29 = fp ∧ rb1.x19 = storesPtr ∧
          rb1.x23 = x23Val ∧ rb1.x28 = x28Val ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit sretPtr 344 ∗ ptsToUninit callPtr 56 ∗
        (if hn0 : n = 0 then
          KeygenEpilogueFrame γ spF sretPtr storesPtr 0 tape x23Val x28Val ∗
          StoresOwn pl (MallocngBlock γ) storesPtr .full (keygenStoresFinal meName meDev 0 tape) ∗
          ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff 0) tape.length)) ∗
          CoinsState pl dqTape
            (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff 0) tape.length))
            (tape.drop (keygenCoinsOff 0)) ∗
          Sha512HwStorageInv pl ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
            (remPhys - PRELUDE_POOL_PHYS) (remSlots6400 - PRELUDE_POOL_SLOTS6400)
        else
          let inv : KeygenLoopInv pl γ :=
            { k := 0, n := n, hk_lt := Nat.pos_of_ne_zero hn0, hn_le := hn_le,
              spF := spF, fp := fp, storesPtr := storesPtr, sretPtr := sretPtr,
              x23Val := x23Val, x28Val := x28Val,
              meName := meName, meDev := meDev, tape := tape, nextPtr := nextPtr, dqTape := dqTape,
              gid0 := gid0, ma0 := ma0, m0 := m0, paFloor := paFloor, saFloor := saFloor,
              remPhys0 := remPhys - PRELUDE_POOL_PHYS,
              remSlots0 := remSlots6400 - PRELUDE_POOL_SLOTS6400,
              hphys_rem := by pm_omega, hslots_rem := by pm_omega }
          ⌜inv.regsOk rb1⌝ ∗ inv.sepProp)) := by
  have _ : True := by let _ := hplK; let _ := hctxK; let _ := hsret; trivial
  have h1a_p := stage1aPhys_le hname; have h1a_s := stage1aSlots_le meName.length
  have hspk_p := spkStagePhys_le; have hspk_s := spkStageSlots_le
  have h6_p := stage6Phys_le; have h6_s := stage6Slots_le
  have h7_p := stage7Phys_le (keygenCurveKeyPair tape 0).privateKey tape
  have h7_s := stage7Slots_le (keygenCurveKeyPair tape 0).privateKey tape
  have hpre_p : PRELUDE_POOL_PHYS = 4194304 := rfl; have hpre_s : PRELUDE_POOL_SLOTS6400 = 4000000 := rfl
  unfold ReachesAt; dsimp only [CLI_RUN_KEYGEN_ENTRY_OFF]
  sep_rw [Entails.of_eq (keygen_frame_uninit_eq spF)]
  have hsp_pre_eq :
      (ptsToUninit (spF + 0x38#64) 0x158 ∗ ptsToUninit (spF + 0x320#64) 88 ∗ ptsToUninit (spF + 0x380#64) 56 ∗
       ptsToUninit (spF + 0x4d0#64) 4736 ∗ ptsToUninit (spF + 0x1750#64) 3168 ∗ ptsToUninit (spF + 0x23b0#64) 1568) =
      (ptsToUninit (spF + 0x38#64) 0x18 ∗ ptsToUninit (spF + 0x50#64) 8 ∗ ptsToUninit (spF + 0x58#64) 0x138 ∗
       ptsToUninit (spF + 0x320#64) 16 ∗ ptsToUninit (spF + 0x330#64) 72 ∗
       ptsToUninit (spF + 0x380#64) 8 ∗ ptsToUninit (spF + 0x388#64) 48 ∗
       ptsToUninit (spF + 0x4d0#64) 64 ∗ ptsToUninit (spF + 0x510#64) 4672 ∗
       ptsToUninit (spF + 0x1750#64) 32 ∗ ptsToUninit (spF + 0x1770#64) 3136 ∗
       ptsToUninit (spF + 0x23b0#64) 24 ∗ ptsToUninit (spF + 0x23c8#64) 1544) := by
    rw [show ptsToUninit (spF + 0x38#64) 0x158 = UninitSegments (spF + 0x38#64) [0x18, 8, 0x138] from ptsToUninit_eq_segments [0x18, 8, 0x138] _ (by decide),
        show ptsToUninit (spF + 0x320#64) 88 = UninitSegments (spF + 0x320#64) [16, 72] from ptsToUninit_eq_segments [16, 72] _ (by decide),
        show ptsToUninit (spF + 0x380#64) 56 = UninitSegments (spF + 0x380#64) [8, 48] from ptsToUninit_eq_segments [8, 48] _ (by decide),
        show ptsToUninit (spF + 0x4d0#64) 4736 = UninitSegments (spF + 0x4d0#64) [64, 4672] from ptsToUninit_eq_segments [64, 4672] _ (by decide),
        show ptsToUninit (spF + 0x1750#64) 3168 = UninitSegments (spF + 0x1750#64) [32, 3136] from ptsToUninit_eq_segments [32, 3136] _ (by decide),
        show ptsToUninit (spF + 0x23b0#64) 1568 = UninitSegments (spF + 0x23b0#64) [24, 1544] from ptsToUninit_eq_segments [24, 1544] _ (by decide)]
    simp only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  sep_rw [Entails.of_eq hsp_pre_eq]
  dsimp only [StoresOwn]; sym_open_inv as ⟨_⟩
  have hdup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (AtomSep.pers_dup ctx)
  sep_rw [hdup]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_prelude_0220_at deps rb0 rb spF fp sretPtr storesPtr nextPtr dqTape tape gid0 ma0 m0 paFloor saFloor
      remPhys remSlots6400 remCap hpl hctx hsp_al hsp_bnd callPtr meName meDev n hrt hname (by pm_omega) (by pm_omega)
      (by pm_omega) hsp hfp hx19 hx20 hx21 hx25 hx27 hsimd) ?_
  sym_open_inv as ⟨rb1, cap23, ptr23, h1_sp, h1_fp, h1_x19, h1_x20, h1_x21, h1_x23, h1_x24, h1_x26, h1_x27, h1_x28, hcap23_63, h1_simd⟩
  let st1 : StoresState :=
    { identityOwn := [(keygenAddressFileBytes, addressTextBytes meName meDev),
        (idKeyPairFileBytes, IdentityKeyPairStructure.encode ⟨(keygenCurveKeyPair tape 0).publicKey.serialize, (keygenCurveKeyPair tape 0).privateKey.bytes.toList⟩),
        (regIdFileBytes, le32 (keygenRegId tape))] }
  sep_rw [(by unfold StoresOwn; exact pure_sepConj_intro_left hstores Entails.rfl :
    (DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full st1.identityOwn ∗
      DirOwn (MallocngBlock γ) (storesPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full [] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 80#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full [] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 120#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full [] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 160#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full [] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 200#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full [] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 240#64) (pl.atomAddr cst8Atom.id) 8 .full [] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full []) ⊢
      StoresOwn pl (MallocngBlock γ) storesPtr .full st1)]
  sep_rw [hdup]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_prelude_spk_stores_0354_at deps rb0 rb1 spF fp sretPtr storesPtr nextPtr dqTape tape st1 rfl rfl cap23 ptr23 rb.x28
      gid0 ma0 m0 paFloor saFloor (remPhys - stage1aPhys meName.length) (remSlots6400 - stage1aSlots meName.length) remCap
      hpl hctx hrt (by pm_omega) (by pm_omega) hsp_al hsp_bnd (by pm_omega) h1_sp h1_fp h1_x19 h1_x20 h1_x21 h1_x23 h1_x24 h1_x26 h1_x27 h1_x28 h1_simd) ?_
  sym_open_inv as ⟨rb2, spkSigCopy1, h2_sp, h2_fp, h2_x19, h2_x20, h2_x21, h2_x23, _, h2_x28, h2_simd⟩
  sep_rw [Entails.of_eq hsp_pre_eq.symm]
  rcases hkp : keygenKyberPair tape 132 with ⟨lrEk, lrDk⟩
  have h56 := run_prelude_14c8_to_1bdc deps rb0 rb2 spF fp sretPtr storesPtr nextPtr dqTape tape gid0 ma0 m0 paFloor saFloor
    (remPhys - stage1aPhys meName.length - spkStagePhys) (remSlots6400 - stage1aSlots meName.length - spkStageSlots) remCap
    hpl hctx hsp_al hsp_bnd spkSigCopy1 hrt hntt (by pm_omega) (by pm_omega) hstack h2_sp h2_fp h2_x19 h2_x20 h2_x21 h2_simd
  dsimp only at h56; rw [hkp] at h56; dsimp only at h56
  sep_rw [hdup]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) h56 ?_
  sym_open_inv as ⟨rb6, msgPtr, h6_sp, h6_fp, h6_x19, h6_x20, h6_x21, h6_x22, h6_x23, h6_x28, hmsg_ne, h6_simd⟩
  rw [h2_x23] at h6_x23; rw [h2_x28] at h6_x28
  have hst7 := run_prelude_1bdc_at deps rb0 rb6 spF fp sretPtr storesPtr nextPtr dqTape tape gid0 ma0 m0 paFloor saFloor
    (remPhys - stage1aPhys meName.length - spkStagePhys - stage6Phys)
    (remSlots6400 - stage1aSlots meName.length - spkStageSlots - stage6Slots) remCap
    hpl hctx hsp_al hsp_bnd msgPtr ptr23 rb.x28 meName meDev n cap23
    (remPhys - PRELUDE_POOL_PHYS) (remSlots6400 - PRELUDE_POOL_SLOTS6400)
    hn_le hcap23_63 hmsg_ne (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega) hstores (by pm_omega)
    h6_sp h6_fp h6_x19 h6_x20 h6_x21 h6_x22 h6_x23 h6_x28 h6_simd
  dsimp only at hst7; rw [hkp] at hst7; dsimp only at hst7; unfold ReachesAt at hst7
  have hfr := Reaches.frame (R := ptsToUninit sretPtr 344 ∗ ptsToUninit callPtr 56) hst7
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hfr)
  · generalize (keygenKyberRecord (keygenCurveKeyPair tape 0).privateKey tape 1#32 132 388).signature = lrSigBytes
    generalize (realXeddsaSignVec (keygenCurveKeyPair tape 0).privateKey.bytes (keygenCurveKeyPair tape 36).publicKey.serialize (tapeSliceVec tape 68 64)).toList = spkSigBytes
    sep_cancel
  · intro pc_end; rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hpc => pure_sepConj_intro_left hpc ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_mono fun rb3 => ?_
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap23))
    refine Entails.trans ?_ (sepExists_intro _ rb.x28); sep_cancel

/-- Post-loop `Call::Keygen` epilogue (`cliRunAtom + 0x233c..+0x2c84`): drops the concrete
`KeygenEpilogueFrame`, packs `CliRunResultOwn pl (MallocngBlock γ) sretPtr (some (keygenStoresFinal ..., []))`,
and reclaims the full `10,736`-byte local frame (`C12`). -/
theorem run_keygen_epilogue_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (rb0 rb : MachineRegs) (spF fp sretPtr storesPtr nextPtr x23Val x28Val : BitVec 64)
    (dqTape : Dfrac) (meName : List (BitVec 8)) (meDev : BitVec 8) (n : Nat)
    (tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remCap : Nat)
    (hpl : CliAllPlacement pl) (hplK : CliKeygenPlacement pl)
    (hctx : ctx ⊢ CliAllLoadedCtx pl) (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hstack : 4096 ≤ remCap)
    (hsp : rb.sp = spF) (hfp : rb.x29 = fp) (hx19 : rb.x19 = storesPtr)
    (hx23 : rb.x23 = x23Val) (hx28 : rb.x28 = x28Val)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + CLI_RUN_KEYGEN_LOOP_EXIT_OFF)
      (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit sretPtr 344 ∗
        KeygenEpilogueFrame γ spF sretPtr storesPtr n tape x23Val x28Val ∗
        StoresOwn pl (MallocngBlock γ) storesPtr .full (keygenStoresFinal meName meDev n tape) ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff n) tape.length)) ∗
        CoinsState pl dqTape
          (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff n) tape.length))
          (tape.drop (keygenCoinsOff n)) ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit spF 10736 ∗ ptsToUninit storesPtr 320 ∗
        CliRunResultOwn pl (MallocngBlock γ) sretPtr
          (some (keygenStoresFinal meName meDev n tape, [])) ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff n) tape.length)) ∗
        CoinsState pl dqTape
          (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff n) tape.length))
          (tape.drop (keygenCoinsOff n)) ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have _ : True := by let _ := hplK; let _ := hctxK; let _ := hrt; let _ := hfp; trivial
  unfold ReachesAt
  have hspkSig_len : (realXeddsaSignVec (keygenCurveKeyPair tape 0).privateKey.bytes (keygenCurveKeyPair tape 36).publicKey.serialize (tapeSliceVec tape 68 64)).toList.length = 64 := (realXeddsaSignVec _ _ _).2
  have hlrSig_len : (keygenKyberRecord (keygenCurveKeyPair tape 0).privateKey tape 1#32 132 388).signature.length = 64 := by
    dsimp only [keygenKyberRecord]; exact (realXeddsaSignVec _ _ _).2
  rcases hkp : keygenKyberPair tape 132 with ⟨lrEk, lrDk⟩
  unfold KeygenEpilogueFrame KeygenPreludeLiveFrame; rw [hkp]; dsimp only
  generalize keygenStoresFinal meName meDev n tape = st'
  generalize (keygenKyberRecord (keygenCurveKeyPair tape 0).privateKey tape 1#32 132 388) = lrRec at hlrSig_len ⊢
  generalize (realXeddsaSignVec (keygenCurveKeyPair tape 0).privateKey.bytes (keygenCurveKeyPair tape 36).publicKey.serialize (tapeSliceVec tape 68 64)).toList = spkSig at hspkSig_len ⊢
  generalize ({ id := 1#32, publicKey := (keygenCurveKeyPair tape 36).publicKey.serialize, privateKey := (keygenCurveKeyPair tape 36).privateKey.bytes.toList, signature := spkSig, timestamp := 0#64 } : SignedPreKeyRecordStructure) = spkRec
  generalize keygenCurveKeyPair tape 0 = idKp
  sep_rw [(by split_ifs; · exact bupd_intro _
              · exact ptsTo_uninit_of_full (spF + 0x30#64) (Arm64.leBytes64 storesPtr) :
    (if n = 0 then ptsToUninit (spF + 0x30#64) 8 else ptsToU64 (spF + 0x30#64) .full storesPtr) ⊢ |==> ptsToUninit (spF + 0x30#64) 8)]
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub233cAtom.id) (startOff := 0x233c) hpl.hrm.no_veneers
  have v04 := hnv cliRunSub233cAtom.id 0x04; have v18 := hnv cliRunSub233cAtom.id 0x18; have v20 := hnv cliRunSub233cAtom.id 0x20
  have v28 := hnv cliRunSub233cAtom.id 0x28; have v3c := hnv cliRunSub233cAtom.id 0x3c; have v60 := hnv cliRunSub233cAtom.id 0x60
  have v70 := hnv cliRunSub233cAtom.id 0x70; have v94 := hnv cliRunSub233cAtom.id 0x94; have vb0 := hnv cliRunSub233cAtom.id 0xb0
  have hmc_ctx := hrm_to_memcpy hctx
  have hmc : ∀ bs, AbiCallOk onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub233cAtom.id 0x233c).symAddr "memcpy") ctx (memcpyUninitSpec .full bs) := fun bs =>
    liftRunSymOk cliRunSub233cAtom 0x233c (AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok .full bs hpl.hrm.sym_memcpy))
  have hdealloc := fun ptr req => liftRunSymOk cliRunSub233cAtom 0x233c (deps.pool.rust_dealloc_ok ptr req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
  have hdrop_kpk := fun selfPtr rec => liftRunAtomOk cliRunSub233cAtom 0x233c
    (StoresDropRec.cli_drop_glue_kyber_pre_key_record_gen_ok (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ) 1680 selfPtr rec remPhys remSlots6400
      hpl.storesDrop (cliAllLoadedCtx_to_storesDrop hctx) (fun p req => deps.pool.rust_dealloc_ok p req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400))
  have hdrop_kem := liftRunAtomOk cliRunSub233cAtom 0x233c
    (StoresDropRec.cli_drop_glue_kem_key_pair_gen_ok (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ) 1680 (spF + 0x300#64) lrEk lrDk remPhys remSlots6400
      hpl.storesDrop (cliAllLoadedCtx_to_storesDrop hctx) (fun p req => deps.pool.rust_dealloc_ok p req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400))
  sym_open_inv as ⟨w28, cap23, ptr23, hx23_eq, hcap23_63⟩
  have hbox_lr := open_boxSlice64 (γ := γ) (spF + 0x190#64) hlrSig_len; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbox_lr
  have hbox_spk := open_boxSlice64 (γ := γ) (spF + 0x1b8#64) hspkSig_len; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbox_spk
  sep_rw [hbox_lr]; sym_open_inv as ⟨lrSigPtr, _, _, hlrSig_ne, _⟩
  sep_rw [hbox_spk]; sym_open_inv as ⟨spkSigPtr, _, _, hspkSig_ne, _⟩
  forget_p lrSigPtr, 64, hlrSig_len; forget_p spkSigPtr, 64, hspkSig_len
  refine reaches_forget_u32 (spF + 0x1c8#64) (BitVec.ofNat 32 n) (by sep_frame; exact Entails.rfl) ?_
  sep_rw [(by unfold IdentityKeyPairAt IdentityKeyAt PublicKeyAt PrivateKeyAt
              exact pure_sepConj_elim_left fun _ => sepConj_mono (pure_sepConj_elim_left fun _ => Entails.rfl) (pure_sepConj_elim_left fun _ => Entails.rfl) :
    IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ⊢ ptsTo (spF + 0x220#64) .full idKp.publicKey.bytes.toList ∗ ptsTo (spF + 0x220#64 + 32#64) .full idKp.privateKey.bytes.toList)]
  forget_p spF + 0x220#64, 32, (by simp); forget_p spF + 0x220#64 + 32#64, 32, (by simp); merge_u spF + 0x220#64, 32, 32
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x23 := BitVec.ofNat 64 cap23, x28 := x28Val } := by
    cases rb; dsimp only at hsp hx19 hx23 hx28; rw [hsp, hx19, hx23, hx23_eq, hx28]
  rw [hrb]; split_u spF + 0x1cc#64, [0x3c, 8, 8, 8]; split_u spF + 0x4d0#64, [320, 16, 8, 4392]
  sep_rw [storesOwn_detach pl (MallocngBlock γ) storesPtr st']
  sym_open_inv as ⟨bs320, _, hbs320⟩
  refine reaches_enter_cliRunSub cliRunSub233cAtom 0x233c 0x00 cliRunSub233cAtom_ok rfl (by sep_frame; exact Entails.rfl) ?_
  -- 1. Drop `lrRec`, `lrSig`, `lrKemKeyPair`, `spkRec`, `spkSig`
  rw [show SignedPreKeyRecordStructureOwn = LibsignalBinary.Proofs.Cli.ParseDefs.SignedPreKeyRecordStructureOwn from rfl]
  sym_steps to 0x04; sym_call (hdrop_kpk (spF + 0x320#64) lrRec); step_simd_r
  sym_steps to 0x10
  have hpair_lr := ptsToU64_pair_eq (spF + 0x190#64) lrSigPtr 64#64; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpair_lr
  sep_rw [Entails.of_eq hpair_lr]; sym_steps to 0x18; sym_call (hdealloc lrSigPtr 64); step_simd_r
  forget_p spF + 0x190#64, 16, (by simp [Arm64.leBytes64])
  sym_steps to 0x20; sym_call hdrop_kem; step_simd_r
  sym_steps to 0x28; sym_call (hdrop_kpk (spF + 0x2a0#64) spkRec); step_simd_r
  sym_steps to 0x34
  have hpair_spk := ptsToU64_pair_eq (spF + 0x1b8#64) spkSigPtr 64#64; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpair_spk
  sep_rw [Entails.of_eq hpair_spk]; sym_steps to 0x3c; sym_call (hdealloc spkSigPtr 64); step_simd_r
  forget_p spF + 0x1b8#64, 16, (by simp [Arm64.leBytes64])
  -- 2. Empty `Vec` header, optional `dealloc(ptr23, cap23)`, copy `(stores, [])` to `sretPtr`, optional `dealloc(x28, w28)`
  sym_steps to 0x50; sym_bind_regs rb23
  have htail64 : ∀ rbIn : MachineRegs, rbIn.sp = spF → rbIn.x19 = storesPtr → rbIn.x28 = x28Val → RunSimdSaved rb0 rbIn →
      Reaches onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub233cAtom.id 0x233c).atomAddr cliRunSub233cAtom.id + 0x64#64)
        (ctx ∗ CodeAtomLoaded cliRunSub233cAtom (shiftAtomPl pl cliRunAtom.id cliRunSub233cAtom.id 0x233c) ∗
          CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbIn ∗ StackBelow spF remCap ∗ ptsToUninit sretPtr 344 ∗
          ptsToUninit spF 0x28 ∗ ptsToU64 (spF + 0x28#64) .full sretPtr ∗ ptsToUninit (spF + 0x30#64) 8 ∗ ptsToUninit (spF + 0x38#64) 0x158 ∗
          ptsToUninit (spF + 0x190#64) 16 ∗ ptsToUninit (spF + 0x1a0#64) 8 ∗ ptsToU64 (spF + 0x1a8#64) .full w28 ∗
          (if BitVec.slt w28 1#64 then emp else ⌜x28Val ≠ 0#64⌝ ∗ ptsToUninit x28Val w28.toNat ∗ MallocngBlock γ x28Val w28.toNat) ∗
          ptsToU64 (spF + 0x1b0#64) .full ptr23 ∗ ptsToUninit (spF + 0x1b8#64) 16 ∗ ptsToUninit (spF + 0x1c8#64) 4 ∗
          ptsToUninit (spF + 0x1cc#64) 0x3c ∗ ptsToU64 (spF + 0x208#64) .full 0#64 ∗ ptsToU64 (spF + 0x210#64) .full 1#64 ∗
          ptsToU64 (spF + 0x218#64) .full 0#64 ∗ ptsToUninit (spF + 0x220#64) 64 ∗ ptsToUninit (spF + 0x260#64) 0x40 ∗
          ptsToUninit (spF + 0x2a0#64) 88 ∗ ptsToUninit (spF + 0x2f8#64) 8 ∗ ptsToUninit (spF + 0x300#64) 32 ∗
          ptsToUninit (spF + 0x320#64) 88 ∗ ptsToUninit (spF + 0x378#64) 8 ∗ ptsToUninit (spF + 0x380#64) 56 ∗
          ptsToUninit (spF + 0x3b8#64) 32 ∗ ptsToUninit (spF + 0x3d8#64) 0xf8 ∗ ptsToUninit (spF + 0x4d0#64) 320 ∗
          ptsToUninit (spF + 0x610#64) 16 ∗ ptsToUninit (spF + 0x620#64) 8 ∗ ptsToUninit (spF + 0x628#64) 4392 ∗
          ptsToUninit (spF + 0x1750#64) 3168 ∗ ptsToUninit (spF + 0x23b0#64) 1568 ∗ ptsToUninit (spF + 0x29d0#64) 0x20 ∗
          ptsTo storesPtr .full bs320 ∗ StoresDetached pl (MallocngBlock γ) st' bs320 ∗
          ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff n) tape.length)) ∗
          CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff n) tape.length)) (tape.drop (keygenCoinsOff n)) ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
        (fun pc => ⌜pc = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗
          ∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
            CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
            ptsToUninit spF 10736 ∗ ptsToUninit storesPtr 320 ∗ CliRunResultOwn pl (MallocngBlock γ) sretPtr (some (st', [])) ∗
            ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff n) tape.length)) ∗
            CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff n) tape.length)) (tape.drop (keygenCoinsOff n)) ∗
            DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
    intro rbIn hspI hx19I hx28I hsimdI
    have hrI : rbIn = { rbIn with sp := spF, x19 := storesPtr, x28 := x28Val } := by cases rbIn; dsimp only at hspI hx19I hx28I; rw [hspI, hx19I, hx28I]
    rw [hrI]; have h4d0_bnd : (spF + 0x4d0#64).toNat + 344 ≤ 2 ^ 64 := by fast_bv
    sym_steps to 0x70
    have hmc1_p : bs320.length = (320#64 : BitVec 64).toNat ∧ (spF + 0x4d0#64).toNat + (320#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧ storesPtr.toNat + (320#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
      ⟨hbs320, by change (spF + 0x4d0#64).toNat + 320 ≤ 2 ^ 64; pm_omega, hstores⟩
    sym_call (hmc bs320); have hsimdI := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimdI
    forget_p storesPtr, 320, hbs320
    have hpair_vec := ptsToU64_pair_eq (spF + 0x208#64) 0#64 1#64; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpair_vec
    sep_rw [Entails.of_eq hpair_vec]; sym_steps to 0x94
    forget_p spF + 0x208#64, 16, (by simp [Arm64.leBytes64]); forget_p spF + 0x218#64, 8, (by simp [Arm64.leBytes64])
    merge_u spF + 0x208#64, 16, 8; merge_u spF + 0x1cc#64, 0x3c, 24
    let bsVec24 := Arm64.leBytes64 0#64 ++ Arm64.leBytes64 1#64 ++ Arm64.leBytes64 0#64; let bs344 := bs320 ++ bsVec24
    have hbs344 : bs344.length = 344 := by simp [bs344, bsVec24, hbs320, Arm64.leBytes64]
    rw [show Arm64.leBytes128 18446744073709551616#128 = Arm64.leBytes64 0#64 ++ Arm64.leBytes64 1#64 by decide]
    sep_rw [(by apply Entails.of_eq; dsimp only [bs344, bsVec24]; symm
                rw [ptsTo_append (addr := spF + 0x4d0#64) (by simp [hbs320, Arm64.leBytes64]), hbs320,
                    show (spF + 0x4d0#64) + BitVec.ofNat 64 320 = spF + 0x610#64 by fast_bv,
                    ptsTo_append (addr := spF + 0x610#64) (by simp [Arm64.leBytes64]),
                    show (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 1#64).length = 16 from rfl,
                    show (spF + 0x610#64) + BitVec.ofNat 64 16 = spF + 0x620#64 by fast_bv] :
      (ptsTo (spF + 0x4d0#64) .full bs320 ∗ ptsTo (spF + 0x610#64) .full (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 1#64) ∗ ptsTo (spF + 0x620#64) .full (Arm64.leBytes64 0#64)) ⊢ ptsTo (spF + 0x4d0#64) .full bs344)]
    have hmc2_p : bs344.length = (344#64 : BitVec 64).toNat ∧ sretPtr.toNat + (344#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧ (spF + 0x4d0#64).toNat + (344#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
      ⟨hbs344, hsret, h4d0_bnd⟩
    sym_call (hmc bs344); have hsimdI := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimdI
    forget_p spF + 0x4d0#64, 344, hbs344; merge_u spF + 0x4d0#64, 344, 4392
    sep_rw [(by have hsp_sret : ptsTo sretPtr .full bs344 = (ptsTo sretPtr .full bs320 ∗ ptsToU64 (sretPtr + 320#64) .full 0#64 ∗ ptsToU64 ((sretPtr + 320#64) + 8#64) .full 1#64 ∗ ptsToU64 ((sretPtr + 320#64) + 16#64) .full 0#64) := by
                  dsimp only [ptsToU64, bs344, bsVec24]
                  rw [ptsTo_append (addr := sretPtr) (by simp [hbs320, Arm64.leBytes64]), hbs320,
                      ptsTo_append (addr := sretPtr + 320#64) (by simp [Arm64.leBytes64]), ptsTo_append (addr := sretPtr + 320#64) (by simp [Arm64.leBytes64])]
                  simp only [List.length_append, len_leBytes64, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc]
                rw [hsp_sret]; unfold CliRunResultOwn; refine pure_sepConj_intro_left hsret ?_
                have hre_st := storesOwn_reattach pl (MallocngBlock γ) (dst := sretPtr) (st := st') (bs320 := bs320) (by pm_omega)
                have hre_vec : (ptsToU64 (sretPtr + 320#64) .full 0#64 ∗ ptsToU64 ((sretPtr + 320#64) + 8#64) .full 1#64 ∗ ptsToU64 ((sretPtr + 320#64) + 16#64) .full 0#64) ⊢ RustVecU8Own (MallocngBlock γ) (sretPtr + 320#64) .full [] := by
                  unfold RustVecU8Own; refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 1#64)
                  refine pure_sepConj_intro_left ⟨by fast_bv, by decide, by decide, by decide, by decide⟩ ?_; simp only [List.length_nil, ↓reduceIte]; sep_cancel
                sep_rw [hre_st]; sep_rw [hre_vec]; sep_cancel :
      (ptsTo sretPtr .full bs344 ∗ StoresDetached pl (MallocngBlock γ) st' bs320) ⊢ CliRunResultOwn pl (MallocngBlock γ) sretPtr (some (st', [])))]
    forget_u64 spF + 0x28#64, sretPtr; forget_u64 spF + 0x1b0#64, ptr23
    sym_steps to 0xa0; sym_branch hlt
    · simp only [hlt, ↓reduceIte]; forget_u64 spF + 0x1a8#64, w28
      refine reaches_exit_cliRunSub_bv cliRunSub233cAtom 0x233c 0x948#64 0x2c84#64 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbFin; refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
      refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rbFin))
      refine pure_sepConj_intro_left ⟨rfl, hsimdI⟩ ?_; rw [keygen_frame_uninit_eq spF]; sep_cancel
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte]; sym_open_inv as ⟨hx28_ne⟩
      sym_steps to 0xb0; sym_call (hdealloc x28Val w28.toNat)
      have hsimdI := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimdI
      sym_steps to 0x948; forget_u64 spF + 0x1a8#64, w28
      refine reaches_exit_cliRunSub_bv cliRunSub233cAtom 0x233c 0x948#64 0x2c84#64 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbFin; refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
      refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rbFin))
      refine pure_sepConj_intro_left ⟨rfl, hsimdI⟩ ?_; rw [keygen_frame_uninit_eq spF]; sep_cancel
  sym_branch hcbz23
  · have hcap0 : cap23 = 0 := (ofNat64_eq_zero_iff (by pm_omega)).mp hcbz23; subst hcap0; simp only [↓reduceIte]
    sym_bind_regs rbJ; exact Reaches.mono_pre (by dsimp only [ptsToU64]; sep_cancel) (htail64 rbJ rfl rfl rfl hsimd)
  · have hcap_ne : cap23 ≠ 0 := fun h0 => by subst h0; simp at hcbz23
    simp only [hcap_ne, ↓reduceIte]
    sym_open_inv as ⟨hptr23_ne⟩; sym_steps to 0x60; sym_call (hdealloc ptr23 cap23); step_simd_r
    sym_bind_regs rbJ; exact Reaches.mono_pre (by dsimp only [ptsToU64]; sep_cancel) (htail64 rbJ rfl rfl rfl hsimd)

end LibsignalBinary.Proofs.Cli.MainRunKeygenPrelude
