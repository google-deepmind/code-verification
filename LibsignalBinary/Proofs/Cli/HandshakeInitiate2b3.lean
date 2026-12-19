/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean
public import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2 -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.SpqrSendEncryptLayout
import LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Common.RflKernel
import ProofLib.ABI.FrameAuto

/-!
# `libsignal_cli_handshake::initiate` Step 3 (`+0x0b68..+0x12e8`) (`Cli.HandshakeInitiate2b3`)

Proves the complete KEM + derive + `sendKp` + `RootKey::create_chain` + `spqr::initial_state` stage
of `libsignal_cli_handshake::initiate` (`+0x0b68..+0x109c` and `+0x109c..+0x12e8`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeInitiate2b3

open scoped LibsignalBinary.Proofs.Common.RflKernel

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Qp Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  CodeAtomLoaded StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  emp_sepConj sepConj_emp sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepConj_elim_right pers_dup
  sepExists sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left sepImp sepImp_intro
  pure_sepConj_elim_left ptsTo_append ptsToUninit_add ptsTo_halve ptsTo_agree)
open AtomSep.ObjLink (CodeAtom LinkPlacement)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.MLKEM (Kyber1024EncapsTerminates)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem Error)
open LibsignalBinary.Generated.Cli (str1_1_off3d5Atom)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments listNatSum ptsToUninit_eq_segments)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord RustVecU8Own RustBoxSliceOwn
  SignalProtocolErrorAnyOwn PublicKeyAt PrivateKeyAt KeyPairAt ChainKeyAt ProtoSessionData
  SessionRecordRawOwn)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length coinsFillSym)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PreKeyBundleData HandshakeKeysAt PollReadyUnitResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (kemCiphertextSerializeSym spqrErrorFmtSym
  BoxSliceRegsOwn CreateChainResultOwn SpqrErrorOwn SpqrParamsOwn SpqrByteVecResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (kemCiphertextSerializeSpec_frameX16
  kemCiphertextSerializeSpec_frameX30 privateKeyDerivePubBytesSpec_frameX16
  privateKeyDerivePubBytesSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (handshakeKeysDeriveSpec_frameX16
  handshakeKeysDeriveSpec_frameX30 kyber1024EncapsulateSpec_frameX16 kyber1024EncapsulateSpec_frameX30
  kyber1024EncapsStuckSpec_frameX16 kyber1024EncapsStuckSpec_frameX30
  rootKeyCreateChainSpec_frameX16 rootKeyCreateChainSpec_frameX30
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
  spqrChainParamsSpec_frameX16 spqrChainParamsSpec_frameX30
  allocFmtFormatInnerErrSpec_frameX16 allocFmtFormatInnerErrSpec_frameX30
  spqrInitialStateRes spqrInitialStateSpec_frameX16 spqrInitialStateSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptLayout (SpqrErrorRest spqrErrorOwn_to_chunks
  spqrErrorOwn_of_chunks)
open LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams (spqrInitialState_not_invalidParams)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeInitiateAtom hrm_memcpy_uninit_ok)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (reloc_vecU8)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq simdCsEq_v8_15 pure_eq_emp ptsToU64_pair_eq
  reaches_contradict_false)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_hrm_ctx reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (SavedRegs96 split_ptsTo_word64 split_ptsTo_word128
  reaches_materialize_uninit relocHead_speAny)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (speOwn_to_any spe_withString_own
  reaches_forget_ptsTo_len reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq
  reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (CliHandshakeInitLoadedCtx hsInit_ctx_hrm hsInit_ctx_code
  initKeyPairFromRaw32 initKemCoins
  initKemCoins_length initBuildSecrets initSpqrParams coinsFillUninitDropSpec_frameX16
  coinsFillUninitDropSpec_frameX30 hrm_coins_fill_uninit_drop_ok clampScalar_toList_eq
  hrm_ctx_cst8_off48_u64 InitiateLocals InitiateWakerSlots mallocPhysCost_le_of_le_1600
  mallocSlotsCost_le_32)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (regs_eq_of_fields simdCsEq_of_cs
  reaches_pers_extract reaches_clean_ctx sepImp_mp_swap split_ptsTo_40_5x64 pack_leBytes64_5)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b (drop_min_length_eq clampScalarBytes_split32
  InitiateParams75c reaches_forget_keyPair initiate_err_12c0)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2 (mk_lens reaches_mono_pre')
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (carveSubAtom checkSubCodeAtom
  codeAtomLoaded_subAtom shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne
  shiftAtomPl_symAddr_apply shiftAtomPl_no_veneers)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  coinsFillUninitDropSpec_frameX16 coinsFillUninitDropSpec_frameX30
  kemCiphertextSerializeSpec_frameX16 kemCiphertextSerializeSpec_frameX30
  privateKeyDerivePubBytesSpec_frameX16 privateKeyDerivePubBytesSpec_frameX30
  handshakeKeysDeriveSpec_frameX16 handshakeKeysDeriveSpec_frameX30
  kyber1024EncapsulateSpec_frameX16 kyber1024EncapsulateSpec_frameX30
  rootKeyCreateChainSpec_frameX16 rootKeyCreateChainSpec_frameX30
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
  spqrChainParamsSpec_frameX16 spqrChainParamsSpec_frameX30
  spqrInitialStateSpec_frameX16 spqrInitialStateSpec_frameX30
  allocFmtFormatInnerErrSpec_frameX16 allocFmtFormatInnerErrSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16


private meta def isArithProp (ty : Lean.Expr) : Bool :=
  let h := ty.cleanupAnnotations.getAppFn
  h.isConstOf ``LE.le || h.isConstOf ``LT.lt || h.isConstOf ``GE.ge ||
  h.isConstOf ``GT.gt || h.isConstOf ``Eq || h.isConstOf ``Ne ||
  h.isConstOf ``Not || h.isConstOf ``And || h.isConstOf ``Or

private meta def fvarsOverlap (a b : Lean.FVarIdSet) : Bool :=
  a.any fun fv => b.contains fv

private meta def pmOmegaCore (g : Lean.MVarId) : Lean.MetaM Unit := do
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
      if s == "onExit" || s == "pl" || s == "ctx" || s == "m" || s == "F" || s == "K" || s == "pops" || s == "sops" || s == "abortP" || s == "abortPre" || s == "Keep" || s == "Rest" || s == "Frame" || s == "Out" || s == "post" || s == "rb0" || s == "rb" || s == "r7" || s == "r8" || s == "rS" || s == "hpl" || s == "hctx" || s == "hm" || s == "hproto" || s == "hs" || s == "hk" || s == "hok" || s == "herr" || s == "a" || s == "ha" || s == "hp" then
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
    let mut t1a : Array Lean.Expr := #[negExpr]
    let mut t1b : Array Lean.Expr := #[negExpr]
    let mut fvs1 := seedTight
    for (e, _, fvs, nonAnd) in cands do
      if fvarsOverlap fvs seedTight then
        t1b := t1b.push e
        if nonAnd then t1a := t1a.push e
        fvs1 := fvs.foldl (init := fvs1) fun acc fv => if ignoreSet.contains fv then acc else acc.insert fv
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

run_cmd Lean.Elab.Command.liftCoreM do
  AtomSep.registerCodeWordTreeDecl {
    atomName := ``LibsignalBinary.Proofs.Cli.HandshakeBase.handshakeInitiateAtom
    treeDef := ``LibsignalBinary.Proofs.Cli.HandshakeBase.rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtom_wtree
    treeOk := ``LibsignalBinary.Proofs.Cli.HandshakeBase.rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtom_wtree_ok
    nWords := 1615
    isPublic := false
  }

@[local simp] private theorem readSlice_leBytes32_pair (a b : BitVec 32) : AtomSep.Pure.readSlice (leBytes32 a ++ leBytes32 b) 0 8 = leBytes32 a ++ leBytes32 b := rfl
@[local simp] private theorem word32_leBytes32_pair_0 (a b : BitVec 32) : word32OfBytesLE (leBytes32 a ++ leBytes32 b) 0 = a := by simp
@[local simp] private theorem word32_leBytes32_pair_4 (a b : BitVec 32) : word32OfBytesLE (leBytes32 a ++ leBytes32 b) 4 = b := by simp
@[local simp] private theorem trunc8_zext64_32 (w : BitVec 32) : (w.zeroExtend 64).truncate 8 = w.truncate 8 := by ext i hi; simp [BitVec.truncate]
@[local simp] private theorem readSlice_leBytes64_pair (a b : BitVec 64) : AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl
@[local simp] private theorem word64_leBytes64_pair_0 (a b : BitVec 64) : word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp
@[local simp] private theorem word64_leBytes64_pair_8 (a b : BitVec 64) : word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp
@[local simp] private theorem readSlice_leBytes64_pair_8 (a b : BitVec 64) : AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 8 8 = leBytes64 b := rfl

/-! ## 1. Shared Pure Helpers, Splitters, Lenses, & Borrowed `Ciphertext::serialize` -/

section Private

private def initWin1220Atom : CodeAtom :=
  carveSubAtom handshakeInitiateAtom "__hs_init_sub" 0x1220 0xa0

private theorem initWin1220Atom_ok :
    checkSubCodeAtom handshakeInitiateAtom initWin1220Atom 0x1220 = true := by rfl_kernel

private #derive_code_word_tree initWin1220Atom

private theorem reaches_with_initWin1220 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (localOff : Nat) {offBv : BitVec 64}
    (hcode : ctx ⊢ CodeAtomLoaded handshakeInitiateAtom pl)
    (hoff : offBv = BitVec.ofNat 64 (0x1220 + localOff) := by rfl)
    (hk :
      let plSub := shiftAtomPl pl handshakeInitiateAtom.id initWin1220Atom.id 0x1220
      let ctxSub := CodeAtomLoaded initWin1220Atom plSub ∗ ctx
      (ctxSub ⊢ CodeAtomLoaded initWin1220Atom plSub) →
      Reaches onExit (plSub.atomAddr initWin1220Atom.id + BitVec.ofNat 64 localOff)
        (ctxSub ∗ rest) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + offBv) (ctx ∗ rest) post := by
  subst hoff
  let plSub := shiftAtomPl pl handshakeInitiateAtom.id initWin1220Atom.id 0x1220
  have hsub : ctx ⊢ CodeAtomLoaded initWin1220Atom plSub :=
    Entails.trans hcode (codeAtomLoaded_subAtom initWin1220Atom_ok)
  have hdup : ctx ⊢ (CodeAtomLoaded initWin1220Atom plSub ∗ ctx) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_left ctx hsub)
  have hpc : pl.atomAddr handshakeInitiateAtom.id + BitVec.ofNat 64 (0x1220 + localOff) =
      plSub.atomAddr initWin1220Atom.id + BitVec.ofNat 64 localOff := by
    dsimp only [plSub]
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hpc]
  exact Reaches.mono_pre (sepConj_mono_left rest hdup) (hk (sepConj_elim_left _ _))

private theorem exit_initWin1220 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rest : SepProp} {post : BitVec 64 → SepProp}
    {pcSub : BitVec 64} (targetOff : BitVec 64)
    (hpc : pcSub = pl.atomAddr handshakeInitiateAtom.id + targetOff := by
      try dsimp only []
      rw [shiftAtomPl_atomAddr_self]
      try simp only [BitVec.add_assoc]
      rfl)
    (hk : Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + targetOff) rest post) :
    Reaches onExit pcSub
      (CodeAtomLoaded initWin1220Atom
          (shiftAtomPl pl handshakeInitiateAtom.id initWin1220Atom.id 0x1220) ∗ rest) post := by
  rw [hpc]
  exact Reaches.mono_pre (sepConj_elim_right _ _) hk

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
  {sops : CliStoresSpqrOps} {abortP abortPre : SepProp}

private theorem uninit_seg (a : BitVec 64) (ns : List Nat) {N : Nat}
    (hsum : listNatSum ns = N := by decide) (hb : listNatSum ns ≤ 2 ^ 64 := by decide) :
    ptsToUninit a N = UninitSegments a ns := hsum ▸ ptsToUninit_eq_segments ns a hb

private def drawWord (tape1 : List (BitVec 8)) (k : Nat) : BitVec 32 := word32OfBytesLE (coinsDraw (tape1.drop (4 * k)) 4).1 0
private def npAfter (np1 : BitVec 64) (tape1 : List (BitVec 8)) (k : Nat) : BitVec 64 := np1 + BitVec.ofNat 64 (min tape1.length (4 * k))

private def coins4StepSpec (pl : LinkPlacement) (dqTape : Dfrac) (dstPtr np1 : BitVec 64) (tape1 : List (BitVec 8)) (k : Nat) : AbiSpec where
  stackNeed := 80
  pre := fun rb => ⌜rb.x0 = dstPtr ∧ rb.x1 = 4#64 ∧ dstPtr.toNat + 4 ≤ 2 ^ 64⌝ ∗ ptsToU32 dstPtr .full 0#32 ∗ CoinsState pl dqTape (npAfter np1 tape1 k) (tape1.drop (4 * k))
  post := fun _ _ => ptsToU32 dstPtr .full (drawWord tape1 k) ∗ CoinsState pl dqTape (npAfter np1 tape1 (k + 1)) (tape1.drop (4 * (k + 1)))

private #derive_abi_frames coins4StepSpec

private theorem hrm_coins4_step_ok (dqTape : Dfrac) (dstPtr np1 : BitVec 64) (tape1 : List (BitVec 8)) (k : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr coinsFillSym) ctx (coins4StepSpec pl dqTape dstPtr np1 tape1 k) := by
  have hraw := hrm_coins_fill_uninit_drop_ok (onExit := onExit) dqTape dstPtr (npAfter np1 tape1 k) 4 (tape1.drop (4 * k)) hpl hctx
  intro rb cap hsp hcap; dsimp only [coins4StepSpec]; sym_open_inv as ⟨h0, h1, hb⟩
  refine reaches_forget_ptsTo_len (bs := leBytes32 0#32) dstPtr 4 rfl (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  have h1' : rb.x1.toNat = 4 := by rw [h1]; rfl
  have hp : ptsTo dstPtr .full (coinsDraw (tape1.drop (4 * k)) 4).1 = ptsToU32 dstPtr .full (drawWord tape1 k) := by
    dsimp only [ptsToU32, drawWord]
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (xs := (coinsDraw (tape1.drop (4 * k)) 4).1) (off := 0) (by simp [coinsDraw_fst_length]),
      List.drop_zero, List.take_of_length_le (by simp [coinsDraw_fst_length])]
  have hc : CoinsState pl dqTape (npAfter np1 tape1 k + BitVec.ofNat 64 (min (tape1.drop (4 * k)).length 4))
      ((tape1.drop (4 * k)).drop (min (tape1.drop (4 * k)).length 4)) =
      CoinsState pl dqTape (npAfter np1 tape1 (k + 1)) (tape1.drop (4 * (k + 1))) := by
    rw [drop_min_length_eq, List.drop_drop, show 4 * k + 4 = 4 * (k + 1) by pm_omega]
    have hmin : min tape1.length (4 * k) + min (tape1.drop (4 * k)).length 4 = min tape1.length (4 * (k + 1)) := by simp [List.length_drop]; pm_omega
    have hnp : npAfter np1 tape1 k + BitVec.ofNat 64 (min (tape1.drop (4 * k)).length 4) = npAfter np1 tape1 (k + 1) := by dsimp only [npAfter]; rw [← hmin]; fast_bv
    rw [hnp]
  refine Reaches.mono_pre (by dsimp only [HandshakeInitiate0.coinsFillUninitDropSpec]; rw [pure_eq_emp ⟨h0, h1', hb⟩, emp_sepConj]; sep_perm)
    (Reaches.mono_post (fun _ => sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by dsimp only [HandshakeInitiate0.coinsFillUninitDropSpec]; rw [hp, hc]; exact Entails.rfl)))))
      (hraw rb cap hsp hcap))

private theorem drawWord_trunc8 (tape1 : List (BitVec 8)) (i : Nat) :
    (drawWord tape1 i).truncate 8 = (coinsDraw (tape1.drop (4 * i)) 4).1.getD 0 0#8 := by
  dsimp only [drawWord]; have hd : (coinsDraw (tape1.drop (4 * i)) 4).1.length = 4 := coinsDraw_fst_length _ 4
  rcases hcs : (coinsDraw (tape1.drop (4 * i)) 4).1 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩
    <;> try (exfalso; rw [hcs] at hd; simp at hd; done)
  have hle := AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b0, b1, b2, b3]) (off := 0) (by simp)
  rw [List.drop_zero] at hle; have hhead := congrArg List.head? hle; unfold leBytes32 at hhead
  simp only [List.take_succ_cons, List.head?_cons, Option.some.injEq] at hhead
  simpa using BitVec.eq_of_toNat_eq (by simpa using congrArg BitVec.toNat hhead)

private theorem ptsToU32_pair_eq (addr : BitVec 64) (w0 w1 : BitVec 32) :
    (ptsToU32 addr .full w0 ∗ ptsToU32 (addr + 4#64) .full w1) = ptsTo addr .full (leBytes32 w0 ++ leBytes32 w1) :=
  (ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes32 w0) (bs2 := leBytes32 w1) (by simp [leBytes32])).symm

private theorem join_ptsToU8_8 (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (ptsToU8 p .full b0 ∗ ptsToU8 (p + 1#64) .full b1 ∗ ptsToU8 (p + 2#64) .full b2 ∗ ptsToU8 (p + 3#64) .full b3 ∗
      ptsToU8 (p + 4#64) .full b4 ∗ ptsToU8 (p + 5#64) .full b5 ∗ ptsToU8 (p + 6#64) .full b6 ∗ ptsToU8 (p + 7#64) .full b7) =
    ptsTo p .full [b0, b1, b2, b3, b4, b5, b6, b7] := by
  dsimp only [ptsToU8]
  have s7 := (ptsTo_append (addr := p + 6#64) (dq := .full) (bs1 := [b6]) (bs2 := [b7]) (by simp)).symm
  have s6 := (ptsTo_append (addr := p + 5#64) (dq := .full) (bs1 := [b5]) (bs2 := [b6, b7]) (by simp)).symm
  have s5 := (ptsTo_append (addr := p + 4#64) (dq := .full) (bs1 := [b4]) (bs2 := [b5, b6, b7]) (by simp)).symm
  have s4 := (ptsTo_append (addr := p + 3#64) (dq := .full) (bs1 := [b3]) (bs2 := [b4, b5, b6, b7]) (by simp)).symm
  have s3 := (ptsTo_append (addr := p + 2#64) (dq := .full) (bs1 := [b2]) (bs2 := [b3, b4, b5, b6, b7]) (by simp)).symm
  have s2 := (ptsTo_append (addr := p + 1#64) (dq := .full) (bs1 := [b1]) (bs2 := [b2, b3, b4, b5, b6, b7]) (by simp)).symm
  have s1 := (ptsTo_append (addr := p) (dq := .full) (bs1 := [b0]) (bs2 := [b1, b2, b3, b4, b5, b6, b7]) (by simp)).symm
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, List.cons_append, List.nil_append] at s7 s6 s5 s4 s3 s2 s1
  rw [s7, s6, s5, s4, s3, s2, s1]

private theorem join_kem_coins_32 (p : BitVec 64) (tape1 : List (BitVec 8)) :
    (ptsToU8 p .full ((drawWord tape1 0).truncate 8) ∗ ptsToU8 (p + 1#64) .full ((drawWord tape1 1).truncate 8) ∗ ptsToU8 (p + 2#64) .full ((drawWord tape1 2).truncate 8) ∗ ptsToU8 (p + 3#64) .full ((drawWord tape1 3).truncate 8) ∗
      ptsToU8 (p + 4#64) .full ((drawWord tape1 4).truncate 8) ∗ ptsToU8 (p + 5#64) .full ((drawWord tape1 5).truncate 8) ∗ ptsToU8 (p + 6#64) .full ((drawWord tape1 6).truncate 8) ∗ ptsToU8 (p + 7#64) .full ((drawWord tape1 7).truncate 8) ∗
      ptsToU8 (p + 8#64) .full ((drawWord tape1 8).truncate 8) ∗ ptsToU8 (p + 9#64) .full ((drawWord tape1 9).truncate 8) ∗ ptsToU8 (p + 10#64) .full ((drawWord tape1 10).truncate 8) ∗ ptsToU8 (p + 11#64) .full ((drawWord tape1 11).truncate 8) ∗
      ptsToU8 (p + 12#64) .full ((drawWord tape1 12).truncate 8) ∗ ptsToU8 (p + 13#64) .full ((drawWord tape1 13).truncate 8) ∗ ptsToU8 (p + 14#64) .full ((drawWord tape1 14).truncate 8) ∗ ptsToU8 (p + 15#64) .full ((drawWord tape1 15).truncate 8) ∗
      ptsToU8 (p + 16#64) .full ((drawWord tape1 16).truncate 8) ∗ ptsToU8 (p + 17#64) .full ((drawWord tape1 17).truncate 8) ∗ ptsToU8 (p + 18#64) .full ((drawWord tape1 18).truncate 8) ∗ ptsToU8 (p + 19#64) .full ((drawWord tape1 19).truncate 8) ∗
      ptsToU8 (p + 20#64) .full ((drawWord tape1 20).truncate 8) ∗ ptsToU8 (p + 21#64) .full ((drawWord tape1 21).truncate 8) ∗ ptsToU8 (p + 22#64) .full ((drawWord tape1 22).truncate 8) ∗ ptsToU8 (p + 23#64) .full ((drawWord tape1 23).truncate 8) ∗
      ptsToU8 (p + 24#64) .full ((drawWord tape1 24).truncate 8) ∗ ptsToU8 (p + 25#64) .full ((drawWord tape1 25).truncate 8) ∗ ptsToU8 (p + 26#64) .full ((drawWord tape1 26).truncate 8) ∗ ptsToU8 (p + 27#64) .full ((drawWord tape1 27).truncate 8) ∗
      ptsToU8 (p + 28#64) .full ((drawWord tape1 28).truncate 8) ∗ ptsToU8 (p + 29#64) .full ((drawWord tape1 29).truncate 8) ∗ ptsToU8 (p + 30#64) .full ((drawWord tape1 30).truncate 8) ∗ ptsToU8 (p + 31#64) .full ((drawWord tape1 31).truncate 8)) ⊢
    ptsTo p .full (initKemCoins tape1) := by
  let b := fun i => (drawWord tape1 i).truncate 8
  have g0 := join_ptsToU8_8 p (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7)
  have g1 := join_ptsToU8_8 (p + 8#64) (b 8) (b 9) (b 10) (b 11) (b 12) (b 13) (b 14) (b 15)
  have g2 := join_ptsToU8_8 (p + 16#64) (b 16) (b 17) (b 18) (b 19) (b 20) (b 21) (b 22) (b 23)
  have g3 := join_ptsToU8_8 (p + 24#64) (b 24) (b 25) (b 26) (b 27) (b 28) (b 29) (b 30) (b 31)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at g1 g2 g3
  let l0 := [b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7]; let l1 := [b 8, b 9, b 10, b 11, b 12, b 13, b 14, b 15]
  let l2 := [b 16, b 17, b 18, b 19, b 20, b 21, b 22, b 23]; let l3 := [b 24, b 25, b 26, b 27, b 28, b 29, b 30, b 31]
  have hgroup : (ptsTo p .full l0 ∗ ptsTo (p + 8#64) .full l1 ∗ ptsTo (p + 16#64) .full l2 ∗ ptsTo (p + 24#64) .full l3) =
      ptsTo p .full (initKemCoins tape1) := by
    have a3 := (ptsTo_append (addr := p + 16#64) (dq := .full) (bs1 := l2) (bs2 := l3) (by simp [l2, l3])).symm
    have a2 := (ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := l1) (bs2 := l2 ++ l3) (by simp [l1, l2, l3])).symm
    have a1 := (ptsTo_append (addr := p) (dq := .full) (bs1 := l0) (bs2 := l1 ++ (l2 ++ l3)) (by simp [l0, l1, l2, l3])).symm
    simp only [l0, l1, l2, l3, List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, List.cons_append, List.nil_append] at a3 a2 a1 ⊢
    rw [a3, a2, a1]; congr 1
    have hr : List.range 32 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := by decide
    unfold initKemCoins; rw [hr]; simp only [b, drawWord_trunc8]; rfl
  dsimp only [b, l0, l1, l2, l3] at g0 g1 g2 g3 hgroup
  rw [← hgroup, ← g0, ← g1, ← g2, ← g3]; sep_perm

private theorem params75c_kpk_lens (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) :
    InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      ⌜kpkClonePtr ≠ 0#64 ∧ kpkClonePtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
      (ptsToU64 (spF + 0x428#64) .full kpkClonePtr ∗ ptsToU64 (spF + 0x430#64) .full 1568#64 ∗ ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw) ∗
      ((ptsToU64 (spF + 0x428#64) .full kpkClonePtr ∗ ptsToU64 (spF + 0x430#64) .full 1568#64 ∗ ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw) -∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) := by
  dsimp only [InitiateParams75c]; refine pure_sepConj_elim_left fun hp => ?_
  rw [pure_eq_emp hp]; simp only [emp_sepConj]; refine mk_lens (by sep_frame; exact Entails.rfl) ?_; sep_perm

private theorem params75c_spk408_selfS_lens (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) :
    InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      (PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗ ptsToU8 (spF + 0x459#64) .full (if selfS then 1#8 else 0#8)) ∗
      ((PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗ ptsToU8 (spF + 0x459#64) .full (if selfS then 1#8 else 0#8)) -∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) := by
  unfold InitiateParams75c; refine pure_sepConj_elim_left fun hp => ?_
  rw [pure_eq_emp hp]; simp only [emp_sepConj]; refine mk_lens (by sep_frame; exact Entails.rfl) ?_; sep_perm

private def kemCtSerializeBorrowSpec (m : MallocngIface onExit pl) (selfPtr bufPtr : BitVec 64) (ct : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + m.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ ct.length = 1568 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + 1568 ≤ 2 ^ 64 ∧
      mallocPhysCost 1569 ≤ physAvail ∧ mallocSlotsCost 1569 ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full bufPtr ∗ ptsToU64 (selfPtr + 8#64) .full 1568#64 ∗ ptsTo bufPtr .full ct ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    ptsToU64 selfPtr .full bufPtr ∗ ptsToU64 (selfPtr + 8#64) .full 1568#64 ∗ ptsTo bufPtr .full ct ∗
    BoxSliceRegsOwn m.Block rb'.x0 rb'.x1 (8#8 :: ct) ∗ m.Heap (physAvail - mallocPhysCost 1569) (slotsAvail - mallocSlotsCost 1569)

private #derive_abi_frames kemCtSerializeBorrowSpec

private theorem kem_ct_serialize_borrowed_ok (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (selfPtr bufPtr : BitVec 64) {ct : List (BitVec 8)} (hlen : ct.length = 1568) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr kemCiphertextSerializeSym) ctx (kemCtSerializeBorrowSpec m selfPtr bufPtr ct pa sa) := by
  let qh : Qp := Qp.full.div2
  have hnot_full : ¬ (Dfrac.own qh = Dfrac.full) := fun h => by
    have hv := congrArg (fun d => match d with | .own q => q.val | .discarded => 0) h
    dsimp only [qh, Dfrac.full, Qp.div2, Qp.full] at hv; grind
  let Rhalf : SepProp := ptsTo selfPtr (.own qh) (leBytes64 bufPtr) ∗ ptsTo (selfPtr + 8#64) (.own qh) (leBytes64 1568#64) ∗ ptsTo bufPtr (.own qh) ct
  refine AbiCallOk.conseq (spec := (ExtDepsProtocol1.kemCiphertextSerializeSpec m selfPtr (.own qh) ct pa sa).frame Rhalf)
    (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_) (AbiCallOk.frame Rhalf (hproto.kem_ct_serialize_ok selfPtr (.own qh) ct pa sa))
  · dsimp only [kemCtSerializeBorrowSpec, AbiSpec.frame, ExtDepsProtocol1.kemCiphertextSerializeSpec, Rhalf, ptsToU64]
    refine pure_sepConj_elim_left fun ⟨hx0, _, hs16, hne, hbnd, hpa, hsa⟩ => ?_
    rw [ptsTo_halve selfPtr Qp.full (leBytes64 bufPtr), ptsTo_halve (selfPtr + 8#64) Qp.full (leBytes64 1568#64), ptsTo_halve bufPtr Qp.full ct]
    have hbox : (ptsTo selfPtr (.own qh) (leBytes64 bufPtr) ∗ ptsTo (selfPtr + 8#64) (.own qh) (leBytes64 1568#64) ∗ ptsTo bufPtr (.own qh) ct) ⊢
        RustBoxSliceOwn m.Block selfPtr (.own qh) ct := by
      dsimp only [RustBoxSliceOwn, ptsToU64]; refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      rw [pure_eq_emp ⟨hs16, by pm_omega, hne, by pm_omega⟩, emp_sepConj]
      simp only [hlen, show (1568 = 0) = False by decide, eq_false hnot_full, ↓reduceIte, sepConj_emp]; sep_perm
    rw [pure_eq_emp ⟨hx0, hlen, hpa, hsa⟩, emp_sepConj]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ hbox)); sep_perm
  · dsimp only [kemCtSerializeBorrowSpec, AbiSpec.frame, ExtDepsProtocol1.kemCiphertextSerializeSpec, RustBoxSliceOwn, Rhalf, ptsToU64]
    rw [sepExists_sepConj_left, sepExists_sepConj_left]; refine sepExists_elim fun b' => ?_
    simp only [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
    simp only [hlen, show (1568 = 0) = False by decide, eq_false hnot_full, ↓reduceIte, sepConj_emp]
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ (ptsTo selfPtr (.own qh) (leBytes64 b') ∗ ptsTo selfPtr (.own qh) (leBytes64 bufPtr)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (AtomSep.extract_pers (ptsTo_agree rfl))) ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hle_eq => ?_
    have hb_eq : b' = bufPtr := by simpa using congrArg (fun bs => word64OfBytesLE bs 0) hle_eq
    subst hb_eq
    rw [ptsTo_halve selfPtr Qp.full (leBytes64 b'), ptsTo_halve (selfPtr + 8#64) Qp.full (leBytes64 1568#64), ptsTo_halve b' Qp.full ct]; sep_perm

private theorem reaches_forget_ptsTo_at {pc : BitVec 64} {P R : SepProp} (p : BitVec 64) (n : Nat) {bs : List (BitVec 8)}
    {post : BitVec 64 → SepProp} (hperm : P ⊢ ptsTo p .full bs ∗ R) (hlen : bs.length = n)
    (hk : Reaches onExit pc (ptsToUninit p n ∗ R) post) : Reaches onExit pc P post :=
  reaches_forget_ptsTo_len (bs := bs) p n hlen hperm hk

private theorem reaches_forget_u32 {pc : BitVec 64} {P R : SepProp} (p : BitVec 64) (v : BitVec 32)
    {post : BitVec 64 → SepProp} (hperm : P ⊢ ptsToU32 p .full v ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 4 ∗ R) post) : Reaches onExit pc P post :=
  reaches_forget_ptsTo_len (bs := leBytes32 v) p 4 rfl hperm hk

private theorem reaches_forget_chainKey {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (p : BitVec 64) (ck : ChainKey) (hperm : P ⊢ ChainKeyAt p .full ck ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 36 ∗ R) post) : Reaches onExit pc P post := by
  have h1 : ChainKeyAt p .full ck ⊢ ptsTo p .full (keyToBytes32 ck.key) ∗ ptsToU32 (p + 0x20#64) .full ck.index := by
    dsimp only [ChainKeyAt]; exact pure_sepConj_elim_left fun _ => Entails.rfl
  refine reaches_apply_sub h1 hperm (reaches_forget_ptsTo_at p 32 (by sep_frame; exact Entails.rfl) (by simp [keyToBytes32])
    (reaches_forget_u32 (p + 0x20#64) _ (by sep_frame; exact Entails.rfl) (reaches_merge_uninit p 32 4 (by decide) (by sep_perm) hk)))

private theorem split32_8_16_8 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 32) :
    ptsTo p .full bs = (ptsToU64 p .full (word64OfBytesLE bs 0) ∗ ptsToU128 (p + 8#64) .full (word128OfBytesLE (bs.drop 8) 0) ∗
      ptsToU64 (p + 24#64) .full (word64OfBytesLE (bs.drop 24) 0)) := by
  rw [split_ptsTo_word64 p (n := 24) hl, split_ptsTo_word128 (p + 8#64) (n := 8) (by simp [hl]),
    split_ptsTo_word64 ((p + 8#64) + 16#64) (n := 0) (by simp [hl]),
    List.eq_nil_of_length_eq_zero (by simp [hl] : (((bs.drop 8).drop 16).drop 8).length = 0), AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

private theorem split32_16_16 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 32) :
    ptsTo p .full bs = (ptsToU128 p .full (word128OfBytesLE bs 0) ∗ ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0)) := by
  rw [split_ptsTo_word128 p (n := 16) hl, split_ptsTo_word128 (p + 16#64) (n := 0) (by simp [hl]),
    List.eq_nil_of_length_eq_zero (by simp [hl] : ((bs.drop 16).drop 16).length = 0), AtomSep.ptsTo_nil, sepConj_emp]

private theorem split24_3x64 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 24) :
    ptsTo p .full bs = (ptsToU64 p .full (word64OfBytesLE bs 0) ∗ ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
      ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 16) 0)) := by
  rw [split_ptsTo_word64 p (n := 16) hl, split_ptsTo_word64 (p + 8#64) (n := 8) (by simp [hl]),
    split_ptsTo_word64 ((p + 8#64) + 8#64) (n := 0) (by simp [hl]),
    List.eq_nil_of_length_eq_zero (by simp [hl] : (((bs.drop 8).drop 8).drop 8).length = 0), AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

private theorem pack_leBytes64_3 {bs : List (BitVec 8)} (hl : bs.length = 24) :
    leBytes64 (word64OfBytesLE bs 0) ++ leBytes64 (word64OfBytesLE (bs.drop 8) 0) ++ leBytes64 (word64OfBytesLE (bs.drop 16) 0) = bs := by
  have e0 : leBytes64 (word64OfBytesLE bs 0) = bs.take 8 := by simpa only [List.drop_zero] using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by pm_omega)
  have e1 : leBytes64 (word64OfBytesLE (bs.drop 8) 0) = (bs.drop 8).take 8 := by simpa only [List.drop_zero] using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs.drop 8) (off := 0) (by simp [hl])
  have e2 : leBytes64 (word64OfBytesLE (bs.drop 16) 0) = bs.drop 16 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs.drop 16) (off := 0) (by simp [hl]), List.drop_zero, List.take_of_length_le (by simp [hl])]
  rw [e0, e1, e2, List.append_assoc, show (bs.drop 8).take 8 ++ bs.drop 16 = bs.drop 8 by simpa [List.drop_drop] using List.take_append_drop 8 (bs.drop 8), List.take_append_drop]

private theorem pack64_lo32 (a b : BitVec 32) : (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)).truncate 32 = a := by
  ext i hi; simp [BitVec.truncate_eq_setWidth]

private theorem pack64_hi32 (a b : BitVec 32) : ((a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) >>> 32).truncate 32 = b := by
  ext i hi; simp [BitVec.truncate_eq_setWidth, show 32 + i < 64 by pm_omega]; simp [BitVec.getLsbD, BitVec.getElem_eq_testBit_toNat]

private theorem leBytes64_pack32 (a b : BitVec 32) :
    leBytes64 (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) = leBytes32 a ++ leBytes32 b := by
  have hb : ∀ (k : Nat), k < 4 → ((a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) >>> (8 * k)).truncate 8 = (a >>> (8 * k)).truncate 8 := fun k hk => by
    ext i hi
    simp [BitVec.truncate_eq_setWidth, show 8 * k + i < 64 by pm_omega, show 8 * k + i < 32 by pm_omega]
  have hc : ∀ (k : Nat), k < 4 → ((a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) >>> (32 + 8 * k)).truncate 8 = (b >>> (8 * k)).truncate 8 := fun k hk => by
    ext i hi
    have ha0 : a.getLsbD (32 + 8 * k + i) = false := by
      have hlt : a.toNat < 2 ^ (32 + 8 * k + i) := Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) (by pm_omega))
      simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
    simp [BitVec.truncate_eq_setWidth, show 32 + 8 * k + i < 64 by pm_omega, show ¬(32 + 8 * k + i < 32) by pm_omega,
      ha0, show 32 + 8 * k + i - 32 = 8 * k + i by pm_omega]
  unfold leBytes64 leBytes32
  have h0 := hb 0 (by decide); have h1 := hb 1 (by decide); have h2 := hb 2 (by decide); have h3 := hb 3 (by decide)
  have h4 := hc 0 (by decide); have h5 := hc 1 (by decide); have h6 := hc 2 (by decide); have h7 := hc 3 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, BitVec.ushiftRight_zero] at h0 h1 h2 h3 h4 h5 h6 h7
  exact congrArg₂ List.cons h0 (congrArg₂ List.cons h1 (congrArg₂ List.cons h2 (congrArg₂ List.cons h3
    (congrArg₂ List.cons h4 (congrArg₂ List.cons h5 (congrArg₂ List.cons h6 (congrArg₂ List.cons h7 rfl)))))))

private theorem split_createChain_ok (sret dstRk dstCk : BitVec 64) {sendRk : List (BitVec 8)} (sendCk : ChainKey)
    (hrk32 : sendRk.length = 32) (hdstCk : dstCk.toNat + 36 ≤ 2 ^ 64) :
    ∃ (w0 w28 ck0 : BitVec 32) (x20 : BitVec 64) (q4 ck4 qTail : BitVec 128),
      ((ptsTo (sret + 4#64) .full sendRk ∗ ChainKeyAt (sret + 0x24#64) .full sendCk) ⊢
        ptsToU32 (sret + 4#64) .full w0 ∗ ptsToU128 (sret + 8#64) .full q4 ∗ ptsToU64 (sret + 0x18#64) .full x20 ∗
        ptsToU64 (sret + 0x20#64) .full (w28.zeroExtend 64 ||| (ck0.zeroExtend 64 <<< 32)) ∗
        ptsToU128 (sret + 0x28#64) .full ck4 ∗ ptsToU128 (sret + 0x38#64) .full qTail) ∧
      ((ptsTo dstRk .full (leBytes32 w0) ∗ ptsTo (dstRk + 4#64) .full (leBytes128 q4) ∗
          ptsTo (dstRk + 0x14#64) .full (leBytes64 x20) ∗ ptsTo (dstRk + 0x1c#64) .full (leBytes32 w28)) ⊢
        ptsTo dstRk .full sendRk) ∧
      ((ptsTo dstCk .full (leBytes32 ck0) ∗ ptsTo (dstCk + 4#64) .full (leBytes128 ck4) ∗
          ptsTo (dstCk + 0x14#64) .full (leBytes128 qTail)) ⊢ ChainKeyAt dstCk .full sendCk) := by
  let ckBs := keyToBytes32 sendCk.key; have hck32 : ckBs.length = 32 := by simp [ckBs, keyToBytes32]
  let w0 := word32OfBytesLE sendRk 0; let q4 := word128OfBytesLE (sendRk.drop 4) 0
  let x20 := word64OfBytesLE (sendRk.drop 20) 0; let w28 := word32OfBytesLE (sendRk.drop 28) 0
  let ck0 := word32OfBytesLE ckBs 0; let ck4 := word128OfBytesLE (ckBs.drop 4) 0
  let qTail := word128OfBytesLE (ckBs.drop 20 ++ leBytes32 sendCk.index) 0
  have ew0 : leBytes32 w0 = sendRk.take 4 := by simpa only [List.drop_zero] using AtomSep.Pure.leBytes32_word32OfBytesLE (xs := sendRk) (off := 0) (by pm_omega)
  have eq4 : leBytes128 q4 = (sendRk.drop 4).take 16 := by simpa only [List.drop_zero] using AtomSep.Pure.leBytes128_word128OfBytesLE (xs := sendRk.drop 4) (off := 0) (by simp [hrk32])
  have ex20 : leBytes64 x20 = (sendRk.drop 20).take 8 := by simpa only [List.drop_zero] using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := sendRk.drop 20) (off := 0) (by simp [hrk32])
  have ew28 : leBytes32 w28 = sendRk.drop 28 := by rw [AtomSep.Pure.leBytes32_word32OfBytesLE (xs := sendRk.drop 28) (off := 0) (by simp [hrk32]), List.drop_zero, List.take_of_length_le (by simp [hrk32])]
  have hrk_eq : leBytes32 w0 ++ (leBytes128 q4 ++ (leBytes64 x20 ++ leBytes32 w28)) = sendRk := by
    rw [ew0, eq4, ex20, ew28, show (sendRk.drop 20).take 8 ++ sendRk.drop 28 = sendRk.drop 20 by simpa [List.drop_drop] using List.take_append_drop 8 (sendRk.drop 20),
      show (sendRk.drop 4).take 16 ++ sendRk.drop 20 = sendRk.drop 4 by simpa [List.drop_drop] using List.take_append_drop 16 (sendRk.drop 4), List.take_append_drop]
  have eck0 : leBytes32 ck0 = ckBs.take 4 := by simpa only [List.drop_zero] using AtomSep.Pure.leBytes32_word32OfBytesLE (xs := ckBs) (off := 0) (by pm_omega)
  have eck4 : leBytes128 ck4 = (ckBs.drop 4).take 16 := by simpa only [List.drop_zero] using AtomSep.Pure.leBytes128_word128OfBytesLE (xs := ckBs.drop 4) (off := 0) (by simp [hck32])
  have eqTail : leBytes128 qTail = ckBs.drop 20 ++ leBytes32 sendCk.index := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := ckBs.drop 20 ++ leBytes32 sendCk.index) (off := 0) (by simp [hck32]), List.drop_zero, List.take_of_length_le (by simp [hck32])]
  have hck_eq : leBytes32 ck0 ++ (leBytes128 ck4 ++ ckBs.drop 20) = ckBs := by
    rw [eck0, eck4, show (ckBs.drop 4).take 16 ++ ckBs.drop 20 = ckBs.drop 4 by simpa [List.drop_drop] using List.take_append_drop 16 (ckBs.drop 4), List.take_append_drop]
  have hrk_pts : ∀ p : BitVec 64, ptsTo p .full sendRk =
      (ptsTo p .full (leBytes32 w0) ∗ ptsTo (p + 4#64) .full (leBytes128 q4) ∗ ptsTo (p + 0x14#64) .full (leBytes64 x20) ∗ ptsTo (p + 0x1c#64) .full (leBytes32 w28)) := fun p => by
    conv_lhs => rw [← hrk_eq]
    rw [ptsTo_append (addr := p) (bs1 := leBytes32 w0) (by simp), show BitVec.ofNat 64 (leBytes32 w0).length = 4#64 from rfl,
      ptsTo_append (addr := p + 4#64) (bs1 := leBytes128 q4) (by simp), show BitVec.ofNat 64 (leBytes128 q4).length = 16#64 from rfl,
      ptsTo_append (addr := (p + 4#64) + 16#64) (bs1 := leBytes64 x20) (by simp), show BitVec.ofNat 64 (leBytes64 x20).length = 8#64 from rfl]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hck_pts : ∀ p : BitVec 64, (ptsTo p .full ckBs ∗ ptsToU32 (p + 0x20#64) .full sendCk.index) =
      (ptsTo p .full (leBytes32 ck0) ∗ ptsTo (p + 4#64) .full (leBytes128 ck4) ∗ ptsTo (p + 0x14#64) .full (leBytes128 qTail)) := fun p => by
    dsimp only [ptsToU32]; conv_lhs => rw [← hck_eq]
    rw [ptsTo_append (addr := p) (bs1 := leBytes32 ck0) (by simp [hck32]), show BitVec.ofNat 64 (leBytes32 ck0).length = 4#64 from rfl,
      ptsTo_append (addr := p + 4#64) (bs1 := leBytes128 ck4) (by simp [hck32]), show BitVec.ofNat 64 (leBytes128 ck4).length = 16#64 from rfl,
      eqTail, ptsTo_append (addr := p + 0x14#64) (bs1 := ckBs.drop 20) (bs2 := leBytes32 sendCk.index) (by simp [hck32]),
      show BitVec.ofNat 64 (ckBs.drop 20).length = 12#64 by simp [hck32]]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  refine ⟨w0, w28, ck0, x20, q4, ck4, qTail, ?_, by rw [hrk_pts dstRk]; sep_perm, by dsimp only [ChainKeyAt]; rw [pure_eq_emp hdstCk, emp_sepConj, hck_pts dstCk]; sep_perm⟩
  dsimp only [ChainKeyAt]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(sret + 0x24#64).toNat + 36 ≤ 2 ^ 64⌝ ∗ (ptsTo (sret + 4#64) .full sendRk ∗ (ptsTo (sret + 0x24#64) .full ckBs ∗ ptsToU32 ((sret + 0x24#64) + 0x20#64) .full sendCk.index))) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  rw [hrk_pts (sret + 4#64), hck_pts (sret + 0x24#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hstrad : (ptsTo (sret + 0x20#64) .full (leBytes32 w28) ∗ ptsTo (sret + 0x24#64) .full (leBytes32 ck0)) =
      ptsTo (sret + 0x20#64) .full (leBytes64 (w28.zeroExtend 64 ||| (ck0.zeroExtend 64 <<< 32))) := by
    rw [leBytes64_pack32, ptsTo_append (addr := sret + 0x20#64) (bs1 := leBytes32 w28) (bs2 := leBytes32 ck0) (by simp),
      show BitVec.ofNat 64 (leBytes32 w28).length = 4#64 from rfl, show (sret + 0x20#64) + 4#64 = sret + 0x24#64 by fast_bv]
  dsimp only [ptsToU32, ptsToU64, ptsToU128]
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ (ptsTo (sret + 0x20#64) .full (leBytes32 w28) ∗ ptsTo (sret + 0x24#64) .full (leBytes32 ck0)) ∗ _) ?_
  rw [hstrad]; sep_perm

private theorem reaches_open_spqrErrorOwn {pc ptr : BitVec 64} {P R : SepProp} (err : Error) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ SpqrErrorOwn ptr .full err ∗ R) (hk : ∀ errBs : List (BitVec 8), errBs.length = 24 → Reaches onExit pc (ptsTo ptr .full errBs ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [SpqrErrorOwn]; rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun errBs => ?_; simp only [sepConj_assoc]; refine Reaches.pure_left fun ⟨_, hmatch⟩ => ?_
  cases err <;> dsimp only
  case invalidParams msg =>
    rw [show ∀ (A B C : SepProp), A ∗ B ∗ C = B ∗ (A ∗ C) from fun _ _ _ => by sep_perm, sepExists_sepConj_left]
    refine Reaches.exists_left fun _ => ?_; simp only [sepConj_assoc]; exact Reaches.pure_left fun _ => Reaches.mono_pre (by sep_cancel) (hk errBs hmatch.1)
  all_goals rw [emp_sepConj]; exact hk errBs hmatch.1

private theorem fold_spqrParamsOwn (p authPtr : BitVec 64) {pqrKey pad4 : List (BitVec 8)} (selfS : Bool)
    (hp : p.toNat + 0x28 ≤ 2 ^ 64) (hpad : pad4.length = 4) (hauth_ne : authPtr ≠ 0#64)
    (hpqr32 : pqrKey.length = 32) (hauth_bnd : authPtr.toNat + 32 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 authPtr) ∗ ptsTo (p + 8#64) .full (leBytes64 32#64) ∗
      ptsTo (p + 0x10#64) .full (leBytes32 (if selfS then 0xffffffff#32 else 25000#32)) ∗
      ptsTo (p + 0x14#64) .full (leBytes32 2000#32) ∗ ptsTo (p + 0x18#64) .full (leBytes64 0x0000000100000000#64) ∗
      ptsTo (p + 0x20#64) .full (leBytes32 1#32) ∗ ptsTo (p + 0x24#64) .full pad4 ∗ ptsTo authPtr .full pqrKey) ⊢
      SpqrParamsOwn p authPtr .full .full (initSpqrParams pqrKey selfS) := by
  have hd0 : ptsTo (p + 0x18#64) .full (leBytes64 0x0000000100000000#64) = (ptsToU32 (p + 0x18#64) .full 0#32 ∗ ptsToU32 (p + 0x1c#64) .full 1#32) := by
    dsimp only [ptsToU32]
    have ha := ptsTo_append (addr := p + 0x18#64) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := leBytes32 1#32) (by decide)
    rw [show leBytes32 0#32 ++ leBytes32 1#32 = leBytes64 0x0000000100000000#64 from rfl,
      show BitVec.ofNat 64 (leBytes32 0#32).length = 4#64 from rfl, show (p + 0x18#64) + 4#64 = p + 0x1c#64 by fast_bv] at ha; exact ha
  rw [hd0]; unfold SpqrParamsOwn; refine Entails.trans ?_ (sepExists_intro _ pad4); dsimp only [initSpqrParams]
  rw [pure_eq_emp ⟨hp, hpad, hauth_ne, by pm_omega, by pm_omega⟩, emp_sepConj, show BitVec.ofNat 64 pqrKey.length = 32#64 by simp [hpqr32]]
  dsimp only [ptsToU64, ptsToU32, CryptoVerification.LibsignalSpqrV1.Direction.toI32, CryptoVerification.LibsignalSpqrV1.Version.toI32]; sep_perm

private theorem reaches_forget_spqrParams {pc p authPtr : BitVec 64} {P R : SepProp} {pqrKey : List (BitVec 8)}
    (selfS : Bool) (hpqr32 : pqrKey.length = 32) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ SpqrParamsOwn p authPtr .full .full (initSpqrParams pqrKey selfS) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 0x28 ∗ ptsToUninit authPtr 32 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [SpqrParamsOwn]; rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun pad => ?_; simp only [sepConj_assoc]; refine Reaches.pure_left fun ⟨_, hl4, _, _, _⟩ => ?_
  refine reaches_forget_u64 p _ (by sep_frame; exact Entails.rfl) (reaches_forget_u64 (p + 8#64) _ (by sep_frame; exact Entails.rfl)
    (reaches_forget_u32 (p + 0x10#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_u32 (p + 0x14#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u32 (p + 0x18#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_u32 (p + 0x1c#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u32 (p + 0x20#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_ptsTo_at (p + 0x24#64) 4 (by sep_frame; exact Entails.rfl) hl4
          (reaches_forget_ptsTo_at authPtr 32 (by dsimp only [initSpqrParams]; sep_frame; exact Entails.rfl) hpqr32 ?_))))))))
  have hm := uninit_seg p [8, 8, 4, 4, 4, 4, 4, 4] (N := 0x28)
  exact Reaches.mono_pre (by rw [hm]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) hk

/-! ## 2. 32 `coins_fill(4)` Draws & `initKemCoins` Packing (`+0x0b88..+0x0fac`) -/

private def CoinsFrameEq (r0 r : MachineRegs) : Prop := r.x19 = r0.x19 ∧ r.x20 = r0.x20 ∧ r.x21 = r0.x21 ∧ r.x29 = r0.x29
private theorem coinsFrameEq_trans {a b c : MachineRegs} (h1 : CoinsFrameEq a b) (h2 : CoinsFrameEq b c) :
    CoinsFrameEq a c := ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

local macro "coins4_quad" ctx:ident "," hpl:ident "," hctx:ident "," dqTape:ident "," rb0:ident "," np1:ident "," tape1:ident "," hsimd:ident ","
    o0:num "," k0:num "," o1:num "," k1:num "," o2:num "," k2:num "," o3:num "," k3:num : tactic =>
  `(tactic| (
    have v0 := CliHrmPlacement.no_veneers $hpl handshakeInitiateAtom.id $o0; sym_steps to $o0; (apply reaches_clean_ctx $ctx; (case h => infer_instance))
    sym_call (hrm_coins4_step_ok $dqTape ((MachineRegs.sp $rb0 - 7408#64) + 0x1600#64) $np1 $tape1 $k0 $hpl $hctx); have cs := ‹CalleeSavedPreserved _ _›; replace $hsimd := simdCsEq_of_cs $hsimd cs; clear cs v0
    have v1 := CliHrmPlacement.no_veneers $hpl handshakeInitiateAtom.id $o1; sym_steps to $o1; (apply reaches_clean_ctx $ctx; (case h => infer_instance))
    sym_call (hrm_coins4_step_ok $dqTape ((MachineRegs.sp $rb0 - 7408#64) + 0x1600#64) $np1 $tape1 $k1 $hpl $hctx); have cs := ‹CalleeSavedPreserved _ _›; replace $hsimd := simdCsEq_of_cs $hsimd cs; clear cs v1
    have v2 := CliHrmPlacement.no_veneers $hpl handshakeInitiateAtom.id $o2; sym_steps to $o2; (apply reaches_clean_ctx $ctx; (case h => infer_instance))
    sym_call (hrm_coins4_step_ok $dqTape ((MachineRegs.sp $rb0 - 7408#64) + 0x1600#64) $np1 $tape1 $k2 $hpl $hctx); have cs := ‹CalleeSavedPreserved _ _›; replace $hsimd := simdCsEq_of_cs $hsimd cs; clear cs v2
    have v3 := CliHrmPlacement.no_veneers $hpl handshakeInitiateAtom.id $o3; sym_steps to $o3; (apply reaches_clean_ctx $ctx; (case h => infer_instance))
    sym_call (hrm_coins4_step_ok $dqTape ((MachineRegs.sp $rb0 - 7408#64) + 0x1600#64) $np1 $tape1 $k3 $hpl $hctx); have cs := ‹CalleeSavedPreserved _ _›; replace $hsimd := simdCsEq_of_cs $hsimd cs; clear cs v3))

set_option maxHeartbeats 400000 in
private theorem initiate_coins_0_to_3 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac} {Keep : SepProp} {post : BitVec 64 → SepProp}
    (np1 : BitVec 64) (tape1 : List (BitVec 8)) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem) (hsp : rb.sp = rb0.sp - 7408#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r4 : MachineRegs, let spF := rb0.sp - 7408#64
      r4.sp = spF → CoinsFrameEq rb r4 → SimdCsEq rb0 r4 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xbf0#64)
        (ctx ∗ regsOwn r4 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x68#64) .full (drawWord tape1 0) ∗
          ptsToU32 (spF + 0x60#64) .full (drawWord tape1 1) ∗ ptsToU32 (spF + 0x5c#64) .full (drawWord tape1 2) ∗
          ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 3) ∗ CoinsState pl dqTape (npAfter np1 tape1 4) (tape1.drop (4 * 4)) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xb88#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x68#64) 4 ∗ ptsToUninit (spF + 0x5c#64) 8 ∗
        ptsToUninit (spF + 0x1600#64) 4 ∗ CoinsState pl dqTape np1 tape1 ∗ Keep) post := by
  have hcode := hsInit_ctx_code hctx; have _ := hcode; have h1600_4 : ((rb0.sp - 7408#64) + 0x1600#64).toNat + 4 ≤ 2 ^ 64 := by fast_bv
  have _ := h1600_4; intro spF
  have h5c_sp : ptsToUninit (spF + 0x5c#64) 8 = (ptsToUninit (spF + 0x5c#64) 4 ∗ ptsToUninit (spF + 0x60#64) 4) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using uninit_seg (spF + 0x5c#64) [4, 4]
  sep_rw [Entails.of_eq h5c_sp]
  have hc0 : CoinsState pl dqTape np1 tape1 = CoinsState pl dqTape (npAfter np1 tape1 0) (tape1.drop (4 * 0)) := by dsimp only [npAfter]; simp
  rw [hc0, regs_eq_of_fields rb { rb with sp := spF } (hsp := hsp)]; dsimp only [spF]; clear hc0 h5c_sp
  coins4_quad ctx, hpl, hctx, dqTape, rb0, np1, tape1, hsimd, 0xb98, 0, 0xbb4, 1, 0xbd0, 2, 0xbec, 3
  sym_bind_regs rOut; exact Reaches.mono_pre (by sep_perm) (hk rOut rfl ⟨rfl, rfl, rfl, rfl⟩ hsimd)

local macro "prove_coins_mid" ctx:ident "," hpl:ident "," hctx:ident "," dqTape:ident "," rb0:ident "," rb:ident "," np1:ident "," tape1:ident ","
    hsp:ident "," hsimd:ident "," hk:ident "," slotOff:term "," o0:num "," k0:num "," o1:num "," k1:num "," o2:num "," k2:num "," o3:num "," k3:num : tactic =>
  `(tactic| (
    have hcode := hsInit_ctx_code $hctx; have _ := hcode; have h1600_4 : ((MachineRegs.sp $rb0 - 7408#64) + 0x1600#64).toNat + 4 ≤ 2 ^ 64 := by fast_bv
    have _ := h1600_4; intro spF
    have hsp16 : ptsToUninit (spF + $slotOff) 16 =
        (ptsToUninit (spF + $slotOff) 4 ∗ ptsToUninit (spF + ($slotOff + 4#64)) 4 ∗
          ptsToUninit (spF + ($slotOff + 8#64)) 4 ∗ ptsToUninit (spF + ($slotOff + 12#64)) 4) := by
      simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using uninit_seg (spF + $slotOff) [4, 4, 4, 4]
    sep_rw [Entails.of_eq hsp16]; rw [regs_eq_of_fields $rb { $rb with sp := spF } (hsp := $hsp)]; dsimp only [spF]; clear hsp16
    coins4_quad $ctx, $hpl, $hctx, $dqTape, $rb0, $np1, $tape1, $hsimd, $o0, $k0, $o1, $k1, $o2, $k2, $o3, $k3
    sym_bind_regs rOut; exact Reaches.mono_pre (by sep_perm) ($hk rOut rfl ⟨rfl, rfl, rfl, rfl⟩ $hsimd)))

set_option maxHeartbeats 400000 in
private theorem initiate_coins_4_to_7 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac} {Keep : SepProp} {post : BitVec 64 → SepProp}
    (np1 : BitVec 64) (tape1 : List (BitVec 8)) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem) (hsp : rb.sp = rb0.sp - 7408#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r8 : MachineRegs, let spF := rb0.sp - 7408#64; r8.sp = spF → CoinsFrameEq rb r8 → SimdCsEq rb0 r8 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xc60#64) (ctx ∗ regsOwn r8 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x58#64) .full (drawWord tape1 3) ∗
        ptsToU32 (spF + 0x54#64) .full (drawWord tape1 4) ∗ ptsToU32 (spF + 0x50#64) .full (drawWord tape1 5) ∗ ptsToU32 (spF + 0x4c#64) .full (drawWord tape1 6) ∗
        ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 7) ∗ CoinsState pl dqTape (npAfter np1 tape1 8) (tape1.drop (4 * 8)) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xbf0#64) (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x4c#64) 16 ∗
      ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 3) ∗ CoinsState pl dqTape (npAfter np1 tape1 4) (tape1.drop (4 * 4)) ∗ Keep) post := by
  prove_coins_mid ctx, hpl, hctx, dqTape, rb0, rb, np1, tape1, hsp, hsimd, hk, 0x4c#64, 0xc08, 4, 0xc24, 5, 0xc40, 6, 0xc5c, 7

set_option maxHeartbeats 400000 in
private theorem initiate_coins_8_to_11 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac} {Keep : SepProp} {post : BitVec 64 → SepProp}
    (np1 : BitVec 64) (tape1 : List (BitVec 8)) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem) (hsp : rb.sp = rb0.sp - 7408#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r12 : MachineRegs, let spF := rb0.sp - 7408#64; r12.sp = spF → CoinsFrameEq rb r12 → SimdCsEq rb0 r12 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xcd0#64) (ctx ∗ regsOwn r12 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x48#64) .full (drawWord tape1 7) ∗
        ptsToU32 (spF + 0x44#64) .full (drawWord tape1 8) ∗ ptsToU32 (spF + 0x40#64) .full (drawWord tape1 9) ∗ ptsToU32 (spF + 0x3c#64) .full (drawWord tape1 10) ∗
        ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 11) ∗ CoinsState pl dqTape (npAfter np1 tape1 12) (tape1.drop (4 * 12)) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xc60#64) (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x3c#64) 16 ∗
      ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 7) ∗ CoinsState pl dqTape (npAfter np1 tape1 8) (tape1.drop (4 * 8)) ∗ Keep) post := by
  prove_coins_mid ctx, hpl, hctx, dqTape, rb0, rb, np1, tape1, hsp, hsimd, hk, 0x3c#64, 0xc78, 8, 0xc94, 9, 0xcb0, 10, 0xccc, 11

set_option maxHeartbeats 400000 in
private theorem initiate_coins_12_to_15 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac} {Keep : SepProp} {post : BitVec 64 → SepProp}
    (np1 : BitVec 64) (tape1 : List (BitVec 8)) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem) (hsp : rb.sp = rb0.sp - 7408#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r16 : MachineRegs, let spF := rb0.sp - 7408#64; r16.sp = spF → CoinsFrameEq rb r16 → SimdCsEq rb0 r16 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xd40#64) (ctx ∗ regsOwn r16 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x38#64) .full (drawWord tape1 11) ∗
        ptsToU32 (spF + 0x34#64) .full (drawWord tape1 12) ∗ ptsToU32 (spF + 0x30#64) .full (drawWord tape1 13) ∗ ptsToU32 (spF + 0x2c#64) .full (drawWord tape1 14) ∗
        ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 15) ∗ CoinsState pl dqTape (npAfter np1 tape1 16) (tape1.drop (4 * 16)) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xcd0#64) (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x2c#64) 16 ∗
      ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 11) ∗ CoinsState pl dqTape (npAfter np1 tape1 12) (tape1.drop (4 * 12)) ∗ Keep) post := by
  prove_coins_mid ctx, hpl, hctx, dqTape, rb0, rb, np1, tape1, hsp, hsimd, hk, 0x2c#64, 0xce8, 12, 0xd04, 13, 0xd20, 14, 0xd3c, 15

set_option maxHeartbeats 400000 in
private theorem initiate_coins_16_to_19 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac} {Keep : SepProp} {post : BitVec 64 → SepProp}
    (np1 : BitVec 64) (tape1 : List (BitVec 8)) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem) (hsp : rb.sp = rb0.sp - 7408#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r20 : MachineRegs, let spF := rb0.sp - 7408#64; r20.sp = spF → CoinsFrameEq rb r20 → SimdCsEq rb0 r20 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xdb0#64) (ctx ∗ regsOwn r20 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x28#64) .full (drawWord tape1 15) ∗
        ptsToU32 (spF + 0x24#64) .full (drawWord tape1 16) ∗ ptsToU32 (spF + 0x20#64) .full (drawWord tape1 17) ∗ ptsToU32 (spF + 0x1c#64) .full (drawWord tape1 18) ∗
        ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 19) ∗ CoinsState pl dqTape (npAfter np1 tape1 20) (tape1.drop (4 * 20)) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xd40#64) (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x1c#64) 16 ∗
      ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 15) ∗ CoinsState pl dqTape (npAfter np1 tape1 16) (tape1.drop (4 * 16)) ∗ Keep) post := by
  prove_coins_mid ctx, hpl, hctx, dqTape, rb0, rb, np1, tape1, hsp, hsimd, hk, 0x1c#64, 0xd58, 16, 0xd74, 17, 0xd90, 18, 0xdac, 19

set_option maxHeartbeats 400000 in
private theorem initiate_coins_20_to_23 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac} {Keep : SepProp} {post : BitVec 64 → SepProp}
    (np1 : BitVec 64) (tape1 : List (BitVec 8)) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem) (hsp : rb.sp = rb0.sp - 7408#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r24 : MachineRegs, let spF := rb0.sp - 7408#64; r24.sp = spF → CoinsFrameEq rb r24 → SimdCsEq rb0 r24 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xe20#64) (ctx ∗ regsOwn r24 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x18#64) .full (drawWord tape1 19) ∗
        ptsToU32 (spF + 0x14#64) .full (drawWord tape1 20) ∗ ptsToU32 (spF + 0x10#64) .full (drawWord tape1 21) ∗ ptsToU32 (spF + 0x0c#64) .full (drawWord tape1 22) ∗
        ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 23) ∗ CoinsState pl dqTape (npAfter np1 tape1 24) (tape1.drop (4 * 24)) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xdb0#64) (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x0c#64) 16 ∗
      ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 19) ∗ CoinsState pl dqTape (npAfter np1 tape1 20) (tape1.drop (4 * 20)) ∗ Keep) post := by
  prove_coins_mid ctx, hpl, hctx, dqTape, rb0, rb, np1, tape1, hsp, hsimd, hk, 0x0c#64, 0xdc8, 20, 0xde4, 21, 0xe00, 22, 0xe1c, 23

set_option maxHeartbeats 400000 in
private theorem initiate_coins_24_to_27 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac} {Keep : SepProp} {post : BitVec 64 → SepProp}
    (sretPtr np1 : BitVec 64) (tape1 : List (BitVec 8)) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem) (hsp : rb.sp = rb0.sp - 7408#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rb.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx29 : rb.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r28 : MachineRegs, let spF := rb0.sp - 7408#64
      r28.sp = spF → r28.x19 = sretPtr → r28.x20 = spF + 0x348#64 → r28.x21 = spF + 0x388#64 →
      r28.x22 = (drawWord tape1 25).zeroExtend 64 → r28.x25 = (drawWord tape1 24).zeroExtend 64 →
      r28.x26 = (drawWord tape1 26).zeroExtend 64 → r28.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r28 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xe84#64) (ctx ∗ regsOwn r28 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x08#64) .full (drawWord tape1 23) ∗
        ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 27) ∗ CoinsState pl dqTape (npAfter np1 tape1 28) (tape1.drop (4 * 28)) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xe20#64) (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 4 ∗
      ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 23) ∗ CoinsState pl dqTape (npAfter np1 tape1 24) (tape1.drop (4 * 24)) ∗ Keep) post := by
  have hcode := hsInit_ctx_code hctx; have _ := hcode; have h1600_4 : ((rb0.sp - 7408#64) + 0x1600#64).toNat + 4 ≤ 2 ^ 64 := by fast_bv
  have _ := h1600_4; intro spF
  rw [regs_eq_of_fields rb { rb with sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64, x29 := spF + 0x1c90#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h29 := hx29) (hsp := hsp)]; dsimp only [spF]
  coins4_quad ctx, hpl, hctx, dqTape, rb0, np1, tape1, hsimd, 0xe38, 24, 0xe50, 25, 0xe68, 26, 0xe80, 27
  sym_bind_regs rOut; exact Reaches.mono_pre (by sep_perm) (hk rOut rfl rfl rfl rfl rfl rfl rfl rfl hsimd)

set_option maxHeartbeats 400000 in
private theorem initiate_coins_28_to_31 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac} {Keep : SepProp} {post : BitVec 64 → SepProp}
    (sretPtr np1 : BitVec 64) (tape1 : List (BitVec 8)) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem) (hsp : rb.sp = rb0.sp - 7408#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rb.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx22 : rb.x22 = (drawWord tape1 25).zeroExtend 64) (hx25 : rb.x25 = (drawWord tape1 24).zeroExtend 64)
    (hx26 : rb.x26 = (drawWord tape1 26).zeroExtend 64) (hx29 : rb.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r32 : MachineRegs, let spF := rb0.sp - 7408#64
      r32.sp = spF → r32.x19 = sretPtr → r32.x20 = spF + 0x348#64 → r32.x21 = spF + 0x388#64 →
      r32.x22 = (drawWord tape1 25).zeroExtend 64 → r32.x23 = (drawWord tape1 27).zeroExtend 64 →
      r32.x24 = (drawWord tape1 30).zeroExtend 64 → r32.x25 = (drawWord tape1 24).zeroExtend 64 →
      r32.x26 = (drawWord tape1 26).zeroExtend 64 → r32.x27 = (drawWord tape1 28).zeroExtend 64 →
      r32.x28 = (drawWord tape1 29).zeroExtend 64 → r32.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r32 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xee4#64) (ctx ∗ regsOwn r32 ∗ StackBelow spF rem ∗
        ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 31) ∗ CoinsState pl dqTape (npAfter np1 tape1 32) (tape1.drop (4 * 32)) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xe84#64) (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
      ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 27) ∗ CoinsState pl dqTape (npAfter np1 tape1 28) (tape1.drop (4 * 28)) ∗ Keep) post := by
  have hcode := hsInit_ctx_code hctx; have _ := hcode; have h1600_4 : ((rb0.sp - 7408#64) + 0x1600#64).toNat + 4 ≤ 2 ^ 64 := by fast_bv
  have _ := h1600_4; intro spF
  rw [regs_eq_of_fields rb { rb with
      sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64, x22 := (drawWord tape1 25).zeroExtend 64,
      x25 := (drawWord tape1 24).zeroExtend 64, x26 := (drawWord tape1 26).zeroExtend 64, x29 := spF + 0x1c90#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h25 := hx25) (h26 := hx26) (h29 := hx29) (hsp := hsp)]; dsimp only [spF]
  coins4_quad ctx, hpl, hctx, dqTape, rb0, np1, tape1, hsimd, 0xe98, 28, 0xeb0, 29, 0xec8, 30, 0xee0, 31
  sym_bind_regs rOut; exact Reaches.mono_pre (by sep_perm) (hk rOut rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd)

set_option maxHeartbeats 400000 in
private theorem pack_part_a_ee4_to_f4c {rb0 r32 : MachineRegs} {rem : Nat} {Keep : SepProp} {post : BitVec 64 → SepProp}
    (sretPtr : BitVec 64) (tape1 : List (BitVec 8)) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat)
    (hsp : r32.sp = rb0.sp - 7408#64) (hx19 : r32.x19 = sretPtr) (hx20 : r32.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : r32.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx22 : r32.x22 = (drawWord tape1 25).zeroExtend 64) (hx23 : r32.x23 = (drawWord tape1 27).zeroExtend 64) (hx24 : r32.x24 = (drawWord tape1 30).zeroExtend 64)
    (hx25 : r32.x25 = (drawWord tape1 24).zeroExtend 64) (hx26 : r32.x26 = (drawWord tape1 26).zeroExtend 64) (hx27 : r32.x27 = (drawWord tape1 28).zeroExtend 64)
    (hx28 : r32.x28 = (drawWord tape1 29).zeroExtend 64) (hx29 : r32.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r32)
    (hk : ∀ rMid : MachineRegs, let spF := rb0.sp - 7408#64
      rMid.sp = spF → rMid.x0 = spF + 0x9c0#64 → rMid.x1 = spF + 0xfe0#64 →
      rMid.x19 = sretPtr → rMid.x20 = spF + 0x348#64 → rMid.x21 = spF + 0x388#64 → rMid.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rMid →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xf4c#64)
        (ctx ∗ regsOwn rMid ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x3c#64) 40 ∗ ptsToUninit (spF + 0x68#64) 4 ∗
          ptsToU8 (spF + 0xfe0#64) .full ((drawWord tape1 0).truncate 8) ∗ ptsToU8 (spF + 0xfe1#64) .full ((drawWord tape1 1).truncate 8) ∗ ptsToU8 (spF + 0xfe2#64) .full ((drawWord tape1 2).truncate 8) ∗ ptsToU8 (spF + 0xfe3#64) .full ((drawWord tape1 3).truncate 8) ∗
          ptsToU8 (spF + 0xfe4#64) .full ((drawWord tape1 4).truncate 8) ∗ ptsToU8 (spF + 0xfe5#64) .full ((drawWord tape1 5).truncate 8) ∗ ptsToU8 (spF + 0xfe6#64) .full ((drawWord tape1 6).truncate 8) ∗ ptsToU8 (spF + 0xfe7#64) .full ((drawWord tape1 7).truncate 8) ∗
          ptsToU8 (spF + 0xfe8#64) .full ((drawWord tape1 8).truncate 8) ∗ ptsToU8 (spF + 0xfe9#64) .full ((drawWord tape1 9).truncate 8) ∗ ptsToU8 (spF + 0xfea#64) .full ((drawWord tape1 10).truncate 8) ∗
          ptsToU8 (spF + 0xff8#64) .full ((drawWord tape1 24).truncate 8) ∗ ptsToU8 (spF + 0xff9#64) .full ((drawWord tape1 25).truncate 8) ∗ ptsToU8 (spF + 0xffa#64) .full ((drawWord tape1 26).truncate 8) ∗ ptsToU8 (spF + 0xffb#64) .full ((drawWord tape1 27).truncate 8) ∗
          ptsToU8 (spF + 0xffc#64) .full ((drawWord tape1 28).truncate 8) ∗ ptsToU8 (spF + 0xffd#64) .full ((drawWord tape1 29).truncate 8) ∗ ptsToU8 (spF + 0xffe#64) .full ((drawWord tape1 30).truncate 8) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xee4#64)
      (ctx ∗ regsOwn r32 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x68#64) .full (drawWord tape1 0) ∗
        ptsToU32 (spF + 0x60#64) .full (drawWord tape1 1) ∗ ptsToU32 (spF + 0x5c#64) .full (drawWord tape1 2) ∗ ptsToU32 (spF + 0x58#64) .full (drawWord tape1 3) ∗ ptsToU32 (spF + 0x54#64) .full (drawWord tape1 4) ∗
        ptsToU32 (spF + 0x50#64) .full (drawWord tape1 5) ∗ ptsToU32 (spF + 0x4c#64) .full (drawWord tape1 6) ∗ ptsToU32 (spF + 0x48#64) .full (drawWord tape1 7) ∗ ptsToU32 (spF + 0x44#64) .full (drawWord tape1 8) ∗
        ptsToU32 (spF + 0x40#64) .full (drawWord tape1 9) ∗ ptsToU32 (spF + 0x3c#64) .full (drawWord tape1 10) ∗ ptsToUninit (spF + 0xfe0#64) 11 ∗ ptsToUninit (spF + 0xff8#64) 7 ∗ Keep) post := by
  have hcode := hsInit_ctx_code hctx; have _ := hcode; clear hctx; intro spF
  have hu11 : ptsToUninit (spF + 0xfe0#64) 11 = (ptsToUninit (spF + 0xfe0#64) 1 ∗ ptsToUninit (spF + 0xfe1#64) 1 ∗ ptsToUninit (spF + 0xfe2#64) 1 ∗ ptsToUninit (spF + 0xfe3#64) 1 ∗ ptsToUninit (spF + 0xfe4#64) 1 ∗ ptsToUninit (spF + 0xfe5#64) 1 ∗ ptsToUninit (spF + 0xfe6#64) 1 ∗ ptsToUninit (spF + 0xfe7#64) 1 ∗ ptsToUninit (spF + 0xfe8#64) 1 ∗ ptsToUninit (spF + 0xfe9#64) 1 ∗ ptsToUninit (spF + 0xfea#64) 1) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using uninit_seg (spF + 0xfe0#64) [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  have hu7 : ptsToUninit (spF + 0xff8#64) 7 = (ptsToUninit (spF + 0xff8#64) 1 ∗ ptsToUninit (spF + 0xff9#64) 1 ∗ ptsToUninit (spF + 0xffa#64) 1 ∗ ptsToUninit (spF + 0xffb#64) 1 ∗ ptsToUninit (spF + 0xffc#64) 1 ∗ ptsToUninit (spF + 0xffd#64) 1 ∗ ptsToUninit (spF + 0xffe#64) 1) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using uninit_seg (spF + 0xff8#64) [1, 1, 1, 1, 1, 1, 1]
  have hp5 : (ptsToU32 (spF + 0x3c#64) .full (drawWord tape1 10) ∗ ptsToU32 (spF + 0x40#64) .full (drawWord tape1 9) ∗ ptsToU32 (spF + 0x44#64) .full (drawWord tape1 8) ∗ ptsToU32 (spF + 0x48#64) .full (drawWord tape1 7) ∗
      ptsToU32 (spF + 0x4c#64) .full (drawWord tape1 6) ∗ ptsToU32 (spF + 0x50#64) .full (drawWord tape1 5) ∗ ptsToU32 (spF + 0x54#64) .full (drawWord tape1 4) ∗ ptsToU32 (spF + 0x58#64) .full (drawWord tape1 3) ∗
      ptsToU32 (spF + 0x5c#64) .full (drawWord tape1 2) ∗ ptsToU32 (spF + 0x60#64) .full (drawWord tape1 1)) ⊢
      ptsTo (spF + 0x3c#64) .full (leBytes32 (drawWord tape1 10) ++ leBytes32 (drawWord tape1 9)) ∗ ptsTo (spF + 0x44#64) .full (leBytes32 (drawWord tape1 8) ++ leBytes32 (drawWord tape1 7)) ∗
      ptsTo (spF + 0x4c#64) .full (leBytes32 (drawWord tape1 6) ++ leBytes32 (drawWord tape1 5)) ∗ ptsTo (spF + 0x54#64) .full (leBytes32 (drawWord tape1 4) ++ leBytes32 (drawWord tape1 3)) ∗
      ptsTo (spF + 0x5c#64) .full (leBytes32 (drawWord tape1 2) ++ leBytes32 (drawWord tape1 1)) := by
    simp only [← ptsToU32_pair_eq, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  sep_rw [Entails.of_eq hu11]; sep_rw [Entails.of_eq hu7]; refine reaches_apply_sub hp5 (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields r32 { r32 with
      sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64, x22 := (drawWord tape1 25).zeroExtend 64,
      x23 := (drawWord tape1 27).zeroExtend 64, x24 := (drawWord tape1 30).zeroExtend 64, x25 := (drawWord tape1 24).zeroExtend 64,
      x26 := (drawWord tape1 26).zeroExtend 64, x27 := (drawWord tape1 28).zeroExtend 64, x28 := (drawWord tape1 29).zeroExtend 64, x29 := spF + 0x1c90#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h23 := hx23) (h24 := hx24) (h25 := hx25) (h26 := hx26) (h27 := hx27) (h28 := hx28) (h29 := hx29) (hsp := hsp)]
  dsimp only [spF]; clear hu11 hu7 hp5; sym_steps to 0xf4c; sym_bind_regs rMid; dsimp only [ptsToU32]
  refine reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 10) ++ leBytes32 (drawWord tape1 9)) ((rb0.sp - 7408#64) + 0x3c#64) 8 rfl (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 8) ++ leBytes32 (drawWord tape1 7)) ((rb0.sp - 7408#64) + 0x44#64) 8 rfl (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 6) ++ leBytes32 (drawWord tape1 5)) ((rb0.sp - 7408#64) + 0x4c#64) 8 rfl (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 4) ++ leBytes32 (drawWord tape1 3)) ((rb0.sp - 7408#64) + 0x54#64) 8 rfl (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 2) ++ leBytes32 (drawWord tape1 1)) ((rb0.sp - 7408#64) + 0x5c#64) 8 rfl (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 0)) ((rb0.sp - 7408#64) + 0x68#64) 4 rfl (by sep_frame; exact Entails.rfl) ?_)))))
  have hm3c := uninit_seg ((rb0.sp - 7408#64) + 0x3c#64) [8, 8, 8, 8, 8] (N := 40)
  exact Reaches.mono_pre (by rw [hm3c]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) (hk rMid rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

set_option maxHeartbeats 400000 in
private theorem pack_part_b_f4c_to_fac {rb0 rMid : MachineRegs} {rem : Nat} {Keep : SepProp} {post : BitVec 64 → SepProp}
    (sretPtr : BitVec 64) (tape1 : List (BitVec 8)) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat)
    (hsp : rMid.sp = rb0.sp - 7408#64) (hx0 : rMid.x0 = (rb0.sp - 7408#64) + 0x9c0#64) (hx1 : rMid.x1 = (rb0.sp - 7408#64) + 0xfe0#64)
    (hx19 : rMid.x19 = sretPtr) (hx20 : rMid.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rMid.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx29 : rMid.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rMid)
    (hk : ∀ rFac : MachineRegs, let spF := rb0.sp - 7408#64
      rFac.sp = spF → rFac.x0 = spF + 0x9c0#64 → rFac.x1 = spF + 0xfe0#64 → rFac.x8 = spF + 0x1600#64 →
      rFac.x19 = sretPtr → rFac.x20 = spF + 0x348#64 → rFac.x21 = spF + 0x388#64 → rFac.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rFac →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xfac#64)
        (ctx ∗ regsOwn rFac ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 52 ∗ ptsToUninit (spF + 0x1600#64) 4 ∗
          ptsToU8 (spF + 0xfeb#64) .full ((drawWord tape1 11).truncate 8) ∗ ptsToU8 (spF + 0xfec#64) .full ((drawWord tape1 12).truncate 8) ∗ ptsToU8 (spF + 0xfed#64) .full ((drawWord tape1 13).truncate 8) ∗ ptsToU8 (spF + 0xfee#64) .full ((drawWord tape1 14).truncate 8) ∗
          ptsToU8 (spF + 0xfef#64) .full ((drawWord tape1 15).truncate 8) ∗ ptsToU8 (spF + 0xff0#64) .full ((drawWord tape1 16).truncate 8) ∗ ptsToU8 (spF + 0xff1#64) .full ((drawWord tape1 17).truncate 8) ∗ ptsToU8 (spF + 0xff2#64) .full ((drawWord tape1 18).truncate 8) ∗
          ptsToU8 (spF + 0xff3#64) .full ((drawWord tape1 19).truncate 8) ∗ ptsToU8 (spF + 0xff4#64) .full ((drawWord tape1 20).truncate 8) ∗ ptsToU8 (spF + 0xff5#64) .full ((drawWord tape1 21).truncate 8) ∗ ptsToU8 (spF + 0xff6#64) .full ((drawWord tape1 22).truncate 8) ∗
          ptsToU8 (spF + 0xff7#64) .full ((drawWord tape1 23).truncate 8) ∗ ptsToU8 (spF + 0xfff#64) .full ((drawWord tape1 31).truncate 8) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xf4c#64)
      (ctx ∗ regsOwn rMid ∗ StackBelow spF rem ∗
        ptsToU32 (spF + 0x38#64) .full (drawWord tape1 11) ∗ ptsToU32 (spF + 0x34#64) .full (drawWord tape1 12) ∗ ptsToU32 (spF + 0x30#64) .full (drawWord tape1 13) ∗ ptsToU32 (spF + 0x2c#64) .full (drawWord tape1 14) ∗
        ptsToU32 (spF + 0x28#64) .full (drawWord tape1 15) ∗ ptsToU32 (spF + 0x24#64) .full (drawWord tape1 16) ∗ ptsToU32 (spF + 0x20#64) .full (drawWord tape1 17) ∗ ptsToU32 (spF + 0x1c#64) .full (drawWord tape1 18) ∗
        ptsToU32 (spF + 0x18#64) .full (drawWord tape1 19) ∗ ptsToU32 (spF + 0x14#64) .full (drawWord tape1 20) ∗ ptsToU32 (spF + 0x10#64) .full (drawWord tape1 21) ∗ ptsToU32 (spF + 0x0c#64) .full (drawWord tape1 22) ∗
        ptsToU32 (spF + 0x08#64) .full (drawWord tape1 23) ∗ ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 31) ∗ ptsToUninit (spF + 0xfeb#64) 13 ∗ ptsToUninit (spF + 0xfff#64) 1 ∗ Keep) post := by
  have hcode := hsInit_ctx_code hctx; have _ := hcode; clear hctx; intro spF
  have hu13 : ptsToUninit (spF + 0xfeb#64) 13 = (ptsToUninit (spF + 0xfeb#64) 1 ∗ ptsToUninit (spF + 0xfec#64) 1 ∗ ptsToUninit (spF + 0xfed#64) 1 ∗ ptsToUninit (spF + 0xfee#64) 1 ∗ ptsToUninit (spF + 0xfef#64) 1 ∗ ptsToUninit (spF + 0xff0#64) 1 ∗ ptsToUninit (spF + 0xff1#64) 1 ∗ ptsToUninit (spF + 0xff2#64) 1 ∗ ptsToUninit (spF + 0xff3#64) 1 ∗ ptsToUninit (spF + 0xff4#64) 1 ∗ ptsToUninit (spF + 0xff5#64) 1 ∗ ptsToUninit (spF + 0xff6#64) 1 ∗ ptsToUninit (spF + 0xff7#64) 1) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using uninit_seg (spF + 0xfeb#64) [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  have hp6 : (ptsToU32 (spF + 0x0c#64) .full (drawWord tape1 22) ∗ ptsToU32 (spF + 0x10#64) .full (drawWord tape1 21) ∗ ptsToU32 (spF + 0x14#64) .full (drawWord tape1 20) ∗ ptsToU32 (spF + 0x18#64) .full (drawWord tape1 19) ∗
      ptsToU32 (spF + 0x1c#64) .full (drawWord tape1 18) ∗ ptsToU32 (spF + 0x20#64) .full (drawWord tape1 17) ∗ ptsToU32 (spF + 0x24#64) .full (drawWord tape1 16) ∗ ptsToU32 (spF + 0x28#64) .full (drawWord tape1 15) ∗
      ptsToU32 (spF + 0x2c#64) .full (drawWord tape1 14) ∗ ptsToU32 (spF + 0x30#64) .full (drawWord tape1 13) ∗ ptsToU32 (spF + 0x34#64) .full (drawWord tape1 12) ∗ ptsToU32 (spF + 0x38#64) .full (drawWord tape1 11)) ⊢
      ptsTo (spF + 0x0c#64) .full (leBytes32 (drawWord tape1 22) ++ leBytes32 (drawWord tape1 21)) ∗ ptsTo (spF + 0x14#64) .full (leBytes32 (drawWord tape1 20) ++ leBytes32 (drawWord tape1 19)) ∗
      ptsTo (spF + 0x1c#64) .full (leBytes32 (drawWord tape1 18) ++ leBytes32 (drawWord tape1 17)) ∗ ptsTo (spF + 0x24#64) .full (leBytes32 (drawWord tape1 16) ++ leBytes32 (drawWord tape1 15)) ∗
      ptsTo (spF + 0x2c#64) .full (leBytes32 (drawWord tape1 14) ++ leBytes32 (drawWord tape1 13)) ∗ ptsTo (spF + 0x34#64) .full (leBytes32 (drawWord tape1 12) ++ leBytes32 (drawWord tape1 11)) := by
    simp only [← ptsToU32_pair_eq, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  sep_rw [Entails.of_eq hu13]; refine reaches_apply_sub hp6 (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields rMid { rMid with
      sp := spF, x0 := spF + 0x9c0#64, x1 := spF + 0xfe0#64, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64, x29 := spF + 0x1c90#64 }
    (h0 := hx0) (h1 := hx1) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h29 := hx29) (hsp := hsp)]
  dsimp only [spF]; clear hu13 hp6; sym_steps to 0xfac; sym_bind_regs rFac; dsimp only [ptsToU32]
  refine reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 23)) ((rb0.sp - 7408#64) + 0x08#64) 4 rfl (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 22) ++ leBytes32 (drawWord tape1 21)) ((rb0.sp - 7408#64) + 0x0c#64) 8 rfl (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 20) ++ leBytes32 (drawWord tape1 19)) ((rb0.sp - 7408#64) + 0x14#64) 8 rfl (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 18) ++ leBytes32 (drawWord tape1 17)) ((rb0.sp - 7408#64) + 0x1c#64) 8 rfl (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 16) ++ leBytes32 (drawWord tape1 15)) ((rb0.sp - 7408#64) + 0x24#64) 8 rfl (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 14) ++ leBytes32 (drawWord tape1 13)) ((rb0.sp - 7408#64) + 0x2c#64) 8 rfl (by sep_frame; exact Entails.rfl)
              (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 12) ++ leBytes32 (drawWord tape1 11)) ((rb0.sp - 7408#64) + 0x34#64) 8 rfl (by sep_frame; exact Entails.rfl)
                (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 31)) ((rb0.sp - 7408#64) + 0x1600#64) 4 rfl (by sep_frame; exact Entails.rfl) ?_)))))))
  have hm08 := uninit_seg ((rb0.sp - 7408#64) + 0x08#64) [4, 8, 8, 8, 8, 8, 8] (N := 52)
  exact Reaches.mono_pre (by rw [hm08]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) (hk rFac rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

set_option maxHeartbeats 400000 in
private theorem initiate_coins_all_b88_to_fac {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac} {Keep : SepProp} {post : BitVec 64 → SepProp}
    (sretPtr np1 : BitVec 64) (tape1 : List (BitVec 8)) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 80 ≤ rem)
    (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rb.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx29 : rb.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ rFac : MachineRegs, let spF := rb0.sp - 7408#64
      rFac.sp = spF → rFac.x0 = spF + 0x9c0#64 → rFac.x1 = spF + 0xfe0#64 → rFac.x8 = spF + 0x1600#64 →
      rFac.x19 = sretPtr → rFac.x20 = spF + 0x348#64 → rFac.x21 = spF + 0x388#64 → rFac.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rFac →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xfac#64)
        (ctx ∗ regsOwn rFac ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 0x5c ∗ ptsToUninit (spF + 0x68#64) 4 ∗
          ptsTo (spF + 0xfe0#64) .full (initKemCoins tape1) ∗ ptsToUninit (spF + 0x1600#64) 4 ∗
          CoinsState pl dqTape (np1 + BitVec.ofNat 64 (min tape1.length 128)) (tape1.drop 128) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xb88#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 0x5c ∗
        ptsToUninit (spF + 0x68#64) 4 ∗ ptsToUninit (spF + 0xfe0#64) 32 ∗ ptsToUninit (spF + 0x1600#64) 4 ∗ CoinsState pl dqTape np1 tape1 ∗ Keep) post := by
  intro spF
  have h08_sp : ptsToUninit (spF + 0x08#64) 0x5c = (ptsToUninit (spF + 0x08#64) 4 ∗ ptsToUninit (spF + 0x0c#64) 16 ∗ ptsToUninit (spF + 0x1c#64) 16 ∗ ptsToUninit (spF + 0x2c#64) 16 ∗ ptsToUninit (spF + 0x3c#64) 16 ∗ ptsToUninit (spF + 0x4c#64) 16 ∗ ptsToUninit (spF + 0x5c#64) 8) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using uninit_seg (spF + 0x08#64) [4, 16, 16, 16, 16, 16, 8]
  have hfe0_4 : ptsToUninit (spF + 0xfe0#64) 32 = (ptsToUninit (spF + 0xfe0#64) 11 ∗ ptsToUninit (spF + 0xfeb#64) 13 ∗ ptsToUninit (spF + 0xff8#64) 7 ∗ ptsToUninit (spF + 0xfff#64) 1) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using uninit_seg (spF + 0xfe0#64) [11, 13, 7, 1]
  sep_rw [Entails.of_eq h08_sp]; sep_rw [Entails.of_eq hfe0_4]; clear h08_sp hfe0_4
  let Ufe := ptsToUninit (spF + 0xfe0#64) 11 ∗ ptsToUninit (spF + 0xfeb#64) 13 ∗ ptsToUninit (spF + 0xff8#64) 7 ∗ ptsToUninit (spF + 0xfff#64) 1
  let B0a := ptsToU32 (spF + 0x68#64) .full (drawWord tape1 0) ∗ ptsToU32 (spF + 0x60#64) .full (drawWord tape1 1) ∗ ptsToU32 (spF + 0x5c#64) .full (drawWord tape1 2)
  let B0b := ptsToU32 (spF + 0x58#64) .full (drawWord tape1 3) ∗ ptsToU32 (spF + 0x54#64) .full (drawWord tape1 4) ∗ ptsToU32 (spF + 0x50#64) .full (drawWord tape1 5) ∗ ptsToU32 (spF + 0x4c#64) .full (drawWord tape1 6)
  let B8a := ptsToU32 (spF + 0x48#64) .full (drawWord tape1 7) ∗ ptsToU32 (spF + 0x44#64) .full (drawWord tape1 8) ∗ ptsToU32 (spF + 0x40#64) .full (drawWord tape1 9) ∗ ptsToU32 (spF + 0x3c#64) .full (drawWord tape1 10)
  let B8b := ptsToU32 (spF + 0x38#64) .full (drawWord tape1 11) ∗ ptsToU32 (spF + 0x34#64) .full (drawWord tape1 12) ∗ ptsToU32 (spF + 0x30#64) .full (drawWord tape1 13) ∗ ptsToU32 (spF + 0x2c#64) .full (drawWord tape1 14)
  let B16a := ptsToU32 (spF + 0x28#64) .full (drawWord tape1 15) ∗ ptsToU32 (spF + 0x24#64) .full (drawWord tape1 16) ∗ ptsToU32 (spF + 0x20#64) .full (drawWord tape1 17) ∗ ptsToU32 (spF + 0x1c#64) .full (drawWord tape1 18)
  let B16b := ptsToU32 (spF + 0x18#64) .full (drawWord tape1 19) ∗ ptsToU32 (spF + 0x14#64) .full (drawWord tape1 20) ∗ ptsToU32 (spF + 0x10#64) .full (drawWord tape1 21) ∗ ptsToU32 (spF + 0x0c#64) .full (drawWord tape1 22)
  let OutA := ptsToU8 (spF + 0xfe0#64) .full ((drawWord tape1 0).truncate 8) ∗ ptsToU8 (spF + 0xfe1#64) .full ((drawWord tape1 1).truncate 8) ∗ ptsToU8 (spF + 0xfe2#64) .full ((drawWord tape1 2).truncate 8) ∗ ptsToU8 (spF + 0xfe3#64) .full ((drawWord tape1 3).truncate 8) ∗ ptsToU8 (spF + 0xfe4#64) .full ((drawWord tape1 4).truncate 8) ∗ ptsToU8 (spF + 0xfe5#64) .full ((drawWord tape1 5).truncate 8) ∗ ptsToU8 (spF + 0xfe6#64) .full ((drawWord tape1 6).truncate 8) ∗ ptsToU8 (spF + 0xfe7#64) .full ((drawWord tape1 7).truncate 8) ∗ ptsToU8 (spF + 0xfe8#64) .full ((drawWord tape1 8).truncate 8) ∗ ptsToU8 (spF + 0xfe9#64) .full ((drawWord tape1 9).truncate 8) ∗ ptsToU8 (spF + 0xfea#64) .full ((drawWord tape1 10).truncate 8) ∗ ptsToU8 (spF + 0xff8#64) .full ((drawWord tape1 24).truncate 8) ∗ ptsToU8 (spF + 0xff9#64) .full ((drawWord tape1 25).truncate 8) ∗ ptsToU8 (spF + 0xffa#64) .full ((drawWord tape1 26).truncate 8) ∗ ptsToU8 (spF + 0xffb#64) .full ((drawWord tape1 27).truncate 8) ∗ ptsToU8 (spF + 0xffc#64) .full ((drawWord tape1 28).truncate 8) ∗ ptsToU8 (spF + 0xffd#64) .full ((drawWord tape1 29).truncate 8) ∗ ptsToU8 (spF + 0xffe#64) .full ((drawWord tape1 30).truncate 8)
  refine Reaches.mono_pre (by dsimp only [spF, Ufe]; sep_perm)
    (initiate_coins_0_to_3 (rb0 := rb0) (rb := rb) (rem := rem) (dqTape := dqTape)
      (Keep := ptsToUninit (spF + 0x08#64) 4 ∗ ptsToUninit (spF + 0x0c#64) 16 ∗ ptsToUninit (spF + 0x1c#64) 16 ∗ ptsToUninit (spF + 0x2c#64) 16 ∗ ptsToUninit (spF + 0x3c#64) 16 ∗ ptsToUninit (spF + 0x4c#64) 16 ∗ Ufe ∗ Keep)
      np1 tape1 hpl hctx hsp0 hf_le hrem hsp hsimd fun r4 hsp4 cs4 simd4 => ?_)
  refine Reaches.mono_pre (by dsimp only [spF, B0a]; sep_perm)
    (initiate_coins_4_to_7 (rb0 := rb0) (rb := r4) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ ptsToUninit (spF + 0x08#64) 4 ∗ ptsToUninit (spF + 0x0c#64) 16 ∗ ptsToUninit (spF + 0x1c#64) 16 ∗ ptsToUninit (spF + 0x2c#64) 16 ∗ ptsToUninit (spF + 0x3c#64) 16 ∗ Ufe ∗ Keep)
      np1 tape1 hpl hctx hsp0 hf_le hrem hsp4 simd4 fun r8 hsp8 cs8 simd8 => ?_); replace cs8 := coinsFrameEq_trans cs4 cs8
  refine Reaches.mono_pre (by dsimp only [spF, B0a, B0b]; sep_perm)
    (initiate_coins_8_to_11 (rb0 := rb0) (rb := r8) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ B0b ∗ ptsToUninit (spF + 0x08#64) 4 ∗ ptsToUninit (spF + 0x0c#64) 16 ∗ ptsToUninit (spF + 0x1c#64) 16 ∗ ptsToUninit (spF + 0x2c#64) 16 ∗ Ufe ∗ Keep)
      np1 tape1 hpl hctx hsp0 hf_le hrem hsp8 simd8 fun r12 hsp12 cs12 simd12 => ?_); replace cs12 := coinsFrameEq_trans cs8 cs12
  refine Reaches.mono_pre (by dsimp only [spF, B0a, B0b, B8a]; sep_perm)
    (initiate_coins_12_to_15 (rb0 := rb0) (rb := r12) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ B0b ∗ B8a ∗ ptsToUninit (spF + 0x08#64) 4 ∗ ptsToUninit (spF + 0x0c#64) 16 ∗ ptsToUninit (spF + 0x1c#64) 16 ∗ Ufe ∗ Keep)
      np1 tape1 hpl hctx hsp0 hf_le hrem hsp12 simd12 fun r16 hsp16 cs16 simd16 => ?_); replace cs16 := coinsFrameEq_trans cs12 cs16
  refine Reaches.mono_pre (by dsimp only [spF, B0a, B0b, B8a, B8b]; sep_perm)
    (initiate_coins_16_to_19 (rb0 := rb0) (rb := r16) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ B0b ∗ B8a ∗ B8b ∗ ptsToUninit (spF + 0x08#64) 4 ∗ ptsToUninit (spF + 0x0c#64) 16 ∗ Ufe ∗ Keep)
      np1 tape1 hpl hctx hsp0 hf_le hrem hsp16 simd16 fun r20 hsp20 cs20 simd20 => ?_); replace cs20 := coinsFrameEq_trans cs16 cs20
  refine Reaches.mono_pre (by dsimp only [spF, B0a, B0b, B8a, B8b, B16a]; sep_perm)
    (initiate_coins_20_to_23 (rb0 := rb0) (rb := r20) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ B0b ∗ B8a ∗ B8b ∗ B16a ∗ ptsToUninit (spF + 0x08#64) 4 ∗ Ufe ∗ Keep)
      np1 tape1 hpl hctx hsp0 hf_le hrem hsp20 simd20 fun r24 hsp24 cs24 simd24 => ?_); replace cs24 := coinsFrameEq_trans cs20 cs24
  refine Reaches.mono_pre (by dsimp only [spF, B0a, B0b, B8a, B8b, B16a, B16b]; sep_perm)
    (initiate_coins_24_to_27 (rb0 := rb0) (rb := r24) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ B0b ∗ B8a ∗ B8b ∗ B16a ∗ B16b ∗ Ufe ∗ Keep)
      sretPtr np1 tape1 hpl hctx hsp0 hf_le hrem hsp24 (cs24.1.trans hx19) (cs24.2.1.trans hx20) (cs24.2.2.1.trans hx21) (cs24.2.2.2.trans hx29) simd24
      fun r28 hsp28 h19_28 h20_28 h21_28 h22_28 h25_28 h26_28 h29_28 simd28 => ?_)
  refine Reaches.mono_pre (by dsimp only [spF]; sep_perm)
    (initiate_coins_28_to_31 (rb0 := rb0) (rb := r28) (rem := rem) (dqTape := dqTape)
      (Keep := ptsToU32 (spF + 0x08#64) .full (drawWord tape1 23) ∗ B0a ∗ B0b ∗ B8a ∗ B8b ∗ B16a ∗ B16b ∗ Ufe ∗ Keep)
      sretPtr np1 tape1 hpl hctx hsp0 hf_le hrem hsp28 h19_28 h20_28 h21_28 h22_28 h25_28 h26_28 h29_28 simd28
      fun r32 hsp32 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 simd32 => ?_)
  let CS32 := CoinsState pl dqTape (np1 + BitVec.ofNat 64 (min tape1.length 128)) (tape1.drop 128)
  refine Reaches.mono_pre (by dsimp only [spF, B0a, B0b, B8a, Ufe, CS32]; sep_perm)
    (pack_part_a_ee4_to_f4c (rb0 := rb0) (r32 := r32) (rem := rem)
      (Keep := ptsToU32 (spF + 0x08#64) .full (drawWord tape1 23) ∗ B8b ∗ B16a ∗ B16b ∗ ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 31) ∗ ptsToUninit (spF + 0xfeb#64) 13 ∗ ptsToUninit (spF + 0xfff#64) 1 ∗ CS32 ∗ Keep)
      sretPtr tape1 hctx hsp0 hf_le hsp32 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 simd32
      fun rMid hspM h0M h1M h19M h20M h21M h29M simdM => ?_)
  refine Reaches.mono_pre (by dsimp only [spF, B8b, B16a, B16b, OutA]; sep_perm)
    (pack_part_b_f4c_to_fac (rb0 := rb0) (rMid := rMid) (rem := rem)
      (Keep := ptsToUninit (spF + 0x3c#64) 40 ∗ ptsToUninit (spF + 0x68#64) 4 ∗ OutA ∗ CS32 ∗ Keep)
      sretPtr tape1 hctx hsp0 hf_le hspM h0M h1M h19M h20M h21M h29M simdM
      fun rFac hspF h0 h1 h8 h19F h20F h21F h29F simdF => ?_)
  dsimp only [OutA, CS32]
  refine reaches_apply_sub (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using join_kem_coins_32 (spF + 0xfe0#64) tape1) (by sep_frame; exact Entails.rfl) ?_
  have hm_all := uninit_seg (spF + 0x08#64) [52, 40] (N := 0x5c)
  exact Reaches.mono_pre (by rw [hm_all]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) (hk rFac hspF h0 h1 h8 h19F h20F h21F h29F simdF)

/-! ## 3. `encapsulate` & `HandshakeKeys::derive` (`+0x0fac..+0x109c`) -/

private theorem reaches_reset_tail_994 {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (spF ctBuf secBuf secLenWord : BitVec 64) {kpkRaw ctBs ssBs : List (BitVec 8)}
    (hkpk_len : kpkRaw.length = 1568) (hct_len : ctBs.length = 1568)
    (hperm : P ⊢ (ptsToUninit (spF + 0x994#64) 0x2c ∗ ptsTo (spF + 0x9c0#64) .full kpkRaw ∗
      ptsTo (spF + 0xfe0#64) .full ctBs ∗ ptsToU64 (spF + 0x1600#64) .full ctBuf ∗
      ptsToU64 (spF + 0x1608#64) .full 1568#64 ∗ ptsToUninit (spF + 0x1610#64) 1552 ∗
      ptsToU128 (spF + 0x1c20#64) .full (word128OfBytesLE ssBs 0) ∗ ptsToU128 (spF + 0x1c30#64) .full (word128OfBytesLE (ssBs.drop 16) 0) ∗
      ptsTo (spF + 0x1c40#64) .full (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
      ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗ ptsToU64 (spF + 0x1c70#64) .full secLenWord ∗
      ptsToUninit (spF + 0x1c78#64) 0x18) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x994#64) 0x12fc ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [ptsToU64, ptsToU128]
  refine reaches_forget_ptsTo_len (bs := kpkRaw) (spF + 0x9c0#64) 1568 hkpk_len (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (bs := ctBs) (spF + 0xfe0#64) 1568 hct_len (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (bs := leBytes64 ctBuf) (spF + 0x1600#64) 8 rfl (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (bs := leBytes64 1568#64) (spF + 0x1608#64) 8 rfl (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (bs := leBytes128 (word128OfBytesLE ssBs 0)) (spF + 0x1c20#64) 16 rfl (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (bs := leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) (spF + 0x1c30#64) 16 rfl (by sep_frame; exact Entails.rfl)
              (reaches_forget_ptsTo_len (bs := leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) (spF + 0x1c40#64) 32 rfl (by sep_frame; exact Entails.rfl)
                (reaches_forget_ptsTo_len (bs := leBytes64 192#64 ++ leBytes64 secBuf) (spF + 0x1c60#64) 16 rfl (by sep_frame; exact Entails.rfl)
                  (reaches_forget_ptsTo_len (bs := leBytes64 secLenWord) (spF + 0x1c70#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_))))))))
  have hm994 := uninit_seg (spF + 0x994#64) [0x2c, 1568, 1568, 8, 8, 1552, 16, 16, 32, 16, 8, 0x18] (N := 0x12fc)
  exact Reaches.mono_pre (by rw [hm994]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) hk

set_option maxHeartbeats 400000 in
private theorem initiate_derive_1074_to_109c {Rest : SepProp} {rb0 rD0 : MachineRegs} {rem paS saS : Nat} {post : BitVec 64 → SepProp}
    (sretPtr ctPtr ctLen ctBuf secBuf : BitVec 64) (kpkRaw ctBs ssBs dh1 dh2 dh3 : List (BitVec 8)) (dh4Opt : Option (List (BitVec 8)))
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed + pops.callStack ≤ rem)
    (hkpk_len : kpkRaw.length = 1568) (hct_len : ctBs.length = 1568) (hss_len : ssBs.length = 32)
    (hsec_len : (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Opt.getD []).length = 128 ∨
      (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Opt.getD []).length = 160)
    (hsec_ne : secBuf ≠ 0#64) (hsec_bnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hsp : rD0.sp = rb0.sp - 7408#64) (hx19 : rD0.x19 = sretPtr) (hx20 : rD0.x20 = (rb0.sp - 7408#64) + 0x348#64)
    (hx21 : rD0.x21 = (rb0.sp - 7408#64) + 0x388#64) (hx25 : rD0.x25 = secBuf) (hx27 : rD0.x27 = 192#64)
    (hx28 : rD0.x28 = BitVec.ofNat 64 (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Opt.getD []).length)
    (hx29 : rD0.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rD0)
    (hok : ∀ rEnd : MachineRegs, let spF := rb0.sp - 7408#64
      let (rk, ck, pqrKey) := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs)
      rEnd.sp = spF → rEnd.x19 = sretPtr → rEnd.x20 = spF + 0x348#64 → rEnd.x21 = spF + 0x388#64 → rEnd.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rEnd →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x109c#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow spF rem ∗ ptsToUninit spF 0x60 ∗ ptsToU64 (spF + 0x60#64) .full ctPtr ∗
          ptsToU64 (spF + 0x68#64) .full ctLen ∗ HandshakeKeysAt (spF + 0x930#64) .full rk ck pqrKey ∗
          ptsToUninit (spF + 0x994#64) 0x12fc ∗ m.Heap paS saS ∗ Rest) post) :
    let spF := rb0.sp - 7408#64; let secPrefix := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Opt.getD []
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1074#64)
      (ctx ∗ regsOwn rD0 ∗ StackBelow spF rem ∗ ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 0x58 ∗
        ptsTo (spF + 0x60#64) .full (leBytes64 ctPtr ++ leBytes64 ctLen) ∗ ptsToUninit (spF + 0x930#64) 100 ∗ ptsToUninit (spF + 0x994#64) 0x2c ∗
        ptsTo (spF + 0x9c0#64) .full kpkRaw ∗ ptsTo (spF + 0xfe0#64) .full ctBs ∗ ptsToU64 (spF + 0x1600#64) .full ctBuf ∗
        ptsToU64 (spF + 0x1608#64) .full 1568#64 ∗ ptsToUninit (spF + 0x1610#64) 1552 ∗
        ptsToU128 (spF + 0x1c20#64) .full (word128OfBytesLE ssBs 0) ∗ ptsToU128 (spF + 0x1c30#64) .full (word128OfBytesLE (ssBs.drop 16) 0) ∗
        ptsTo (spF + 0x1c40#64) .full (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
        ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗ ptsToU64 (spF + 0x1c70#64) .full (BitVec.ofNat 64 secPrefix.length) ∗
        ptsToUninit (spF + 0x1c78#64) 0x18 ∗ ptsTo secBuf .full secPrefix ∗
        ptsTo (secBuf + BitVec.ofNat 64 secPrefix.length) .full (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 (secPrefix.length + 32)) (160 - secPrefix.length) ∗ m.Block secBuf 192 ∗ m.Heap paS saS ∗ Rest) post := by
  have hcode := hsInit_ctx_code hctx; clear hctx; have hv_der := hpl.no_veneers handshakeInitiateAtom.id 0x1084
  have hv_f3 := hpl.no_veneers handshakeInitiateAtom.id 0x1098
  have _ := hcode; have _ := hv_der; have _ := hv_f3; have _ := hsp0; have _ := hf_le; have _ := hrem; have _ := hsec_ne; have _ := hsec_bnd
  intro spF secPrefix; have hsec_len' : secPrefix.length = 128 ∨ secPrefix.length = 160 := hsec_len
  have hsec_join : (ptsTo secBuf .full secPrefix ∗ ptsTo (secBuf + BitVec.ofNat 64 secPrefix.length) .full
      (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0))) =
      ptsTo secBuf .full (initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs) := by
    rw [← ptsToU128_pair_eq, ← split32_16_16 _ hss_len]
    exact (ptsTo_append (addr := secBuf) (dq := .full) (bs1 := secPrefix) (bs2 := ssBs) (by rw [hss_len]; rcases hsec_len' with h | h <;> (rw [h]; decide))).symm
  sep_rw [Entails.of_eq hsec_join]
  have hsecrets_len : (initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs).length = secPrefix.length + 32 := by change (secPrefix ++ ssBs).length = _; simp [hss_len]
  rw [regs_eq_of_fields rD0 { rD0 with
      sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64, x25 := secBuf, x27 := 192#64,
      x28 := BitVec.ofNat 64 secPrefix.length, x29 := spF + 0x1c90#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h25 := hx25) (h27 := hx27) (h28 := hx28) (h29 := hx29) (hsp := hsp)]; dsimp only [spF]
  sym_steps to 0x1084; sym_bind_regs rDer
  rw [regs_eq_of_fields rDer { rDer with x1 := BitVec.ofNat 64 (initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs).length } (h1 := by dsimp only [rDer]; rw [hsecrets_len]; fast_bv)]
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.handshake_keys_derive_ok ((rb0.sp - 7408#64) + 0x930#64) secBuf .full (initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs) paS saS)
  have hcsD := ‹CalleeSavedPreserved _ _›
  refine reaches_forget_ptsTo_len (bs := initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs) secBuf (secPrefix.length + 32) hsecrets_len (by sep_frame; exact Entails.rfl)
    (reaches_merge_uninit secBuf (secPrefix.length + 32) (160 - secPrefix.length) (by rcases hsec_len' with h | h <;> (rw [h]; pm_omega)) (by sep_frame; exact Entails.rfl) ?_)
  rw [show (secPrefix.length + 32) + (160 - secPrefix.length) = 192 by rcases hsec_len' with h | h <;> rw [h]]
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x1098; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_hrm_ctx m secBuf 192 paS saS hpl hs.runtimeCtx hm)
  have hcsF3 := ‹CalleeSavedPreserved _ _›; sym_bind_regs rEnd
  refine reaches_reset_tail_994 (rb0.sp - 7408#64) ctBuf secBuf (BitVec.ofNat 64 secPrefix.length) hkpk_len hct_len (by sep_frame; exact Entails.rfl)
    (reaches_merge_uninit (rb0.sp - 7408#64) 8 0x58 (by decide) (by sep_frame; exact Entails.rfl) ?_)
  simp only [Nat.reduceAdd, ← ptsToU64_pair_eq ((rb0.sp - 7408#64) + 0x60#64), BitVec.add_assoc, BitVec.reduceAdd]
  exact Reaches.mono_pre (by sep_perm) (hok rEnd rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsD)) hcsF3))

set_option maxHeartbeats 400000 in
private theorem initiate_post_serialize_102c_to_109c {Rest : SepProp} {rb0 rSer : MachineRegs} {rem paS saS : Nat} {post : BitVec 64 → SepProp}
    (sretPtr ctPtr ctLen ctBuf ssBuf secBuf : BitVec 64) (kpkRaw ctBs ssBs dh1 dh2 dh3 : List (BitVec 8)) (dh4Opt : Option (List (BitVec 8)))
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed + pops.callStack ≤ rem)
    (hkpk_len : kpkRaw.length = 1568) (hct_len : ctBs.length = 1568) (hss_len : ssBs.length = 32)
    (hsec_len : (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Opt.getD []).length = 128 ∨
      (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Opt.getD []).length = 160)
    (hsec_ne : secBuf ≠ 0#64) (hsec_bnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hct_ne : ctBuf ≠ 0#64) (hss_ne : ssBuf ≠ 0#64) (hss_bnd : ssBuf.toNat + 32 ≤ 2 ^ 64)
    (hsp : rSer.sp = rb0.sp - 7408#64) (hx0 : rSer.x0 = ctPtr) (hx1 : rSer.x1 = ctLen)
    (hx19 : rSer.x19 = sretPtr) (hx20 : rSer.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rSer.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx25 : rSer.x25 = ctBuf) (hx26 : rSer.x26 = ssBuf) (hx29 : rSer.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rSer)
    (hok : ∀ rEnd : MachineRegs, let spF := rb0.sp - 7408#64
      let (rk, ck, pqrKey) := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs)
      rEnd.sp = spF → rEnd.x19 = sretPtr → rEnd.x20 = spF + 0x348#64 → rEnd.x21 = spF + 0x388#64 → rEnd.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rEnd →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x109c#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow spF rem ∗ ptsToUninit spF 0x60 ∗ ptsToU64 (spF + 0x60#64) .full ctPtr ∗
          ptsToU64 (spF + 0x68#64) .full ctLen ∗ HandshakeKeysAt (spF + 0x930#64) .full rk ck pqrKey ∗
          ptsToUninit (spF + 0x994#64) 0x12fc ∗ m.Heap paS saS ∗ Rest) post) :
    let spF := rb0.sp - 7408#64; let secPrefix := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Opt.getD []
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x102c#64)
      (ctx ∗ regsOwn rSer ∗ StackBelow spF rem ∗ ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 0x58 ∗
        ptsToUninit (spF + 0x60#64) 8 ∗ ptsToUninit (spF + 0x68#64) 8 ∗ ptsToUninit (spF + 0x930#64) 100 ∗ ptsToUninit (spF + 0x994#64) 0x2c ∗
        ptsTo (spF + 0x9c0#64) .full kpkRaw ∗ ptsTo (spF + 0xfe0#64) .full ctBs ∗ ptsToU64 (spF + 0x1600#64) .full ctBuf ∗
        ptsToU64 (spF + 0x1608#64) .full 1568#64 ∗ ptsToUninit (spF + 0x1610#64) 1552 ∗
        ptsToU128 (spF + 0x1c20#64) .full (word128OfBytesLE ssBs 0) ∗ ptsToU128 (spF + 0x1c30#64) .full (word128OfBytesLE (ssBs.drop 16) 0) ∗
        ptsTo (spF + 0x1c40#64) .full (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
        ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗ ptsToU64 (spF + 0x1c70#64) .full (BitVec.ofNat 64 secPrefix.length) ∗
        ptsToUninit (spF + 0x1c78#64) 0x18 ∗ ptsToUninit ctBuf 1568 ∗ m.Block ctBuf 1568 ∗
        ptsTo ssBuf .full (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗ m.Block ssBuf 32 ∗
        ptsTo secBuf .full secPrefix ∗ ptsToUninit (secBuf + BitVec.ofNat 64 secPrefix.length) (192 - secPrefix.length) ∗ m.Block secBuf 192 ∗ m.Heap paS saS ∗ Rest) post := by
  have hcode := hsInit_ctx_code hctx; have hv_f1 := hpl.no_veneers handshakeInitiateAtom.id 0x103c; have hv_f2 := hpl.no_veneers handshakeInitiateAtom.id 0x1070
  have _ := hcode; have _ := hv_f1; have _ := hv_f2; have _ := hsp0; have _ := hf_le; have _ := hrem; have _ := hct_ne; have _ := hss_ne; have _ := hss_bnd
  intro spF secPrefix; have hsec_len' : secPrefix.length = 128 ∨ secPrefix.length = 160 := hsec_len
  rw [regs_eq_of_fields rSer { rSer with
      sp := spF, x0 := ctPtr, x1 := ctLen, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64, x25 := ctBuf, x26 := ssBuf, x29 := spF + 0x1c90#64 }
    (h0 := hx0) (h1 := hx1) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h25 := hx25) (h26 := hx26) (h29 := hx29) (hsp := hsp)]; dsimp only [spF]
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x60#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  simp only [Nat.reduceAdd]; sym_steps to 0x103c; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_hrm_ctx m ctBuf 1568 paS saS hpl hs.runtimeCtx hm); have hcsF1 := ‹CalleeSavedPreserved _ _›
  have hsec_uninit : ptsToUninit (secBuf + BitVec.ofNat 64 secPrefix.length) (192 - secPrefix.length) =
      (ptsToUninit (secBuf + BitVec.ofNat 64 secPrefix.length) 32 ∗ ptsToUninit (secBuf + BitVec.ofNat 64 (secPrefix.length + 32)) (160 - secPrefix.length)) := by
    rw [show 192 - secPrefix.length = 32 + (160 - secPrefix.length) by rcases hsec_len' with h | h <;> rw [h],
      ptsToUninit_add (m := 32) (n := 160 - secPrefix.length) (by rcases hsec_len' with h | h <;> (rw [h]; pm_omega)),
      show (secBuf + BitVec.ofNat 64 secPrefix.length) + 32#64 = secBuf + BitVec.ofNat 64 (secPrefix.length + 32) by fast_bv]
  sep_rw [Entails.of_eq hsec_uninit]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_steps to 0x1050; sym_branch hls
  · exfalso; rcases hsec_len' with h | h <;> simp [h] at hls
  · sym_steps to 0x1070
    sep_rw [Entails.of_eq (show ptsTo ssBuf .full (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) = ptsTo ssBuf .full ssBs by rw [← ptsToU128_pair_eq, ← split32_16_16 ssBuf hss_len])]
    refine reaches_forget_ptsTo_len (bs := ssBs) ssBuf 32 hss_len (by sep_frame; exact Entails.rfl) ?_
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (dealloc_no_refund_in_hrm_ctx m ssBuf 32 paS saS hpl hs.runtimeCtx hm); have hcsF2 := ‹CalleeSavedPreserved _ _›; sym_bind_regs rD0
    exact Reaches.mono_pre (by sep_perm)
      (initiate_derive_1074_to_109c (rb0 := rb0) (rD0 := rD0) (rem := rem) (paS := paS) (saS := saS) (Rest := Rest)
        sretPtr ctPtr ctLen ctBuf secBuf kpkRaw ctBs ssBs dh1 dh2 dh3 dh4Opt hpl hctx hm hproto hs hsp0 hf_le hrem
        hkpk_len hct_len hss_len hsec_len hsec_ne hsec_bnd rfl rfl rfl rfl rfl rfl rfl rfl
        (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsF1)) hcsF2) hok)

set_option maxHeartbeats 400000 in
private theorem initiate_encaps_ff0_to_102c {KeepFf0 : SepProp} {rb0 rSs : MachineRegs} {rem pa3a sa3a : Nat} {post : BitVec 64 → SepProp}
    (sretPtr ssBuf : BitVec 64) (ctBs : List (BitVec 8))
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem)
    (hct_len : ctBs.length = 1568) (hpa3a : 415744 ≤ pa3a) (hsa3a : 64 ≤ sa3a)
    (hsp : rSs.sp = rb0.sp - 7408#64) (hx19 : rSs.x19 = sretPtr) (hx20 : rSs.x20 = (rb0.sp - 7408#64) + 0x348#64)
    (hx21 : rSs.x21 = (rb0.sp - 7408#64) + 0x388#64) (hx26 : rSs.x26 = ssBuf) (hx29 : rSs.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rSs)
    (hokFf0 : ∀ (ctPtr ctLen ctBuf : BitVec 64) paS saS (rSer : MachineRegs), let spF := rb0.sp - 7408#64
      ctBuf ≠ 0#64 → pa3a - 415744 ≤ paS → sa3a - 64 ≤ saS → rSer.sp = spF → rSer.x0 = ctPtr → rSer.x1 = ctLen → rSer.x19 = sretPtr →
      rSer.x20 = spF + 0x348#64 → rSer.x21 = spF + 0x388#64 → rSer.x25 = ctBuf → rSer.x26 = ssBuf → rSer.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rSer →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x102c#64)
        (ctx ∗ regsOwn rSer ∗ StackBelow spF rem ∗ ptsTo (spF + 0xfe0#64) .full ctBs ∗ ptsToU64 (spF + 0x1600#64) .full ctBuf ∗
          ptsToU64 (spF + 0x1608#64) .full 1568#64 ∗ ptsToUninit (spF + 0x1610#64) 1552 ∗ BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
          ptsToUninit ctBuf 1568 ∗ m.Block ctBuf 1568 ∗ m.Heap paS saS ∗ KeepFf0) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xff0#64)
      (ctx ∗ regsOwn rSs ∗ StackBelow spF rem ∗ ptsTo (spF + 0xfe0#64) .full ctBs ∗ ptsTo (spF + 0x1600#64) .full ctBs ∗ m.Heap pa3a sa3a ∗ KeepFf0) post := by
  have hcode := hsInit_ctx_code hctx; have hv_ff0 := hpl.no_veneers handshakeInitiateAtom.id 0xff0; have hv_ffc := hpl.no_veneers handshakeInitiateAtom.id 0xffc
  have hv_1014 := hpl.no_veneers handshakeInitiateAtom.id 0x1014; have hv_ser := hpl.no_veneers handshakeInitiateAtom.id 0x1028
  have _ := hcode; have _ := hv_ff0; have _ := hv_ffc; have _ := hv_1014; have _ := hv_ser; have _ := hsp0; have _ := hf_le; have _ := hrem
  have h2_eq : 2 * 207872 = 415744 := by clear * -; pm_omega
  obtain ⟨C, hC_mc, hC2, hpa3a_C⟩ : ∃ C, (∀ req, req ≤ 1600 → mallocPhysCost req ≤ C) ∧ (∀ x y, x - 415744 ≤ y ↔ x - 2 * C ≤ y) ∧ 2 * C ≤ pa3a :=
    ⟨207872, fun _ => mallocPhysCost_le_of_le_1600, fun _ _ => by rw [h2_eq], by rw [h2_eq]; exact hpa3a⟩
  clear h2_eq hpa3a; intro spF; dsimp only [spF]
  rw [regs_eq_of_fields rSs { rSs with
      sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x348#64, x21 := (rb0.sp - 7408#64) + 0x388#64, x26 := ssBuf, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h26 := hx26) (h29 := hx29) (hsp := hsp)]
  sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hs.runtimeCtx); have hcsS2 := ‹CalleeSavedPreserved _ _›
  sym_steps to 0xffc; sym_bind_regs rReq2; rw [regs_eq_of_fields rReq2 { rReq2 with x0 := 1568#64, x1 := 1#64 } (h0 := rfl) (h1 := rfl)]
  have hpa_1568 : mallocPhysCost 1568 ≤ pa3a := Nat.le_trans (hC_mc 1568 (by decide)) (by pm_omega)
  have hsa_1568 : mallocSlotsCost 1568 ≤ sa3a := Nat.le_trans (mallocSlotsCost_le_32 1568) (by clear hpa_1568; pm_omega)
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_call (rust_alloc_in_runtime_ctx m pa3a sa3a hpl.runtime hs.runtimeCtx hm)
  have _ : True := by have _ := hpa_1568; have _ := hsa_1568; trivial
  have hcsA2 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨hct_ne, _, _, hct_bnd0⟩
  have hct_bnd : _ + 1568 ≤ 2 ^ 64 := Nat.add_le_add_right hct_bnd0 1568
  have hpa3b_ge : pa3a - C ≤ pa3a - mallocPhysCost 1568 := Nat.sub_le_sub_left (hC_mc 1568 (by decide)) pa3a
  have hsa3b_ge : sa3a - 32 ≤ sa3a - mallocSlotsCost 1568 := Nat.sub_le_sub_left (mallocSlotsCost_le_32 1568) sa3a
  generalize hpa3b_eq : pa3a - mallocPhysCost 1568 = pa3b at hpa3b_ge ⊢
  generalize hsa3b_eq : sa3a - mallocSlotsCost 1568 = sa3b at hsa3b_ge ⊢
  clear hpa_1568 hsa_1568 hpa3b_eq hsa3b_eq; (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_branch hz2
  · exact False.elim (hct_ne (beq_iff_eq.mp hz2))
  · sym_steps to 0x1014; sym_bind_regs rMc2
    have hmc2_ne : rMc2.x0 ≠ 0#64 := hct_ne
    have hdst_mc2 : rMc2.x0.toNat + (BitVec.ofNat 64 ctBs.length).toNat ≤ 2 ^ 64 := by rw [hct_len]; exact hct_bnd
    have hsrc_mc2 : rMc2.x1.toNat + (BitVec.ofNat 64 ctBs.length).toNat ≤ 2 ^ 64 := by dsimp only [rMc2]; simp [hct_len]; fast_bv
    have hlen_mc2 : ctBs.length = (BitVec.ofNat 64 ctBs.length).toNat := by simp [hct_len]
    rw [regs_eq_of_fields rMc2 { rMc2 with x2 := BitVec.ofNat 64 ctBs.length } (h2 := by dsimp only [rMc2]; simp [hct_len])]
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_call (hrm_memcpy_uninit_ok .full ctBs hpl (hsInit_ctx_hrm hctx)); have hcsMc2 := ‹CalleeSavedPreserved _ _›
    refine reaches_forget_ptsTo_len (bs := ctBs) ((rb0.sp - 7408#64) + 0x1600#64) 1568 hct_len (by sep_frame; exact Entails.rfl) ?_
    have h1600_hdr : ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 1568 = (ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1608#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1610#64) 1552) := by
      simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using uninit_seg ((rb0.sp - 7408#64) + 0x1600#64) [8, 8, 1552]
    sep_rw [Entails.of_eq h1600_hdr]; (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x1028
    have hser_pa : mallocPhysCost 1569 ≤ pa3b := Nat.le_trans (hC_mc 1569 (by decide)) (by pm_omega)
    have hser_sa : mallocSlotsCost 1569 ≤ sa3b := Nat.le_trans (mallocSlotsCost_le_32 1569) (by clear hser_pa; pm_omega)
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (kem_ct_serialize_borrowed_ok hproto ((rb0.sp - 7408#64) + 0x1600#64) rMc2.x0 hct_len pa3b sa3b)
    (have _ : True := by have _ := hser_pa; have _ := hser_sa; trivial); clear hser_pa hser_sa
    have hcsSer := ‹CalleeSavedPreserved _ _›; sym_bind_regs rSer
    have hpa3c_ge : pa3b - C ≤ pa3b - mallocPhysCost 1569 := Nat.sub_le_sub_left (hC_mc 1569 (by decide)) pa3b
    have hsa3c_ge : sa3b - 32 ≤ sa3b - mallocSlotsCost 1569 := Nat.sub_le_sub_left (mallocSlotsCost_le_32 1569) sa3b
    generalize hpa3c_eq : pa3b - mallocPhysCost 1569 = pa3c at hpa3c_ge ⊢
    generalize hsa3c_eq : sa3b - mallocSlotsCost 1569 = sa3c at hsa3c_ge ⊢
    clear hpa3c_eq hsa3c_eq
    refine reaches_forget_ptsTo_len (bs := ctBs) rMc2.x0 1568 hct_len (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by sep_perm)
      (hokFf0 rSer.x0 rSer.x1 rMc2.x0 pa3c sa3c rSer hmc2_ne (hC2 _ _ |>.mpr (by pm_omega)) (by pm_omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs hsimd hcsS2)) hcsA2)) hcsMc2)) hcsSer))

set_option maxHeartbeats 400000 in
private theorem initiate_encaps_fac_to_102c {KeepEnc : SepProp} {rb0 rFac : MachineRegs} {rem pa3 sa3 : Nat} {post : BitVec 64 → SepProp}
    (sretPtr : BitVec 64) (kpkRaw tape1 : List (BitVec 8))
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem)
    (hkpk_len : kpkRaw.length = 1568)
    (henc_ok : pops.allowSampleNttExcuse ∨ Kyber1024EncapsTerminates kpkRaw)
    (hmlkem : pops.allowMlKem)
    (hpa3 : 623616 ≤ pa3) (hsa3 : 96 ≤ sa3)
    (hF_sp : rFac.sp = rb0.sp - 7408#64) (hF_0 : rFac.x0 = (rb0.sp - 7408#64) + 0x9c0#64) (hF_1 : rFac.x1 = (rb0.sp - 7408#64) + 0xfe0#64)
    (hF_8 : rFac.x8 = (rb0.sp - 7408#64) + 0x1600#64) (hF_19 : rFac.x19 = sretPtr) (hF_20 : rFac.x20 = (rb0.sp - 7408#64) + 0x348#64)
    (hF_21 : rFac.x21 = (rb0.sp - 7408#64) + 0x388#64) (hF_29 : rFac.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hF_simd : SimdCsEq rb0 rFac)
    (hokEnc : ∀ (ctPtr ctLen ctBuf ssBuf : BitVec 64) paS saS (rSer : MachineRegs), let spF := rb0.sp - 7408#64
      let (ctBs, ssBs) := pops.kyberEncaps kpkRaw (initKemCoins tape1)
      Kyber1024EncapsTerminates kpkRaw → ctBs.length = 1568 → ssBs.length = 32 →
      ctBuf ≠ 0#64 → ssBuf ≠ 0#64 → ssBuf.toNat + 32 ≤ 2 ^ 64 → pa3 - 623616 ≤ paS → sa3 - 96 ≤ saS →
      rSer.sp = spF → rSer.x0 = ctPtr → rSer.x1 = ctLen → rSer.x19 = sretPtr → rSer.x20 = spF + 0x348#64 →
      rSer.x21 = spF + 0x388#64 → rSer.x25 = ctBuf → rSer.x26 = ssBuf → rSer.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rSer →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x102c#64)
        (ctx ∗ regsOwn rSer ∗ StackBelow spF rem ∗ ptsTo (spF + 0x9c0#64) .full kpkRaw ∗ ptsTo (spF + 0xfe0#64) .full ctBs ∗
          ptsToU64 (spF + 0x1600#64) .full ctBuf ∗ ptsToU64 (spF + 0x1608#64) .full 1568#64 ∗ ptsToUninit (spF + 0x1610#64) 1552 ∗
          ptsToU128 (spF + 0x1c20#64) .full (word128OfBytesLE ssBs 0) ∗ ptsToU128 (spF + 0x1c30#64) .full (word128OfBytesLE (ssBs.drop 16) 0) ∗
          ptsTo (spF + 0x1c40#64) .full (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
          BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗ ptsToUninit ctBuf 1568 ∗ m.Block ctBuf 1568 ∗
          ptsTo ssBuf .full (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗ m.Block ssBuf 32 ∗ m.Heap paS saS ∗ KeepEnc) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xfac#64)
      (ctx ∗ regsOwn rFac ∗ StackBelow spF rem ∗ ptsTo (spF + 0x9c0#64) .full kpkRaw ∗ ptsTo (spF + 0xfe0#64) .full (initKemCoins tape1) ∗
        ptsToUninit (spF + 0x1000#64) 0x600 ∗ ptsToUninit (spF + 0x1600#64) 4 ∗ ptsToUninit (spF + 0x1604#64) 1596 ∗
        ptsToUninit (spF + 0x1c40#64) 32 ∗ m.Heap pa3 sa3 ∗ KeepEnc) post := by
  have hcode := hsInit_ctx_code hctx; have hv_fac := hpl.no_veneers handshakeInitiateAtom.id 0xfac; have hv_fc0 := hpl.no_veneers handshakeInitiateAtom.id 0xfc0
  have hv_fd0 := hpl.no_veneers handshakeInitiateAtom.id 0xfd0; have hv_fdc := hpl.no_veneers handshakeInitiateAtom.id 0xfdc
  have _ := hcode; have _ := hv_fac; have _ := hv_fc0; have _ := hv_fd0; have _ := hv_fdc; have _ := hsp0; have _ := hf_le; have _ := hrem
  have h3_eq : 3 * 207872 = 623616 := by clear * -; pm_omega
  have h2_eq : 2 * 207872 = 415744 := by clear * -; pm_omega
  obtain ⟨C, hC_mc, hC1_207, hC2_le, hpa3_C⟩ : ∃ C, (∀ req, req ≤ 1600 → mallocPhysCost req ≤ C) ∧ (∀ x y, x - C ≤ y → x - 207872 ≤ y) ∧ (∀ y, 2 * C ≤ y → 415744 ≤ y) ∧ 3 * C ≤ pa3 :=
    ⟨207872, fun _ => mallocPhysCost_le_of_le_1600, fun _ _ h => h, fun _ h => by rwa [← h2_eq], by rw [h3_eq]; exact hpa3⟩
  clear h3_eq h2_eq hpa3; intro spF; dsimp only [spF]
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x1600#64) 4 1596 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  simp only [Nat.reduceAdd]
  rw [regs_eq_of_fields rFac { rFac with
      sp := rb0.sp - 7408#64, x0 := (rb0.sp - 7408#64) + 0x9c0#64, x1 := (rb0.sp - 7408#64) + 0xfe0#64, x8 := (rb0.sp - 7408#64) + 0x1600#64,
      x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x348#64, x21 := (rb0.sp - 7408#64) + 0x388#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h0 := hF_0) (h1 := hF_1) (h8 := hF_8) (h19 := hF_19) (h20 := hF_20) (h21 := hF_21) (h29 := hF_29) (hsp := hF_sp)]
  by_cases hterm : Kyber1024EncapsTerminates kpkRaw
  · (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hproto.kyber_encaps_ok hmlkem ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0x9c0#64) ((rb0.sp - 7408#64) + 0xfe0#64) .full .full kpkRaw (initKemCoins tape1))
    have hcsE := ‹CalleeSavedPreserved _ _›
    let ctBs := (pops.kyberEncaps kpkRaw (initKemCoins tape1)).1; let ssBs := (pops.kyberEncaps kpkRaw (initKemCoins tape1)).2
    obtain ⟨hct_len0, hss_len0⟩ := hproto.encaps_len kpkRaw (initKemCoins tape1) hkpk_len (initKemCoins_length tape1)
    have hct_len : ctBs.length = 1568 := hct_len0; have hss_len : ssBs.length = 32 := hss_len0; clear hct_len0 hss_len0
    have h1600_sp : ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full (ctBs ++ ssBs) = (ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full ctBs ∗ ptsTo ((rb0.sp - 7408#64) + 0x1c20#64) .full ssBs) := by
      have ha := ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1600#64) (dq := .full) (bs1 := ctBs) (bs2 := ssBs) (by simp [hct_len, hss_len])
      rw [show BitVec.ofNat 64 ctBs.length = 0x620#64 by simp [hct_len], show ((rb0.sp - 7408#64) + 0x1600#64) + 0x620#64 = (rb0.sp - 7408#64) + 0x1c20#64 by fast_bv] at ha; exact ha
    sep_rw [Entails.of_eq h1600_sp]
    refine reaches_forget_ptsTo_len (bs := initKemCoins tape1) ((rb0.sp - 7408#64) + 0xfe0#64) 32 (initKemCoins_length tape1) (by sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 7408#64) + 0xfe0#64) 32 0x600 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)
    simp only [Nat.reduceAdd]; (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0xfc0; sym_bind_regs rMcCt
    have hdst_mc1 : rMcCt.x0.toNat + (BitVec.ofNat 64 ctBs.length).toNat ≤ 2 ^ 64 := by dsimp only [rMcCt]; simp [hct_len]; fast_bv
    have hsrc_mc1 : rMcCt.x1.toNat + (BitVec.ofNat 64 ctBs.length).toNat ≤ 2 ^ 64 := by dsimp only [rMcCt]; simp [hct_len]; fast_bv
    have hlen_mc1 : ctBs.length = (BitVec.ofNat 64 ctBs.length).toNat := by simp [hct_len]
    rw [regs_eq_of_fields rMcCt { rMcCt with x2 := BitVec.ofNat 64 ctBs.length } (h2 := by dsimp only [rMcCt]; simp [hct_len])]
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_call (hrm_memcpy_uninit_ok .full ctBs hpl (hsInit_ctx_hrm hctx)); have hcsMc1 := ‹CalleeSavedPreserved _ _›
    sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split32_16_16 ((rb0.sp - 7408#64) + 0x1c20#64) hss_len)]
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0xfd0; (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hs.runtimeCtx); have hcsS1 := ‹CalleeSavedPreserved _ _›
    sym_steps to 0xfdc; sym_bind_regs rReq1; rw [regs_eq_of_fields rReq1 { rReq1 with x0 := 32#64, x1 := 1#64 } (h0 := rfl) (h1 := rfl)]
    have hpa_32 : mallocPhysCost 32 ≤ pa3 := Nat.le_trans (hC_mc 32 (by decide)) (by pm_omega)
    have hsa_32 : mallocSlotsCost 32 ≤ sa3 := Nat.le_trans (mallocSlotsCost_le_32 32) (by clear hpa_32; pm_omega)
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_call (rust_alloc_in_runtime_ctx m pa3 sa3 hpl.runtime hs.runtimeCtx hm)
    have _ : True := by have _ := hpa_32; have _ := hsa_32; trivial
    have hcsA1 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨hss_ne, _, _, hss_bnd0⟩
    have hss_bnd : _ + 32 ≤ 2 ^ 64 := Nat.add_le_add_right hss_bnd0 32
    have hpa3a_ge : pa3 - C ≤ pa3 - mallocPhysCost 32 := Nat.sub_le_sub_left (hC_mc 32 (by decide)) pa3
    have hsa3a_ge : sa3 - 32 ≤ sa3 - mallocSlotsCost 32 := Nat.sub_le_sub_left (mallocSlotsCost_le_32 32) sa3
    generalize hpa3a_eq : pa3 - mallocPhysCost 32 = pa3a at hpa3a_ge ⊢
    generalize hsa3a_eq : sa3 - mallocSlotsCost 32 = sa3a at hsa3a_ge ⊢
    clear hpa_32 hsa_32 hpa3a_eq hsa3a_eq; (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_branch hz1
    · exact False.elim (hss_ne (beq_iff_eq.mp hz1))
    · sym_steps to 0xff0; sym_bind_regs rSs
      have hsimd_ss : SimdCsEq rb0 rSs :=
        simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 hF_simd) hcsE)) hcsMc1)) hcsS1)) hcsA1)
      have hpa3a_207 : pa3 - 207872 ≤ pa3a := hC1_207 _ _ hpa3a_ge
      exact Reaches.mono_pre (by sep_perm)
        (initiate_encaps_ff0_to_102c (rb0 := rb0) (rSs := rSs) (rem := rem) (pa3a := pa3a) (sa3a := sa3a)
          (KeepFf0 := ptsTo ((rb0.sp - 7408#64) + 0x9c0#64) .full kpkRaw ∗ ptsToU128 ((rb0.sp - 7408#64) + 0x1c20#64) .full (word128OfBytesLE ssBs 0) ∗
            ptsToU128 ((rb0.sp - 7408#64) + 0x1c30#64) .full (word128OfBytesLE (ssBs.drop 16) 0) ∗
            ptsTo ((rb0.sp - 7408#64) + 0x1c40#64) .full (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
            ptsTo rSs.x26 .full (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗ m.Block rSs.x26 32 ∗ KeepEnc)
          sretPtr rSs.x26 ctBs hpl hctx hm hproto hs hsp0 hf_le hrem hct_len (hC2_le _ (by clear hpa3a_207; pm_omega)) (by clear hpa3a_207; pm_omega) rfl rfl rfl rfl rfl rfl hsimd_ss
          fun ctPtr ctLen ctBuf paS saS rSer hct_ne hpaS hsaS hS_sp hS_0 hS_1 hS_19 hS_20 hS_21 hS_25 hS_26 hS_29 hS_simd =>
            Reaches.mono_pre (by sep_perm)
              (hokEnc ctPtr ctLen ctBuf rSs.x26 paS saS rSer hterm hct_len hss_len hct_ne hss_ne hss_bnd
                (Nat.le_trans (by rw [show 623616 = 207872 + 415744 from rfl, ← Nat.sub_sub]; exact Nat.sub_le_sub_right hpa3a_207 415744) hpaS)
                (Nat.le_trans (by rw [show (96 : Nat) = 32 + 64 from rfl, ← Nat.sub_sub]; exact Nat.sub_le_sub_right hsa3a_ge 64) hsaS)
                hS_sp hS_0 hS_1 hS_19 hS_20 hS_21 hS_25 hS_26 hS_29 hS_simd))
  · have hexc : pops.allowSampleNttExcuse := henc_ok.resolve_right hterm
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hproto.kyber_encaps_stuck_ok hexc ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0x9c0#64) ((rb0.sp - 7408#64) + 0xfe0#64) .full .full kpkRaw (initKemCoins tape1))
    exact reaches_contradict_false (by sep_cancel)

/-! ## 4. Rearrange Keys, Derive `sendKp`, `RootKey::create_chain`, & `spqr::initial_state` (`+0x109c..+0x12e8`) -/

set_option maxHeartbeats 400000 in
private theorem initiate_rearrange_keys_109c_to_1114 {Rest : SepProp} {rb0 r8 : MachineRegs} {rem : Nat} {post : BitVec 64 → SepProp}
    (sretPtr np2 : BitVec 64) {dqTape : Dfrac} (rk pqrKey tape2 : List (BitVec 8)) (ck : ChainKey)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 80 ≤ rem)
    (hsp : r8.sp = rb0.sp - 7408#64) (hx19 : r8.x19 = sretPtr) (hx20 : r8.x20 = (rb0.sp - 7408#64) + 0x348#64)
    (hx21 : r8.x21 = (rb0.sp - 7408#64) + 0x388#64) (hx29 : r8.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r8)
    (hk : ∀ (rA : MachineRegs), let spF := rb0.sp - 7408#64; let np3 := np2 + BitVec.ofNat 64 (min tape2.length 32); let tape3 := tape2.drop 32
      rk.length = 32 → pqrKey.length = 32 → rA.sp = spF → rA.x19 = sretPtr → rA.x20 = spF + 0x348#64 → rA.x21 = spF + 0x388#64 →
      rA.x25 = spF + 0x8b0#64 → rA.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rA →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1114#64)
        (ctx ∗ regsOwn rA ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x5f0#64) 0x2c0 ∗ ptsTo (spF + 0x8b0#64) .full rk ∗
          ChainKeyAt (spF + 0x8d0#64) .full ck ∗ ptsToUninit (spF + 0x8f4#64) 0x0c ∗ ptsTo (spF + 0x900#64) .full pqrKey ∗
          ptsToUninit (spF + 0x920#64) 0xce0 ∗ ptsTo (spF + 0x1600#64) .full (coinsDraw tape2 32).1 ∗
          ptsToUninit (spF + 0x1620#64) 0x670 ∗ CoinsState pl dqTape np3 tape3 ∗ Rest) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x109c#64)
      (ctx ∗ regsOwn r8 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x5f0#64) 0x340 ∗ HandshakeKeysAt (spF + 0x930#64) .full rk ck pqrKey ∗
        ptsToUninit (spF + 0x994#64) 0x12fc ∗ CoinsState pl dqTape np2 tape2 ∗ Rest) post := by
  have hcode := hsInit_ctx_code hctx; have hv := hpl.no_veneers handshakeInitiateAtom.id 0x1110; have _ := hcode; have _ := hv; have _ := hrem; intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; fast_bv
  have _ := hspF_al; dsimp only [HandshakeKeysAt, ChainKeyAt]; sym_open_inv as ⟨_, hrk32, hpqr32⟩
  have hck32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h5f0_sp : ptsToUninit (spF + 0x5f0#64) 0x340 = (ptsToUninit (spF + 0x5f0#64) 0x2a0 ∗ ptsToUninit (spF + 0x890#64) 16 ∗ ptsToUninit (spF + 0x8a0#64) 8 ∗ ptsToUninit (spF + 0x8a8#64) 8 ∗ ptsToUninit (spF + 0x8b0#64) 8 ∗ ptsToUninit (spF + 0x8b8#64) 16 ∗ ptsToUninit (spF + 0x8c8#64) 8 ∗ ptsToUninit (spF + 0x8d0#64) 16 ∗ ptsToUninit (spF + 0x8e0#64) 16 ∗ ptsToUninit (spF + 0x8f0#64) 4 ∗ ptsToUninit (spF + 0x8f4#64) 0x0c ∗ ptsToUninit (spF + 0x900#64) 8 ∗ ptsToUninit (spF + 0x908#64) 16 ∗ ptsToUninit (spF + 0x918#64) 8 ∗ ptsToUninit (spF + 0x920#64) 0x10) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using uninit_seg (spF + 0x5f0#64) [0x2a0, 16, 8, 8, 8, 16, 8, 16, 16, 4, 0x0c, 8, 16, 8, 0x10]
  have h994_sp : ptsToUninit (spF + 0x994#64) 0x12fc = (ptsToUninit (spF + 0x994#64) 0xc6c ∗ ptsToUninit (spF + 0x1600#64) 16 ∗ ptsToUninit (spF + 0x1610#64) 16 ∗ ptsToUninit (spF + 0x1620#64) 0x670) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using uninit_seg (spF + 0x994#64) [0xc6c, 16, 16, 0x670]
  sep_rw [Entails.of_eq h5f0_sp]; sep_rw [Entails.of_eq h994_sp]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split32_8_16_8 (spF + 0x930#64) hrk32)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split32_8_16_8 (spF + 0x950#64) hpqr32)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split32_16_16 (spF + 0x970#64) hck32)]
  rw [regs_eq_of_fields r8 { r8 with sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64, x29 := spF + 0x1c90#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h29 := hx29) (hsp := hsp)]; dsimp only [spF]; sym_steps to 0x1110
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_8_16_8 ((rb0.sp - 7408#64) + 0x8b0#64) hrk32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_8_16_8 ((rb0.sp - 7408#64) + 0x900#64) hpqr32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_16_16 ((rb0.sp - 7408#64) + 0x8d0#64) hck32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_8_16_8 ((rb0.sp - 7408#64) + 0x930#64) hrk32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_8_16_8 ((rb0.sp - 7408#64) + 0x950#64) hpqr32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_16_16 ((rb0.sp - 7408#64) + 0x970#64) hck32).symm)]
  have hfold_ck : (ptsTo ((rb0.sp - 7408#64) + 0x8d0#64) .full (keyToBytes32 ck.key) ∗ ptsToU32 ((rb0.sp - 7408#64) + 0x8f0#64) .full ck.index) ⊢ ChainKeyAt ((rb0.sp - 7408#64) + 0x8d0#64) .full ck := by
    dsimp only [ChainKeyAt]; rw [pure_eq_emp (by fast_bv), emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfold_ck (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x890#64) 16 (by sep_frame; exact Entails.rfl) rfl
      (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x8a0#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x930#64) 32 (by sep_frame; exact Entails.rfl) hrk32
          (reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x950#64) 32 (by sep_frame; exact Entails.rfl) hpqr32
            (reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x970#64) 32 (by sep_frame; exact Entails.rfl) hck32
              (reaches_forget_u32 ((rb0.sp - 7408#64) + 0x990#64) _ (by sep_frame; exact Entails.rfl)
                (reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x1600#64) 16 (by sep_frame; exact Entails.rfl) rfl
                  (reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x1610#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_))))))))
  have hm_all : ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x2a0 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x890#64) 16 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x8a0#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x8a8#64) 8 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 0x10 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x930#64) 32 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x950#64) 32 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x970#64) 32 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x990#64) 4 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x994#64) 0xc6c ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1610#64) 16 ⊢
      ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x2c0 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 0xce0 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 32 := by
    rw [uninit_seg ((rb0.sp - 7408#64) + 0x5f0#64) [0x2a0, 16, 8, 8] (N := 0x2c0),
      uninit_seg ((rb0.sp - 7408#64) + 0x920#64) [0x10, 32, 32, 32, 4, 0xc6c] (N := 0xce0),
      uninit_seg ((rb0.sp - 7408#64) + 0x1600#64) [16, 16] (N := 32)]
    dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_apply_sub hm_all (by sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins_fill_uninit_drop_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np2 32 tape2 hpl hctx)
  have hcsC := ‹CalleeSavedPreserved _ _›; sym_bind_regs rA; rw [drop_min_length_eq tape2 32]
  exact Reaches.mono_pre (by sep_perm) (hk rA hrk32 hpqr32 rfl rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsC))

set_option maxHeartbeats 400000 in
private theorem initiate_sendkp_derive_1114_to_115c {Frame : SepProp} {rb0 rA : MachineRegs} {rem : Nat} {post : BitVec 64 → SepProp}
    (sretPtr : BitVec 64) (tape2 : List (BitVec 8)) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : pops.callStack ≤ rem)
    (hsp : rA.sp = rb0.sp - 7408#64) (hx19 : rA.x19 = sretPtr) (hx20 : rA.x20 = (rb0.sp - 7408#64) + 0x348#64)
    (hx21 : rA.x21 = (rb0.sp - 7408#64) + 0x388#64) (hx25 : rA.x25 = (rb0.sp - 7408#64) + 0x8b0#64)
    (hx29 : rA.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rA)
    (hk : ∀ (rM : MachineRegs), rM.sp = rb0.sp - 7408#64 → rM.x19 = sretPtr → rM.x20 = (rb0.sp - 7408#64) + 0x348#64 →
      rM.x21 = (rb0.sp - 7408#64) + 0x388#64 → rM.x22 = (rb0.sp - 7408#64) + 0xfe0#64 → rM.x23 = (rb0.sp - 7408#64) + 0x9c0#64 →
      rM.x25 = (rb0.sp - 7408#64) + 0x8b0#64 → rM.x26 = (rb0.sp - 7408#64) + 0x1600#64 → rM.x29 = (rb0.sp - 7408#64) + 0x1c90#64 → SimdCsEq rb0 rM →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x115c#64)
        (ctx ∗ regsOwn rM ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 0xa0 ∗
          PublicKeyAt ((rb0.sp - 7408#64) + 0x9c0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)).publicKey ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x9e0#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x9f0#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0xa00#64) 0x5e0 ∗
          ptsTo ((rb0.sp - 7408#64) + 0xfe0#64) .full (clampScalarBytes (coinsDraw tape2 32).1) ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0x600 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 32 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1114#64)
      (ctx ∗ regsOwn rA ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 0xce0 ∗
        ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full (coinsDraw tape2 32).1 ∗ Frame) post := by
  let spF := rb0.sp - 7408#64
  have hspF_al : spF.toNat % 16 = 0 := by clear hk hproto hctx hpl hsp hx19 hx20 hx21 hx25 hx29 hsimd; dsimp only [spF]; fast_bv
  have h9c0_64 : (spF + 0x9c0#64).toNat + 64 ≤ 2 ^ 64 := by clear hk hproto hctx hpl hsp hx19 hx20 hx21 hx25 hx29 hsimd; dsimp only [spF]; fast_bv
  have hcode := hsInit_ctx_code hctx; have hv_d := hpl.no_veneers handshakeInitiateAtom.id 0x1158
  have _ := hcode; have _ := hv_d; have _ := hrem; have _ := hspF_al
  have h32 : (coinsDraw tape2 32).1.length = 32 := coinsDraw_fst_length tape2 32
  obtain ⟨b0, mid30, b31, hl30, hsplit32, hcl_eq⟩ := clampScalarBytes_split32 h32
  have hsplit_3 : ∀ (x0 x31 : BitVec 8), ptsTo (spF + 0x1600#64) .full ([x0] ++ mid30 ++ [x31]) =
      (ptsToU8 (spF + 0x1600#64) .full x0 ∗ ptsTo (spF + 0x1601#64) .full mid30 ∗ ptsToU8 (spF + 0x161f#64) .full x31) := fun x0 x31 => by
    dsimp only [ptsToU8]
    have a1 := ptsTo_append (addr := spF + 0x1600#64) (dq := .full) (bs1 := [x0]) (bs2 := mid30 ++ [x31]) (by simp [hl30])
    have a2 := ptsTo_append (addr := spF + 0x1601#64) (dq := .full) (bs1 := mid30) (bs2 := [x31]) (by simp [hl30])
    rw [show BitVec.ofNat 64 ([x0] : List (BitVec 8)).length = 1#64 from rfl, show (spF + 0x1600#64) + 1#64 = spF + 0x1601#64 by clear hk hproto hctx hpl; dsimp only [spF]; fast_bv] at a1
    rw [show BitVec.ofNat 64 mid30.length = 30#64 by simp [hl30], show (spF + 0x1601#64) + 30#64 = spF + 0x161f#64 by clear hk hproto hctx hpl; dsimp only [spF]; fast_bv] at a2
    rw [List.append_assoc, a1, a2]
  have h1600_sp : ptsTo (spF + 0x1600#64) .full (coinsDraw tape2 32).1 = (ptsToU8 (spF + 0x1600#64) .full b0 ∗ ptsTo (spF + 0x1601#64) .full mid30 ∗ ptsToU8 (spF + 0x161f#64) .full b31) := by
    rw [hsplit32]; exact hsplit_3 b0 b31
  have h920_sp : ptsToUninit (spF + 0x920#64) 0xce0 = (ptsToUninit (spF + 0x920#64) 0xa0 ∗ ptsToUninit (spF + 0x9c0#64) 32 ∗ ptsToUninit (spF + 0x9e0#64) 16 ∗ ptsToUninit (spF + 0x9f0#64) 16 ∗ ptsToUninit (spF + 0xa00#64) 0x5e0 ∗ ptsToUninit (spF + 0xfe0#64) 16 ∗ ptsToUninit (spF + 0xff0#64) 16 ∗ ptsToUninit (spF + 0x1000#64) 0x600) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using uninit_seg (spF + 0x920#64) [0xa0, 32, 16, 16, 0x5e0, 16, 16, 0x600]
  dsimp only [spF] at h1600_sp h920_sp h9c0_64 hsplit_3; sep_rw [Entails.of_eq h1600_sp]; sep_rw [Entails.of_eq h920_sp]
  rw [regs_eq_of_fields rA { rA with
      sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x348#64, x21 := (rb0.sp - 7408#64) + 0x388#64,
      x25 := (rb0.sp - 7408#64) + 0x8b0#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h25 := hx25) (h29 := hx29) (hsp := hsp)]; sym_steps to 0x1148
  have hjoin_cl : ∀ (v0 v31 : BitVec 8), v0 = b0 &&& 0xf8#8 → v31 = (b31 &&& 0x7f#8) ||| 0x40#8 →
      (ptsToU8 ((rb0.sp - 7408#64) + 0x1600#64) .full v0 ∗ ptsTo ((rb0.sp - 7408#64) + 0x1601#64) .full mid30 ∗ ptsToU8 ((rb0.sp - 7408#64) + 0x161f#64) .full v31) ⊢
      ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full (clampScalarBytes (coinsDraw tape2 32).1) := by
    rintro _ _ rfl rfl; rw [hcl_eq]; exact Entails.of_eq (hsplit_3 _ _).symm
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_left _ (hjoin_cl _ _
    (by ext i hi; simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_and]; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp)
    (by ext i hi; simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_or, BitVec.getElem_and]; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp)))) ?_
  have hcl32 : (clampScalarBytes (coinsDraw tape2 32).1).length = 32 := by rw [hcl_eq]; simp [hl30]
  sep_rw [Entails.of_eq (split32_16_16 ((rb0.sp - 7408#64) + 0x1600#64) hcl32)]; sym_steps to 0x1158
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_16_16 ((rb0.sp - 7408#64) + 0xfe0#64) hcl32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_16_16 ((rb0.sp - 7408#64) + 0x1600#64) hcl32).symm)]
  refine reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x1600#64) 32 (by sep_frame; exact Entails.rfl) hcl32 ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.private_key_derive_pub_ok ((rb0.sp - 7408#64) + 0x9c0#64) ((rb0.sp - 7408#64) + 0xfe0#64) .full (clampScalarBytes (coinsDraw tape2 32).1))
  have hcsD := ‹CalleeSavedPreserved _ _›; sym_bind_regs rM
  have hfold_pub : ptsTo ((rb0.sp - 7408#64) + 0x9c0#64) .full (CryptoGames.RFC7748.x25519Pubkey (clampScalarBytes (coinsDraw tape2 32).1)) ⊢
      PublicKeyAt ((rb0.sp - 7408#64) + 0x9c0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).publicKey := by
    have hp1 : (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).publicKey.bytes.toList = CryptoGames.RFC7748.x25519Pubkey (clampScalarBytes (coinsDraw tape2 32).1) :=
      congrArg CryptoGames.RFC7748.x25519Pubkey (clampScalar_toList_eq h32)
    dsimp only [PublicKeyAt]; rw [hp1, pure_eq_emp (by pm_omega), emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hfold_pub (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm) (hk rM rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsD))

set_option maxHeartbeats 400000 in
private theorem initiate_sendkp_drop_chain_115c_to_118c {Rest : SepProp} {rb0 rM : MachineRegs} {rem pa4 sa4 : Nat} {post : BitVec 64 → SepProp}
    (sretPtr : BitVec 64) (rk tape2 : List (BitVec 8)) (theirRk : PublicKey)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : pops.callStack ≤ rem) (hrk32 : rk.length = 32)
    (hpa : pops.callPhys ≤ pa4) (hsa : pops.callSlots ≤ sa4)
    (hspM : rM.sp = rb0.sp - 7408#64) (h19M : rM.x19 = sretPtr) (h20M : rM.x20 = (rb0.sp - 7408#64) + 0x348#64)
    (h21M : rM.x21 = (rb0.sp - 7408#64) + 0x388#64) (h22M : rM.x22 = (rb0.sp - 7408#64) + 0xfe0#64)
    (h23M : rM.x23 = (rb0.sp - 7408#64) + 0x9c0#64) (h25M : rM.x25 = (rb0.sp - 7408#64) + 0x8b0#64)
    (h26M : rM.x26 = (rb0.sp - 7408#64) + 0x1600#64) (h29M : rM.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimdM : SimdCsEq rb0 rM)
    (hk : ∀ pa5 sa5 (rB : MachineRegs), let spF := rb0.sp - 7408#64; let sendKp := initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)
      pa4 - pops.callPhys ≤ pa5 → sa4 - pops.callSlots ≤ sa5 → rB.sp = spF → rB.x19 = sretPtr → rB.x20 = spF + 0x348#64 →
      rB.x21 = spF + 0x388#64 → rB.x22 = spF + 0xfe0#64 → rB.x23 = spF + 0x9c0#64 → rB.x25 = spF + 0x8b0#64 →
      rB.x26 = spF + 0x1600#64 → rB.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rB →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x118c#64)
        (ctx ∗ regsOwn rB ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ PublicKeyAt (spF + 0x408#64) .full theirRk ∗
          ptsToUninit (spF + 0x8b0#64) 32 ∗ ptsToUninit (spF + 0x920#64) 0xa0 ∗ KeyPairAt (spF + 0x9c0#64) .full sendKp ∗ ptsToUninit (spF + 0xa00#64) 0xc00 ∗
          CreateChainResultOwn m.Block (spF + 0x1600#64) .full (pops.createChainEval rk theirRk sendKp.privateKey) ∗
          ptsToUninit (spF + 0x1648#64) 0x648 ∗ m.Heap pa5 sa5 ∗ Rest) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x115c#64)
      (ctx ∗ regsOwn rM ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 0xa0 ∗
        PublicKeyAt ((rb0.sp - 7408#64) + 0x9c0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)).publicKey ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x9e0#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x9f0#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0xa00#64) 0x5e0 ∗
        ptsTo ((rb0.sp - 7408#64) + 0xfe0#64) .full (clampScalarBytes (coinsDraw tape2 32).1) ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0x600 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 32 ∗
        (ptsToU64 ((rb0.sp - 7408#64) + 0x70#64) .full ((rb0.sp - 7408#64) + 0x408#64) ∗ PublicKeyAt ((rb0.sp - 7408#64) + 0x408#64) .full theirRk ∗
          ptsTo ((rb0.sp - 7408#64) + 0x8b0#64) .full rk ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1620#64) 0x670 ∗ m.Heap pa4 sa4 ∗ Rest)) post := by
  have hbnds : (rb0.sp - 7408#64).toNat % 16 = 0 ∧ ((rb0.sp - 7408#64) + 0x9c0#64).toNat + 64 ≤ 2 ^ 64 ∧
      ((rb0.sp - 7408#64) + 0x9e0#64).toNat + 32 ≤ 2 ^ 64 ∧ (rb0.sp - 7408#64) + 0x8b0#64 ≠ 0#64 := by
    clear hk hproto hctx hpl hspM h19M h20M h21M h22M h23M h25M h26M h29M hsimdM; exact ⟨by fast_bv, by fast_bv, by fast_bv, by fast_bv⟩
  rcases hbnds with ⟨hspF_al, h9c0_64, h9e0_32, h8b0_ne⟩
  have hcode := hsInit_ctx_code hctx; have hv_x := hpl.no_veneers handshakeInitiateAtom.id 0x1170; have hv_c := hpl.no_veneers handshakeInitiateAtom.id 0x1188
  have _ := hcode; have _ := hv_x; have _ := hv_c; have _ := hrem; have _ := hpa; have _ := hsa; have _ := hspF_al; have _ := h8b0_ne
  have h32 : (coinsDraw tape2 32).1.length = 32 := coinsDraw_fst_length tape2 32
  obtain ⟨_, mid30, _, hl30, _, hcl_eq⟩ := clampScalarBytes_split32 h32
  have hcl32 : (clampScalarBytes (coinsDraw tape2 32).1).length = 32 := by rw [hcl_eq]; simp [hl30]
  rw [regs_eq_of_fields rM { rM with
      sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x348#64, x21 := (rb0.sp - 7408#64) + 0x388#64,
      x22 := (rb0.sp - 7408#64) + 0xfe0#64, x23 := (rb0.sp - 7408#64) + 0x9c0#64, x25 := (rb0.sp - 7408#64) + 0x8b0#64,
      x26 := (rb0.sp - 7408#64) + 0x1600#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h19 := h19M) (h20 := h20M) (h21 := h21M) (h22 := h22M) (h23 := h23M) (h25 := h25M) (h26 := h26M) (h29 := h29M) (hsp := hspM)]
  sep_rw [Entails.of_eq (split32_16_16 ((rb0.sp - 7408#64) + 0xfe0#64) hcl32)]
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x1170
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_16_16 ((rb0.sp - 7408#64) + 0x9e0#64) hcl32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_16_16 ((rb0.sp - 7408#64) + 0xfe0#64) hcl32).symm)]
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.x25519_static_drop_ok ((rb0.sp - 7408#64) + 0xfe0#64) (clampScalarBytes (coinsDraw tape2 32).1))
  have hcsX := ‹CalleeSavedPreserved _ _›
  have hfold_priv : ptsTo ((rb0.sp - 7408#64) + 0x9e0#64) .full (clampScalarBytes (coinsDraw tape2 32).1) ⊢
      PrivateKeyAt ((rb0.sp - 7408#64) + 0x9e0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).privateKey := by
    have hp2 : (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).privateKey.bytes.toList = clampScalarBytes (coinsDraw tape2 32).1 := clampScalar_toList_eq h32
    dsimp only [PrivateKeyAt]; rw [hp2, pure_eq_emp h9e0_32, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hfold_priv (by sep_frame; exact Entails.rfl) ?_
  have h1600_72 : (ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 32 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1620#64) 0x670) =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 72 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1648#64) 0x648) := by
    have h1 := uninit_seg ((rb0.sp - 7408#64) + 0x1600#64) [32, 0x670] (N := 0x690)
    have h2 := uninit_seg ((rb0.sp - 7408#64) + 0x1600#64) [72, 0x648] (N := 0x690)
    dsimp only [UninitSegments] at h1 h2; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2; rw [← h1, h2]
  sep_rw [Entails.of_eq h1600_72]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_steps to 0x1188; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.root_key_create_chain_ok ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0x8b0#64)
    ((rb0.sp - 7408#64) + 0x408#64) ((rb0.sp - 7408#64) + 0x9e0#64) .full .full .full rk theirRk (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).privateKey pa4 sa4)
  have hcsC := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa5, sa5, hpa5, hsa5⟩; sym_bind_regs rB
  refine reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x8b0#64) 32 (by sep_frame; exact Entails.rfl) hrk32 ?_
  have hm_a00 := uninit_seg ((rb0.sp - 7408#64) + 0xa00#64) [0x5e0, 32, 0x600] (N := 0xc00)
  have hfold_kp2 : (PublicKeyAt ((rb0.sp - 7408#64) + 0x9c0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).publicKey ∗
      PrivateKeyAt ((rb0.sp - 7408#64) + 0x9e0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).privateKey) ⊢
      KeyPairAt ((rb0.sp - 7408#64) + 0x9c0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32) := by
    dsimp only [KeyPairAt]; rw [pure_eq_emp h9c0_64, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfold_kp2 (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by rw [hm_a00]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hk pa5 sa5 rB hpa5 hsa5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 hsimdM) hcsX)) hcsC))

set_option maxHeartbeats 400000 in
private theorem post_spqr_ok_1264_to_12e8 {Rest : SepProp} {rb0 rS : MachineRegs} {rem : Nat} {post : BitVec 64 → SepProp}
    (sretPtr : BitVec 64) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat)
    (hsp : rS.sp = rb0.sp - 7408#64) (hx19 : rS.x19 = sretPtr) (hx20 : rS.x20 = (rb0.sp - 7408#64) + 0x348#64)
    (hx21 : rS.x21 = (rb0.sp - 7408#64) + 0x388#64) (hx24 : rS.x24 = (rb0.sp - 7408#64) + 0x1c40#64)
    (hx29 : rS.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rS)
    (hk : ∀ (r9 : MachineRegs), r9.sp = rb0.sp - 7408#64 → r9.x19 = sretPtr → r9.x20 = (rb0.sp - 7408#64) + 0x348#64 →
      r9.x21 = (rb0.sp - 7408#64) + 0x388#64 → r9.x24 = (rb0.sp - 7408#64) + 0x1c40#64 → r9.x29 = (rb0.sp - 7408#64) + 0x1c90#64 → SimdCsEq rb0 r9 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x12e8#64)
        (ctx ∗ regsOwn r9 ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x8f4#64) 0x2c ∗
          ptsToU64 ((rb0.sp - 7408#64) + 0xfe0#64) .full 0#64 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0xc40 ∗ Rest) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1264#64)
      (ctx ∗ regsOwn rS ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x8f4#64) 0x0c ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x900#64) 32 ∗ ptsToU64 ((rb0.sp - 7408#64) + 0xfe0#64) .full 0#64 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0x600 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 0x28 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1628#64) 0x618 ∗ Rest) post := by
  have hspF_al : (rb0.sp - 7408#64).toNat % 16 = 0 := by clear hk hctx hsp hx19 hx20 hx21 hx24 hx29 hsimd; fast_bv
  have hcode := hsInit_ctx_code hctx; have _ := hcode; have _ := hspF_al
  have hm8f4 := uninit_seg ((rb0.sp - 7408#64) + 0x8f4#64) [0x0c, 32] (N := 0x2c)
  have hm1000 := uninit_seg ((rb0.sp - 7408#64) + 0x1000#64) [0x600, 0x28, 0x618] (N := 0xc40)
  dsimp only [UninitSegments] at hm8f4 hm1000; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm8f4 hm1000
  sep_rw [Entails.of_eq hm8f4.symm]; sep_rw [Entails.of_eq hm1000.symm]
  rw [regs_eq_of_fields rS { rS with
      sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x348#64, x21 := (rb0.sp - 7408#64) + 0x388#64,
      x24 := (rb0.sp - 7408#64) + 0x1c40#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h24 := hx24) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x12e8; sym_bind_regs r9
  exact Reaches.mono_pre (by sep_perm) (hk r9 rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

private theorem reaches_unpack_spqrError {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp} (ptr : BitVec 64) (err : Error)
    (hpull : P ⊢ SpqrErrorOwn ptr .full err ∗ R)
    (hk : ∀ c0 c1 : List (BitVec 8), c0.length = 16 → c1.length = 8 → Reaches onExit pc (ptsTo ptr .full c0 ∗ ptsTo (ptr + 16#64) .full c1 ∗ SpqrErrorRest err (c0 ++ c1) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hpull (sepConj_mono_left R (spqrErrorOwn_to_chunks ptr err))) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun c0 => ?_; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun c1 => ?_
  simp only [sepConj_assoc]; exact Reaches.pure_left fun ⟨hc0, hc1⟩ => hk c0 c1 hc0 hc1

set_option maxHeartbeats 400000 in
private theorem post_spqr_err_step_1264_to_12c0 {KeepErr : SepProp} {rb0 rS : MachineRegs} {rem pa6 sa6 : Nat}
    {post : BitVec 64 → SepProp}
    (sretPtr : BitVec 64) (pqrKey c0 c1 : List (BitVec 8)) (selfS : Bool) (err : Error)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : pops.callStack ≤ rem) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa6 : pops.callPhys ≤ pa6) (hsa6 : pops.callSlots ≤ sa6) (hfmt : pops.allowAllocFormat)
    (hres : spqrInitialStateRes F K (initSpqrParams pqrKey selfS) = .error err)
    (hc0 : c0.length = 16) (hc1 : c1.length = 8)
    (hc0_w : leBytes128 (word128OfBytesLE c0 0) = c0) (hc1_w : leBytes64 (word64OfBytesLE c1 0) = c1)
    (hsp : rS.sp = rb0.sp - 7408#64) (hx19 : rS.x19 = sretPtr)
    (hx22 : rS.x22 = (rb0.sp - 7408#64) + 0xfe0#64) (hx23 : rS.x23 = (rb0.sp - 7408#64) + 0x1600#64)
    (hsimd : SimdCsEq rb0 rS)
    (hk : ∀ (rE : MachineRegs) (fmtBytes vBs tail16 : List (BitVec 8)) (pa' sa' : Nat),
      pa6 - pops.callPhys ≤ pa' → sa6 - pops.callSlots ≤ sa' →
      vBs.length = 24 → tail16.length = 16 →
      rE.sp = rb0.sp - 7408#64 → rE.x19 = sretPtr →
      rE.x26 = speTagBaseWord + BitVec.ofNat 64 0 →
      leBytes64 rE.x27 ++ leBytes64 rE.x25 ++ leBytes64 rE.x28 ++ leBytes64 rE.x24 ++ leBytes64 rE.x21 = vBs ++ tail16 →
      SimdCsEq rb0 rE →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x12c0#64)
        (ctx ∗ regsOwn rE ∗ StackBelow (rb0.sp - 7408#64) rem ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x890#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x898#64) 8 ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x9a0#64) 24 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0xfe0#64) 8 ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0xfe8#64) 24 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1608#64) 24 ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x1620#64) 16 ∗
          (ptsTo (sretPtr + 8#64) .full vBs -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full fmtBytes) ∗
          m.Heap pa' sa' ∗ KeepErr) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1264#64)
      (ctx ∗ regsOwn rS ∗ StackBelow spF rem ∗
        ptsToUninit (spF + 0x890#64) 8 ∗ ptsToUninit (spF + 0x898#64) 8 ∗
        ptsToUninit (spF + 0x9a0#64) 16 ∗ ptsToUninit (spF + 0x9b0#64) 8 ∗
        ptsToU64 (spF + 0xfe0#64) .full 1#64 ∗
        ptsToU128 (spF + 0xfe8#64) .full (word128OfBytesLE c0 0) ∗
        ptsToU64 (spF + 0xff8#64) .full (word64OfBytesLE c1 0) ∗
        SpqrErrorRest err (c0 ++ c1) ∗
        ptsToUninit (spF + 0x1608#64) 24 ∗ ptsToUninit (spF + 0x1620#64) 16 ∗
        m.Heap pa6 sa6 ∗ KeepErr) post := by
  have hcode := hsInit_ctx_code hctx; have hv_fmt := hpl.no_veneers handshakeInitiateAtom.id 0x12a4
  have _ := hcode; have _ := hv_fmt; have _ := hpa6; have _ := hsa6; have _ := hrem; intro spF
  have hspF_al : spF.toNat % 16 = 0 := by clear hk hproto hctx hpl; dsimp only [spF]; fast_bv
  have _ := hspF_al
  rw [regs_eq_of_fields rS { rS with sp := spF, x19 := sretPtr, x22 := spF + 0xfe0#64, x23 := spF + 0x1600#64 } (h19 := hx19) (h22 := hx22) (h23 := hx23) (hsp := hsp)]
  dsimp only [spF]
  refine reaches_with_initWin1220 0x44 hcode rfl fun hsub => ?_
  sym_steps to 0x84
  apply exit_initWin1220 (pl := pl) 0x12a4#64
  rw [shiftAtomPl_atomAddr_ne pl handshakeInitiateAtom.id initWin1220Atom.id LibsignalBinary.Generated.Cli.str1_1_off3d5AtomId 0x1220 (by decide),
      shiftAtomPl_symAddr_apply]
  sym_bind_regs rFmt
  have hargs_pair := ptsToU64_pair_eq ((rb0.sp - 7408#64) + 0x890#64) ((rb0.sp - 7408#64) + 0x9a0#64) (pl.symAddr spqrErrorFmtSym)
  dsimp only [ptsToU64] at hargs_pair; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hargs_pair
  have herr_pack : ptsTo ((rb0.sp - 7408#64) + 0x9a0#64) .full c0 ∗
      ptsTo (((rb0.sp - 7408#64) + 0x9a0#64) + 16#64) .full c1 ∗ SpqrErrorRest err (c0 ++ c1) ⊢
      SpqrErrorOwn ((rb0.sp - 7408#64) + 0x9a0#64) .full err :=
    spqrErrorOwn_of_chunks ((rb0.sp - 7408#64) + 0x9a0#64) err c0 c1 (by clear hk hproto hctx hpl; fast_bv) hc0 hc1
  sep_rw [Entails.of_eq hargs_pair]
  refine Reaches.mono_pre (by rw [hc0_w, hc1_w, show (rb0.sp - 7408#64) + 0x9b0#64 = ((rb0.sp - 7408#64) + 0x9a0#64) + 16#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]; sep_rw [herr_pack]; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.alloc_format_inner_err_ok hfmt (pl.atomAddr str1_1_off3d5Atom.id) ((rb0.sp - 7408#64) + 0x890#64)
    ((rb0.sp - 7408#64) + 0x9a0#64) ((rb0.sp - 7408#64) + 0x1608#64) .full err pa6 sa6 (Or.inl rfl)
    (by cases hc : err with | invalidParams m => exact False.elim (spqrInitialState_not_invalidParams F K (initSpqrParams pqrKey selfS) hres m hc) | _ => trivial))
  have hcsFmt := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨fmtBytes, pa', sa', hpa', hsa'⟩
  refine reaches_open_spqrErrorOwn (ptr := (rb0.sp - 7408#64) + 0x9a0#64) err (by sep_frame; exact Entails.rfl) fun errBs9a0 herr9a0 => ?_
  refine reaches_apply_sub (reloc_vecU8 m.Block .full fmtBytes ((rb0.sp - 7408#64) + 0x1608#64) (sretPtr + 8#64) (by clear hk hproto hctx hpl; fast_bv)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨vBs, hvBs24⟩
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split24_3x64 ((rb0.sp - 7408#64) + 0x1608#64) hvBs24)]
  refine reaches_materialize_uninit ((rb0.sp - 7408#64) + 0x1620#64) 16 (by sep_frame; exact Entails.rfl) fun tail16 htail16 => ?_
  have ht16 : ptsTo ((rb0.sp - 7408#64) + 0x1620#64) .full tail16 =
      (ptsToU64 ((rb0.sp - 7408#64) + 0x1620#64) .full (word64OfBytesLE tail16 0) ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x1628#64) .full (word64OfBytesLE (tail16.drop 8) 0)) := by
    rw [split_ptsTo_word64 _ (n := 8) htail16, split_ptsTo_word64 _ (n := 0) (by simp [htail16]),
      List.eq_nil_of_length_eq_zero (by simp [htail16] : ((tail16.drop 8).drop 8).length = 0), AtomSep.ptsTo_nil, sepConj_emp]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq ht16]; (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x12c0; sym_bind_regs rE
  sep_rw [Entails.of_eq ht16.symm]; sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split24_3x64 ((rb0.sp - 7408#64) + 0x1608#64) hvBs24).symm)]
  sep_rw [Entails.of_eq hargs_pair.symm]
  have hfe8_merge : (ptsToU128 ((rb0.sp - 7408#64) + 0xfe8#64) .full (word128OfBytesLE c0 0) ∗ ptsToU64 ((rb0.sp - 7408#64) + 0xff8#64) .full (word64OfBytesLE c1 0)) =
      ptsTo ((rb0.sp - 7408#64) + 0xfe8#64) .full (c0 ++ c1) := by
    dsimp only [ptsToU128, ptsToU64]; rw [hc0_w, hc1_w]
    have ha := (ptsTo_append (addr := (rb0.sp - 7408#64) + 0xfe8#64) (dq := .full) (bs1 := c0) (bs2 := c1) (by rw [hc0, hc1]; clear hk hproto hctx hpl; fast_bv)).symm
    rw [hc0] at ha; simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ha
  sep_rw [Entails.of_eq hfe8_merge]
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x890#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x898#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x9a0#64) 24 (by sep_frame; exact Entails.rfl) herr9a0
        (reaches_forget_u64 ((rb0.sp - 7408#64) + 0xfe0#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0xfe8#64) 24 (by sep_frame; exact Entails.rfl) (by simp [hc0, hc1])
            (reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x1608#64) 24 (by sep_frame; exact Entails.rfl) hvBs24
              (reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x1620#64) 16 (by sep_frame; exact Entails.rfl) htail16 ?_))))))
  have ht16_pack : leBytes64 rE.x24 ++ leBytes64 rE.x21 = tail16 := by
    dsimp only [rE]
    have p0 : leBytes64 (word64OfBytesLE tail16 0) = tail16.take 8 := by simpa only [List.drop_zero] using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := tail16) (off := 0) (by pm_omega)
    have p1 : leBytes64 (word64OfBytesLE (tail16.drop 8) 0) = tail16.drop 8 := by rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := tail16.drop 8) (off := 0) (by simp [htail16]), List.drop_zero, List.take_of_length_le (by simp [htail16])]
    rw [p0, p1, List.take_append_drop]
  have h40 : leBytes64 rE.x27 ++ leBytes64 rE.x25 ++ leBytes64 rE.x28 ++ leBytes64 rE.x24 ++ leBytes64 rE.x21 = vBs ++ tail16 := by
    rw [List.append_assoc (leBytes64 rE.x27 ++ leBytes64 rE.x25 ++ leBytes64 rE.x28), pack_leBytes64_3 hvBs24, ht16_pack]
  exact Reaches.mono_pre (by sep_perm)
    (hk rE fmtBytes vBs tail16 pa' sa' hpa' hsa' hvBs24 htail16 rfl rfl rfl h40 (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsFmt)))

set_option maxHeartbeats 400000 in
private theorem initiate_post_spqr_1264_to_12e8 {Frame Out : SepProp} {rb0 rS : MachineRegs} {rem pa6 sa6 : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ctPtr ctLen np3 : BitVec 64) {dqTape : Dfrac}
    (ctBs pqrKey sendRk tape3 : List (BitVec 8)) (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp sendKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) (ck sendCk : ChainKey) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed + pops.callStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hpqr32 : pqrKey.length = 32) (hsrk32 : sendRk.length = 32) (hpa6 : pops.callPhys ≤ pa6) (hsa6 : pops.callSlots ≤ sa6)
    (hfmt : pops.allowAllocFormat)
    (hsp : rS.sp = rb0.sp - 7408#64) (hx19 : rS.x19 = sretPtr) (hx20 : rS.x20 = (rb0.sp - 7408#64) + 0x348#64)
    (hx21 : rS.x21 = (rb0.sp - 7408#64) + 0x388#64) (hx22 : rS.x22 = (rb0.sp - 7408#64) + 0xfe0#64)
    (hx23 : rS.x23 = (rb0.sp - 7408#64) + 0x1600#64) (hx24 : rS.x24 = (rb0.sp - 7408#64) + 0x1c40#64)
    (hx29 : rS.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rS)
    (herr : (∃ err, spqrInitialStateRes F K (initSpqrParams pqrKey selfS) = .error err) →
      ∀ pa' sa', pa6 - pops.callPhys ≤ pa' → sa6 - pops.callSlots ≤ sa' →
      PollReadyUnitResultOwn m.Block sretPtr false ∗ CoinsState pl dqTape np3 tape3 ∗ m.Heap pa' sa' ∗ Frame ⊢ Out)
    (hok : ∀ pqState (r9 : MachineRegs), let spF := rb0.sp - 7408#64
      spqrInitialStateRes F K (initSpqrParams pqrKey selfS) = .ok pqState →
      r9.sp = spF → r9.x19 = sretPtr → r9.x20 = spF + 0x348#64 → r9.x21 = spF + 0x388#64 → r9.x24 = spF + 0x1c40#64 → r9.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r9 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x12e8#64)
        (ctx ∗ regsOwn r9 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x60 ∗
          ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗ ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗
          ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗ BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗ SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
          InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗ InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x2e0 ∗
          ChainKeyAt (spF + 0x8d0#64) .full ck ∗ ptsToUninit (spF + 0x8f4#64) 0x2c ∗ ChainKeyAt (spF + 0x920#64) .full sendCk ∗
          ptsToUninit (spF + 0x944#64) 0x7c ∗ KeyPairAt (spF + 0x9c0#64) .full sendKp ∗ ptsToUninit (spF + 0xa00#64) 0x5e0 ∗
          ptsToU64 (spF + 0xfe0#64) .full 0#64 ∗ RustVecU8Own m.Block (spF + 0xfe8#64) .full pqState ∗ ptsToUninit (spF + 0x1000#64) 0xc40 ∗
          ptsTo (spF + 0x1c40#64) .full sendRk ∗ ptsToUninit (spF + 0x1c60#64) 0x30 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
          CoinsState pl dqTape np3 tape3 ∗ m.Heap pa6 sa6 ∗ Frame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out)) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1264#64)
      (ctx ∗ regsOwn rS ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x60 ∗
        ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗ ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗
        ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗ BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗ SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗ InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x2e0 ∗
        ChainKeyAt (spF + 0x8d0#64) .full ck ∗ ptsToUninit (spF + 0x8f4#64) 0x0c ∗ ChainKeyAt (spF + 0x920#64) .full sendCk ∗
        ptsToUninit (spF + 0x944#64) 0x7c ∗ KeyPairAt (spF + 0x9c0#64) .full sendKp ∗ ptsToUninit (spF + 0xa00#64) 0x5e0 ∗
        SpqrByteVecResultOwn m.Block (spF + 0xfe0#64) .full (spqrInitialStateRes F K (initSpqrParams pqrKey selfS)) ∗
        SpqrParamsOwn (spF + 0x1600#64) (spF + 0x900#64) .full .full (initSpqrParams pqrKey selfS) ∗
        ptsToUninit (spF + 0x1000#64) 0x600 ∗ ptsToUninit (spF + 0x1628#64) 0x618 ∗ ptsTo (spF + 0x1c40#64) .full sendRk ∗
        ptsToUninit (spF + 0x1c60#64) 0x30 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗ CoinsState pl dqTape np3 tape3 ∗ m.Heap pa6 sa6 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hsInit_ctx_code hctx; have hv_fmt := hpl.no_veneers handshakeInitiateAtom.id 0x12a4
  have _ := hcode; have _ := hv_fmt; have _ := hpa6; have _ := hsa6; intro spF
  have hspF_al : spF.toNat % 16 = 0 := by clear herr hok hproto hs hctx hm hpl; dsimp only [spF]; fast_bv
  have _ := hspF_al
  refine reaches_forget_spqrParams (p := spF + 0x1600#64) (authPtr := spF + 0x900#64) selfS hpqr32 (by sep_frame; exact Entails.rfl) ?_
  cases hres : spqrInitialStateRes F K (initSpqrParams pqrKey selfS) with
  | ok pqState =>
    dsimp only [SpqrByteVecResultOwn]; sym_open_inv as ⟨_⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact Reaches.mono_pre (by dsimp only [spF]; sep_perm)
      (post_spqr_ok_1264_to_12e8 (rem := rem)
        (Rest := ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x60 ∗ ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
          ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗ BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗ SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
          InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗ InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x2e0 ∗
          ChainKeyAt (spF + 0x8d0#64) .full ck ∗ ChainKeyAt (spF + 0x920#64) .full sendCk ∗ ptsToUninit (spF + 0x944#64) 0x7c ∗
          KeyPairAt (spF + 0x9c0#64) .full sendKp ∗ ptsToUninit (spF + 0xa00#64) 0x5e0 ∗ RustVecU8Own m.Block (spF + 0xfe8#64) .full pqState ∗
          ptsTo (spF + 0x1c40#64) .full sendRk ∗ ptsToUninit (spF + 0x1c60#64) 0x30 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗ CoinsState pl dqTape np3 tape3 ∗ m.Heap pa6 sa6 ∗ Frame)
        sretPtr hctx hsp0 hf_le hsp hx19 hx20 hx21 hx24 hx29 hsimd
        fun r9 hsp9 h19_9 h20_9 h21_9 h24_9 h29_9 hsimd9 => Reaches.mono_pre (by dsimp only [spF]; sep_perm) (hok pqState r9 hres hsp9 h19_9 h20_9 h21_9 h24_9 h29_9 hsimd9))
  | error err =>
    dsimp only [SpqrByteVecResultOwn]; sym_open_inv as ⟨_⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_unpack_spqrError (spF + 0xfe8#64) err (by sep_frame; exact Entails.rfl) fun c0 c1 hc0 hc1 => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hc0_w : leBytes128 (word128OfBytesLE c0 0) = c0 := by rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by pm_omega), List.drop_zero, List.take_of_length_le (by pm_omega)]
    have hc1_w : leBytes64 (word64OfBytesLE c1 0) = c1 := by rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by pm_omega), List.drop_zero, List.take_of_length_le (by pm_omega)]
    sep_rw [Entails.of_eq (show ptsTo (spF + 0xfe8#64) .full c0 = ptsToU128 (spF + 0xfe8#64) .full (word128OfBytesLE c0 0) by dsimp only [ptsToU128]; rw [hc0_w])]
    sep_rw [Entails.of_eq (show ptsTo (spF + 0xff8#64) .full c1 = ptsToU64 (spF + 0xff8#64) .full (word64OfBytesLE c1 0) by dsimp only [ptsToU64]; rw [hc1_w])]
    refine reaches_forget_chainKey (spF + 0x8d0#64) ck (by sep_frame; exact Entails.rfl)
      (reaches_forget_chainKey (spF + 0x920#64) sendCk (by sep_frame; exact Entails.rfl)
        (reaches_forget_keyPair (spF + 0x9c0#64) sendKp (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_at (spF + 0x1c40#64) 32 (by sep_frame; exact Entails.rfl) hsrk32
            (reaches_forget_u64 (spF + 0x70#64) _ (by sep_frame; exact Entails.rfl)
              (reaches_forget_u64 (spF + 0x78#64) _ (by sep_frame; exact Entails.rfl)
                (reaches_merge_uninit (spF + 0x70#64) 8 8 (by decide) (by rw [show (spF + 0x70#64) + 8#64 = spF + 0x78#64 by rw [BitVec.add_assoc]; rfl]; sep_frame; exact Entails.rfl) ?_))))))
    have hsp_fmt : (ptsToUninit (spF + 0x5f0#64) 0x2e0 ∗ ptsToUninit (spF + 0x8d0#64) 36 ∗ ptsToUninit (spF + 0x8f4#64) 0x0c ∗ ptsToUninit (spF + 0x900#64) 32 ∗
        ptsToUninit (spF + 0x920#64) 36 ∗ ptsToUninit (spF + 0x944#64) 0x7c ∗ ptsToUninit (spF + 0x9c0#64) 64 ∗ ptsToUninit (spF + 0xa00#64) 0x5e0 ∗
        ptsToUninit (spF + 0x1000#64) 0x600 ∗ ptsToUninit (spF + 0x1600#64) 0x28 ∗ ptsToUninit (spF + 0x1628#64) 0x618 ∗ ptsToUninit (spF + 0x1c40#64) 32 ∗ ptsToUninit (spF + 0x1c60#64) 0x30) ⊢
        ptsToUninit (spF + 0x5f0#64) 0x2a0 ∗ ptsToUninit (spF + 0x890#64) 8 ∗ ptsToUninit (spF + 0x898#64) 8 ∗ ptsToUninit (spF + 0x8a0#64) 0x100 ∗
        ptsToUninit (spF + 0x9a0#64) 16 ∗ ptsToUninit (spF + 0x9b0#64) 8 ∗ ptsToUninit (spF + 0x9b8#64) 0x628 ∗ ptsToUninit (spF + 0x1000#64) 0x608 ∗
        ptsToUninit (spF + 0x1608#64) 24 ∗ ptsToUninit (spF + 0x1620#64) 16 ∗ ptsToUninit (spF + 0x1630#64) 0x660 := by
      have l1 := uninit_seg (spF + 0x5f0#64) [0x2e0, 36, 0x0c, 32, 36, 0x7c, 64, 0x5e0] (N := 0x9f0)
      have r1 := uninit_seg (spF + 0x5f0#64) [0x2a0, 8, 8, 0x100, 16, 8, 0x628] (N := 0x9f0)
      have l2 := uninit_seg (spF + 0x1000#64) [0x600, 0x28, 0x618, 32, 0x30] (N := 0xc90)
      have r2 := uninit_seg (spF + 0x1000#64) [0x608, 24, 16, 0x660] (N := 0xc90)
      dsimp only [UninitSegments] at l1 r1 l2 r2; simp only [BitVec.add_assoc, BitVec.reduceAdd] at l1 r1 l2 r2
      have e1 : _ = _ := l1.symm.trans r1; have e2 : _ = _ := l2.symm.trans r2
      exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono (Entails.of_eq e1) (Entails.of_eq e2)) (by sep_perm))
    refine reaches_apply_sub hsp_fmt (by sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre (by dsimp only [spF]; sep_perm)
      (post_spqr_err_step_1264_to_12c0 (rb0 := rb0) (rS := rS) (rem := rem) (pa6 := pa6) (sa6 := sa6)
        (KeepErr := ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x60 ∗ ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
          ptsToUninit (spF + 0x70#64) 16 ∗ BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗ SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
          InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗ InitiateWakerSlots pl spF ∗
          ptsToUninit (spF + 0x5f0#64) 0x2a0 ∗ ptsToUninit (spF + 0x8a0#64) 0x100 ∗ ptsToUninit (spF + 0x9b8#64) 0x628 ∗
          ptsToUninit (spF + 0x1000#64) 0x608 ∗ ptsToUninit (spF + 0x1630#64) 0x660 ∗
          SavedRegs96 (spF + 0x1c90#64) rb0 ∗ CoinsState pl dqTape np3 tape3 ∗ Frame)
        sretPtr pqrKey c0 c1 selfS err hpl hctx hproto hsp0 hf_le (by pm_omega) hsret_48 hpa6 hsa6 hfmt hres hc0 hc1 hc0_w hc1_w hsp hx19 hx22 hx23 hsimd
        fun rE fmtBytes vBs tail16 pa' sa' hpa' hsa' hvBs24 htail16 hspE h19E hx26E h40 hsimdE => ?_)
    have hm_all := uninit_seg ((rb0.sp - 7408#64) + 0x5f0#64) [0x2a0, 8, 8, 0x100, 24, 0x628, 8, 24, 0x608, 24, 16, 0x660] (N := 0x16a0)
    have hwand_spe : (ptsToU64 sretPtr .full rE.x26 ∗ ptsTo (sretPtr + 8#64) .full (leBytes64 rE.x27 ++ leBytes64 rE.x25 ++ leBytes64 rE.x28 ++ leBytes64 rE.x24 ++ leBytes64 rE.x21)) ∗
        (ptsTo (sretPtr + 8#64) .full vBs -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full fmtBytes) ⊢ PollReadyUnitResultOwn m.Block sretPtr false := by
      rw [hx26E, h40, ptsTo_append (addr := sretPtr + 8#64) (bs1 := vBs) (bs2 := tail16) (by simp [hvBs24, htail16]),
        show BitVec.ofNat 64 vBs.length = 24#64 by simp [hvBs24], show (sretPtr + 8#64) + 24#64 = sretPtr + 32#64 by rw [BitVec.add_assoc]; rfl]
      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (sepImp_mp_swap (ptsTo (sretPtr + 8#64) .full vBs) _)))
        (spe_withString_own m.Block sretPtr 0 fmtBytes tail16 hsret_48 (by decide) htail16))
    exact Reaches.mono_pre (by dsimp only [spF]; rw [hm_all]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
      (initiate_err_12c0 (rb := rE) (pa := pa') (sa := sa')
        (Frame := (ptsTo (sretPtr + 8#64) .full vBs -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full fmtBytes) ∗ CoinsState pl dqTape np3 tape3 ∗ Frame)
        sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ctPtr ctLen (8#8 :: ctBs) ourIk ourIdSk baseKp bundle selfS prev curr
        hpl hctx hm hs hsp0 hf_le (by pm_omega) hsret_al hsret_48 hkpk_len hspE h19E (by rw [hx26E]; decide)
        hsimdE
        (Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hwand_spe) (Entails.trans (by sep_perm) (herr ⟨err, hres⟩ pa' sa' hpa' hsa')))))

set_option maxHeartbeats 400000 in
private theorem step_cc_err_load_118c_to_12c0 {Rest : SepProp} {rb0 rB : MachineRegs} {rem : Nat} {post : BitVec 64 → SepProp}
    (sretPtr wSpe : BitVec 64) {bs40 : List (BitVec 8)} (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (hl40 : bs40.length = 40)
    (hspB : rB.sp = rb0.sp - 7408#64) (h19B : rB.x19 = sretPtr) (hsimdB : SimdCsEq rb0 rB)
    (hk : ∀ (rE : MachineRegs), rE.sp = rb0.sp - 7408#64 → rE.x19 = sretPtr → rE.x26 = wSpe →
      leBytes64 rE.x27 ++ leBytes64 rE.x25 ++ leBytes64 rE.x28 ++ leBytes64 rE.x24 ++ leBytes64 rE.x21 = bs40 → SimdCsEq rb0 rE →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x12c0#64)
        (ctx ∗ regsOwn rE ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsToU32 ((rb0.sp - 7408#64) + 0x1600#64) .full 1#32 ∗
          ptsToU64 ((rb0.sp - 7408#64) + 0x1608#64) .full wSpe ∗ ptsTo ((rb0.sp - 7408#64) + 0x1610#64) .full bs40 ∗ Rest) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x118c#64)
      (ctx ∗ regsOwn rB ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsToU32 ((rb0.sp - 7408#64) + 0x1600#64) .full 1#32 ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x1608#64) .full wSpe ∗ ptsTo ((rb0.sp - 7408#64) + 0x1610#64) .full bs40 ∗ Rest) post := by
  have hspF_al : (rb0.sp - 7408#64).toNat % 16 = 0 := by clear hk hctx hspB h19B hsimdB; fast_bv
  have hcode := hsInit_ctx_code hctx; have _ := hcode; have _ := hspF_al
  rw [regs_eq_of_fields rB { rB with sp := rb0.sp - 7408#64, x19 := sretPtr } (h19 := h19B) (hsp := hspB)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split_ptsTo_40_5x64 ((rb0.sp - 7408#64) + 0x1610#64) hl40)]
  sym_steps to 0x12c0; sym_bind_regs rE
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split_ptsTo_40_5x64 ((rb0.sp - 7408#64) + 0x1610#64) hl40).symm)]
  exact Reaches.mono_pre (by sep_perm) (hk rE rfl rfl rfl (pack_leBytes64_5 hl40) (simdCsEq_v8_15 hsimdB))

set_option maxHeartbeats 400000 in
private theorem step_spqr_init_1220_to_1264 {Rest : SepProp} {rb0 rAfterCp : MachineRegs} {rem pa5 sa5 : Nat} {post : BitVec 64 → SepProp}
    (sretPtr : BitVec 64) (pqrKey padSpqr : List (BitVec 8)) (selfS : Bool)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : pops.callStack ≤ rem)
    (hpqr32 : pqrKey.length = 32) (hpadSpqr : padSpqr.length = 4) (hpa5 : pops.callPhys ≤ pa5) (hsa5 : pops.callSlots ≤ sa5)
    (hsp : rAfterCp.sp = rb0.sp - 7408#64) (hx0 : rAfterCp.x0 = if selfS then 0xffffffff#64 else 25000#64) (hx1 : rAfterCp.x1 = 2000#64)
    (hx19 : rAfterCp.x19 = sretPtr) (hx20 : rAfterCp.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rAfterCp.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx22 : rAfterCp.x22 = (rb0.sp - 7408#64) + 0xfe0#64) (hx24 : rAfterCp.x24 = (rb0.sp - 7408#64) + 0x1c40#64)
    (hx29 : rAfterCp.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rAfterCp)
    (hk : ∀ pa6 sa6 (rS : MachineRegs), pa5 - pops.callPhys ≤ pa6 → sa5 - pops.callSlots ≤ sa6 →
      rS.sp = rb0.sp - 7408#64 → rS.x19 = sretPtr → rS.x20 = (rb0.sp - 7408#64) + 0x348#64 → rS.x21 = (rb0.sp - 7408#64) + 0x388#64 →
      rS.x22 = (rb0.sp - 7408#64) + 0xfe0#64 → rS.x23 = (rb0.sp - 7408#64) + 0x1600#64 → rS.x24 = (rb0.sp - 7408#64) + 0x1c40#64 →
      rS.x29 = (rb0.sp - 7408#64) + 0x1c90#64 → SimdCsEq rb0 rS →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1264#64)
        (ctx ∗ regsOwn rS ∗ StackBelow (rb0.sp - 7408#64) rem ∗
          SpqrByteVecResultOwn m.Block ((rb0.sp - 7408#64) + 0xfe0#64) .full (spqrInitialStateRes F K (initSpqrParams pqrKey selfS)) ∗
          SpqrParamsOwn ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0x900#64) .full .full (initSpqrParams pqrKey selfS) ∗ m.Heap pa6 sa6 ∗ Rest) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1220#64)
      (ctx ∗ regsOwn rAfterCp ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsTo ((rb0.sp - 7408#64) + 0x900#64) .full pqrKey ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0xfe0#64) 32 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 8 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1608#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1610#64) 4 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1614#64) 4 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1618#64) 8 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1620#64) 4 ∗ ptsTo ((rb0.sp - 7408#64) + 0x1624#64) .full padSpqr ∗ m.Heap pa5 sa5 ∗ Rest) post := by
  have hbnds : (rb0.sp - 7408#64).toNat % 16 = 0 ∧ ((rb0.sp - 7408#64) + 0x1600#64).toNat + 40 ≤ 2 ^ 64 ∧
      (rb0.sp - 7408#64) + 0x900#64 ≠ 0#64 ∧ ((rb0.sp - 7408#64) + 0x900#64).toNat + 32 ≤ 2 ^ 64 ∧
      (rb0.sp - 7408#64) + 0x1600#64 ≠ 0#64 ∧ ((rb0.sp - 7408#64) + 0x1600#64).toNat % 8 = 0 ∧
      (rb0.sp - 7408#64) + 0xfe0#64 ≠ 0#64 ∧ ((rb0.sp - 7408#64) + 0xfe0#64).toNat % 8 = 0 ∧ ((rb0.sp - 7408#64) + 0xfe0#64).toNat + 0x20 ≤ 2 ^ 64 := by
    clear hk hproto hctx hpl hsp hx0 hx1 hx19 hx20 hx21 hx22 hx24 hx29 hsimd
    exact ⟨by fast_bv, by fast_bv, by fast_bv, by fast_bv, by fast_bv, by fast_bv, by fast_bv, by fast_bv, by fast_bv⟩
  rcases hbnds with ⟨hspF_al, h1600_40, h900_ne, h900_32, h1600_ne, h1600_al, hfe0_ne, hfe0_al, hfe0_32⟩
  have hauth_lt : (initSpqrParams pqrKey selfS).authKey.length ≤ 1024 := by simp [initSpqrParams, hpqr32]
  have hcode := hsInit_ctx_code hctx; have hv_is := hpl.no_veneers handshakeInitiateAtom.id 0x1260
  have _ := h1600_ne; have _ := h1600_al; have _ := hfe0_ne; have _ := hfe0_al; have _ := hfe0_32; have _ := hauth_lt
  have _ := hcode; have _ := hv_is; have _ := hrem; have _ := hpa5; have _ := hsa5; have _ := hspF_al
  refine reaches_pers_extract (hrm_ctx_cst8_off48_u64 hctx) ?_
  rw [regs_eq_of_fields rAfterCp { rAfterCp with
      sp := rb0.sp - 7408#64, x0 := if selfS then 0xffffffff#64 else 25000#64, x1 := 2000#64, x19 := sretPtr,
      x20 := (rb0.sp - 7408#64) + 0x348#64, x21 := (rb0.sp - 7408#64) + 0x388#64, x22 := (rb0.sp - 7408#64) + 0xfe0#64,
      x24 := (rb0.sp - 7408#64) + 0x1c40#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h0 := hx0) (h1 := hx1) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h24 := hx24) (h29 := hx29) (hsp := hsp)]
  rw [← shiftAtomPl_atomAddr_ne pl handshakeInitiateAtom.id initWin1220Atom.id
        LibsignalBinary.Generated.Cli.cst8_off48Atom.id 0x1220 (by decide)]
  refine reaches_with_initWin1220 0 hcode rfl fun hsub => ?_
  sym_steps to 0x40
  apply exit_initWin1220 (pl := pl) 0x1260#64
  rw [shiftAtomPl_atomAddr_ne pl handshakeInitiateAtom.id initWin1220Atom.id
        LibsignalBinary.Generated.Cli.cst8_off48Atom.id 0x1220 (by decide)]
  rw [show BitVec.truncate 32 (if selfS then 0xffffffff#64 else 25000#64) = if selfS then 0xffffffff#32 else 25000#32 by cases selfS <;> rfl]
  refine reaches_apply_sub (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using fold_spqrParamsOwn ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0x900#64) selfS h1600_40 hpadSpqr h900_ne hpqr32 h900_32) (by sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.spqr_initial_state_ok ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0x900#64) ((rb0.sp - 7408#64) + 0xfe0#64) .full .full (initSpqrParams pqrKey selfS) emp pa5 sa5)
  have hcsIs := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa6, sa6, hpa6, hsa6⟩; sym_bind_regs rS
  exact Reaches.mono_pre (by sep_perm) (hk pa6 sa6 rS hpa6 hsa6 rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsIs))

end Private

/-! ## 5. Public Stage Theorems (`+0x0b68..+0x109c` and `+0x109c..+0x12e8`) -/

set_option maxHeartbeats 400000 in
theorem initiate_step_b68_to_109c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Keep : SepProp} {rb0 r7 : MachineRegs} {rem pa3 sa3 : Nat}
    {dqTape : Dfrac} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf np1 : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) (tape1 : List (BitVec 8))
    (dh1 dh2 dh3 : List (BitVec 8)) (dh4Opt : Option (List (BitVec 8)))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (henc_ok : pops.allowSampleNttExcuse ∨ Kyber1024EncapsTerminates bundle.kyberPreKeyPublicRaw)
    (hsec_len : (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Opt.getD []).length = 128 ∨
      (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Opt.getD []).length = 160)
    (hsec_ne : secBuf ≠ 0#64) (hsec_bnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hpa3 : 623616 ≤ pa3) (hsa3 : 96 ≤ sa3)
    (hsp : r7.sp = rb0.sp - 7408#64) (hx19 : r7.x19 = sretPtr)
    (hx20 : r7.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : r7.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx22 : r7.x22 = (rb0.sp - 7408#64) + 0x408#64) (hx23 : r7.x23 = (rb0.sp - 7408#64) + 0x80#64)
    (hx29 : r7.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r7)
    (hok : ∀ (ctPtr ctLen : BitVec 64) pa4 sa4 (r8 : MachineRegs),
      let spF := rb0.sp - 7408#64
      let kemCoins := initKemCoins tape1
      let (ctBs, ssBs) := pops.kyberEncaps bundle.kyberPreKeyPublicRaw kemCoins
      let secretsBs := initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs
      let (rk, ck, pqrKey) := pops.deriveKeys secretsBs
      let np2 := np1 + BitVec.ofNat 64 (min tape1.length 128)
      let tape2 := tape1.drop 128
      Kyber1024EncapsTerminates bundle.kyberPreKeyPublicRaw →
      ctBs.length = 1568 → ssBs.length = 32 →
      pa3 - 623616 ≤ pa4 → sa3 - 96 ≤ sa4 →
      r8.sp = spF → r8.x19 = sretPtr → r8.x20 = spF + 0x348#64 →
      r8.x21 = spF + 0x388#64 → r8.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r8 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x109c#64)
        (ctx ∗ regsOwn r8 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x60 ∗
          ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
          ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
          BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
          InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x340 ∗
          HandshakeKeysAt (spF + 0x930#64) .full rk ck pqrKey ∗
          ptsToUninit (spF + 0x994#64) 0x12fc ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
          CoinsState pl dqTape np2 tape2 ∗ m.Heap pa4 sa4 ∗ Keep) post)
    (hmlkem : pops.allowMlKem := by trivial) :
    let spF := rb0.sp - 7408#64
    let secPrefix := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Opt.getD []
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xb68#64)
      (ctx ∗ regsOwn r7 ∗ StackBelow spF rem ∗
        ptsToUninit spF 0x78 ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x1670 ∗
        ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
        ptsToU64 (spF + 0x1c70#64) .full (BitVec.ofNat 64 secPrefix.length) ∗
        ptsToUninit (spF + 0x1c78#64) 0x18 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
        ptsTo secBuf .full secPrefix ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 secPrefix.length) (192 - secPrefix.length) ∗
        m.Block secBuf 192 ∗ CoinsState pl dqTape np1 tape1 ∗ m.Heap pa3 sa3 ∗ Keep) post := by
  have hcode := hsInit_ctx_code hctx; have hv_b84 := hpl.no_veneers handshakeInitiateAtom.id 0xb84
  have _ := hcode; have _ := hv_b84; have _ := hx23; intro spF secPrefix
  have h00_sp : ptsToUninit spF 0x78 = (ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 0x5c ∗ ptsToUninit (spF + 0x64#64) 4 ∗ ptsToUninit (spF + 0x68#64) 4 ∗ ptsToUninit (spF + 0x6c#64) 4 ∗ ptsToUninit (spF + 0x70#64) 8) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using uninit_seg spF [8, 0x5c, 4, 4, 4, 8]
  have h5f0_sp : ptsToUninit (spF + 0x5f0#64) 0x1670 = (ptsToUninit (spF + 0x5f0#64) 0x340 ∗ ptsToUninit (spF + 0x930#64) 100 ∗ ptsToUninit (spF + 0x994#64) 0x2c ∗ ptsToUninit (spF + 0x9c0#64) 1568 ∗ ptsToUninit (spF + 0xfe0#64) 32 ∗ ptsToUninit (spF + 0x1000#64) 0x600 ∗ ptsToUninit (spF + 0x1600#64) 4 ∗ ptsToUninit (spF + 0x1604#64) 1596 ∗ ptsToUninit (spF + 0x1c40#64) 32) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using uninit_seg (spF + 0x5f0#64) [0x340, 100, 0x2c, 1568, 32, 0x600, 4, 1596, 32]
  sep_rw [Entails.of_eq h00_sp]; sep_rw [Entails.of_eq h5f0_sp]
  refine reaches_apply_sub (params75c_kpk_lens m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hkpk_ne, hkpk_bnd⟩; have _ := hkpk_ne
  rw [regs_eq_of_fields r7 { r7 with
      sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64, x22 := spF + 0x408#64, x29 := spF + 0x1c90#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h29 := hx29) (hsp := hsp)]; dsimp only [spF]
  sym_steps to 0xb84; sym_bind_regs rMc
  have hdst_mc0 : rMc.x0.toNat + (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat ≤ 2 ^ 64 := by dsimp only [rMc]; simp [hkpk_len]; fast_bv
  have hsrc_mc0 : rMc.x1.toNat + (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat ≤ 2 ^ 64 := by dsimp only [rMc]; simp [hkpk_len]; pm_omega
  have hlen_mc0 : bundle.kyberPreKeyPublicRaw.length = (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat := by simp [hkpk_len]
  rw [regs_eq_of_fields rMc { rMc with x2 := BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length } (h2 := by dsimp only [rMc]; simp [hkpk_len])]
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_memcpy_uninit_ok .full bundle.kyberPreKeyPublicRaw hpl (hsInit_ctx_hrm hctx)); have hcsM := ‹CalleeSavedPreserved _ _›; sym_bind_regs rB88
  refine reaches_apply_sub (sepImp_mp_swap (ptsToU64 ((rb0.sp - 7408#64) + 0x428#64) .full kpkClonePtr ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x430#64) .full 1568#64 ∗ ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw) (InitiateParams75c m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS)) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by dsimp only [spF, ptsToU64]; sep_perm)
    (initiate_coins_all_b88_to_fac (rb0 := rb0) (rb := rB88) (rem := rem) (dqTape := dqTape)
      (Keep := ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x64#64) 4 ∗ ptsToUninit (spF + 0x6c#64) 4 ∗
        ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗ SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗ InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x340 ∗
        ptsToUninit (spF + 0x930#64) 100 ∗ ptsToUninit (spF + 0x994#64) 0x2c ∗ ptsTo (spF + 0x9c0#64) .full bundle.kyberPreKeyPublicRaw ∗
        ptsToUninit (spF + 0x1000#64) 0x600 ∗ ptsToUninit (spF + 0x1604#64) 1596 ∗ ptsToUninit (spF + 0x1c40#64) 32 ∗
        ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗ ptsToU64 (spF + 0x1c70#64) .full (BitVec.ofNat 64 secPrefix.length) ∗
        ptsToUninit (spF + 0x1c78#64) 0x18 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗ ptsTo secBuf .full secPrefix ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 secPrefix.length) (192 - secPrefix.length) ∗ m.Block secBuf 192 ∗ m.Heap pa3 sa3 ∗ Keep)
      sretPtr np1 tape1 hpl hctx hsp0 hf_le (by pm_omega) rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsM)
      fun rFac hF_sp hF_0 hF_1 hF_8 hF_19 hF_20 hF_21 hF_29 hF_simd => ?_)
  have h60_eq : (ptsToUninit (spF + 0x08#64) 0x58 ∗ ptsToUninit (spF + 0x60#64) 8 ∗ ptsToUninit (spF + 0x68#64) 8) =
      (ptsToUninit (spF + 0x08#64) 0x5c ∗ ptsToUninit (spF + 0x64#64) 4 ∗ ptsToUninit (spF + 0x68#64) 4 ∗ ptsToUninit (spF + 0x6c#64) 4) := by
    have a := uninit_seg (spF + 0x08#64) [0x58, 8, 8] (N := 0x68); have b := uninit_seg (spF + 0x08#64) [0x5c, 4, 4, 4] (N := 0x68)
    dsimp only [UninitSegments] at a b; simp only [BitVec.add_assoc, BitVec.reduceAdd] at a b; exact a.symm.trans b
  refine reaches_apply_sub (Entails.of_eq h60_eq.symm) (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
  let KeepShared := ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
    InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗ SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
    InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗ InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x340 ∗
    SavedRegs96 (spF + 0x1c90#64) rb0 ∗ CoinsState pl dqTape (np1 + BitVec.ofNat 64 (min tape1.length 128)) (tape1.drop 128) ∗ Keep
  refine Reaches.mono_pre (by dsimp only [spF, KeepShared]; sep_perm)
    (initiate_encaps_fac_to_102c (rb0 := rb0) (rFac := rFac) (rem := rem) (pa3 := pa3) (sa3 := sa3)
      (KeepEnc := ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 0x58 ∗ ptsToUninit (spF + 0x60#64) 8 ∗ ptsToUninit (spF + 0x68#64) 8 ∗
        ptsToUninit (spF + 0x930#64) 100 ∗ ptsToUninit (spF + 0x994#64) 0x2c ∗ ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
        ptsToU64 (spF + 0x1c70#64) .full (BitVec.ofNat 64 secPrefix.length) ∗ ptsToUninit (spF + 0x1c78#64) 0x18 ∗
        ptsTo secBuf .full secPrefix ∗ ptsToUninit (secBuf + BitVec.ofNat 64 secPrefix.length) (192 - secPrefix.length) ∗ m.Block secBuf 192 ∗ KeepShared)
      sretPtr bundle.kyberPreKeyPublicRaw tape1 hpl hctx hm hproto hs hsp0 hf_le hrem hkpk_len henc_ok hmlkem hpa3 hsa3
      hF_sp hF_0 hF_1 hF_8 hF_19 hF_20 hF_21 hF_29 hF_simd
      fun ctPtr ctLen ctBuf ssBuf paS saS rSer hterm hct_len hss_len hct_ne hss_ne hss_bnd hpaS hsaS hS_sp hS_0 hS_1 hS_19 hS_20 hS_21 hS_25 hS_26 hS_29 hS_simd => ?_)
  let ctBs := (pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)).1
  let ssBs := (pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)).2
  exact Reaches.mono_pre (by dsimp only [spF, KeepShared]; sep_perm)
    (initiate_post_serialize_102c_to_109c (rb0 := rb0) (rSer := rSer) (rem := rem) (paS := paS) (saS := saS)
      (Rest := BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗ KeepShared)
      sretPtr ctPtr ctLen ctBuf ssBuf secBuf bundle.kyberPreKeyPublicRaw ctBs ssBs dh1 dh2 dh3 dh4Opt
      hpl hctx hm hproto hs hsp0 hf_le (by pm_omega) hkpk_len hct_len hss_len hsec_len hsec_ne hsec_bnd
      hct_ne hss_ne hss_bnd hS_sp hS_0 hS_1 hS_19 hS_20 hS_21 hS_25 hS_26 hS_29 hS_simd
      fun rEnd hspE h19E h20E h21E h29E hsimdE => Reaches.mono_pre (by dsimp only [spF, KeepShared]; sep_perm)
        (hok ctPtr ctLen paS saS rEnd hterm hct_len hss_len hpaS hsaS hspE h19E h20E h21E h29E hsimdE))

set_option maxHeartbeats 400000 in
theorem initiate_step_109c_to_12e8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Frame Out : SepProp} {rb0 r8 : MachineRegs} {rem pa4 sa4 : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ctPtr ctLen np2 : BitVec 64)
    {dqTape : Dfrac} (ctBs rk pqrKey tape2 : List (BitVec 8))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) (ck : ChainKey)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed + pops.callStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hpa4 : 3 * pops.callPhys ≤ pa4) (hsa4 : 3 * pops.callSlots ≤ sa4) (hfmt : pops.allowAllocFormat)
    (hsp : r8.sp = rb0.sp - 7408#64) (hx19 : r8.x19 = sretPtr) (hx20 : r8.x20 = (rb0.sp - 7408#64) + 0x348#64)
    (hx21 : r8.x21 = (rb0.sp - 7408#64) + 0x388#64) (hx29 : r8.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r8)
    (herr :
      let sendKp := initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)
      let np3 := np2 + BitVec.ofNat 64 (min tape2.length 32); let tape3 := tape2.drop 32
      ((∃ e, pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey = .error e) ∨
        (∃ sendRk sendCk e, pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey = .ok (sendRk, sendCk) ∧
          spqrInitialStateRes F K (initSpqrParams pqrKey selfS) = .error e)) →
      ∀ pa' sa', pa4 - 3 * pops.callPhys ≤ pa' → sa4 - 3 * pops.callSlots ≤ sa' →
      PollReadyUnitResultOwn m.Block sretPtr false ∗ CoinsState pl dqTape np3 tape3 ∗ m.Heap pa' sa' ∗ Frame ⊢ Out)
    (hok : ∀ (sendRk pqState : List (BitVec 8)) (sendCk : ChainKey) pa6 sa6 (r9 : MachineRegs),
      let spF := rb0.sp - 7408#64; let sendKp := initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)
      let np3 := np2 + BitVec.ofNat 64 (min tape2.length 32); let tape3 := tape2.drop 32
      pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey = .ok (sendRk, sendCk) →
      spqrInitialStateRes F K (initSpqrParams pqrKey selfS) = .ok pqState →
      sendRk.length = 32 → pa4 - 2 * pops.callPhys ≤ pa6 → sa4 - 2 * pops.callSlots ≤ sa6 →
      r9.sp = spF → r9.x19 = sretPtr → r9.x20 = spF + 0x348#64 → r9.x21 = spF + 0x388#64 →
      r9.x24 = spF + 0x1c40#64 → r9.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r9 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x12e8#64)
        (ctx ∗ regsOwn r9 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x60 ∗
          ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
          ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
          BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗ InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x2e0 ∗ ChainKeyAt (spF + 0x8d0#64) .full ck ∗ ptsToUninit (spF + 0x8f4#64) 0x2c ∗
          ChainKeyAt (spF + 0x920#64) .full sendCk ∗ ptsToUninit (spF + 0x944#64) 0x7c ∗ KeyPairAt (spF + 0x9c0#64) .full sendKp ∗ ptsToUninit (spF + 0xa00#64) 0x5e0 ∗
          ptsToU64 (spF + 0xfe0#64) .full 0#64 ∗ RustVecU8Own m.Block (spF + 0xfe8#64) .full pqState ∗ ptsToUninit (spF + 0x1000#64) 0xc40 ∗
          ptsTo (spF + 0x1c40#64) .full sendRk ∗ ptsToUninit (spF + 0x1c60#64) 0x30 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗ CoinsState pl dqTape np3 tape3 ∗ m.Heap pa6 sa6 ∗ Frame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out)) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x109c#64)
      (ctx ∗ regsOwn r8 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x60 ∗
        ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
        ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
        BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗ InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x340 ∗ HandshakeKeysAt (spF + 0x930#64) .full rk ck pqrKey ∗
        ptsToUninit (spF + 0x994#64) 0x12fc ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗ CoinsState pl dqTape np2 tape2 ∗ m.Heap pa4 sa4 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hsInit_ctx_code hctx; have hv_cp := hpl.no_veneers handshakeInitiateAtom.id 0x121c; have _ := hcode; have _ := hv_cp; intro spF
  have hspF_al : spF.toNat % 16 = 0 := by clear herr hok hproto hs hctx hm hpl; dsimp only [spF]; fast_bv
  have h920_36 : (spF + 0x920#64).toNat + 36 ≤ 2 ^ 64 := by clear herr hok hproto hs hctx hm hpl; dsimp only [spF]; fast_bv
  have _ := hspF_al
  refine Reaches.mono_pre (by dsimp only [spF]; sep_perm)
    (initiate_rearrange_keys_109c_to_1114 (rb0 := rb0) (r8 := r8) (rem := rem) (dqTape := dqTape)
      (Rest := ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x60 ∗ ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
        ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗ BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗ SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗ InitiateWakerSlots pl spF ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Heap pa4 sa4 ∗ Frame)
      sretPtr np2 rk pqrKey tape2 ck hpl hctx hsp0 hf_le (by pm_omega) hsp hx19 hx20 hx21 hx29 hsimd
      fun rA hrk32 hpqr32 hspA h19A h20A h21A h25A h29A hsimdA => ?_)
  refine reaches_apply_sub (params75c_spk408_selfS_lens m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
  let RestSend := ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x60 ∗ ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
    ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗ BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
    InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗ SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
    ptsToU8 (spF + 0x459#64) .full (if selfS then 1#8 else 0#8) ∗
    ((PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗ ptsToU8 (spF + 0x459#64) .full (if selfS then 1#8 else 0#8)) -∗
      InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) ∗
    InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x2c0 ∗ ChainKeyAt (spF + 0x8d0#64) .full ck ∗
    ptsToUninit (spF + 0x8f4#64) 0x0c ∗ ptsTo (spF + 0x900#64) .full pqrKey ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
    CoinsState pl dqTape (np2 + BitVec.ofNat 64 (min tape2.length 32)) (tape2.drop 32) ∗ Frame
  refine reaches_mono_pre'
    (initiate_sendkp_derive_1114_to_115c (rb0 := rb0) (rA := rA) (rem := rem)
      (Frame := ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗
        ptsTo (spF + 0x8b0#64) .full rk ∗ ptsToUninit (spF + 0x1620#64) 0x670 ∗ m.Heap pa4 sa4 ∗ RestSend)
      sretPtr tape2 hpl hctx hproto hsp0 hf_le (by pm_omega) hspA h19A h20A h21A h25A h29A hsimdA
      fun rM hspM h19M h20M h21M h22M h23M h25M h26M h29M hsimdM =>
        initiate_sendkp_drop_chain_115c_to_118c (rb0 := rb0) (rM := rM) (rem := rem) (pa4 := pa4) (sa4 := sa4) (Rest := RestSend)
          sretPtr rk tape2 bundle.signedPreKeyPublic hpl hctx hproto hsp0 hf_le (by pm_omega) hrk32 (by pm_omega) (by pm_omega)
          hspM h19M h20M h21M h22M h23M h25M h26M h29M hsimdM
          fun pa5 sa5 rB hpa5 hsa5 hspB h19B h20B h21B h22B h23B h25B h26B h29B hsimdB => ?_)
    (by dsimp only [spF, RestSend]; sep_perm)
  dsimp only [RestSend]
  let sendKp := initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)
  let np3 := np2 + BitVec.ofNat 64 (min tape2.length 32); let tape3 := tape2.drop 32
  cases hcc : pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey with
  | error ccErr =>
    refine reaches_apply_sub (sepImp_mp_swap (PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗ ptsToU8 (spF + 0x459#64) .full (if selfS then 1#8 else 0#8)) (InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS)) (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
    dsimp only [CreateChainResultOwn]; sym_open_inv as ⟨pad4, tail16, _, hlpad4, hltail16⟩
    refine reaches_apply_sub (Entails.trans speOwn_to_any (relocHead_speAny m.Block ((rb0.sp - 7408#64) + 0x1608#64) sretPtr hsret_48)) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨wSpe, bs40, hwSpe, hl40⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Reaches.mono_pre (by dsimp only [spF]; sep_perm)
      (step_cc_err_load_118c_to_12c0 (rem := rem)
        (Rest := ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
          InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗ ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗
          ptsToUninit (spF + 0x8b0#64) 32 ∗ ptsToUninit (spF + 0x920#64) 0xa0 ∗ KeyPairAt (spF + 0x9c0#64) .full sendKp ∗ ptsToUninit (spF + 0xa00#64) 0xc00 ∗
          ptsTo (spF + 0x1604#64) .full pad4 ∗ ptsTo (spF + 0x1638#64) .full tail16 ∗ ptsToUninit (spF + 0x1648#64) 0x648 ∗ m.Heap pa5 sa5 ∗
          ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x60 ∗ ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
          ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗ BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗ InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x2c0 ∗ ChainKeyAt (spF + 0x8d0#64) .full ck ∗
          ptsToUninit (spF + 0x8f4#64) 0x0c ∗ ptsTo (spF + 0x900#64) .full pqrKey ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗ CoinsState pl dqTape np3 tape3 ∗ Frame)
        sretPtr wSpe hctx hsp0 hf_le hl40 hspB h19B hsimdB fun rE hspE h19E hx26E hbs40E hsimdE => ?_)
    dsimp only [spF]
    refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x70#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x78#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_merge_uninit ((rb0.sp - 7408#64) + 0x70#64) 8 8 (by decide) (by rw [show ((rb0.sp - 7408#64) + 0x70#64) + 8#64 = (rb0.sp - 7408#64) + 0x78#64 by rw [BitVec.add_assoc]; rfl]; sep_frame; exact Entails.rfl)
          (reaches_forget_chainKey ((rb0.sp - 7408#64) + 0x8d0#64) ck (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x900#64) 32 (by sep_frame; exact Entails.rfl) hpqr32
              (reaches_forget_keyPair ((rb0.sp - 7408#64) + 0x9c0#64) sendKp (by sep_frame; exact Entails.rfl)
                (reaches_forget_u32 ((rb0.sp - 7408#64) + 0x1600#64) _ (by sep_frame; exact Entails.rfl)
                  (reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x1604#64) 4 (by sep_frame; exact Entails.rfl) hlpad4
                    (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1608#64) _ (by sep_frame; exact Entails.rfl)
                      (reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x1610#64) 40 (by sep_frame; exact Entails.rfl) hl40
                        (reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x1638#64) 16 (by sep_frame; exact Entails.rfl) hltail16 ?_))))))))))
    have hm_5f0 := uninit_seg ((rb0.sp - 7408#64) + 0x5f0#64) [0x2c0, 32, 36, 0x0c, 32, 0xa0, 64, 0xc00, 4, 4, 8, 40, 16, 0x648] (N := 0x16a0)
    exact Reaches.mono_pre (by rw [hm_5f0]; dsimp only [UninitSegments]; simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
      (initiate_err_12c0 (rb := rE) (pa := pa5) (sa := sa5)
        (Frame := ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗ CoinsState pl dqTape np3 tape3 ∗ Frame)
        sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ctPtr ctLen (8#8 :: ctBs) ourIk ourIdSk baseKp bundle selfS prev curr
        hpl hctx hm hs hsp0 hf_le (by pm_omega) hsret_al hsret_48 hkpk_len hspE h19E (hx26E ▸ hwSpe.2) hsimdE
        (by rw [hx26E, hbs40E]
            refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left (m.Heap pa5 sa5 ∗ CoinsState pl dqTape np3 tape3 ∗ Frame) (sepImp_mp_swap (ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) (SignalProtocolErrorAnyOwn m.Block sretPtr .full))) ?_)
            refine Entails.trans ?_ (herr (Or.inl ⟨ccErr, hcc⟩) pa5 sa5 (by pm_omega) (by pm_omega))
            dsimp only [PollReadyUnitResultOwn]; simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm))
  | ok pair =>
    rcases pair with ⟨sendRk, sendCk⟩; dsimp only [CreateChainResultOwn]; sym_open_inv as ⟨_, hsrk32⟩
    obtain ⟨w0, w28, ck0, x20, q4, ck4, qTail, hsrc_cc, hdst_srk, hdst_sck⟩ := split_createChain_ok (spF + 0x1600#64) (spF + 0x1c40#64) (spF + 0x920#64) sendCk hsrk32 h920_36
    refine reaches_apply_sub hsrc_cc (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
    have hsp_cc : (ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x2c0 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x8b0#64) 32 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 0xa0 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0xa00#64) 0xc00 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1648#64) 0x648) ⊢
        ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x2e0 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 4 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x924#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x934#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x944#64) 0x7c ∗ ptsToUninit ((rb0.sp - 7408#64) + 0xa00#64) 0x5e0 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0xfe0#64) 32 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0x600 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1648#64) 0x5f8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1c40#64) 4 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1c44#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1c54#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1c5c#64) 4 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1c60#64) 0x30 := by
      have s1 := uninit_seg ((rb0.sp - 7408#64) + 0x5f0#64) [0x2c0, 32] (N := 0x2e0)
      have s2 := uninit_seg ((rb0.sp - 7408#64) + 0x920#64) [4, 16, 16, 0x7c] (N := 0xa0)
      have s3 := uninit_seg ((rb0.sp - 7408#64) + 0xa00#64) [0x5e0, 32, 0x600] (N := 0xc00)
      have s4 := uninit_seg ((rb0.sp - 7408#64) + 0x1648#64) [0x5f8, 4, 16, 8, 4, 0x30] (N := 0x648)
      rw [s1, s2, s3, s4]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    refine reaches_apply_sub hsp_cc (by sep_frame; exact Entails.rfl) ?_
    rw [regs_eq_of_fields rB { rB with
        sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64, x22 := spF + 0xfe0#64,
        x25 := spF + 0x8b0#64, x26 := spF + 0x1600#64, x29 := spF + 0x1c90#64 }
      (h19 := h19B) (h20 := h20B) (h21 := h21B) (h22 := h22B) (h25 := h25B) (h26 := h26B) (h29 := h29B) (hsp := hspB)]
    dsimp only [spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x121c; sym_bind_regs rCp
    rw [pack64_lo32 w28 ck0, pack64_hi32 w28 ck0]; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hdst_srk hdst_sck
    refine reaches_apply_sub hdst_srk (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub hdst_sck (by sep_frame; exact Entails.rfl)
        (reaches_apply_sub (sepImp_mp_swap (PublicKeyAt ((rb0.sp - 7408#64) + 0x408#64) .full bundle.signedPreKeyPublic ∗ ptsToU8 ((rb0.sp - 7408#64) + 0x459#64) .full (if selfS then 1#8 else 0#8)) (InitiateParams75c m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS)) (by sep_frame; exact Entails.rfl)
          (reaches_forget_u32 ((rb0.sp - 7408#64) + 0x1600#64) _ (by sep_frame; exact Entails.rfl)
            (reaches_forget_u32 ((rb0.sp - 7408#64) + 0x1604#64) _ (by sep_frame; exact Entails.rfl)
              (reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x1608#64) 16 (by dsimp only [AtomSep.ptsToU128]; sep_frame; exact Entails.rfl) rfl
                (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1618#64) _ (by sep_frame; exact Entails.rfl)
                  (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1620#64) _ (by sep_frame; exact Entails.rfl)
                    (reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x1628#64) 16 (by sep_frame; exact Entails.rfl) rfl
                      (reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x1638#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_)))))))))
    have hm1600 : (ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 4 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1604#64) 4 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1608#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1618#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1620#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1628#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1638#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1648#64) 0x5f8) =
        (ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1608#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1610#64) 4 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1614#64) 4 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1618#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1620#64) 4 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1624#64) 4 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1628#64) 0x618) := by
      have a := uninit_seg ((rb0.sp - 7408#64) + 0x1600#64) [4, 4, 16, 8, 8, 16, 16, 0x5f8] (N := 0x640)
      have b := uninit_seg ((rb0.sp - 7408#64) + 0x1600#64) [8, 8, 4, 4, 8, 4, 4, 0x618] (N := 0x640)
      dsimp only [UninitSegments] at a b; simp only [BitVec.add_assoc, BitVec.reduceAdd] at a b; exact a.symm.trans b
    refine reaches_apply_sub (Entails.of_eq hm1600) (by sep_frame; exact Entails.rfl)
      (reaches_materialize_uninit ((rb0.sp - 7408#64) + 0x1624#64) 4 (by sep_frame; exact Entails.rfl) fun padSpqr hpadSpqr => ?_)
    have hx0_cp : (BitVec.zeroExtend 32 (if selfS = true then 1#8 else 0#8) != 0#32) = selfS := by cases selfS <;> decide
    have _ := hx0_cp; (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hproto.spqr_chain_params_ok selfS); have hcsCp := ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨hx0_ret, hx1_ret⟩; sym_bind_regs rAfterCp
    exact Reaches.mono_pre (by sep_perm)
      (step_spqr_init_1220_to_1264 (rb0 := rb0) (rAfterCp := rAfterCp) (rem := rem) (pa5 := pa5) (sa5 := sa5)
        (Rest := ptsToUninit sretPtr 48 ∗ ptsToUninit (rb0.sp - 7408#64) 0x60 ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x60#64) .full ctPtr ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x68#64) .full ctLen ∗
          ptsToU64 ((rb0.sp - 7408#64) + 0x70#64) .full ((rb0.sp - 7408#64) + 0x408#64) ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x78#64) .full ((rb0.sp - 7408#64) + 0x3c8#64) ∗
          BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗ InitiateLocals pl (rb0.sp - 7408#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full prev curr ∗ InitiateParams75c m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          InitiateWakerSlots pl (rb0.sp - 7408#64) ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x2e0 ∗ ChainKeyAt ((rb0.sp - 7408#64) + 0x8d0#64) .full ck ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x8f4#64) 0x0c ∗ ChainKeyAt ((rb0.sp - 7408#64) + 0x920#64) .full sendCk ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x944#64) 0x7c ∗
          KeyPairAt ((rb0.sp - 7408#64) + 0x9c0#64) .full sendKp ∗ ptsToUninit ((rb0.sp - 7408#64) + 0xa00#64) 0x5e0 ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0x600 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1628#64) 0x618 ∗ ptsTo ((rb0.sp - 7408#64) + 0x1c40#64) .full sendRk ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x1c60#64) 0x30 ∗ SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗ CoinsState pl dqTape np3 tape3 ∗ Frame)
        sretPtr pqrKey padSpqr selfS hpl hctx hproto hsp0 hf_le (by pm_omega) hpqr32 hpadSpqr (by pm_omega) (by pm_omega)
        rfl hx0_ret hx1_ret rfl rfl rfl rfl (by change rCp.x24 = _; dsimp only [rCp]; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl) rfl
        (simdCsEq_of_cs (simdCsEq_v8_15 hsimdB) hcsCp)
        fun pa6 sa6 rS hpa6 hsa6 hspS h19S h20S h21S h22S h23S h24S h29S hsimdS => Reaches.mono_pre (by sep_perm)
          (initiate_post_spqr_1264_to_12e8 (rb0 := rb0) (rS := rS) (rem := rem) (pa6 := pa6) (sa6 := sa6) (dqTape := dqTape) (Frame := Frame) (Out := Out)
            sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ctPtr ctLen np3 ctBs pqrKey sendRk tape3 ourIk ourIdSk baseKp sendKp bundle selfS ck sendCk prev curr
            hpl hctx hm hproto hs hsp0 hf_le hrem hsret_al hsret_48 hkpk_len hpqr32 hsrk32 (by pm_omega) (by pm_omega) hfmt
            hspS h19S h20S h21S h22S h23S h24S h29S hsimdS
            (fun ⟨e, he⟩ pa' sa' hpa' hsa' => herr (Or.inr ⟨sendRk, sendCk, e, hcc, he⟩) pa' sa' (by pm_omega) (by pm_omega))
            (fun pqState r9 hok_s hsp9 h19_9 h20_9 h21_9 h24_9 h29_9 hsimd9 =>
              hok sendRk pqState sendCk pa6 sa6 r9 hcc hok_s hsrk32 (by pm_omega) (by pm_omega) hsp9 h19_9 h20_9 h21_9 h24_9 h29_9 hsimd9)))

end LibsignalBinary.Proofs.Cli.HandshakeInitiate2b3
