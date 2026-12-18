/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase -- proof-setup: allow-public-import
import ProofLib.VDec
import GeneratedLean.VDec.SpqrRecvCt2ChunkDecomp
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.RawVecBase
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrBase
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Pure
meta import Lean

/-!
# SPQR v1.6.0 `EkSentCt1Received::recv_ct2_chunk` Contract (`ChunkedRecvEkCt2`)

Proves `0-sorry` `ek_sent_ct1_recv_recv_ct2_chunk_ok` (`AbiCallOk` for
`ekSentCt1RecvRecvCt2ChunkAtom` against `ekSentCt1RecvRecvCt2ChunkSpec`) via VDec
(`GeneratedLean.VDec.SpqrRecvCt2ChunkDecomp`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2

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
    let mut cands : Array (Lean.Expr × Lean.Expr × Lean.FVarIdSet × Bool × Bool) := #[]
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
      if s == "F" || s == "K" || s == "onExit" || s == "pl" || s == "ctx" || s == "m" || s == "deps" || s == "outPtr" || s == "selfPtr" || s == "chunkPtr" || s == "dqChunk" || s == "ep" || s == "epoch" || s == "authSelf" || s == "dkSelf" || s == "ct1Self" || s == "receivingCt2" || s == "chunk" || s == "self" || s == "ab" || s == "tailPost" || s == "wit" || s == "dec1" || s == "decoded" || s == "ct2" || s == "mac" || s == "pa" || s == "sa" || s == "physAvail" || s == "slotsAvail" then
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
      cands := cands.push (decl.toExpr, ty, fvs, !isAnd, true)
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
    for (e, _, fvs, nonAnd, _) in cands do
      if fvarsOverlap fvs seedTight then
        t1b := t1b.push e
        if nonAnd then t1a := t1a.push e
        fvs1 := fvs.foldl (init := fvs1) fun acc fv => if ignoreSet.contains fv then acc else acc.insert fv
    if t1a.size > 1 && (← tryFacts t1a.toList) then return
    if t1b.size > t1a.size && (← tryFacts t1b.toList) then return
    let mut t2 : Array Lean.Expr := #[negExpr]
    for (e, _, fvs, _, _) in cands do
      if fvarsOverlap fvs fvs1 then
        t2 := t2.push e
    if t2.size > t1b.size && (← tryFacts t2.toList) then return
    let mut t3 : Array Lean.Expr := #[negExpr]
    for (e, _, fvs, _, _) in cands do
      if fvarsOverlap fvs seed0 || fvarsOverlap fvs fvs1 then
        t3 := t3.push e
    if t3.size > 1 && (← tryFacts t3.toList) then return
    let mut t4 : Array Lean.Expr := #[negExpr]
    for (e, _, _, _, _) in cands do
      t4 := t4.push e
    if (← tryFacts t4.toList) then return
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

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj pers_dup
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro bupd_mono
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.Pure (readSlice writeSlice readSlice_length writeSlice_length)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (CALLOC_ALLZEROP_ZERO_MAX MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rustAllocSym rdlAllocSpec rustAllocZeroedSym rdlAllocZeroedSpec
  rustDeallocSym rustNoAllocShimSym rustNoAllocShimSpec
  doReserveGrowSpec rawVecGrowCapGen rawVecGrowCapGen_ge_req
)
open CryptoGames.HMAC (toBEBytes hmacWith)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch Chunk PolyDecoder Authenticator StatesResult MlKem
  sckaKeyInfoPrefix hkdfToSliceUnchecked u64ToBeBytes
  compare_prefix isNonZero spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Chunked.SendEk (EkSentCt1ReceivedRecvChunk)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord
  SpqrByteVecOwn SpqrOptByteVecOwn AuthenticatorOwn ChunkOwn SpqrErrorOwn
  SortedSetSliceOwn PolyDecoderOwn
  extLibcruxHmacSym extMlKemDecapsSym spqrAuthUpdateSym
  spqrPolyDecoderAddChunkSym spqrPolyDecoderDecodedMsgSym
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (roDataAtomLoaded_ptsTo_bounds EpochSecretOwn)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound relocatable_polyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Spqr.PolyBase (PolyDecoderWf reclaim_byteVec_buf)
open LibsignalBinary.Proofs.Spqr.RawVecBase (spqrDoReserveAtom)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedEkSentCt1ReceivedOwn ChunkedEkSentCt1ReceivedOwn
  UnchunkedNoHeaderReceivedOwn dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx DecoderRecvWf resultErrNicheWord
  optAllocPhysCost optAllocSlotsCost cap_ne_niche_words
  decodedMessage_some_length req_le_max_of_phys_avail
  ekSentCt1RecvRecvCt2ChunkAtom dropGlueSortedSet16Atom
  hkdfToSliceAtom isNonZeroAtom sliceConcatAtom
  ctLabelAtom sckaLabelAtom zeroSalt32Atom
  ctLabelAtom_bytes sckaLabelAtom_bytes zeroSalt32Atom_bytes
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps polyDecoderAddChunkCallSpec polyDecoderDecodedMsgCallSpec
  mlKemDecapsCallSpec sliceConcat2CallSpec sliceConcat3CallSpec
  hkdfToSliceCallSpec authUpdateCallSpec libcruxHmacSha256CallSpec isNonZeroCallSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  EkSentCt1RecvCt2ResOwn ekSentCt1RecvRecvCt2ChunkSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase (
  maxUpTo le_maxUpTo emptyPolyDecoder emptyPolyDecoder_wf relocatable_auth_dk_ct1
  abiCallOk_frame_ctx leBytes64_eq_self leBytes128_eq_self
  ptsTo_split_at ptsTo_48_to_3x16 ptsTo_64_to_4x16 ptsTo_96_to_6x16 ptsTo_128_to_8x16
  ptsTo_96_join_rt ptsTo_128_join_rt spqrByteVecOwn_unpack spqrOptByteVecOwn_some_elim
  ptsToU64_48_emptyPolyDecoderOwn cap_eq_zero_of_bv
  ir_add_z_iff ir_add_c_1_iff ir_cc_u64_iff ir_cs_u64_iff ir_ls_u64_iff ir_pl_u64_iff
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrBase (
  xorOrBytes compare_prefix_eq_xorOrBytes
  xorOrBytes_nil_left xorOrBytes_cons xorOrBytes_acc_or xorOrBytes_append
  reduceOr64 reduceOr64_def_zext reduceOr64_zero reduceOr64_or
  reduceOr64_xor_word64 word128_xor_lo_hi
  leBytes64_word64_readSlice8 leBytes128_word128_readSlice16
  ptsTo_macErr_entails_spqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Pure (
  add_one_eq_zero_iff polyDecoder_prepare_drop leBytes64_rev64_eq_u64ToBeBytes
  u64ToBeBytes_eq_toBEBytes8 hkdfToSliceUnchecked_length authUpdate_lengths
  EkSentCt1SomeWitness unpack_ekSentCt1_nonPanic
)
open GeneratedLean.VDec.SpqrRecvCt2ChunkDecomp (
  spqrRecvCt2ChunkMachCFG spqrRecvCt2ChunkHints spqrRecvCt2ChunkIR
  spqrRecvCt2Chunk_decompiled spqrRecvCt2Chunk_all64 spqrRecvCt2Chunk_relocs_eq
)
open VDec.IR (CalleeEnv IRReaches)
open VDec.Lift (
  calleeEnvOfList calleeAbiEnv_ofList calleeEntryOk_abi calleeEntryOk_abi_atom
  calleeEntryOk_abi_sret calleeEntryOk_data abiCallSpec abiCallSpecSret abiCallPost
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
)

attribute [local irreducible] maxUpTo hkdfToSliceUnchecked hmacWith Authenticator.update word64OfBytesLE word128OfBytesLE

/-! ## 1. Resource Budgets -/

@[expose] def ekSentCt1PhysNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F)) : Nat :=
  deps.addChunkPhysNeed + deps.decodedMsgPhysNeed self.receiving_ct2.ptsNeeded +
  maxUpTo mallocPhysCost 32 + mallocPhysCost 128 + mallocPhysCost 32 +
  optAllocPhysCost 41 + mallocPhysCost 32 + deps.authUpdatePhysNeed self.uc.auth +
  maxUpTo reallocPhysCost 2174 + optAllocPhysCost 1131 + deps.hmacPhysNeed + mallocPhysCost 32

@[expose] def ekSentCt1SlotsNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F)) : Nat :=
  deps.addChunkSlotsNeed + deps.decodedMsgSlotsNeed self.receiving_ct2.ptsNeeded +
  maxUpTo mallocSlotsCost 32 + mallocSlotsCost 128 + mallocSlotsCost 32 +
  optAllocSlotsCost 41 + mallocSlotsCost 32 + deps.authUpdateSlotsNeed self.uc.auth +
  maxUpTo reallocSlotsCost 2174 + optAllocSlotsCost 1131 + deps.hmacSlotsNeed + mallocSlotsCost 32

@[expose] def ekSentCt1MidSN {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  Nat.max deps.allocSN (Nat.max deps.allocZeroedSN
    (Nat.max deps.deallocSN (Nat.max (112 + deps.reallocSN)
      (Nat.max deps.decapsSN (Nat.max deps.concat2SN
        (Nat.max deps.hkdfSN (Nat.max deps.authUpdateSN
          (Nat.max deps.concat3SN (Nat.max deps.hmacSN deps.dropSortedSet16SN)))))))))

@[expose] def ekSentCt1StackNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  0x9c0 + Nat.max 16 (Nat.max deps.addChunkSN (Nat.max deps.decodedMsgSN (ekSentCt1MidSN deps)))

/-! ## 2. Flat Callee Specs, Spatial Abbrevs, & Local Helpers -/

private def rdlAllocSpecFlat (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa sn : Nat) : AbiSpec where
  stackNeed := sn
  pre := fun rb =>
    ⌜1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ MAX_MALLOC_REQ ∧ rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat ∧
      mallocPhysCost rb.x0.toNat ≤ pa ∧ mallocSlotsCost rb.x0.toNat ≤ sa⌝ ∗ heap pa sa
  post := fun rb rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧ rb'.x0.toNat + rb.x0.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x0.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb'.x0 rb.x0.toNat ∗ block rb'.x0 rb.x0.toNat ∗ heap (pa - mallocPhysCost rb.x0.toNat) (sa - mallocSlotsCost rb.x0.toNat)

private theorem rdlAllocSpecFlat_eq (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (pa sa sn : Nat) :
    rdlAllocSpecFlat heap block pa sa sn = rdlAllocSpec heap block pa sa sn := rfl

private def rdlAllocZeroedSpecFlat (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa sn : Nat) : AbiSpec where
  stackNeed := sn
  pre := fun rb =>
    ⌜1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ CALLOC_ALLZEROP_ZERO_MAX ∧ rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat ∧
      mallocPhysCost rb.x0.toNat ≤ pa ∧ mallocSlotsCost rb.x0.toNat ≤ sa⌝ ∗ heap pa sa
  post := fun rb rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧ rb'.x0.toNat + rb.x0.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x0.toNat ≤ 2 ^ 64⌝ ∗
    ptsTo rb'.x0 .full (List.replicate rb.x0.toNat 0#8) ∗ block rb'.x0 rb.x0.toNat ∗
    heap (pa - mallocPhysCost rb.x0.toNat) (sa - mallocSlotsCost rb.x0.toNat)

private theorem rdlAllocZeroedSpecFlat_eq (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (pa sa sn : Nat) :
    rdlAllocZeroedSpecFlat heap block pa sa sn = rdlAllocZeroedSpec heap block CALLOC_ALLZEROP_ZERO_MAX pa sa sn := rfl

private def doReserveGrowSpecFlat (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (pa sa reallocSN : Nat) : AbiSpec where
  stackNeed := 112 + reallocSN
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ rb.x3 = 1#64 ∧ rb.x4 = 1#64 ∧ 1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧
      1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldCap ∧
      1 * rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat) ≤ MAX_MALLOC_REQ ∧
      reallocPhysCost (1 * rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat)) ≤ pa ∧
      reallocSlotsCost (1 * rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat)) ≤ sa⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗ block oldPtr oldCap ∗ heap pa sa
  post := fun rb _rb' =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + 1 * rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat) ≤ USER_VA_LIMIT ∧
        newPtr.toNat + 1 * rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat) ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 (rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat))) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗ ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (1 * rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat) - bs.length) ∗
      block newPtr (1 * rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat)) ∗
      heap (pa - reallocPhysCost (1 * rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat)) + freePhysRefund (1 * oldCap))
        (sa - reallocSlotsCost (1 * rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat)))

private theorem doReserveGrowSpecFlat_eq (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (pa sa reallocSN : Nat) :
    doReserveGrowSpecFlat heap block selfPtr oldPtr oldCap bs pa sa reallocSN =
      doReserveGrowSpec heap block selfPtr oldPtr 1 1 oldCap bs pa sa reallocSN := by
  unfold doReserveGrowSpecFlat doReserveGrowSpec; simp only [Nat.one_mul]

private def sliceConcat2CallSpecFlat (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sret slicesPtr p0 p1 : BitVec 64) (dqArr dq0 dq1 : Dfrac) (s0 s1 : List (BitVec 8)) (pa sa sn : Nat) : AbiSpec where
  stackNeed := sn
  pre := fun rb =>
    ⌜rb.x0 = sret ∧ rb.x1 = slicesPtr ∧ rb.x2 = 2#64 ∧ sret.toNat + 24 ≤ 2 ^ 64 ∧ slicesPtr.toNat + 32 ≤ 2 ^ 64 ∧
      p0.toNat + s0.length ≤ 2 ^ 64 ∧ p1.toNat + s1.length ≤ 2 ^ 64 ∧ s0.length + s1.length ≤ MAX_MALLOC_REQ ∧
      optAllocPhysCost (s0.length + s1.length) ≤ pa ∧ optAllocSlotsCost (s0.length + s1.length) ≤ sa⌝ ∗
    ptsToUninit sret 24 ∗ ptsToU64 slicesPtr dqArr p0 ∗ ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗ ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
    ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗ heap pa sa
  post := fun _ _ =>
    SpqrByteVecOwn block sret .full (s0 ++ s1) ∗
    ptsToU64 slicesPtr dqArr p0 ∗ ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗ ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
    ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗
    heap (pa - optAllocPhysCost (s0.length + s1.length)) (sa - optAllocSlotsCost (s0.length + s1.length))

private theorem sliceConcat2CallSpecFlat_eq (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sret slicesPtr p0 p1 : BitVec 64) (dqArr dq0 dq1 : Dfrac) (s0 s1 : List (BitVec 8)) (pa sa sn : Nat) :
    sliceConcat2CallSpecFlat heap block sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1 pa sa sn =
      sliceConcat2CallSpec heap block sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1 pa sa sn := rfl

private def sliceConcat3CallSpecFlat (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sret slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac) (s0 s1 s2 : List (BitVec 8)) (pa sa sn : Nat) : AbiSpec where
  stackNeed := sn
  pre := fun rb =>
    ⌜rb.x0 = sret ∧ rb.x1 = slicesPtr ∧ rb.x2 = 3#64 ∧ sret.toNat + 24 ≤ 2 ^ 64 ∧ slicesPtr.toNat + 48 ≤ 2 ^ 64 ∧
      p0.toNat + s0.length ≤ 2 ^ 64 ∧ p1.toNat + s1.length ≤ 2 ^ 64 ∧ p2.toNat + s2.length ≤ 2 ^ 64 ∧
      s0.length + s1.length + s2.length ≤ MAX_MALLOC_REQ ∧
      optAllocPhysCost (s0.length + s1.length + s2.length) ≤ pa ∧ optAllocSlotsCost (s0.length + s1.length + s2.length) ≤ sa⌝ ∗
    ptsToUninit sret 24 ∗ ptsToU64 slicesPtr dqArr p0 ∗ ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗ ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
    ptsToU64 (slicesPtr + 32#64) dqArr p2 ∗ ptsToU64 (slicesPtr + 40#64) dqArr (BitVec.ofNat 64 s2.length) ∗
    ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗ ptsTo p2 dq2 s2 ∗ heap pa sa
  post := fun _ _ =>
    SpqrByteVecOwn block sret .full (s0 ++ s1 ++ s2) ∗
    ptsToU64 slicesPtr dqArr p0 ∗ ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗ ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
    ptsToU64 (slicesPtr + 32#64) dqArr p2 ∗ ptsToU64 (slicesPtr + 40#64) dqArr (BitVec.ofNat 64 s2.length) ∗
    ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗ ptsTo p2 dq2 s2 ∗
    heap (pa - optAllocPhysCost (s0.length + s1.length + s2.length)) (sa - optAllocSlotsCost (s0.length + s1.length + s2.length))

private theorem sliceConcat3CallSpecFlat_eq (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sret slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac) (s0 s1 s2 : List (BitVec 8)) (pa sa sn : Nat) :
    sliceConcat3CallSpecFlat heap block sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2 pa sa sn =
      sliceConcat3CallSpec heap block sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2 pa sa sn := rfl

private abbrev authBsOf (rkCap : Nat) (rkBuf : BitVec 64) (rkLen mkCap : Nat) (mkBuf : BitVec 64) (mkLen : Nat) : List (BitVec 8) :=
  leBytes64 (BitVec.ofNat 64 rkCap) ++ leBytes64 rkBuf ++ leBytes64 (BitVec.ofNat 64 rkLen) ++
  leBytes64 (BitVec.ofNat 64 mkCap) ++ leBytes64 mkBuf ++ leBytes64 (BitVec.ofNat 64 mkLen)

private abbrev ct2Head (block : BitVec 64 → Nat → SepProp) (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (chunk : Chunk) (ab0 : BitVec 64) (dec1 : PolyDecoder) (decCap : Nat) (decBuf : BitVec 64) (decLen : Nat) : SepProp :=
  ptsToUninit outPtr 0x1f8 ∗ ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
  PolyDecoderOwn block ab0 .full dec1 ∗ ptsToU64 (ab0 + 400#64) .full (BitVec.ofNat 64 decCap) ∗
  ptsToU64 (ab0 + 408#64) .full decBuf ∗ ptsToU64 (ab0 + 416#64) .full (BitVec.ofNat 64 decLen)

private theorem rodata_3_extract {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl) :
    ctx ⊢
      ⌜(pl.atomAddr sckaLabelAtom.id).toNat + 33 ≤ 2 ^ 48 ∧
        (pl.atomAddr zeroSalt32Atom.id).toNat + 32 ≤ 2 ^ 48 ∧
        (pl.atomAddr ctLabelAtom.id).toNat + 35 ≤ 2 ^ 48⌝ ∗
      ctx ∗
      ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
      ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗
      ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel := by
  have hs1 : ctx ⊢ RODataAtomLoaded sckaLabelAtom pl := Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hs2 : ctx ⊢ RODataAtomLoaded zeroSalt32Atom pl := Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hs3 : ctx ⊢ RODataAtomLoaded ctLabelAtom pl := Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hb1 := Entails.trans hs1 roDataAtomLoaded_ptsTo_bounds
  have hb2 := Entails.trans hs2 roDataAtomLoaded_ptsTo_bounds
  have hb3 := Entails.trans hs3 roDataAtomLoaded_ptsTo_bounds
  have hs1_sz : sckaLabelAtom.size = 33 := by decide
  have hs2_sz : zeroSalt32Atom.size = 32 := by decide
  have hs3_sz : ctLabelAtom.size = 35 := by decide
  rw [sckaLabelAtom_bytes, hs1_sz] at hb1
  rw [zeroSalt32Atom_bytes, hs2_sz] at hb2
  rw [ctLabelAtom_bytes, hs3_sz] at hb3
  have h1 : ctx ⊢ ⌜(pl.atomAddr sckaLabelAtom.id).toNat + 33 ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix := by
    refine Entails.trans hb1 ?_; sep_cancel; pm_omega
  have h2 : ctx ⊢ ⌜(pl.atomAddr zeroSalt32Atom.id).toNat + 32 ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) := by
    refine Entails.trans hb2 ?_; sep_cancel; pm_omega
  have h3 : ctx ⊢ ⌜(pl.atomAddr ctLabelAtom.id).toNat + 35 ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel := by
    refine Entails.trans hb3 ?_; sep_cancel; pm_omega
  have hdup : ctx ⊢ ctx ∗ ctx ∗ ctx ∗ ctx := by
    conv_lhs => rw [pers_dup ctx]
    exact sepConj_mono Entails.rfl
      (Entails.trans (Entails.of_eq (pers_dup ctx))
        (sepConj_mono Entails.rfl (Entails.of_eq (pers_dup ctx))))
  refine Entails.trans hdup ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono h1 (sepConj_mono h2 h3))) ?_
  sep_cancel

private theorem ptsTo_focus_slice (p : BitVec 64) (bs : List (BitVec 8)) (off len : Nat)
    (h : off + len ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64 := by omega) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take off) ∗ ptsTo (p + BitVec.ofNat 64 off) .full (readSlice bs off len) ∗
       ptsTo (p + BitVec.ofNat 64 (off + len)) .full (bs.drop (off + len))) := by
  have h1 : bs = bs.take off ++ (readSlice bs off len ++ bs.drop (off + len)) := by
    unfold readSlice; rw [show bs.drop (off + len) = (bs.drop off).drop len by rw [List.drop_drop], List.take_append_drop, List.take_append_drop]
  have ht : (bs.take off).length = off := List.length_take_of_le (by pm_omega)
  have hr : (readSlice bs off len).length = len := readSlice_length h
  have hd : (bs.drop (off + len)).length = bs.length - (off + len) := by simp
  conv_lhs => rw [h1]
  rw [ptsTo_append (by rw [ht, List.length_append, hr, hd]; pm_omega), ht, ptsTo_append (by rw [hr, hd]; pm_omega), hr, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsTo_join_15_8 (p : BitVec 64) (b15 : List (BitVec 8)) (w8 : BitVec 64) (h15 : b15.length = 15) :
    (ptsTo p .full b15 ∗ ptsToU64 (p + 15#64) .full w8) = ptsTo p .full (b15 ++ leBytes64 w8) := by
  change (ptsTo p .full b15 ∗ ptsTo (p + 15#64) .full (leBytes64 w8)) = _; rw [ptsTo_append (by simp [h15]), h15]

private theorem ptsTo_join_16_7 (p : BitVec 64) (b16 b7 : List (BitVec 8)) (h16 : b16.length = 16) (h7 : b7.length = 7) :
    (ptsTo p .full b16 ∗ ptsTo (p + 16#64) .full b7) = ptsTo p .full (b16 ++ b7) := by
  rw [ptsTo_append (by simp [h16, h7]), h16]

private theorem ptsTo_focus_u8 (p : BitVec 64) (bs : List (BitVec 8)) (off : Nat)
    (h : off + 1 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64 := by omega) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take off) ∗ ptsToU8 (p + BitVec.ofNat 64 off) .full (bs.getD off 0#8) ∗
       ptsTo (p + BitVec.ofNat 64 (off + 1)) .full (bs.drop (off + 1))) := by
  rw [ptsTo_focus_slice p bs off 1 h hlen]; congr 1; congr 1
  change ptsTo _ .full (readSlice bs off 1) = ptsTo _ .full [bs.getD off 0#8]; congr 1; unfold readSlice
  have hlt : off < bs.length := by pm_omega
  have h1 : (bs.drop off).take 1 = [bs[off]] := by rw [List.drop_eq_getElem_cons hlt]; rfl
  rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl

private theorem ptsTo_16_zero_to_2x8 (p : BitVec 64) :
    ptsTo p .full (leBytes128 0#128) = (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 0#64) := by
  rw [show leBytes128 0#128 = leBytes64 0#64 ++ leBytes64 0#64 by decide, ptsTo_append (by decide), AtomSep.Pure.leBytes64_length]; rfl

private theorem ptsTo_32_to_2x16 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 32) :
    ptsTo p .full bs = (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full (bs.drop 16)) :=
  ptsTo_split_at p bs 16 (by pm_omega) (by pm_omega)

private theorem bv_trunc64_zext128 (x : BitVec 64) : (x.zeroExtend 128).truncate 64 = x := by bv_solve
private theorem evalSimd_eor128 (a b vd : BitVec 128) : VDec.IR.evalSimdThreeSameVal true true 0#2 3#5 a b vd = a ^^^ b := by unfold VDec.IR.evalSimdThreeSameVal; bv_solve
private theorem evalSimd_orr128 (a b vd : BitVec 128) : VDec.IR.evalSimdThreeSameVal true false 2#2 3#5 a b vd = a ||| b := by unfold VDec.IR.evalSimdThreeSameVal; bv_solve
private theorem evalSimd_eor64 (a b vd : BitVec 128) : VDec.IR.evalSimdThreeSameVal false true 0#2 3#5 a b vd = ((a.truncate 64 ^^^ b.truncate 64).zeroExtend 128) := by unfold VDec.IR.evalSimdThreeSameVal; bv_solve
private theorem evalSimd_orr64 (a b vd : BitVec 128) : VDec.IR.evalSimdThreeSameVal false false 2#2 3#5 a b vd = ((a.truncate 64 ||| b.truncate 64).zeroExtend 128) := by unfold VDec.IR.evalSimdThreeSameVal; bv_solve
private theorem evalSimd_ext8 (a : BitVec 128) : (VDec.IR.evalSimdExtVal true 8#4 a a).truncate 64 = a.extractLsb' 64 64 := by unfold VDec.IR.evalSimdExtVal; bv_solve
private theorem evalSimd_insDup_b0 (x : BitVec 128) : (VDec.IR.evalSimdInsDupVecVal true false 1#5 3#4 x 0#128).truncate 64 = (x.truncate 8).zeroExtend 64 := by
  unfold VDec.IR.evalSimdInsDupVecVal VDec.IR.simdInsDupEsize VDec.IR.simdInsDupDstIdx; bv_solve

private theorem reduceOr64_trunc8 (w : BitVec 64) :
    ((((w ||| (w >>> 32)) ||| ((w ||| (w >>> 32)) >>> 16)).truncate 32 |||
      (((w ||| (w >>> 32)) ||| ((w ||| (w >>> 32)) >>> 16)) >>> 8).truncate 32).zeroExtend 64).truncate 8 = reduceOr64 w :=
  reduceOr64_def_zext w

private theorem bv_acc_byte (a b : BitVec 8) (c : BitVec 64) :
    ((((b.zeroExtend 32 ^^^ a.zeroExtend 32) ||| c.truncate 32).zeroExtend 64).truncate 8) = c.truncate 8 ||| (a ^^^ b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_xor]
  by_cases hi : i < 8
  · simp only [hi, show i < 32 by pm_omega, show i < 64 by pm_omega, decide_true, Bool.true_and]
    cases c.getLsbD i <;> cases a.getLsbD i <;> cases b.getLsbD i <;> exact fun _ => rfl
  · simp [hi]

private theorem xorOrBytes_32_eq_simd (m c : List (BitVec 8)) (hm : m.length = 32) (hc : c.length = 32) :
    let v0 := word128OfBytesLE (c.take 16) 0 ^^^ word128OfBytesLE (m.take 16) 0
    let v1 := word128OfBytesLE (c.drop 16) 0 ^^^ word128OfBytesLE (m.drop 16) 0
    let v := v1 ||| v0
    reduceOr64 (v.truncate 64 ||| v.extractLsb' 64 64) = xorOrBytes m c 0#8 := by
  intro v0 v1 v
  have hw0 : reduceOr64 (v0.truncate 64 ||| v0.extractLsb' 64 64) = xorOrBytes (m.take 16) (c.take 16) 0#8 :=
    word128_xor_lo_hi (xs := m.take 16) (ys := c.take 16) (by simp [hm]) (by simp [hc])
  have hw1 : reduceOr64 (v1.truncate 64 ||| v1.extractLsb' 64 64) = xorOrBytes (m.drop 16) (c.drop 16) 0#8 :=
    word128_xor_lo_hi (xs := m.drop 16) (ys := c.drop 16) (by simp [hm]) (by simp [hc])
  have htr : v.truncate 64 = v1.truncate 64 ||| v0.truncate 64 := by dsimp only [v]; bv_solve
  have hex : v.extractLsb' 64 64 = v1.extractLsb' 64 64 ||| v0.extractLsb' 64 64 := by dsimp only [v]; bv_solve
  rw [htr, hex,
      show ((v1.truncate 64 ||| v0.truncate 64) ||| (v1.extractLsb' 64 64 ||| v0.extractLsb' 64 64)) =
        (v0.truncate 64 ||| v0.extractLsb' 64 64) ||| (v1.truncate 64 ||| v1.extractLsb' 64 64) by bv_solve,
      reduceOr64_or, hw0, hw1]
  conv_rhs => rw [(List.take_append_drop 16 m).symm, (List.take_append_drop 16 c).symm]
  rw [xorOrBytes_append 0#8 (by simp [hm, hc])]
  simpa using (xorOrBytes_acc_or (m.drop 16) (c.drop 16) (xorOrBytes (m.take 16) (c.take 16) 0#8) 0#8).symm

private theorem auth_unpack_48 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (auth : Authenticator) :
    AuthenticatorOwn block p .full auth ⊢
      ∃ₛ rkCap mkCap : Nat, ∃ₛ rkBuf mkBuf : BitVec 64,
        ⌜p.toNat + 48 ≤ 2 ^ 64 ∧ auth.rootKey.length ≤ rkCap ∧ rkCap < 2 ^ 63 ∧ rkBuf ≠ 0#64 ∧ rkBuf.toNat + rkCap ≤ 2 ^ 64 ∧
          auth.macKey.length ≤ mkCap ∧ mkCap < 2 ^ 63 ∧ mkBuf ≠ 0#64 ∧ mkBuf.toNat + mkCap ≤ 2 ^ 64⌝ ∗
        ptsTo p .full (authBsOf rkCap rkBuf auth.rootKey.length mkCap mkBuf auth.macKey.length) ∗
        (if rkCap = 0 then emp else ptsTo rkBuf .full auth.rootKey ∗ ptsToUninit (rkBuf + BitVec.ofNat 64 auth.rootKey.length) (rkCap - auth.rootKey.length) ∗ block rkBuf rkCap) ∗
        (if mkCap = 0 then emp else ptsTo mkBuf .full auth.macKey ∗ ptsToUninit (mkBuf + BitVec.ofNat 64 auth.macKey.length) (mkCap - auth.macKey.length) ∗ block mkBuf mkCap) := by
  unfold AuthenticatorOwn SpqrByteVecOwn
  apply pure_sepConj_elim_left; intro hp48
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro rkCap; rw [sepExists_sepConj_left]; apply sepExists_elim; intro rkBuf
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨_, hrk_le, hrk_63, hrk_ne, hrk_bnd⟩
  refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro mkCap; rw [sepExists_sepConj_left]; apply sepExists_elim; intro mkBuf
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨_, hmk_le, hmk_63, hmk_ne, hmk_bnd⟩
  refine Entails.trans ?_ (sepExists_intro _ rkCap); refine Entails.trans ?_ (sepExists_intro _ mkCap)
  refine Entails.trans ?_ (sepExists_intro _ rkBuf); refine Entails.trans ?_ (sepExists_intro _ mkBuf)
  apply pure_sepConj_intro_left ⟨hp48, hrk_le, hrk_63, hrk_ne, hrk_bnd, hmk_le, hmk_63, hmk_ne, hmk_bnd⟩
  have h48 : ptsTo p .full (authBsOf rkCap rkBuf auth.rootKey.length mkCap mkBuf auth.macKey.length) =
      (ptsToU64 p .full (BitVec.ofNat 64 rkCap) ∗ ptsToU64 (p + 8#64) .full rkBuf ∗
       ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 auth.rootKey.length) ∗
       ptsToU64 (p + 24#64) .full (BitVec.ofNat 64 mkCap) ∗ ptsToU64 (p + 32#64) .full mkBuf ∗
       ptsToU64 (p + 40#64) .full (BitVec.ofNat 64 auth.macKey.length)) := by
    dsimp only [authBsOf]; simp only [List.append_assoc]
    rw [ptsTo_append (by simp), AtomSep.Pure.leBytes64_length, ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
        ptsTo_append (by simp), AtomSep.Pure.leBytes64_length, ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
        ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; rfl
  rw [h48]; simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem auth_pack_48_if (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (auth : Authenticator) (rkCap mkCap : Nat) (rkBuf mkBuf : BitVec 64)
    (hp48 : p.toNat + 48 ≤ 2 ^ 64)
    (hrk_le : auth.rootKey.length ≤ rkCap) (hrk_63 : rkCap < 2 ^ 63) (hrk_ne : rkBuf ≠ 0#64) (hrk_bnd : rkBuf.toNat + rkCap ≤ 2 ^ 64)
    (hmk_le : auth.macKey.length ≤ mkCap) (hmk_63 : mkCap < 2 ^ 63) (hmk_ne : mkBuf ≠ 0#64) (hmk_bnd : mkBuf.toNat + mkCap ≤ 2 ^ 64) :
    (ptsTo p .full (authBsOf rkCap rkBuf auth.rootKey.length mkCap mkBuf auth.macKey.length) ∗
     (if rkCap = 0 then emp else ptsTo rkBuf .full auth.rootKey ∗ ptsToUninit (rkBuf + BitVec.ofNat 64 auth.rootKey.length) (rkCap - auth.rootKey.length) ∗ block rkBuf rkCap) ∗
     (if mkCap = 0 then emp else ptsTo mkBuf .full auth.macKey ∗ ptsToUninit (mkBuf + BitVec.ofNat 64 auth.macKey.length) (mkCap - auth.macKey.length) ∗ block mkBuf mkCap)) ⊢ AuthenticatorOwn block p .full auth := by
  have hsp : ptsTo p .full (authBsOf rkCap rkBuf auth.rootKey.length mkCap mkBuf auth.macKey.length) =
      (ptsToU64 p .full (BitVec.ofNat 64 rkCap) ∗ ptsToU64 (p + 8#64) .full rkBuf ∗
       ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 auth.rootKey.length) ∗
       ptsToU64 (p + 24#64) .full (BitVec.ofNat 64 mkCap) ∗ ptsToU64 (p + 32#64) .full mkBuf ∗
       ptsToU64 (p + 40#64) .full (BitVec.ofNat 64 auth.macKey.length)) := by
    dsimp only [authBsOf]; simp only [List.append_assoc]
    rw [ptsTo_append (by simp), AtomSep.Pure.leBytes64_length, ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
        ptsTo_append (by simp), AtomSep.Pure.leBytes64_length, ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
        ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; rfl
  rw [hsp]; unfold AuthenticatorOwn SpqrByteVecOwn; apply pure_sepConj_intro_left hp48
  have h1 : (ptsToU64 p .full (BitVec.ofNat 64 rkCap) ∗ ptsToU64 (p + 8#64) .full rkBuf ∗
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 auth.rootKey.length) ∗
      (if rkCap = 0 then emp else ptsTo rkBuf .full auth.rootKey ∗ ptsToUninit (rkBuf + BitVec.ofNat 64 auth.rootKey.length) (rkCap - auth.rootKey.length) ∗ block rkBuf rkCap)) ⊢ SpqrByteVecOwn block p .full auth.rootKey := by
    unfold SpqrByteVecOwn; refine Entails.trans ?_ (sepExists_intro _ rkCap); refine Entails.trans ?_ (sepExists_intro _ rkBuf)
    apply pure_sepConj_intro_left ⟨by pm_omega, hrk_le, hrk_63, hrk_ne, hrk_bnd⟩; simp only [↓reduceIte]; exact Entails.rfl
  have h2 : (ptsToU64 (p + 24#64) .full (BitVec.ofNat 64 mkCap) ∗ ptsToU64 (p + 32#64) .full mkBuf ∗
      ptsToU64 (p + 40#64) .full (BitVec.ofNat 64 auth.macKey.length) ∗
      (if mkCap = 0 then emp else ptsTo mkBuf .full auth.macKey ∗ ptsToUninit (mkBuf + BitVec.ofNat 64 auth.macKey.length) (mkCap - auth.macKey.length) ∗ block mkBuf mkCap)) ⊢ SpqrByteVecOwn block (p + 24#64) .full auth.macKey := by
    unfold SpqrByteVecOwn; refine Entails.trans ?_ (sepExists_intro _ mkCap); refine Entails.trans ?_ (sepExists_intro _ mkBuf)
    apply pure_sepConj_intro_left ⟨add_ofNat_bound (ptr := p) (n1 := 24) (n2 := 24) hp48, hmk_le, hmk_63, hmk_ne, hmk_bnd⟩
    simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine Entails.trans ?_ (sepConj_mono h1 h2); sep_perm

private theorem auth_pack_48 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (auth : Authenticator) (rkCap mkCap : Nat) (rkBuf mkBuf : BitVec 64)
    (hp48 : p.toNat + 48 ≤ 2 ^ 64) (hrk_nz : rkCap ≠ 0)
    (hrk_le : auth.rootKey.length ≤ rkCap) (hrk_63 : rkCap < 2 ^ 63) (hrk_ne : rkBuf ≠ 0#64) (hrk_bnd : rkBuf.toNat + rkCap ≤ 2 ^ 64)
    (hmk_nz : mkCap ≠ 0) (hmk_le : auth.macKey.length ≤ mkCap) (hmk_63 : mkCap < 2 ^ 63) (hmk_ne : mkBuf ≠ 0#64) (hmk_bnd : mkBuf.toNat + mkCap ≤ 2 ^ 64) :
    (ptsTo p .full (authBsOf rkCap rkBuf auth.rootKey.length mkCap mkBuf auth.macKey.length) ∗
     ptsTo rkBuf .full auth.rootKey ∗ ptsToUninit (rkBuf + BitVec.ofNat 64 auth.rootKey.length) (rkCap - auth.rootKey.length) ∗ block rkBuf rkCap ∗
     ptsTo mkBuf .full auth.macKey ∗ ptsToUninit (mkBuf + BitVec.ofNat 64 auth.macKey.length) (mkCap - auth.macKey.length) ∗ block mkBuf mkCap) ⊢
      AuthenticatorOwn block p .full auth := by
  simpa only [hrk_nz, hmk_nz, ↓reduceIte, sepConj_assoc] using
    auth_pack_48_if block p auth rkCap mkCap rkBuf mkBuf hp48 hrk_le hrk_63 hrk_ne hrk_bnd hmk_le hmk_63 hmk_ne hmk_bnd

/-! ## 3. Callee Environment (`ekCt2Callees`) -/

private def ekCt2Callees {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m) : CalleeEnv :=
  calleeEnvOfList pl spqrRecvCt2ChunkMachCFG.symSigs [
    fun s => ∃ pa' sa', s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa' sa' deps.allocSN),
    fun s => ∃ ptr req pa' sa', s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa' sa' deps.deallocSN),
    fun s => ∃ pa' sa', s = abiCallSpec 2 1 (rdlAllocZeroedSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa' sa' deps.allocZeroedSN),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun s => ∃ sretPtr keyPtr dataPtr key data pa' sa', s = abiCallSpecSret 7 0
      (libcruxHmacSha256CallSpec F m.Heap m.Block sretPtr keyPtr dataPtr .full .full key data pa' sa' deps.hmacPhysNeed deps.hmacSlotsNeed deps.hmacSN),
    fun s => ∃ selfP kP auth ep k pa' sa', k.length ≤ 32 ∧ s = abiCallSpec 4 0
      (authUpdateCallSpec F m.Heap m.Block selfP kP .full auth ep k pa' sa' (deps.authUpdatePhysNeed auth) (deps.authUpdateSlotsNeed auth) deps.authUpdateSN),
    fun s => ∃ dkP ct1P ct2P sretP dkV ct1V ct2V, s = abiCallSpecSret 3 0
      (mlKemDecapsCallSpec K deps.decapsSN dkP ct1P ct2P sretP .full .full .full dkV ct1V ct2V),
    fun s => ∃ selfP sretP dq dec opt pa' sa', s = abiCallSpecSret 1 0
      (polyDecoderDecodedMsgCallSpec m.Heap m.Block selfP sretP dq dec opt pa' sa' (deps.decodedMsgPhysNeed dec.ptsNeeded) (deps.decodedMsgSlotsNeed dec.ptsNeeded) deps.decodedMsgSN),
    fun s => ∃ selfP chkP dq dec dec' chk pa' sa', s = abiCallSpec 2 0
      (polyDecoderAddChunkCallSpec m.Heap m.Block selfP chkP dq dec dec' chk pa' sa' deps.addChunkPhysNeed deps.addChunkSlotsNeed deps.addChunkSN),
    fun s => ∃ srcBs, s = abiCallSpec 3 1 (memcpyUninitSpec .full srcBs),
    fun s => ∃ ptr sets pa' sa', sets.length = 16 ∧ s = abiCallSpec 1 0
      (dropGlueSpec m.Heap ptr 0x180 (SortedSetSliceOwn m.Block ptr .full sets) pa' sa' deps.dropSortedSet16SN),
    fun s => ∃ hdrP oldP oldCap bs pa' sa', s = abiCallSpec 5 0
      (doReserveGrowSpec m.Heap m.Block hdrP oldP 1 1 oldCap bs pa' sa' deps.reallocSN),
    fun s => ∃ pa' sa' saltP ikmP infoP okmP salt ikm info okmLen, s = abiCallSpec 8 1
      (hkdfToSliceCallSpec F (m.Heap pa' sa') deps.hkdfSN saltP ikmP infoP okmP .discarded .full .full salt ikm info okmLen),
    fun s => s = abiCallSpec 1 1 isNonZeroCallSpec,
    fun s =>
      (∃ sret slicesP p0 p1 s0 s1 pa' sa', s = abiCallSpec 3 1
        (sliceConcat2CallSpec m.Heap m.Block sret slicesP p0 p1 .full .discarded .full s0 s1 pa' sa' deps.concat2SN)) ∨
      (∃ sret slicesP p0 p1 p2 s0 s1 s2 pa' sa', s = abiCallSpec 3 1
        (sliceConcat3CallSpec m.Heap m.Block sret slicesP p0 p1 p2 .full .discarded .full .full s0 s1 s2 pa' sa' deps.concat3SN)),
    fun _ => False, fun _ => False, fun _ => False
  ]

private abbrev ct2Reaches {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m)
    (ab : VDec.IR.AllocaId → BitVec 64) (tailPost : List VDec.IR.Val → SepProp)
    (blk : Nat) (args : List VDec.IR.Val) (P : SepProp) (tp : List VDec.IR.Val → SepProp) : Prop :=
  IRReaches spqrRecvCt2ChunkIR (ekCt2Callees deps) ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 2328 ∗ emp) blk args P tp

/-! ## 4. Shared Exit (`B53..B56`), Error Drop (`B40..B52`), & Ok Tail (`B57..B72`) Helpers -/

set_option maxHeartbeats 1200000 in
private theorem ek_ct2_b53_b55_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (pa sa : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (tailPost : List VDec.IR.Val → SepProp)
    (dec1 : PolyDecoder) (decCap : Nat) (decBuf : BitVec 64) (roCell : SepProp)
    (hab_bnd : (ab 0).toNat + 2328 ≤ 2 ^ 48)
    (hout_bnd : outPtr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hdec_63 : decCap < 2 ^ 63) (hdec_ne : decBuf ≠ 0#64)
    (htail_post : ∀ (paF saF : Nat),
      pa - ekSentCt1PhysNeed deps self ≤ paF → sa - ekSentCt1SlotsNeed deps self ≤ saF →
      (EkSentCt1RecvCt2ResOwn m.Block outPtr .full (self.recv_ct2_chunk K ep chunk) ∗
       ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
       m.Heap paF saF ∗ ctx ∗ roCell) ⊢ tailPost []) :
    (∀ (paF saF : Nat),
      pa - ekSentCt1PhysNeed deps self ≤ paF → sa - ekSentCt1SlotsNeed deps self ≤ saF →
      ct2Reaches deps ab tailPost 55 []
        (EkSentCt1RecvCt2ResOwn m.Block outPtr .full (self.recv_ct2_chunk K ep chunk) ∗
         ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
         PolyDecoderOwn m.Block (ab 0) .full dec1 ∗ ptsToUninit (ab 0 + 400#64) 1928 ∗
         m.Heap paF saF ∗ ctx ∗ roCell) tailPost) ∧
    (∀ (paF saF : Nat),
      decCap ≠ 0 →
      pa - ekSentCt1PhysNeed deps self ≤ paF → sa - ekSentCt1SlotsNeed deps self ≤ saF →
      ct2Reaches deps ab tailPost 54
        [.i64 decBuf, .i64 (BitVec.ofNat 64 decCap)]
        (EkSentCt1RecvCt2ResOwn m.Block outPtr .full (self.recv_ct2_chunk K ep chunk) ∗
         ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
         PolyDecoderOwn m.Block (ab 0) .full dec1 ∗ ptsToUninit (ab 0 + 400#64) 1928 ∗
         ptsToUninit decBuf decCap ∗ m.Block decBuf decCap ∗
         m.Heap paF saF ∗ ctx ∗ roCell) tailPost) ∧
    (∀ (paF saF : Nat),
      self.recv_ct2_chunk K ep chunk = .error (.err .macVerifyFailed) →
      pa - ekSentCt1PhysNeed deps self ≤ paF → sa - ekSentCt1SlotsNeed deps self ≤ saF →
      ct2Reaches deps ab tailPost 53
        [.i64 outPtr, .i64 3#64, .i64 (BitVec.ofNat 64 decCap), .i64 decBuf]
        (ptsToUninit outPtr 0x1f8 ∗
         ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
         PolyDecoderOwn m.Block (ab 0) .full dec1 ∗ ptsToUninit (ab 0 + 400#64) 1928 ∗
         (if decCap = 0 then emp else ptsToUninit decBuf decCap ∗ m.Block decBuf decCap) ∗
         m.Heap paF saF ∗ ctx ∗ roCell) tailPost) := by
  have hB55 : ∀ (paF saF : Nat),
      pa - ekSentCt1PhysNeed deps self ≤ paF → sa - ekSentCt1SlotsNeed deps self ≤ saF →
      ct2Reaches deps ab tailPost 55 []
        (EkSentCt1RecvCt2ResOwn m.Block outPtr .full (self.recv_ct2_chunk K ep chunk) ∗
         ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
         PolyDecoderOwn m.Block (ab 0) .full dec1 ∗ ptsToUninit (ab 0 + 400#64) 1928 ∗
         m.Heap paF saF ∗ ctx ∗ roCell) tailPost := by
    intro paF saF hpaF hsaF
    ir_sep_apply (polyDecoder_prepare_drop m.Block (ab 0) dec1)
    ir_pure_left h16
    ir_enter
    ir_call (abiCallSpec 1 0 (dropGlueSpec m.Heap (ab 0) 0x180
      (SortedSetSliceOwn m.Block (ab 0) .full dec1.pts) paF saF deps.dropSortedSet16SN))
    · ir_exists paFin; ir_pure_left hpaFin
      ir_alloca_reclaim (ab 0) [384, 16, 1928]
      ir_steps; ir_enter
      refine Entails.trans ?_ (sepConj_mono_left _ (htail_post paFin saF (by pm_omega) hsaF))
      sep_perm
    · exact ⟨ab 0, dec1.pts, paF, saF, h16, rfl⟩
    · exact ⟨rfl, by pm_omega⟩
  have hB54 : ∀ (paF saF : Nat),
      decCap ≠ 0 →
      pa - ekSentCt1PhysNeed deps self ≤ paF → sa - ekSentCt1SlotsNeed deps self ≤ saF →
      ct2Reaches deps ab tailPost 54
        [.i64 decBuf, .i64 (BitVec.ofNat 64 decCap)]
        (EkSentCt1RecvCt2ResOwn m.Block outPtr .full (self.recv_ct2_chunk K ep chunk) ∗
         ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
         PolyDecoderOwn m.Block (ab 0) .full dec1 ∗ ptsToUninit (ab 0 + 400#64) 1928 ∗
         ptsToUninit decBuf decCap ∗ m.Block decBuf decCap ∗
         m.Heap paF saF ∗ ctx ∗ roCell) tailPost := by
    intro paF saF hnz hpaF hsaF
    ir_enter
    ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block decBuf decCap paF saF deps.deallocSN))
    · ir_steps; exact VDec.IR.IRReaches.conseq (by sep_perm) (hB55 paF saF hpaF hsaF)
  refine ⟨hB55, hB54, ?_⟩
  intro paF saF herr hpaF hsaF
  ir_alloca_split (ab 0 + 400#64) [24, 32, 32, 1840]
  ir_alloca_split outPtr [8, 24, 472]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine VDec.IR.IRReaches.materialize_uninit_pre (ab 0 + 456#64) 32 (by sep_perm) fun sp32 hsp32 => ?_
  refine VDec.IR.IRReaches.materialize_uninit_pre (outPtr + 32#64) 472 (by sep_perm) fun tail472 htail472 => ?_
  have hsp32_16 : ptsTo (ab 0 + 456#64) .full sp32 =
      (ptsTo (ab 0 + 456#64) .full (sp32.take 16) ∗ ptsTo (ab 0 + 472#64) .full (sp32.drop 16)) := by
    have h := ptsTo_append (addr := ab 0 + 456#64) (dq := .full) (bs1 := sp32.take 16) (bs2 := sp32.drop 16) (by simp [hsp32])
    rw [List.take_append_drop, show (sp32.take 16).length = 16 by simp [hsp32]] at h
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  have hsp32_15 : ptsTo (ab 0 + 456#64) .full sp32 =
      (ptsTo (ab 0 + 456#64) .full (sp32.take 15) ∗
       ptsToU64 (ab 0 + 471#64) .full (word64OfBytesLE (readSlice sp32 15 8) 0) ∗
       ptsTo (ab 0 + 479#64) .full (sp32.drop 23)) := by
    have h := ptsTo_focus_slice (ab 0 + 456#64) sp32 15 8 (by pm_omega)
    simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at h
    have hle := leBytes64_eq_self (readSlice sp32 15 8) (readSlice_length (by pm_omega))
    rw [h]; unfold ptsToU64; rw [hle]
  ir_enter
  ir_sep_rw [hsp32_16]; ir_steps; ir_sep_rw [hsp32_16.symm]
  ir_sep_rw [hsp32_15]; ir_steps; ir_sep_rw [hsp32_15.symm]
  -- Re-slice `ab+424` (15B) + `ab+439` (8B) into `ab+424` (16B) + `ab+440` (7B) for `loadQ (ab+424)`!
  set spxs := (leBytes128 (word128OfBytesLE (sp32.take 16) 0)).take 15 ++
      leBytes64 (word64OfBytesLE (readSlice sp32 15 8) 0)
  have hspxs_len : spxs.length = 23 := by simp [spxs]
  have hsp_j :
      (ptsTo (ab 0 + 424#64) .full ((leBytes128 (word128OfBytesLE (sp32.take 16) 0)).take 15) ∗
       ptsToU64 (ab 0 + 439#64) .full (word64OfBytesLE (readSlice sp32 15 8) 0)) =
      (ptsTo (ab 0 + 424#64) .full (spxs.take 16) ∗
       ptsTo (ab 0 + 440#64) .full (spxs.drop 16)) := by
    have h1 := ptsTo_join_15_8 (ab 0 + 424#64)
      ((leBytes128 (word128OfBytesLE (sp32.take 16) 0)).take 15)
      (word64OfBytesLE (readSlice sp32 15 8) 0) (by simp)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1
    rw [h1]
    have h2 := ptsTo_append (addr := ab 0 + 424#64) (dq := .full) (bs1 := spxs.take 16) (bs2 := spxs.drop 16) (by simp [hspxs_len])
    rw [List.take_append_drop, show (spxs.take 16).length = 16 by simp [hspxs_len]] at h2
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h2
  simp only [BitVec.reduceOfInt, BitVec.add_assoc, BitVec.reduceAdd]
  ir_sep_rw [hsp_j]
  ir_steps
  have herr24_join : ∀ (b15 : List (BitVec 8)) (w8 : BitVec 64), b15.length = 15 →
      (ptsToU8 (outPtr + 8#64) .full 3#8 ∗ ptsTo (outPtr + 9#64) .full b15 ∗ ptsToU64 (outPtr + 24#64) .full w8) ⊢
        SpqrErrorOwn (outPtr + 8#64) .full .macVerifyFailed := by
    intro b15 w8 hb15
    have hjoin : (ptsToU8 (outPtr + 8#64) .full 3#8 ∗ ptsTo (outPtr + 9#64) .full b15 ∗ ptsToU64 (outPtr + 24#64) .full w8) =
        ptsTo (outPtr + 8#64) .full ([3#8] ++ (b15 ++ leBytes64 w8)) := by
      change (ptsTo (outPtr + 8#64) .full [3#8] ∗ ptsTo (outPtr + 9#64) .full b15 ∗ ptsTo (outPtr + 24#64) .full (leBytes64 w8)) = _
      rw [ptsTo_append (by simp [hb15]), ptsTo_append (by simp [hb15])]
      simp only [List.length_singleton, hb15, BitVec.add_assoc, BitVec.reduceAdd]
    rw [hjoin]
    exact ptsTo_macErr_entails_spqrErrorOwn (outPtr + 8#64)
      (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 24) (by pm_omega))
      (by simp only [List.length_append, List.length_singleton, hb15, AtomSep.Pure.leBytes64_length]) rfl
  have hpack_err :
      (ptsToU64 outPtr .full resultErrNicheWord ∗ SpqrErrorOwn (outPtr + 8#64) .full .macVerifyFailed ∗
       ptsTo (outPtr + 32#64) .full tail472) ⊢
        EkSentCt1RecvCt2ResOwn m.Block outPtr .full (self.recv_ct2_chunk K ep chunk) := by
    rw [herr]; unfold EkSentCt1RecvCt2ResOwn
    refine Entails.trans ?_ (sepExists_intro _ tail472)
    apply pure_sepConj_intro_left ⟨hout_bnd, htail472⟩; sep_perm
  have hsp_recl : ∀ (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat), bs.length = n →
      ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
    intro p bs n hn; simpa only [hn] using ptsTo_uninit_of_full p bs
  have htrunc3_64 : BitVec.truncate 8 (OfNat.ofNat 3 : BitVec 64) = 3#8 := rfl
  ir_branch hdec_z
  · simp only [htrunc3_64]
    ir_sep_apply (herr24_join (List.take 15 (leBytes128 (word128OfBytesLE (spxs.take 16) 0)))
      (word64OfBytesLE (readSlice sp32 15 8) 0) (by simp))
    ir_sep_apply hpack_err
    ir_sep_apply (hsp_recl (ab 0 + 424#64) (spxs.take 16) 16 (by simp [hspxs_len]))
    ir_sep_apply (hsp_recl (ab 0 + 440#64) (spxs.drop 16) 7 (by simp [hspxs_len]))
    ir_sep_apply (hsp_recl (ab 0 + 456#64) sp32 32 hsp32)
    ir_alloca_reclaim (ab 0 + 400#64) [24, 16, 7, 9, 32, 1840]
    have hc0 := cap_eq_zero_of_bv hdec_63 (by simpa using hdec_z)
    simp only [hc0, ↓reduceIte, emp_sepConj]
    exact VDec.IR.IRReaches.conseq (by sep_perm) (hB55 paF saF hpaF hsaF)
  · simp only [htrunc3_64]
    ir_sep_apply (herr24_join (List.take 15 (leBytes128 (word128OfBytesLE (spxs.take 16) 0)))
      (word64OfBytesLE (readSlice sp32 15 8) 0) (by simp))
    ir_sep_apply hpack_err
    ir_sep_apply (hsp_recl (ab 0 + 424#64) (spxs.take 16) 16 (by simp [hspxs_len]))
    ir_sep_apply (hsp_recl (ab 0 + 440#64) (spxs.drop 16) 7 (by simp [hspxs_len]))
    ir_sep_apply (hsp_recl (ab 0 + 456#64) sp32 32 hsp32)
    ir_alloca_reclaim (ab 0 + 400#64) [24, 16, 7, 9, 32, 1840]
    have hcnz : decCap ≠ 0 := by rintro rfl; simp at hdec_z
    simp only [hcnz, ↓reduceIte]
    exact VDec.IR.IRReaches.conseq (by sep_perm) (hB54 paF saF hcnz hpaF hsaF)

set_option maxHeartbeats 1200000 in
private theorem ek_ct2_b40_err_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F))
    (_ep : Epoch) (chunk : Chunk) (pa sa : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (tailPost : List VDec.IR.Val → SepProp)
    (dec1 : PolyDecoder) (auth' : (spqrAuthApi F).Authenticator)
    (rkCap' mkCap' decCap dkCap ct1Cap infoCap : Nat)
    (rkBuf' mkBuf' decBuf dkBuf ct1Buf ct2Buf macBuf ss0Buf infoBuf sckaBuf : BitVec 64)
    (scka ss0 info dk ct12 mac : List (BitVec 8))
    (roCell : SepProp)
    (hrk_len : auth'.rootKey.length = 32) (hmk_len : auth'.macKey.length = 32)
    (hrk_le : auth'.rootKey.length ≤ rkCap') (hrk_63 : rkCap' < 2 ^ 63) (hrk_ne : rkBuf' ≠ 0#64)
    (hmk_le : auth'.macKey.length ≤ mkCap') (hmk_63 : mkCap' < 2 ^ 63) (hmk_ne : mkBuf' ≠ 0#64)
    (hdk_len : dk.length = 2400) (hdk_le : dk.length ≤ dkCap) (hdk_63 : dkCap < 2 ^ 63) (hdk_ne : dkBuf ≠ 0#64)
    (hct1_len : ct12.length = 1088) (hct1_le : ct12.length ≤ ct1Cap) (hct1_63 : ct1Cap < 2 ^ 63) (hct1_ne : ct1Buf ≠ 0#64)
    (hinfo_len : info.length = 41) (hinfo_le : info.length ≤ infoCap) (hinfo_63 : infoCap < 2 ^ 63) (hinfo_ne : infoBuf ≠ 0#64)
    (hscka_len : scka.length = 32) (hscka_ne : sckaBuf ≠ 0#64)
    (hss0_len : ss0.length = 32) (hss0_ne : ss0Buf ≠ 0#64)
    (hct2_ne : ct2Buf ≠ 0#64)
    (hmac_len_lt : mac.length < 2 ^ 63)
    (hmac_ok : mac.length ≠ 0 → macBuf ≠ 0#64)
    (hB53 : ∀ (paF saF : Nat),
      pa - ekSentCt1PhysNeed deps self ≤ paF → sa - ekSentCt1SlotsNeed deps self ≤ saF →
      ct2Reaches deps ab tailPost 53
        [.i64 outPtr, .i64 3#64, .i64 (BitVec.ofNat 64 decCap), .i64 decBuf]
        (ptsToUninit outPtr 0x1f8 ∗
         ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
         PolyDecoderOwn m.Block (ab 0) .full dec1 ∗ ptsToUninit (ab 0 + 400#64) 1928 ∗
         (if decCap = 0 then emp else ptsToUninit decBuf decCap ∗ m.Block decBuf decCap) ∗
         m.Heap paF saF ∗ ctx ∗ roCell) tailPost)
    (paCur saCur : Nat)
    (hpaCur : pa - ekSentCt1PhysNeed deps self ≤ paCur)
    (hsaCur : sa - ekSentCt1SlotsNeed deps self ≤ saCur) :
    let authBs' := authBsOf rkCap' rkBuf' auth'.rootKey.length mkCap' mkBuf' auth'.macKey.length
    ct2Reaches deps ab tailPost 40
      [.i64 sckaBuf, .i64 infoBuf, .i64 dkBuf, .i64 ss0Buf, .i64 (BitVec.ofNat 64 decCap),
       .i64 (BitVec.ofNat 64 dkCap), .i64 ct1Buf, .i64 (BitVec.ofNat 64 mac.length),
       .i64 mkBuf', .i64 ct2Buf, .i64 macBuf, .i64 outPtr, .i64 decBuf]
      (ptsToUninit outPtr 0x1f8 ∗ ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
       PolyDecoderOwn m.Block (ab 0) .full dec1 ∗
       ptsToUninit (ab 0 + 400#64) 696 ∗
       ptsTo (ab 0 + 1096#64) .full authBs' ∗
       ptsToU64 (ab 0 + 1144#64) .full (BitVec.ofNat 64 ct1Cap) ∗
       ptsToUninit (ab 0 + 1152#64) 1120 ∗
       ptsToU64 (ab 0 + 2272#64) .full (BitVec.ofNat 64 infoCap) ∗
       ptsToUninit (ab 0 + 2280#64) 48 ∗
       ptsTo sckaBuf .full scka ∗ m.Block sckaBuf 32 ∗
       ptsTo infoBuf .full info ∗ ptsToUninit (infoBuf + BitVec.ofNat 64 info.length) (infoCap - info.length) ∗ m.Block infoBuf infoCap ∗
       ptsTo ss0Buf .full ss0 ∗ m.Block ss0Buf 32 ∗
       ptsTo ct1Buf .full ct12 ∗ ptsToUninit (ct1Buf + BitVec.ofNat 64 ct12.length) (ct1Cap - ct12.length) ∗ m.Block ct1Buf ct1Cap ∗
       ptsTo dkBuf .full dk ∗ ptsToUninit (dkBuf + BitVec.ofNat 64 dk.length) (dkCap - dk.length) ∗ m.Block dkBuf dkCap ∗
       ptsTo rkBuf' .full auth'.rootKey ∗ ptsToUninit (rkBuf' + BitVec.ofNat 64 auth'.rootKey.length) (rkCap' - auth'.rootKey.length) ∗ m.Block rkBuf' rkCap' ∗
       ptsTo mkBuf' .full auth'.macKey ∗ ptsToUninit (mkBuf' + BitVec.ofNat 64 auth'.macKey.length) (mkCap' - auth'.macKey.length) ∗ m.Block mkBuf' mkCap' ∗
       (if mac.length = 0 then emp else ptsTo macBuf .full mac ∗ m.Block macBuf mac.length) ∗
       ptsToUninit ct2Buf 128 ∗ m.Block ct2Buf 128 ∗
       (if decCap = 0 then emp else ptsToUninit decBuf decCap ∗ m.Block decBuf decCap) ∗
       m.Heap paCur saCur ∗ ctx ∗ roCell) tailPost := by
  intro authBs'
  have hauth_sp : ptsTo (ab 0 + 1096#64) .full authBs' =
      (ptsToU64 (ab 0 + 1096#64) .full (BitVec.ofNat 64 rkCap') ∗ ptsToU64 (ab 0 + 1104#64) .full rkBuf' ∗
       ptsToU64 (ab 0 + 1112#64) .full (BitVec.ofNat 64 auth'.rootKey.length) ∗ ptsToU64 (ab 0 + 1120#64) .full (BitVec.ofNat 64 mkCap') ∗
       ptsToU64 (ab 0 + 1128#64) .full mkBuf' ∗
       ptsToU64 (ab 0 + 1136#64) .full (BitVec.ofNat 64 auth'.macKey.length)) := by
    dsimp only [authBs']; simp only [List.append_assoc]
    rw [ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
        ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
        ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
        ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
        ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; rfl
  ir_sep_rw [hauth_sp]
  have hscka_u : ptsTo sckaBuf .full scka ⊢ |==> ptsToUninit sckaBuf 32 := by
    simpa only [hscka_len] using ptsTo_uninit_of_full sckaBuf scka
  have hss0_u : ptsTo ss0Buf .full ss0 ⊢ |==> ptsToUninit ss0Buf 32 := by
    simpa only [hss0_len] using ptsTo_uninit_of_full ss0Buf ss0
  ir_sep_apply hscka_u
  ir_sep_apply (reclaim_byteVec_buf m hinfo_le hinfo_63)
  ir_sep_apply hss0_u
  ir_sep_apply (reclaim_byteVec_buf m hct1_le hct1_63)
  ir_sep_apply (reclaim_byteVec_buf m hdk_le hdk_63)
  ir_sep_apply (reclaim_byteVec_buf m hrk_le hrk_63)
  ir_sep_apply (reclaim_byteVec_buf m hmk_le hmk_63)
  -- B40: free sckaBuf (32B), branch infoCap == 0
  ir_enter
  ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block sckaBuf 32 paCur saCur deps.deallocSN))
  · ir_steps; ir_branch hinfo_z
    · exfalso; have := cap_eq_zero_of_bv hinfo_63 (by simpa using hinfo_z); pm_omega
    · -- B41: free infoBuf (infoCap) -> B42
      ir_enter
      ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block infoBuf infoCap paCur saCur deps.deallocSN))
      · ir_steps
        -- B42: free ss0Buf (32B), branch ct1Cap == 0
        ir_enter
        ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ss0Buf 32 paCur saCur deps.deallocSN))
        · ir_steps; ir_branch hct1_z
          · exfalso; have := cap_eq_zero_of_bv hct1_63 (by simpa using hct1_z); pm_omega
          · -- B43: free ct1Buf (ct1Cap) -> B44
            ir_enter
            ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ct1Buf ct1Cap paCur saCur deps.deallocSN))
            · ir_steps
              -- B44: branch dkCap == 0
              ir_enter; ir_branch hdk_z
              · exfalso; have := cap_eq_zero_of_bv hdk_63 (by simpa using hdk_z); pm_omega
              · -- B45: free dkBuf (dkCap) -> B46
                ir_enter
                ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block dkBuf dkCap paCur saCur deps.deallocSN))
                · ir_steps
                  -- B46: branch rkCap' == 0
                  ir_enter; ir_steps; ir_branch hrk_z
                  · exfalso; have := cap_eq_zero_of_bv hrk_63 (by simpa using hrk_z); pm_omega
                  · -- B47: free rkBuf' (rkCap') -> B48
                    ir_enter; ir_steps
                    ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block rkBuf' rkCap' paCur saCur deps.deallocSN))
                    · ir_steps
                      -- B48: branch mkCap' == 0
                      ir_enter; ir_steps; ir_branch hmk_z
                      · exfalso; have := cap_eq_zero_of_bv hmk_63 (by simpa using hmk_z); pm_omega
                      · -- B49: free mkBuf' (mkCap') -> B50
                        ir_enter
                        ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block mkBuf' mkCap' paCur saCur deps.deallocSN))
                        · ir_steps
                          -- Shared B52: free ct2Buf (128B) -> B53
                          have hB52 :
                              ct2Reaches deps ab tailPost 52
                                [.i64 ct2Buf, .i64 outPtr, .i64 (BitVec.ofNat 64 decCap), .i64 decBuf]
                                (ptsToUninit outPtr 0x1f8 ∗ ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
                                 PolyDecoderOwn m.Block (ab 0) .full dec1 ∗
                                 ptsToUninit (ab 0 + 400#64) 696 ∗
                                 ptsToU64 (ab 0 + 1096#64) .full (BitVec.ofNat 64 rkCap') ∗ ptsToU64 (ab 0 + 1104#64) .full rkBuf' ∗
                                 ptsToU64 (ab 0 + 1112#64) .full (BitVec.ofNat 64 auth'.rootKey.length) ∗ ptsToU64 (ab 0 + 1120#64) .full (BitVec.ofNat 64 mkCap') ∗
                                 ptsToU64 (ab 0 + 1128#64) .full mkBuf' ∗ ptsToU64 (ab 0 + 1136#64) .full (BitVec.ofNat 64 auth'.macKey.length) ∗
                                 ptsToU64 (ab 0 + 1144#64) .full (BitVec.ofNat 64 ct1Cap) ∗
                                 ptsToUninit (ab 0 + 1152#64) 1120 ∗
                                 ptsToU64 (ab 0 + 2272#64) .full (BitVec.ofNat 64 infoCap) ∗
                                 ptsToUninit (ab 0 + 2280#64) 48 ∗
                                 ptsToUninit ct2Buf 128 ∗ m.Block ct2Buf 128 ∗
                                 (if decCap = 0 then emp else ptsToUninit decBuf decCap ∗ m.Block decBuf decCap) ∗
                                 m.Heap paCur saCur ∗ ctx ∗ roCell) tailPost := by
                            ir_alloca_reclaim (ab 0 + 400#64) [696, 8, 8, 8, 8, 8, 8, 8, 1120, 8, 48]
                            ir_enter
                            ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ct2Buf 128 paCur saCur deps.deallocSN))
                            · ir_steps; exact VDec.IR.IRReaches.conseq (by sep_perm) (hB53 paCur saCur hpaCur hsaCur)
                          -- B50: branch mac.length == 0 -> B52 vs B51 (free macBuf) -> B52
                          ir_enter; ir_branch hmac_z
                          · have hm0 := cap_eq_zero_of_bv hmac_len_lt (by simpa using hmac_z)
                            simp only [hm0, ↓reduceIte, emp_sepConj]
                            exact VDec.IR.IRReaches.conseq (by sep_perm) hB52
                          · have hmnz : mac.length ≠ 0 := fun h => by rw [h] at hmac_z; simp at hmac_z
                            simp only [hmnz, ↓reduceIte]
                            have hmac_u : ptsTo macBuf .full mac ⊢ |==> ptsToUninit macBuf mac.length :=
                              ptsTo_uninit_of_full macBuf mac
                            ir_sep_apply hmac_u
                            ir_enter
                            ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block macBuf mac.length paCur saCur deps.deallocSN))
                            · ir_steps; exact VDec.IR.IRReaches.conseq (by sep_perm) hB52
                            · exact ⟨rfl, hmac_ok hmnz⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2000 in
private theorem ek_ct2_b57_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (pa sa : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (tailPost : List VDec.IR.Val → SepProp)
    (dec1 : PolyDecoder) (auth' : (spqrAuthApi F).Authenticator)
    (rkCap' mkCap' decCap dkCap ct1Cap infoCap : Nat)
    (rkBuf' mkBuf' decBuf dkBuf ct1Buf ct2Buf macBuf ss0Buf infoBuf sckaBuf : BitVec 64)
    (scka ss0 info dk ct12 mac : List (BitVec 8))
    (roCell : SepProp)
    (_hab_bnd : (ab 0).toNat + 2328 ≤ 2 ^ 48)
    (hout_bnd : outPtr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hep_ne : ep ≠ BitVec.allOnes 64)
    (hres_done : self.recv_ct2_chunk K ep chunk = .ok (.done (⟨⟨ep + 1#64, auth'⟩, emptyPolyDecoder 48⟩, ⟨ep, scka⟩)))
    (hrk_len : auth'.rootKey.length = 32) (hmk_len : auth'.macKey.length = 32)
    (hrk_le : auth'.rootKey.length ≤ rkCap') (hrk_63 : rkCap' < 2 ^ 63) (hrk_ne : rkBuf' ≠ 0#64) (hrk_bnd : rkBuf'.toNat + rkCap' ≤ 2 ^ 64)
    (hmk_le : auth'.macKey.length ≤ mkCap') (hmk_63 : mkCap' < 2 ^ 63) (hmk_ne : mkBuf' ≠ 0#64) (hmk_bnd : mkBuf'.toNat + mkCap' ≤ 2 ^ 64)
    (hdec_63 : decCap < 2 ^ 63)
    (hdk_len : dk.length = 2400) (hdk_le : dk.length ≤ dkCap) (hdk_63 : dkCap < 2 ^ 63) (hdk_ne : dkBuf ≠ 0#64)
    (hct1_len : ct12.length = 1088) (hct1_le : ct12.length ≤ ct1Cap) (hct1_63 : ct1Cap < 2 ^ 63) (hct1_ne : ct1Buf ≠ 0#64)
    (hinfo_len : info.length = 41) (hinfo_le : info.length ≤ infoCap) (hinfo_63 : infoCap < 2 ^ 63) (hinfo_ne : infoBuf ≠ 0#64)
    (hscka_len : scka.length = 32) (hscka_ne : sckaBuf ≠ 0#64)
    (hss0_len : ss0.length = 32) (hss0_ne : ss0Buf ≠ 0#64)
    (hct2_ne : ct2Buf ≠ 0#64)
    (hmac_len_lt : mac.length < 2 ^ 63)
    (hmac_ok : mac.length ≠ 0 → macBuf ≠ 0#64)
    (hB55 : ∀ (paF saF : Nat),
      pa - ekSentCt1PhysNeed deps self ≤ paF → sa - ekSentCt1SlotsNeed deps self ≤ saF →
      ct2Reaches deps ab tailPost 55 []
        (EkSentCt1RecvCt2ResOwn m.Block outPtr .full (self.recv_ct2_chunk K ep chunk) ∗
         ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
         PolyDecoderOwn m.Block (ab 0) .full dec1 ∗ ptsToUninit (ab 0 + 400#64) 1928 ∗
         m.Heap paF saF ∗ ctx ∗ roCell) tailPost)
    (hB54 : ∀ (paF saF : Nat),
      decCap ≠ 0 →
      pa - ekSentCt1PhysNeed deps self ≤ paF → sa - ekSentCt1SlotsNeed deps self ≤ saF →
      ct2Reaches deps ab tailPost 54
        [.i64 decBuf, .i64 (BitVec.ofNat 64 decCap)]
        (EkSentCt1RecvCt2ResOwn m.Block outPtr .full (self.recv_ct2_chunk K ep chunk) ∗
         ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
         PolyDecoderOwn m.Block (ab 0) .full dec1 ∗ ptsToUninit (ab 0 + 400#64) 1928 ∗
         ptsToUninit decBuf decCap ∗ m.Block decBuf decCap ∗
         m.Heap paF saF ∗ ctx ∗ roCell) tailPost)
    (paCur saCur : Nat)
    (hpa_al32 : mallocPhysCost 32 ≤ paCur) (hsa_al32 : mallocSlotsCost 32 ≤ saCur)
    (hpaAfter : pa - ekSentCt1PhysNeed deps self ≤ paCur - mallocPhysCost 32)
    (hsaAfter : sa - ekSentCt1SlotsNeed deps self ≤ saCur - mallocSlotsCost 32) :
    let authBs' := authBsOf rkCap' rkBuf' auth'.rootKey.length mkCap' mkBuf' auth'.macKey.length
    ct2Reaches deps ab tailPost 57
      [.i64 ep, .i64 sckaBuf, .i64 ss0Buf, .i64 (BitVec.ofNat 64 decCap), .i64 infoBuf,
       .i64 (BitVec.ofNat 64 dkCap), .i64 ct1Buf, .i64 (BitVec.ofNat 64 mac.length),
       .i64 dkBuf, .i64 ct2Buf, .i64 macBuf, .i64 outPtr, .i64 decBuf]
      (ptsToUninit outPtr 0x1f8 ∗ ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
       PolyDecoderOwn m.Block (ab 0) .full dec1 ∗
       ptsToUninit (ab 0 + 400#64) 696 ∗
       ptsTo (ab 0 + 1096#64) .full authBs' ∗
       ptsToU64 (ab 0 + 1144#64) .full (BitVec.ofNat 64 ct1Cap) ∗
       ptsToUninit (ab 0 + 1152#64) 1120 ∗
       ptsToU64 (ab 0 + 2272#64) .full (BitVec.ofNat 64 infoCap) ∗
       ptsToUninit (ab 0 + 2280#64) 48 ∗
       ptsTo sckaBuf .full scka ∗ m.Block sckaBuf 32 ∗
       ptsTo infoBuf .full info ∗ ptsToUninit (infoBuf + BitVec.ofNat 64 info.length) (infoCap - info.length) ∗ m.Block infoBuf infoCap ∗
       ptsTo ss0Buf .full ss0 ∗ m.Block ss0Buf 32 ∗
       ptsTo ct1Buf .full ct12 ∗ ptsToUninit (ct1Buf + BitVec.ofNat 64 ct12.length) (ct1Cap - ct12.length) ∗ m.Block ct1Buf ct1Cap ∗
       ptsTo dkBuf .full dk ∗ ptsToUninit (dkBuf + BitVec.ofNat 64 dk.length) (dkCap - dk.length) ∗ m.Block dkBuf dkCap ∗
       ptsTo rkBuf' .full auth'.rootKey ∗ ptsToUninit (rkBuf' + BitVec.ofNat 64 auth'.rootKey.length) (rkCap' - auth'.rootKey.length) ∗ m.Block rkBuf' rkCap' ∗
       ptsTo mkBuf' .full auth'.macKey ∗ ptsToUninit (mkBuf' + BitVec.ofNat 64 auth'.macKey.length) (mkCap' - auth'.macKey.length) ∗ m.Block mkBuf' mkCap' ∗
       (if mac.length = 0 then emp else ptsTo macBuf .full mac ∗ m.Block macBuf mac.length) ∗
       ptsToUninit ct2Buf 128 ∗ m.Block ct2Buf 128 ∗
       (if decCap = 0 then emp else ptsToUninit decBuf decCap ∗ m.Block decBuf decCap) ∗
       m.Heap paCur saCur ∗ ctx ∗ roCell) tailPost := by
  intro authBs'
  have hauth_len : authBs'.length = 48 := by simp [authBs']
  have hauth_w0 : word64OfBytesLE (authBs'.take 8) 0 = BitVec.ofNat 64 rkCap' := by
    have h0 : authBs'.take 8 = leBytes64 (BitVec.ofNat 64 rkCap') := by
      dsimp only [authBs']; simp only [List.append_assoc]
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    rw [h0, AtomSep.Pure.word64OfBytesLE_leBytes64]
  -- B57: check ep + 1 does not overflow
  ir_enter; ir_branch hovf
  · exfalso; exact hep_ne ((ir_add_c_1_iff ep).mp hovf)
  · -- B58: shim + alloc(32, 1) -> newSckaBuf
    ir_enter
    ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
    · ir_steps
      ir_call (abiCallSpec 2 1 (rdlAllocSpecFlat m.Heap m.Block paCur saCur deps.allocSN)) with newSckaBuf
      · ir_pure_left ⟨hns_ne, _, _, hns_bnd⟩
        simp only [show (BitVec.zeroExtend 64 32#32).toNat = 32 from rfl] at hns_bnd ⊢
        set paN := paCur - mallocPhysCost 32
        set saN := saCur - mallocSlotsCost 32
        ir_steps; ir_branch hns_z
        · exfalso; exact hns_ne (by simpa using hns_z)
        · -- B59: copy scka (32B), stage auth'[9..48] at ab+456..495, free sckaBuf
          ir_alloca_split (ab 0 + 400#64) [24, 32, 16, 16, 7, 9, 16, 16, 24, 520, 16]
          ir_alloca_split newSckaBuf [16, 16]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          ir_sep_rw [ptsTo_32_to_2x16 sckaBuf scka hscka_len]
          ir_enter; ir_steps
          -- Rejoin ab+456..495 into `authBs'.drop 9` (16B + 15B + 8B = 39B)
          have hst_join :
              (ptsTo (ab 0 + 456#64) .full (leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)) ∗
               ptsTo (ab 0 + 472#64) .full ((leBytes128 (word128OfBytesLE ((authBs'.drop 25).take 16) 0)).take 15) ∗
               ptsToU64 (ab 0 + 487#64) .full (word64OfBytesLE (authBs'.drop 40) 0)) =
              ptsTo (ab 0 + 456#64) .full (authBs'.drop 9) := by
            rw [leBytes128_eq_self _ (by simp [hauth_len]),
                leBytes128_eq_self _ (by simp [hauth_len]),
                List.take_take, Nat.min_eq_left (by decide : 15 ≤ 16)]
            change (ptsTo (ab 0 + 456#64) .full ((authBs'.drop 9).take 16) ∗
              ptsTo (ab 0 + 472#64) .full ((authBs'.drop 25).take 15) ∗
              ptsTo (ab 0 + 487#64) .full (leBytes64 (word64OfBytesLE (authBs'.drop 40) 0))) = _
            rw [leBytes64_eq_self _ (by simp [hauth_len])]
            have hcat : (authBs'.drop 9).take 16 ++ ((authBs'.drop 25).take 15 ++ authBs'.drop 40) = authBs'.drop 9 := by
              have h1 : (authBs'.drop 25).take 15 ++ authBs'.drop 40 = authBs'.drop 25 := by
                have := List.take_append_drop 15 (authBs'.drop 25)
                simpa [List.drop_drop] using this
              rw [h1]
              have := List.take_append_drop 16 (authBs'.drop 9)
              simpa [List.drop_drop] using this
            conv_rhs => rw [← hcat]
            rw [ptsTo_append (by simp [hauth_len]), ptsTo_append (by simp [hauth_len])]
            simp only [List.length_take, List.length_drop, hauth_len, Nat.reduceSub,
              Nat.min_eq_left (by decide : 16 ≤ 39), Nat.min_eq_left (by decide : 15 ≤ 23),
              BitVec.add_assoc, BitVec.reduceAdd]
          simp only [BitVec.add_assoc]
          ir_sep_rw [hst_join]
          -- Rejoin sckaBuf & newSckaBuf, reclaim sckaBuf/infoBuf/ss0Buf/ct1Buf/dkBuf
          ir_sep_rw [(ptsTo_32_to_2x16 sckaBuf scka hscka_len).symm]
          have hns_join :
              (ptsTo newSckaBuf .full (leBytes128 (word128OfBytesLE (scka.take 16) 0)) ∗
               ptsTo (newSckaBuf + 16#64) .full (leBytes128 (word128OfBytesLE (scka.drop 16) 0))) =
              ptsTo newSckaBuf .full scka := by
            rw [leBytes128_eq_self _ (by simp [hscka_len]), leBytes128_eq_self _ (by simp [hscka_len]),
                ← ptsTo_32_to_2x16 newSckaBuf scka hscka_len]
          ir_sep_rw [hns_join]
          have hscka_u : ptsTo sckaBuf .full scka ⊢ |==> ptsToUninit sckaBuf 32 := by
            simpa only [hscka_len] using ptsTo_uninit_of_full sckaBuf scka
          have hss0_u : ptsTo ss0Buf .full ss0 ⊢ |==> ptsToUninit ss0Buf 32 := by
            simpa only [hss0_len] using ptsTo_uninit_of_full ss0Buf ss0
          ir_sep_apply hscka_u
          ir_sep_apply (reclaim_byteVec_buf m hinfo_le hinfo_63)
          ir_sep_apply hss0_u
          ir_sep_apply (reclaim_byteVec_buf m hct1_le hct1_63)
          ir_sep_apply (reclaim_byteVec_buf m hdk_le hdk_63)
          -- [30] call dealloc(sckaBuf, 32, 1)
          ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block sckaBuf 32 paN saN deps.deallocSN))
          · ir_steps; ir_branch hinfo_z
            · exfalso; have := cap_eq_zero_of_bv hinfo_63 (by simpa using hinfo_z); pm_omega
            · -- B60: free infoBuf -> B61
              ir_enter
              ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block infoBuf infoCap paN saN deps.deallocSN))
              · ir_steps
                -- B61: free ss0Buf -> B62
                ir_enter
                ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ss0Buf 32 paN saN deps.deallocSN))
                · ir_steps; ir_branch hct1_z
                  · exfalso; have := cap_eq_zero_of_bv hct1_63 (by simpa using hct1_z); pm_omega
                  · -- B62: free ct1Buf -> B63
                    ir_enter
                    ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ct1Buf ct1Cap paN saN deps.deallocSN))
                    · ir_steps
                      -- B63: branch dkCap == 0 -> B64
                      ir_enter; ir_branch hdk_z
                      · exfalso; have := cap_eq_zero_of_bv hdk_63 (by simpa using hdk_z); pm_omega
                      · -- B64: free dkBuf -> B65
                        ir_enter
                        ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block dkBuf dkCap paN saN deps.deallocSN))
                        · ir_steps
                          -- Shared B67 -> B68 -> B69 -> B70 -> B71 -> B54 | B72->B55
                          have hB67 :
                              ct2Reaches deps ab tailPost 67
                                [.i64 ct2Buf, .i64 (word64OfBytesLE (authBs'.take 8) 0),
                                 .i64 outPtr, .i64 (BitVec.zeroExtend 64 (((authBs'.drop 8).take 1).headD 0#8 |>.zeroExtend 32)),
                                 .i64 (BitVec.ofNat 64 decCap), .i64 decBuf, .i64 (ep + 1#64),
                                 .i64 newSckaBuf, .i64 ep]
                                (ptsToUninit outPtr 0x1f8 ∗ ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
                                 PolyDecoderOwn m.Block (ab 0) .full dec1 ∗
                                 ptsToUninit (ab 0 + 400#64) 24 ∗ ptsToUninit (ab 0 + 424#64) 32 ∗
                                 ptsTo (ab 0 + 456#64) .full (authBs'.drop 9) ∗
                                 ptsToUninit (ab 0 + 495#64) 9 ∗ ptsToUninit (ab 0 + 504#64) 16 ∗
                                 ptsToUninit (ab 0 + 520#64) 16 ∗ ptsToUninit (ab 0 + 536#64) 24 ∗
                                 ptsToUninit (ab 0 + 560#64) 520 ∗ ptsToUninit (ab 0 + 1080#64) 16 ∗
                                 ptsTo (ab 0 + 1096#64) .full authBs' ∗
                                 ptsToU64 (ab 0 + 1144#64) .full (BitVec.ofNat 64 ct1Cap) ∗
                                 ptsToUninit (ab 0 + 1152#64) 1120 ∗
                                 ptsToU64 (ab 0 + 2272#64) .full (BitVec.ofNat 64 infoCap) ∗
                                 ptsToUninit (ab 0 + 2280#64) 48 ∗
                                 ptsTo newSckaBuf .full scka ∗ m.Block newSckaBuf 32 ∗
                                 ptsTo rkBuf' .full auth'.rootKey ∗ ptsToUninit (rkBuf' + BitVec.ofNat 64 auth'.rootKey.length) (rkCap' - auth'.rootKey.length) ∗ m.Block rkBuf' rkCap' ∗
                                 ptsTo mkBuf' .full auth'.macKey ∗ ptsToUninit (mkBuf' + BitVec.ofNat 64 auth'.macKey.length) (mkCap' - auth'.macKey.length) ∗ m.Block mkBuf' mkCap' ∗
                                 ptsToUninit ct2Buf 128 ∗ m.Block ct2Buf 128 ∗
                                 (if decCap = 0 then emp else ptsToUninit decBuf decCap ∗ m.Block decBuf decCap) ∗
                                 m.Heap paN saN ∗ ctx ∗ roCell) tailPost := by
                            have hauth_u : ptsTo (ab 0 + 1096#64) .full authBs' ⊢ |==> ptsToUninit (ab 0 + 1096#64) 48 := by
                              simpa only [hauth_len] using ptsTo_uninit_of_full (ab 0 + 1096#64) authBs'
                            ir_sep_apply hauth_u
                            ir_alloca_reclaim (ab 0 + 1096#64) [48, 8, 1120, 8, 48]
                            -- B67: free ct2Buf (128B), check rkCap' + 1 != 0 -> B68
                            ir_enter
                            ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ct2Buf 128 paN saN deps.deallocSN))
                            · ir_steps; ir_branch hrk_niche
                              · exfalso
                                rw [hauth_w0, ir_add_z_iff] at hrk_niche
                                exact (cap_ne_niche_words hrk_63).1 ((add_one_eq_zero_iff _).mp hrk_niche)
                              · -- B68..B71: auto-stepped via `ir_steps`!
                                ir_alloca_split (ab 0 + 1096#64) [16, 32, 16, 16, 16, 944, 16, 120, 16, 40]
                                ir_alloca_split outPtr [8, 48, 8, 393, 7, 32, 8]
                                simp only [BitVec.add_assoc, BitVec.reduceAdd]
                                refine VDec.IR.IRReaches.materialize_uninit_pre (outPtr + 0x1c9#64) 7 (by sep_perm) fun pad7 hpad7 => ?_
                                refine VDec.IR.IRReaches.materialize_uninit_pre (outPtr + 0x1f0#64) 8 (by sep_perm) fun tail8 htail8 => ?_
                                have ha9_len : (authBs'.drop 9).length = 39 := by simp [hauth_len]
                                have ht23_len : ((authBs'.drop 9).take 23).length = 23 := by simp [hauth_len]
                                have hz16 : ∀ p : BitVec 64,
                                    (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 0#64) = ptsTo p .full (leBytes128 0#128) :=
                                  fun p => (ptsTo_16_zero_to_2x8 p).symm
                                have h520 := hz16 (ab 0 + 520#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at h520
                                have h1176 := hz16 (ab 0 + 1176#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1176
                                have h2136 := hz16 (ab 0 + 2136#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at h2136
                                have h1096 := hz16 (ab 0 + 1096#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1096
                                have h456 := hz16 (ab 0 + 456#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at h456
                                have h2272 := hz16 (ab 0 + 2272#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at h2272
                                have h1144 := hz16 (ab 0 + 1144#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1144
                                have h504 := hz16 (ab 0 + 504#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at h504
                                -- Step B68: loads from ab+456..495, then reclaim ab+456..495, join ab+424 (16+7) and ab+536 (15+8) for cross-boundary reloads!
                                ir_enter; ir_steps
                                have hd9_u : ptsTo (ab 0 + 456#64) .full (authBs'.drop 9) ⊢ |==> ptsToUninit (ab 0 + 456#64) 39 := by
                                  simpa only [ha9_len] using ptsTo_uninit_of_full (ab 0 + 456#64) (authBs'.drop 9)
                                ir_sep_apply hd9_u
                                ir_alloca_split (ab 0 + 456#64) [16, 23]
                                simp only [BitVec.add_assoc, BitVec.reduceAdd]
                                -- Re-slice `ab+424` (16B) + `ab+440` (7B) into `ab+424` (15B) + `ptsToU64 (ab+439)` (8B) for `[24] load X64 (ab+439)`!
                                have ht424_s :
                                    (ptsTo (ab 0 + 424#64) .full (leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)) ∗
                                     ptsTo (ab 0 + 440#64) .full ((leBytes64 (word64OfBytesLE (((authBs'.drop 9).drop 15).take 8) 0)).drop 1)) =
                                    (ptsTo (ab 0 + 424#64) .full ((authBs'.drop 9).take 15) ∗
                                     ptsToU64 (ab 0 + 439#64) .full (word64OfBytesLE ((authBs'.drop 24).take 8) 0)) := by
                                  rw [leBytes128_eq_self _ (by simp [hauth_len]),
                                      leBytes64_eq_self _ (by simp [hauth_len])]
                                  have h1 := ptsTo_join_16_7 (ab 0 + 424#64) ((authBs'.drop 9).take 16)
                                    ((((authBs'.drop 9).drop 15).take 8).drop 1) (by simp [hauth_len]) (by simp [hauth_len])
                                  have h2 := ptsTo_join_15_8 (ab 0 + 424#64) ((authBs'.drop 9).take 15)
                                    (word64OfBytesLE ((authBs'.drop 24).take 8) 0) (by simp [hauth_len])
                                  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
                                  rw [h1, h2, leBytes64_eq_self _ (by simp [hauth_len])]
                                  congr 1
                                ir_sep_rw [ht424_s]; ir_steps
                                -- Re-slice `ab+536` (15B) + `ptsToU64 (ab+551)` (8B) into `ab+536` (16B) + `ab+552` (7B) for `[38] loadQ (ab+536)`!
                                have ht536_s :
                                    (ptsTo (ab 0 + 536#64) .full ((authBs'.drop 9).take 15) ∗
                                     ptsToU64 (ab 0 + 551#64) .full (word64OfBytesLE ((authBs'.drop 24).take 8) 0)) =
                                    (ptsTo (ab 0 + 536#64) .full ((authBs'.drop 9).take 16) ∗
                                     ptsTo (ab 0 + 552#64) .full ((authBs'.drop 25).take 7)) := by
                                  have h1 := ptsTo_join_15_8 (ab 0 + 536#64) ((authBs'.drop 9).take 15)
                                    (word64OfBytesLE ((authBs'.drop 24).take 8) 0) (by simp [hauth_len])
                                  have h2 := ptsTo_join_16_7 (ab 0 + 536#64) ((authBs'.drop 9).take 16)
                                    ((authBs'.drop 25).take 7) (by simp [hauth_len]) (by simp [hauth_len])
                                  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
                                  rw [h1, h2, leBytes64_eq_self _ (by simp [hauth_len])]
                                  congr 1
                                simp only [BitVec.reduceOfInt, BitVec.add_assoc, BitVec.reduceAdd,
                                  leBytes128_eq_self _ (by simp [hauth_len] : ((authBs'.drop 9).take 16).length = 16),
                                  List.take_take, Nat.min_eq_left (by decide : 15 ≤ 16)]
                                ir_sep_rw [ht536_s]; ir_steps
                                ir_sep_rw [h520]
                                ir_sep_rw [h1176]
                                ir_sep_rw [h2136]
                                ir_sep_rw [h1096]
                                ir_sep_rw [h456]
                                ir_sep_rw [ht536_s.symm]; ir_steps
                                -- Step B69, B70, B71!
                                ir_enter
                                ir_sep_rw [h2272]; ir_steps
                                ir_sep_rw [h1144]
                                ir_sep_rw [h504]
                                ir_enter; ir_steps
                                ir_enter; ir_steps
                                -- Fold outPtr+8..56 (`8 + 1 + 15 + 8 + 16 = 48B`) -> `ptsTo (outPtr + 8#64) .full authBs'`!
                                have htr_b8 : BitVec.truncate 8 (BitVec.zeroExtend 64
                                    (((authBs'.drop 8).take 1).headD 0#8 |>.zeroExtend 32)) =
                                    ((authBs'.drop 8).take 1).headD 0#8 := by bv_solve
                                have ho_join :
                                    (ptsToU64 (outPtr + 8#64) .full (word64OfBytesLE (authBs'.take 8) 0) ∗
                                     ptsToU8 (outPtr + 16#64) .full (((authBs'.drop 8).take 1).headD 0#8) ∗
                                     ptsTo (outPtr + 17#64) .full ((authBs'.drop 9).take 15) ∗
                                     ptsToU64 (outPtr + 32#64) .full (word64OfBytesLE ((authBs'.drop 24).take 8) 0) ∗
                                     ptsTo (outPtr + 40#64) .full ((authBs'.drop 9).drop 23)) =
                                    ptsTo (outPtr + 8#64) .full authBs' := by
                                  change (ptsTo (outPtr + 8#64) .full (leBytes64 (word64OfBytesLE (authBs'.take 8) 0)) ∗
                                    ptsTo (outPtr + 16#64) .full [((authBs'.drop 8).take 1).headD 0#8] ∗
                                    ptsTo (outPtr + 17#64) .full ((authBs'.drop 9).take 15) ∗
                                    ptsTo (outPtr + 32#64) .full (leBytes64 (word64OfBytesLE ((authBs'.drop 24).take 8) 0)) ∗
                                    ptsTo (outPtr + 40#64) .full ((authBs'.drop 9).drop 23)) = _
                                  rw [leBytes64_eq_self _ (by simp [hauth_len]),
                                      leBytes64_eq_self _ (by simp [hauth_len]),
                                      List.drop_drop]
                                  have hb8 : [((authBs'.drop 8).take 1).headD 0#8] = (authBs'.drop 8).take 1 := by
                                    have hne : authBs'.drop 8 ≠ [] := by
                                      intro h; have := congrArg List.length h; simp [hauth_len] at this
                                    cases h : authBs'.drop 8 with
                                    | nil => exact absurd h hne
                                    | cons x xs => rfl
                                  rw [hb8]
                                  have hcat : authBs'.take 8 ++ ((authBs'.drop 8).take 1 ++
                                      ((authBs'.drop 9).take 15 ++ ((authBs'.drop 24).take 8 ++ authBs'.drop 32))) = authBs' := by
                                    have h4 : (authBs'.drop 24).take 8 ++ authBs'.drop 32 = authBs'.drop 24 := by
                                      have := List.take_append_drop 8 (authBs'.drop 24); simpa [List.drop_drop] using this
                                    have h3 : (authBs'.drop 9).take 15 ++ authBs'.drop 24 = authBs'.drop 9 := by
                                      have := List.take_append_drop 15 (authBs'.drop 9); simpa [List.drop_drop] using this
                                    have h2 : (authBs'.drop 8).take 1 ++ authBs'.drop 9 = authBs'.drop 8 := by
                                      have := List.take_append_drop 1 (authBs'.drop 8); simpa [List.drop_drop] using this
                                    rw [h4, h3, h2, List.take_append_drop]
                                  conv_rhs => rw [← hcat]
                                  rw [ptsTo_append (by simp [hauth_len]), ptsTo_append (by simp [hauth_len]),
                                      ptsTo_append (by simp [hauth_len]), ptsTo_append (by simp [hauth_len])]
                                  simp only [List.length_take, List.length_drop, hauth_len, Nat.reduceSub,
                                    Nat.min_eq_left (by decide : 8 ≤ 48), Nat.min_eq_left (by decide : 1 ≤ 40),
                                    Nat.min_eq_left (by decide : 15 ≤ 39), Nat.min_eq_left (by decide : 8 ≤ 24),
                                    BitVec.add_assoc, BitVec.reduceAdd]
                                have h0_rt : (0#64 ++ 0#64 : BitVec 128) = 0#128 := rfl
                                have h0_lb : leBytes128 (word128OfBytesLE (leBytes128 0#128) 0) = leBytes128 0#128 :=
                                  leBytes128_eq_self _ (by simp)
                                have ha9_16_lb : leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0) = (authBs'.drop 9).take 16 :=
                                  leBytes128_eq_self _ (by simp [hauth_len])
                                have ha32_lb : leBytes128 (word128OfBytesLE ((authBs'.drop 9).drop 23) 0) = (authBs'.drop 9).drop 23 :=
                                  leBytes128_eq_self _ (by simp [hauth_len])
                                have hdec48_fold :
                                    (ptsToU64 (outPtr + 0x40#64) .full 0#64 ∗ ptsToU64 (outPtr + 0x48#64) .full 2#64 ∗
                                     ptsTo (outPtr + 0x50#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0x60#64) .full 2#64 ∗
                                     ptsTo (outPtr + 0x68#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0x78#64) .full 2#64 ∗
                                     ptsTo (outPtr + 0x80#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0x90#64) .full 2#64 ∗
                                     ptsTo (outPtr + 0x98#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0xa8#64) .full 2#64 ∗
                                     ptsTo (outPtr + 0xb0#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0xc0#64) .full 2#64 ∗
                                     ptsTo (outPtr + 0xc8#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0xd8#64) .full 2#64 ∗
                                     ptsTo (outPtr + 0xe0#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0xf0#64) .full 2#64 ∗
                                     ptsTo (outPtr + 0xf8#64) .full (leBytes128 0#128) ∗
                                     ptsToU64 (outPtr + 0x108#64) .full 2#64 ∗ ptsToU64 (outPtr + 0x110#64) .full 0#64 ∗
                                     ptsToU64 (outPtr + 0x118#64) .full 0#64 ∗ ptsToU64 (outPtr + 0x120#64) .full 2#64 ∗
                                     ptsToU64 (outPtr + 0x128#64) .full 0#64 ∗ ptsToU64 (outPtr + 0x130#64) .full 0#64 ∗
                                     ptsToU64 (outPtr + 0x138#64) .full 2#64 ∗ ptsToU64 (outPtr + 0x140#64) .full 0#64 ∗
                                     ptsToU64 (outPtr + 0x148#64) .full 0#64 ∗ ptsToU64 (outPtr + 0x150#64) .full 2#64 ∗
                                     ptsToU64 (outPtr + 0x158#64) .full 0#64 ∗ ptsToU64 (outPtr + 0x160#64) .full 0#64 ∗
                                     ptsToU64 (outPtr + 0x168#64) .full 2#64 ∗ ptsToU64 (outPtr + 0x170#64) .full 0#64 ∗
                                     ptsToU64 (outPtr + 0x178#64) .full 0#64 ∗ ptsToU64 (outPtr + 0x180#64) .full 2#64 ∗
                                     ptsToU64 (outPtr + 0x188#64) .full 0#64 ∗ ptsToU64 (outPtr + 0x190#64) .full 0#64 ∗
                                     ptsToU64 (outPtr + 0x198#64) .full 2#64 ∗ ptsToU64 (outPtr + 0x1a0#64) .full 0#64 ∗
                                     ptsToU64 (outPtr + 0x1a8#64) .full 0#64 ∗ ptsToU64 (outPtr + 0x1b0#64) .full 2#64 ∗
                                     ptsToU64 (outPtr + 0x1b8#64) .full 0#64 ∗ ptsToU64 (outPtr + 0x1c0#64) .full 48#64 ∗
                                     ptsToU8 (outPtr + 0x1c8#64) .full 0#8 ∗ ptsTo (outPtr + 0x1c9#64) .full pad7) ⊢
                                      PolyDecoderOwn m.Block (outPtr + 0x40#64) .full (emptyPolyDecoder 48) := by
                                  rw [ptsTo_16_zero_to_2x8 (outPtr + 0x50#64), ptsTo_16_zero_to_2x8 (outPtr + 0x68#64),
                                      ptsTo_16_zero_to_2x8 (outPtr + 0x80#64), ptsTo_16_zero_to_2x8 (outPtr + 0x98#64),
                                      ptsTo_16_zero_to_2x8 (outPtr + 0xb0#64), ptsTo_16_zero_to_2x8 (outPtr + 0xc8#64),
                                      ptsTo_16_zero_to_2x8 (outPtr + 0xe0#64), ptsTo_16_zero_to_2x8 (outPtr + 0xf8#64)]
                                  have hm := ptsToU64_48_emptyPolyDecoderOwn m.Block (outPtr + 0x40#64) 48 pad7
                                    (add_ofNat_bound (ptr := outPtr) (n1 := 0x40) (n2 := 0x190) (by pm_omega)) (by decide) hpad7
                                  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm ⊢
                                  exact Entails.trans (by sep_perm) hm
                                have hes_fold :
                                    (ptsToU64 (outPtr + 0x1d0#64) .full 32#64 ∗
                                     ptsToU64 (outPtr + 0x1d8#64) .full newSckaBuf ∗
                                     ptsToU64 (outPtr + 0x1e0#64) .full 32#64 ∗
                                     ptsToU64 (outPtr + 0x1e8#64) .full ep ∗
                                     ptsTo newSckaBuf .full scka ∗ m.Block newSckaBuf 32) ⊢
                                      EpochSecretOwn m.Block (outPtr + 0x1d0#64) .full ⟨ep, scka⟩ := by
                                  unfold EpochSecretOwn SpqrByteVecOwn
                                  apply pure_sepConj_intro_left (add_ofNat_bound (ptr := outPtr) (n1 := 0x1d0) (n2 := 0x20) (by pm_omega))
                                  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ 32))
                                  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ newSckaBuf))
                                  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
                                    ⟨add_ofNat_bound (ptr := outPtr) (n1 := 0x1d0) (n2 := 24) (by pm_omega),
                                     by simp [hscka_len], by decide, hns_ne, hns_bnd⟩ Entails.rfl))
                                  simp only [show (32 : Nat) ≠ 0 by decide, ↓reduceIte, hscka_len, Nat.sub_self,
                                    AtomSep.ptsToUninit_zero, emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd]
                                  sep_perm
                                have hres_fold :
                                    (ptsToU64 outPtr .full vecNoneNicheWord ∗
                                     AuthenticatorOwn m.Block (outPtr + 8#64) .full auth' ∗
                                     ptsToU64 (outPtr + 0x38#64) .full (ep + 1#64) ∗
                                     PolyDecoderOwn m.Block (outPtr + 0x40#64) .full (emptyPolyDecoder 48) ∗
                                     EpochSecretOwn m.Block (outPtr + 0x1d0#64) .full ⟨ep, scka⟩ ∗
                                     ptsTo (outPtr + 0x1f0#64) .full tail8) ⊢
                                      EkSentCt1RecvCt2ResOwn m.Block outPtr .full (self.recv_ct2_chunk K ep chunk) := by
                                  rw [hres_done]; unfold EkSentCt1RecvCt2ResOwn UnchunkedNoHeaderReceivedOwn
                                  refine Entails.trans ?_ (sepExists_intro _ tail8)
                                  apply pure_sepConj_intro_left ⟨hout_bnd, htail8, ⟨emptyPolyDecoder_wf 48, by dsimp [emptyPolyDecoder]; decide⟩⟩
                                  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                                    (pure_sepConj_intro_left (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 0x38) (by pm_omega)) Entails.rfl)))
                                  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
                                have hrecl_p : ∀ (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat), bs.length = n →
                                    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
                                  intro p bs n hn; simpa only [hn] using ptsTo_uninit_of_full p bs
                                ir_branch hdec_nz
                                · simp only [htr_b8, h0_rt, h0_lb, ha9_16_lb, ha32_lb, List.take_take,
                                    Nat.min_eq_left (by decide : 15 ≤ 16), BitVec.add_assoc, BitVec.reduceAdd,
                                    show BitVec.zeroExtend 64 2#32 = 2#64 from rfl,
                                    show BitVec.zeroExtend 64 48#32 = 48#64 from rfl,
                                    show BitVec.zeroExtend 64 32#32 = 32#64 from rfl,
                                    show BitVec.truncate 8 0#32 = 0#8 from rfl]
                                  ir_sep_rw [ho_join]
                                  ir_sep_apply (auth_pack_48 m.Block (outPtr + 8#64) auth' rkCap' mkCap' rkBuf' mkBuf'
                                    (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 48) (by pm_omega))
                                    (by pm_omega) hrk_le hrk_63 hrk_ne hrk_bnd (by pm_omega) hmk_le hmk_63 hmk_ne hmk_bnd)
                                  ir_sep_apply hdec48_fold
                                  ir_sep_apply hes_fold
                                  ir_sep_apply hres_fold
                                  ir_sep_apply (hrecl_p (ab 0 + 424#64) ((authBs'.drop 9).take 15) 15 (by simp [hauth_len]))
                                  ir_sep_apply (hrecl_p (ab 0 + 536#64) ((authBs'.drop 9).take 15) 15 (by simp [hauth_len]))
                                  ir_sep_apply (hrecl_p (ab 0 + 1080#64) ((authBs'.drop 9).drop 23) 16 (by simp [hauth_len]))
                                  ir_alloca_reclaim (ab 0 + 400#64) [24, 15, 8, 9, 16, 23, 9, 16, 16, 15, 8, 1, 520, 16,
                                    16, 32, 16, 16, 16, 944, 16, 120, 16, 40]
                                  have hcnz : decCap ≠ 0 := by rintro rfl; simp at hdec_nz
                                  simp only [hcnz, ↓reduceIte]
                                  exact VDec.IR.IRReaches.conseq (by sep_perm) (hB54 paN saN hcnz hpaAfter hsaAfter)
                                · simp only [htr_b8, h0_rt, h0_lb, ha9_16_lb, ha32_lb, List.take_take,
                                    Nat.min_eq_left (by decide : 15 ≤ 16), BitVec.add_assoc, BitVec.reduceAdd,
                                    show BitVec.zeroExtend 64 2#32 = 2#64 from rfl,
                                    show BitVec.zeroExtend 64 48#32 = 48#64 from rfl,
                                    show BitVec.zeroExtend 64 32#32 = 32#64 from rfl,
                                    show BitVec.truncate 8 0#32 = 0#8 from rfl]
                                  ir_sep_rw [ho_join]
                                  ir_sep_apply (auth_pack_48 m.Block (outPtr + 8#64) auth' rkCap' mkCap' rkBuf' mkBuf'
                                    (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 48) (by pm_omega))
                                    (by pm_omega) hrk_le hrk_63 hrk_ne hrk_bnd (by pm_omega) hmk_le hmk_63 hmk_ne hmk_bnd)
                                  ir_sep_apply hdec48_fold
                                  ir_sep_apply hes_fold
                                  ir_sep_apply hres_fold
                                  ir_sep_apply (hrecl_p (ab 0 + 424#64) ((authBs'.drop 9).take 15) 15 (by simp [hauth_len]))
                                  ir_sep_apply (hrecl_p (ab 0 + 536#64) ((authBs'.drop 9).take 15) 15 (by simp [hauth_len]))
                                  ir_sep_apply (hrecl_p (ab 0 + 1080#64) ((authBs'.drop 9).drop 23) 16 (by simp [hauth_len]))
                                  ir_alloca_reclaim (ab 0 + 400#64) [24, 15, 8, 9, 16, 23, 9, 16, 16, 15, 8, 1, 520, 16,
                                    16, 32, 16, 16, 16, 944, 16, 120, 16, 40]
                                  have hc0 := cap_eq_zero_of_bv hdec_63 (by simpa using hdec_nz)
                                  simp only [hc0, ↓reduceIte, emp_sepConj]
                                  ir_enter
                                  exact VDec.IR.IRReaches.conseq (by sep_perm) (hB55 paN saN hpaAfter hsaAfter)
                          -- B65: branch mac.length == 0 -> B67 vs B66 (free macBuf) -> B67
                          ir_enter; ir_branch hmac_z
                          · have hm0 := cap_eq_zero_of_bv hmac_len_lt (by simpa using hmac_z)
                            simp only [hm0, ↓reduceIte, emp_sepConj]
                            exact VDec.IR.IRReaches.conseq (by sep_perm) hB67
                          · have hmnz : mac.length ≠ 0 := fun h => by rw [h] at hmac_z; simp at hmac_z
                            simp only [hmnz, ↓reduceIte]
                            have hmac_u : ptsTo macBuf .full mac ⊢ |==> ptsToUninit macBuf mac.length :=
                              ptsTo_uninit_of_full macBuf mac
                            ir_sep_apply hmac_u
                            ir_enter
                            ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block macBuf mac.length paN saN deps.deallocSN))
                            · ir_steps; exact VDec.IR.IRReaches.conseq (by sep_perm) hB67
                            · exact ⟨rfl, hmac_ok hmnz⟩
      · exact ⟨by decide, by decide, by decide, by decide, hpa_al32, hsa_al32⟩

/-! ## 5. Constant-Time MAC Compare (`B19..B39`) -/

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2000 in
private theorem ek_ct2_b19_cmp_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (pa sa : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (tailPost : List VDec.IR.Val → SepProp)
    (dec1 : PolyDecoder) (auth' : (spqrAuthApi F).Authenticator)
    (rkCap' mkCap' decCap dkCap ct1Cap infoCap cmacCap : Nat)
    (rkBuf' mkBuf' decBuf dkBuf ct1Buf ct2Buf macBuf ss0Buf infoBuf sckaBuf cmacBuf : BitVec 64)
    (scka ss0 info dk ct12 decoded mac cmac : List (BitVec 8))
    (roCell : SepProp)
    (hab_bnd : (ab 0).toNat + 2328 ≤ 2 ^ 48)
    (hout_bnd : outPtr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hdec_len : 128 ≤ decoded.length)
    (hmac_eq : mac = decoded.drop 128) (hmac_le32 : mac.length ≤ 32)
    (hcmac_len : cmac.length = 32)
    (hcmac_le : cmac.length ≤ cmacCap) (hcmac_63 : cmacCap < 2 ^ 63) (hcmac_ne : cmacBuf ≠ 0#64)
    (herr_fn : (compare_prefix mac cmac != 0#8) = true →
      self.recv_ct2_chunk K ep chunk = .error (.err .macVerifyFailed))
    (hok_fn : (compare_prefix mac cmac != 0#8) = false →
      ep ≠ BitVec.allOnes 64 ∧
      self.recv_ct2_chunk K ep chunk = .ok (.done (⟨⟨ep + 1#64, auth'⟩, emptyPolyDecoder 48⟩, ⟨ep, scka⟩)))
    (hrk_len : auth'.rootKey.length = 32) (hmk_len : auth'.macKey.length = 32)
    (hrk_le : auth'.rootKey.length ≤ rkCap') (hrk_63 : rkCap' < 2 ^ 63) (hrk_ne : rkBuf' ≠ 0#64) (hrk_bnd : rkBuf'.toNat + rkCap' ≤ 2 ^ 64)
    (hmk_le : auth'.macKey.length ≤ mkCap') (hmk_63 : mkCap' < 2 ^ 63) (hmk_ne : mkBuf' ≠ 0#64) (hmk_bnd : mkBuf'.toNat + mkCap' ≤ 2 ^ 64)
    (hdec_63 : decCap < 2 ^ 63) (hdec_ne : decBuf ≠ 0#64)
    (hdk_len : dk.length = 2400) (hdk_le : dk.length ≤ dkCap) (hdk_63 : dkCap < 2 ^ 63) (hdk_ne : dkBuf ≠ 0#64)
    (hct1_len : ct12.length = 1088) (hct1_le : ct12.length ≤ ct1Cap) (hct1_63 : ct1Cap < 2 ^ 63) (hct1_ne : ct1Buf ≠ 0#64)
    (hinfo_len : info.length = 41) (hinfo_le : info.length ≤ infoCap) (hinfo_63 : infoCap < 2 ^ 63) (hinfo_ne : infoBuf ≠ 0#64)
    (hscka_len : scka.length = 32) (hscka_ne : sckaBuf ≠ 0#64)
    (hss0_len : ss0.length = 32) (hss0_ne : ss0Buf ≠ 0#64)
    (hct2_ne : ct2Buf ≠ 0#64)
    (hmac_ok : mac.length ≠ 0 → macBuf ≠ 0#64)
    (htail_post : ∀ (paF saF : Nat),
      pa - ekSentCt1PhysNeed deps self ≤ paF → sa - ekSentCt1SlotsNeed deps self ≤ saF →
      (EkSentCt1RecvCt2ResOwn m.Block outPtr .full (self.recv_ct2_chunk K ep chunk) ∗
       ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
       m.Heap paF saF ∗ ctx ∗ roCell) ⊢ tailPost [])
    (paCur saCur : Nat)
    (hpa_al32 : mallocPhysCost 32 ≤ paCur) (hsa_al32 : mallocSlotsCost 32 ≤ saCur)
    (hpaAfter : pa - ekSentCt1PhysNeed deps self ≤ paCur - mallocPhysCost 32)
    (hsaAfter : sa - ekSentCt1SlotsNeed deps self ≤ saCur - mallocSlotsCost 32) :
    let authBs' := authBsOf rkCap' rkBuf' auth'.rootKey.length mkCap' mkBuf' auth'.macKey.length
    ct2Reaches deps ab tailPost 19
      [.i64 (BitVec.ofNat 64 mac.length), .i64 (BitVec.ofNat 64 decoded.length), .i64 ep,
       .i64 sckaBuf, .i64 infoBuf, .i64 dkBuf, .i64 macBuf, .i64 ss0Buf,
       .i64 (BitVec.ofNat 64 decCap), .i64 (BitVec.ofNat 64 dkCap), .i64 ct1Buf, .i64 mkBuf',
       .i64 ct2Buf, .i64 outPtr, .i64 decBuf]
      (ptsToUninit outPtr 0x1f8 ∗ ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
       PolyDecoderOwn m.Block (ab 0) .full dec1 ∗
       ptsToUninit (ab 0 + 400#64) 696 ∗
       ptsTo (ab 0 + 1096#64) .full authBs' ∗
       ptsToU64 (ab 0 + 1144#64) .full (BitVec.ofNat 64 ct1Cap) ∗
       ptsToUninit (ab 0 + 1152#64) 24 ∗
       ptsToU64 (ab 0 + 1176#64) .full (BitVec.ofNat 64 cmacCap) ∗ ptsToU64 (ab 0 + 1184#64) .full cmacBuf ∗
       ptsToU64 (ab 0 + 1192#64) .full (BitVec.ofNat 64 cmac.length) ∗
       ptsToUninit (ab 0 + 1200#64) 1072 ∗
       ptsToU64 (ab 0 + 2272#64) .full (BitVec.ofNat 64 infoCap) ∗
       ptsToUninit (ab 0 + 2280#64) 48 ∗
       ptsTo cmacBuf .full cmac ∗ ptsToUninit (cmacBuf + BitVec.ofNat 64 cmac.length) (cmacCap - cmac.length) ∗ m.Block cmacBuf cmacCap ∗
       ptsTo sckaBuf .full scka ∗ m.Block sckaBuf 32 ∗
       ptsTo infoBuf .full info ∗ ptsToUninit (infoBuf + BitVec.ofNat 64 info.length) (infoCap - info.length) ∗ m.Block infoBuf infoCap ∗
       ptsTo ss0Buf .full ss0 ∗ m.Block ss0Buf 32 ∗
       ptsTo ct1Buf .full ct12 ∗ ptsToUninit (ct1Buf + BitVec.ofNat 64 ct12.length) (ct1Cap - ct12.length) ∗ m.Block ct1Buf ct1Cap ∗
       ptsTo dkBuf .full dk ∗ ptsToUninit (dkBuf + BitVec.ofNat 64 dk.length) (dkCap - dk.length) ∗ m.Block dkBuf dkCap ∗
       ptsTo rkBuf' .full auth'.rootKey ∗ ptsToUninit (rkBuf' + BitVec.ofNat 64 auth'.rootKey.length) (rkCap' - auth'.rootKey.length) ∗ m.Block rkBuf' rkCap' ∗
       ptsTo mkBuf' .full auth'.macKey ∗ ptsToUninit (mkBuf' + BitVec.ofNat 64 auth'.macKey.length) (mkCap' - auth'.macKey.length) ∗ m.Block mkBuf' mkCap' ∗
       (if mac.length = 0 then emp else ptsTo macBuf .full mac ∗ m.Block macBuf mac.length) ∗
       ptsToUninit ct2Buf 128 ∗ m.Block ct2Buf 128 ∗
       (if decCap = 0 then emp else ptsToUninit decBuf decCap ∗ m.Block decBuf decCap) ∗
       m.Heap paCur saCur ∗ ctx ∗ roCell) tailPost := by
  intro authBs'
  have hmac_len : mac.length = decoded.length - 128 := by rw [hmac_eq, List.length_drop]
  have hdec_le160 : decoded.length ≤ 160 := by pm_omega
  have hmac_lt63 : mac.length < 2 ^ 63 := by pm_omega
  have hcmac_nz : cmacCap ≠ 0 := by pm_omega
  obtain ⟨hB55, hB54, hB53⟩ := ek_ct2_b53_b55_ok deps outPtr selfPtr chunkPtr dqChunk self ep chunk
    pa sa ab tailPost dec1 decCap decBuf roCell hab_bnd hout_bnd hdec_63 hdec_ne htail_post
  -- Shared B37 -> B38 -> B39 -> B57 (ok) | B40 (err)
  have hB37 : ∀ (acc64 : BitVec 64),
      acc64.truncate 8 = xorOrBytes mac cmac 0#8 →
      ct2Reaches deps ab tailPost 37
        [.i64 acc64, .i64 cmacBuf, .i64 ep, .i64 sckaBuf, .i64 infoBuf, .i64 dkBuf, .i64 ss0Buf,
         .i64 (BitVec.ofNat 64 decCap), .i64 (BitVec.ofNat 64 dkCap), .i64 ct1Buf,
         .i64 (BitVec.ofNat 64 mac.length), .i64 mkBuf', .i64 ct2Buf, .i64 macBuf, .i64 outPtr, .i64 decBuf]
        (ptsToUninit outPtr 0x1f8 ∗ ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
         PolyDecoderOwn m.Block (ab 0) .full dec1 ∗
         ptsToUninit (ab 0 + 400#64) 696 ∗
         ptsTo (ab 0 + 1096#64) .full authBs' ∗
         ptsToU64 (ab 0 + 1144#64) .full (BitVec.ofNat 64 ct1Cap) ∗
         ptsToUninit (ab 0 + 1152#64) 24 ∗
         ptsToU64 (ab 0 + 1176#64) .full (BitVec.ofNat 64 cmacCap) ∗ ptsToU64 (ab 0 + 1184#64) .full cmacBuf ∗
         ptsToU64 (ab 0 + 1192#64) .full (BitVec.ofNat 64 cmac.length) ∗
         ptsToUninit (ab 0 + 1200#64) 1072 ∗
         ptsToU64 (ab 0 + 2272#64) .full (BitVec.ofNat 64 infoCap) ∗
         ptsToUninit (ab 0 + 2280#64) 48 ∗
         ptsTo cmacBuf .full cmac ∗ ptsToUninit (cmacBuf + BitVec.ofNat 64 cmac.length) (cmacCap - cmac.length) ∗ m.Block cmacBuf cmacCap ∗
         ptsTo sckaBuf .full scka ∗ m.Block sckaBuf 32 ∗
         ptsTo infoBuf .full info ∗ ptsToUninit (infoBuf + BitVec.ofNat 64 info.length) (infoCap - info.length) ∗ m.Block infoBuf infoCap ∗
         ptsTo ss0Buf .full ss0 ∗ m.Block ss0Buf 32 ∗
         ptsTo ct1Buf .full ct12 ∗ ptsToUninit (ct1Buf + BitVec.ofNat 64 ct12.length) (ct1Cap - ct12.length) ∗ m.Block ct1Buf ct1Cap ∗
         ptsTo dkBuf .full dk ∗ ptsToUninit (dkBuf + BitVec.ofNat 64 dk.length) (dkCap - dk.length) ∗ m.Block dkBuf dkCap ∗
         ptsTo rkBuf' .full auth'.rootKey ∗ ptsToUninit (rkBuf' + BitVec.ofNat 64 auth'.rootKey.length) (rkCap' - auth'.rootKey.length) ∗ m.Block rkBuf' rkCap' ∗
         ptsTo mkBuf' .full auth'.macKey ∗ ptsToUninit (mkBuf' + BitVec.ofNat 64 auth'.macKey.length) (mkCap' - auth'.macKey.length) ∗ m.Block mkBuf' mkCap' ∗
         (if mac.length = 0 then emp else ptsTo macBuf .full mac ∗ m.Block macBuf mac.length) ∗
         ptsToUninit ct2Buf 128 ∗ m.Block ct2Buf 128 ∗
         (if decCap = 0 then emp else ptsToUninit decBuf decCap ∗ m.Block decBuf decCap) ∗
         m.Heap paCur saCur ∗ ctx ∗ roCell) tailPost := by
    intro acc64 hacc
    ir_enter
    ir_call (abiCallSpec 1 1 isNonZeroCallSpec) with resNz
    · ir_pure_left hresNz
      ir_steps; ir_branch hcm_z
      · exfalso; exact hcmac_nz (cap_eq_zero_of_bv hcmac_63 (by simpa using hcm_z))
      · ir_sep_apply (reclaim_byteVec_buf m hcmac_le hcmac_63)
        ir_enter
        ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block cmacBuf cmacCap paCur saCur deps.deallocSN))
        · ir_alloca_reclaim (ab 0 + 1152#64) [24, 8, 8, 8, 1072]
          ir_steps
          have hcmp_eq : compare_prefix mac cmac = isNonZero (acc64.truncate 8) := by
            rw [compare_prefix_eq_xorOrBytes, hacc]
          have hnz_trunc : (resNz.truncate 32 &&& 255#32) = (compare_prefix mac cmac).zeroExtend 32 := by
            rw [hresNz, hcmp_eq]; bv_solve
          have htze : (BitVec.zeroExtend 64 (resNz.truncate 32)).truncate 32 = resNz.truncate 32 := by bv_solve
          ir_enter; ir_branch hmac_eq0
          · -- MAC OK (`B57`)
            have hcmp0 : (compare_prefix mac cmac != 0#8) = false := by
              have hz : (resNz.truncate 32 &&& 255#32) = 0#32 := by
                simpa [AtomSep.logicalPState, htze] using hmac_eq0
              rw [hnz_trunc] at hz
              have ht := congrArg BitVec.toNat hz
              have hlt := (compare_prefix mac cmac).isLt
              simp [BitVec.toNat_setWidth] at ht
              rw [Nat.mod_eq_of_lt (by pm_omega : (compare_prefix mac cmac).toNat < 4294967296)] at ht
              have heq : compare_prefix mac cmac = 0#8 := BitVec.eq_of_toNat_eq ht
              rw [heq]; rfl
            obtain ⟨hep_ne, hres_done⟩ := hok_fn hcmp0
            exact VDec.IR.IRReaches.conseq (by sep_perm)
              (ek_ct2_b57_ok deps outPtr selfPtr chunkPtr dqChunk self ep chunk pa sa ab tailPost
                dec1 auth' rkCap' mkCap' decCap dkCap ct1Cap infoCap
                rkBuf' mkBuf' decBuf dkBuf ct1Buf ct2Buf macBuf ss0Buf infoBuf sckaBuf
                scka ss0 info dk ct12 mac roCell hab_bnd hout_bnd hep_ne hres_done
                hrk_len hmk_len hrk_le hrk_63 hrk_ne hrk_bnd hmk_le hmk_63 hmk_ne hmk_bnd
                hdec_63 hdk_len hdk_le hdk_63 hdk_ne hct1_len hct1_le hct1_63 hct1_ne
                hinfo_len hinfo_le hinfo_63 hinfo_ne hscka_len hscka_ne hss0_len hss0_ne
                hct2_ne hmac_lt63 hmac_ok hB55 hB54 paCur saCur hpa_al32 hsa_al32 hpaAfter hsaAfter)
          · -- MAC FAIL (`B40`)
            have hcmp_nz : (compare_prefix mac cmac != 0#8) = true := by
              cases hne : (compare_prefix mac cmac != 0#8)
              · exfalso
                have h0 : compare_prefix mac cmac = 0#8 := by simpa [bne_iff_ne] using hne
                have hz : (resNz.truncate 32 &&& 255#32) = 0#32 := by rw [hnz_trunc, h0]; rfl
                rw [htze, hz] at hmac_eq0; revert hmac_eq0; decide
              · rfl
            exact VDec.IR.IRReaches.conseq (by sep_perm)
              (ek_ct2_b40_err_ok deps outPtr selfPtr chunkPtr dqChunk self ep chunk pa sa ab tailPost
                dec1 auth' rkCap' mkCap' decCap dkCap ct1Cap infoCap
                rkBuf' mkBuf' decBuf dkBuf ct1Buf ct2Buf macBuf ss0Buf infoBuf sckaBuf
                scka ss0 info dk ct12 mac roCell
                hrk_len hmk_len hrk_le hrk_63 hrk_ne hmk_le hmk_63 hmk_ne
                hdk_len hdk_le hdk_63 hdk_ne hct1_len hct1_le hct1_63 hct1_ne
                hinfo_len hinfo_le hinfo_63 hinfo_ne hscka_len hscka_ne hss0_len hss0_ne
                hct2_ne hmac_lt63 hmac_ok
                (fun paF saF hpaF hsaF => hB53 paF saF (herr_fn hcmp_nz) hpaF hsaF)
                paCur saCur (by pm_omega) (by pm_omega))
  -- Shared B36 1B loop (`k+1` remaining bytes)
  have hB36 : ∀ (k off : Nat) (acc64 : BitVec 64),
      off + (k + 1) = mac.length → mac.length ≠ 0 →
      acc64.truncate 8 = xorOrBytes (mac.take off) (cmac.take off) 0#8 →
      ct2Reaches deps ab tailPost 36
        [.i64 (macBuf + BitVec.ofNat 64 off), .i64 (BitVec.ofNat 64 (k + 1)),
         .i64 (cmacBuf + BitVec.ofNat 64 off), .i64 acc64,
         .i64 cmacBuf, .i64 ep, .i64 sckaBuf, .i64 infoBuf, .i64 dkBuf, .i64 ss0Buf,
         .i64 (BitVec.ofNat 64 decCap), .i64 (BitVec.ofNat 64 dkCap), .i64 ct1Buf,
         .i64 (BitVec.ofNat 64 mac.length), .i64 mkBuf', .i64 ct2Buf, .i64 macBuf, .i64 outPtr, .i64 decBuf]
        (ptsToUninit outPtr 0x1f8 ∗ ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
         PolyDecoderOwn m.Block (ab 0) .full dec1 ∗
         ptsToUninit (ab 0 + 400#64) 696 ∗
         ptsTo (ab 0 + 1096#64) .full authBs' ∗
         ptsToU64 (ab 0 + 1144#64) .full (BitVec.ofNat 64 ct1Cap) ∗
         ptsToUninit (ab 0 + 1152#64) 24 ∗
         ptsToU64 (ab 0 + 1176#64) .full (BitVec.ofNat 64 cmacCap) ∗ ptsToU64 (ab 0 + 1184#64) .full cmacBuf ∗
         ptsToU64 (ab 0 + 1192#64) .full (BitVec.ofNat 64 cmac.length) ∗
         ptsToUninit (ab 0 + 1200#64) 1072 ∗
         ptsToU64 (ab 0 + 2272#64) .full (BitVec.ofNat 64 infoCap) ∗
         ptsToUninit (ab 0 + 2280#64) 48 ∗
         ptsTo cmacBuf .full cmac ∗ ptsToUninit (cmacBuf + BitVec.ofNat 64 cmac.length) (cmacCap - cmac.length) ∗ m.Block cmacBuf cmacCap ∗
         ptsTo sckaBuf .full scka ∗ m.Block sckaBuf 32 ∗
         ptsTo infoBuf .full info ∗ ptsToUninit (infoBuf + BitVec.ofNat 64 info.length) (infoCap - info.length) ∗ m.Block infoBuf infoCap ∗
         ptsTo ss0Buf .full ss0 ∗ m.Block ss0Buf 32 ∗
         ptsTo ct1Buf .full ct12 ∗ ptsToUninit (ct1Buf + BitVec.ofNat 64 ct12.length) (ct1Cap - ct12.length) ∗ m.Block ct1Buf ct1Cap ∗
         ptsTo dkBuf .full dk ∗ ptsToUninit (dkBuf + BitVec.ofNat 64 dk.length) (dkCap - dk.length) ∗ m.Block dkBuf dkCap ∗
         ptsTo rkBuf' .full auth'.rootKey ∗ ptsToUninit (rkBuf' + BitVec.ofNat 64 auth'.rootKey.length) (rkCap' - auth'.rootKey.length) ∗ m.Block rkBuf' rkCap' ∗
         ptsTo mkBuf' .full auth'.macKey ∗ ptsToUninit (mkBuf' + BitVec.ofNat 64 auth'.macKey.length) (mkCap' - auth'.macKey.length) ∗ m.Block mkBuf' mkCap' ∗
         ptsTo macBuf .full mac ∗ m.Block macBuf mac.length ∗
         ptsToUninit ct2Buf 128 ∗ m.Block ct2Buf 128 ∗
         (if decCap = 0 then emp else ptsToUninit decBuf decCap ∗ m.Block decBuf decCap) ∗
         m.Heap paCur saCur ∗ ctx ∗ roCell) tailPost := by
    intro k; induction k with
    | zero =>
      intro off acc64 hoff hmac_nz hacc
      have hm1 : off + 1 ≤ mac.length := by pm_omega
      have hc1 : off + 1 ≤ cmac.length := by pm_omega
      ir_sep_rw [ptsTo_focus_u8 macBuf mac off hm1]
      ir_sep_rw [ptsTo_focus_u8 cmacBuf cmac off hc1]
      ir_enter; ir_steps; ir_branch hrem_ne
      · exfalso; simp at hrem_ne
      · ir_sep_rw [(ptsTo_focus_u8 macBuf mac off hm1).symm]
        ir_sep_rw [(ptsTo_focus_u8 cmacBuf cmac off hc1).symm]
        have hacc_fin :
            ((((((cmac.getD off 0#8).zeroExtend 32 ^^^
                (mac.getD off 0#8).zeroExtend 32) |||
               acc64.truncate 32).zeroExtend 64).truncate 8)) = xorOrBytes mac cmac 0#8 := by
          have hb_m : mac.getD off 0#8 = mac[off]'(by pm_omega) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by pm_omega)]; rfl
          have hb_c : cmac.getD off 0#8 = cmac[off]'(by pm_omega) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by pm_omega)]; rfl
          rw [hb_m, hb_c, bv_acc_byte, hacc]
          have hm_t : mac = mac.take off ++ [mac[off]'(by pm_omega)] := by
            have := List.take_succ_eq_append_getElem (by pm_omega : off < mac.length)
            rw [← this, show off + 1 = mac.length by pm_omega, List.take_length]
          have hc_t : cmac = (cmac.take off ++ [cmac[off]'(by pm_omega)]) ++ cmac.drop (off + 1) := by
            have := List.take_succ_eq_append_getElem (by pm_omega : off < cmac.length)
            rw [← this, List.take_append_drop]
          conv_rhs => rw [hm_t, hc_t, List.append_assoc]
          rw [xorOrBytes_append 0#8 (by simp; pm_omega), List.singleton_append, xorOrBytes_cons, xorOrBytes_nil_left]
        exact VDec.IR.IRReaches.conseq (by simp only [hmac_nz, ↓reduceIte]; sep_perm) (hB37 _ hacc_fin)
    | succ j ih =>
      intro off acc64 hoff hmac_nz hacc
      have hm1 : off + 1 ≤ mac.length := by pm_omega
      have hc1 : off + 1 ≤ cmac.length := by pm_omega
      ir_sep_rw [ptsTo_focus_u8 macBuf mac off hm1]
      ir_sep_rw [ptsTo_focus_u8 cmacBuf cmac off hc1]
      ir_enter; ir_steps; ir_branch hrem_ne
      · ir_sep_rw [(ptsTo_focus_u8 macBuf mac off hm1).symm]
        ir_sep_rw [(ptsTo_focus_u8 cmacBuf cmac off hc1).symm]
        have hsub1 : BitVec.ofNat 64 (j + 1 + 1) - 1#64 = BitVec.ofNat 64 (j + 1) := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le] <;>
            simp [BitVec.le_def, BitVec.toNat_ofNat] <;> pm_omega
        have hadd_m : macBuf + BitVec.ofNat 64 off + 1#64 = macBuf + BitVec.ofNat 64 (off + 1) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hadd_c : cmacBuf + BitVec.ofNat 64 off + 1#64 = cmacBuf + BitVec.ofNat 64 (off + 1) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [hsub1, hadd_m, hadd_c]
        have hacc' :
            ((((((cmac.getD off 0#8).zeroExtend 32 ^^^
                (mac.getD off 0#8).zeroExtend 32) |||
               acc64.truncate 32).zeroExtend 64).truncate 8)) =
              xorOrBytes (mac.take (off + 1)) (cmac.take (off + 1)) 0#8 := by
          have hb_m : mac.getD off 0#8 = mac[off]'(by pm_omega) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by pm_omega)]; rfl
          have hb_c : cmac.getD off 0#8 = cmac[off]'(by pm_omega) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by pm_omega)]; rfl
          rw [hb_m, hb_c, bv_acc_byte, hacc,
              List.take_succ_eq_append_getElem (by pm_omega : off < mac.length),
              List.take_succ_eq_append_getElem (by pm_omega : off < cmac.length),
              xorOrBytes_append 0#8 (by simp; pm_omega), xorOrBytes_cons, xorOrBytes_nil_left]
        exact VDec.IR.IRReaches.conseq (by sep_perm) (ih (off + 1) _ (by pm_omega) hmac_nz hacc')
      · exfalso
        have heq : BitVec.ofNat 64 (j + 1 + 1) = 1#64 := by simpa [AtomSep.subPState] using hrem_ne
        have ht := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega : j + 1 + 1 < 2 ^ 64)] at ht
        change j + 1 + 1 = 1 at ht; pm_omega
  -- Shared B35: enter B36 from `(off, acc64)` with `off < mac.length`
  have hB35 : ∀ (off : Nat) (acc64 : BitVec 64),
      off < mac.length → mac.length ≠ 0 →
      acc64.truncate 8 = xorOrBytes (mac.take off) (cmac.take off) 0#8 →
      ct2Reaches deps ab tailPost 35
        [.i64 macBuf, .i64 (BitVec.ofNat 64 decoded.length), .i64 (BitVec.ofNat 64 off),
         .i64 cmacBuf, .i64 acc64, .i64 ep, .i64 sckaBuf, .i64 infoBuf, .i64 dkBuf, .i64 ss0Buf,
         .i64 (BitVec.ofNat 64 decCap), .i64 (BitVec.ofNat 64 dkCap), .i64 ct1Buf,
         .i64 (BitVec.ofNat 64 mac.length), .i64 mkBuf', .i64 ct2Buf, .i64 outPtr, .i64 decBuf]
        (ptsToUninit outPtr 0x1f8 ∗ ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
         PolyDecoderOwn m.Block (ab 0) .full dec1 ∗
         ptsToUninit (ab 0 + 400#64) 696 ∗
         ptsTo (ab 0 + 1096#64) .full authBs' ∗
         ptsToU64 (ab 0 + 1144#64) .full (BitVec.ofNat 64 ct1Cap) ∗
         ptsToUninit (ab 0 + 1152#64) 24 ∗
         ptsToU64 (ab 0 + 1176#64) .full (BitVec.ofNat 64 cmacCap) ∗ ptsToU64 (ab 0 + 1184#64) .full cmacBuf ∗
         ptsToU64 (ab 0 + 1192#64) .full (BitVec.ofNat 64 cmac.length) ∗
         ptsToUninit (ab 0 + 1200#64) 1072 ∗
         ptsToU64 (ab 0 + 2272#64) .full (BitVec.ofNat 64 infoCap) ∗
         ptsToUninit (ab 0 + 2280#64) 48 ∗
         ptsTo cmacBuf .full cmac ∗ ptsToUninit (cmacBuf + BitVec.ofNat 64 cmac.length) (cmacCap - cmac.length) ∗ m.Block cmacBuf cmacCap ∗
         ptsTo sckaBuf .full scka ∗ m.Block sckaBuf 32 ∗
         ptsTo infoBuf .full info ∗ ptsToUninit (infoBuf + BitVec.ofNat 64 info.length) (infoCap - info.length) ∗ m.Block infoBuf infoCap ∗
         ptsTo ss0Buf .full ss0 ∗ m.Block ss0Buf 32 ∗
         ptsTo ct1Buf .full ct12 ∗ ptsToUninit (ct1Buf + BitVec.ofNat 64 ct12.length) (ct1Cap - ct12.length) ∗ m.Block ct1Buf ct1Cap ∗
         ptsTo dkBuf .full dk ∗ ptsToUninit (dkBuf + BitVec.ofNat 64 dk.length) (dkCap - dk.length) ∗ m.Block dkBuf dkCap ∗
         ptsTo rkBuf' .full auth'.rootKey ∗ ptsToUninit (rkBuf' + BitVec.ofNat 64 auth'.rootKey.length) (rkCap' - auth'.rootKey.length) ∗ m.Block rkBuf' rkCap' ∗
         ptsTo mkBuf' .full auth'.macKey ∗ ptsToUninit (mkBuf' + BitVec.ofNat 64 auth'.macKey.length) (mkCap' - auth'.macKey.length) ∗ m.Block mkBuf' mkCap' ∗
         ptsTo macBuf .full mac ∗ m.Block macBuf mac.length ∗
         ptsToUninit ct2Buf 128 ∗ m.Block ct2Buf 128 ∗
         (if decCap = 0 then emp else ptsToUninit decBuf decCap ∗ m.Block decBuf decCap) ∗
         m.Heap paCur saCur ∗ ctx ∗ roCell) tailPost := by
    intro off acc64 hoff hmac_nz hacc
    ir_enter
    have hrem_eq : BitVec.ofNat 64 decoded.length - BitVec.ofNat 64 off - 128#64 =
        BitVec.ofNat 64 ((mac.length - off - 1) + 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le, BitVec.toNat_sub_of_le] <;>
        simp [BitVec.le_def, BitVec.toNat_ofNat] <;> pm_omega
    rw [hrem_eq]
    exact hB36 (mac.length - off - 1) off acc64 (by pm_omega) hmac_nz hacc
  -- B19: load `cmacBuf`, branch `mac.length == 0`
  ir_enter; ir_steps; ir_branch hmac_z19
  · -- B25 (`mac.length = 0`) -> B37 with `acc = 0#64`
    have hmac0 : mac.length = 0 := cap_eq_zero_of_bv hmac_lt63 (by simpa using hmac_z19)
    have hmac_nil : mac = [] := List.eq_nil_of_length_eq_zero hmac0
    ir_enter
    exact VDec.IR.IRReaches.conseq (by sep_perm)
      (hB37 _ (by rw [hmac_nil, xorOrBytes_nil_left]; rfl))
  · -- B20: `mac.length > 0`, check `cmac.length ≤ decoded.length - 129` (always false!)
    have hmac_nz : mac.length ≠ 0 := fun h => by rw [h] at hmac_z19; simp at hmac_z19
    simp only [hmac_nz, ↓reduceIte]
    ir_enter; ir_steps; ir_branch hgt128
    · exfalso
      have hle := (ir_ls_u64_iff (BitVec.ofNat 64 cmac.length) (BitVec.ofNat 64 decoded.length - 129#64)).mp hgt128
      have hsub129 : (BitVec.ofNat 64 decoded.length - 129#64).toNat = mac.length - 1 := by
        have hle129 : (129#64 : BitVec 64) ≤ BitVec.ofNat 64 decoded.length := by
          simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega : decoded.length < 2 ^ 64)]; pm_omega
        simp only [BitVec.toNat_sub_of_le hle129, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by pm_omega : decoded.length < 2 ^ 64)]; pm_omega
      simp only [hsub129, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega : cmac.length < 2 ^ 64)] at hle; pm_omega
    · -- B21: `8 ≤ mac.length` (B26) vs `1 ≤ mac.length < 8` (B22 -> B35)
      ir_enter; ir_branch hge8
      · have hml_ge8 : 8 ≤ mac.length := by
          have h := (ir_cs_u64_iff (BitVec.ofNat 64 mac.length) 8#64).mp hge8
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega : mac.length < 2 ^ 64)] at h; exact h
        -- B26: `32 ≤ mac.length` (B28 -> B29 -> B30 -> B37) vs `8 ≤ mac.length < 32` (B27 -> B32 -> B33 -> B34)
        ir_enter; ir_branch hge32
        · have hml32 : mac.length = 32 := by
            have h := (ir_cs_u64_iff (BitVec.ofNat 64 mac.length) 32#64).mp hge32
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega : mac.length < 2 ^ 64)] at h; pm_omega
          ir_sep_rw [ptsTo_32_to_2x16 macBuf mac hml32]
          ir_sep_rw [ptsTo_32_to_2x16 cmacBuf cmac hcmac_len]
          ir_enter
          rw [show BitVec.ofNat 64 mac.length &&& 0x7fffffffffffffe0#64 = 32#64 by rw [hml32]; rfl]
          ir_enter; ir_steps
          simp only [BitVec.add_assoc]
          ir_branch hloop32
          · exfalso; simp at hloop32
          · ir_sep_rw [(ptsTo_32_to_2x16 macBuf mac hml32).symm]
            ir_sep_rw [(ptsTo_32_to_2x16 cmacBuf cmac hcmac_len).symm]
            ir_enter; ir_branch hrem32
            · conv => arg 6; simp +zetaDelta only [evalSimd_eor128, evalSimd_orr128, evalSimd_orr64, evalSimd_ext8,
                BitVec.or_zero, bv_trunc64_zext128]
              have hacc32 :
                  ((let v := (word128OfBytesLE (cmac.drop 16) 0 ^^^ word128OfBytesLE (mac.drop 16) 0) |||
                      (word128OfBytesLE (cmac.take 16) 0 ^^^ word128OfBytesLE (mac.take 16) 0)
                    let w := v.truncate 64 ||| v.extractLsb' 64 64
                    let s32 := w ||| (w >>> 32)
                    let s16 := s32 ||| (s32 >>> 16)
                    ((s16.truncate 32 ||| (s16 >>> 8).truncate 32).zeroExtend 64)).truncate 8) =
                    xorOrBytes mac cmac 0#8 := by
                dsimp only
                rw [reduceOr64_trunc8, xorOrBytes_32_eq_simd mac cmac hml32 hcmac_len]
              exact VDec.IR.IRReaches.conseq (by simp only [hmac_nz, ↓reduceIte]; sep_perm) (hB37 _ hacc32)
            · exfalso; rw [hml32] at hrem32; simp at hrem32
        · -- B27 -> B32 -> B33 (8B loop, 1..3 iters) -> B34 -> B37 | B35
          have hml_lt32 : mac.length < 32 := by
            by_contra hge
            have ht := (ir_cs_u64_iff (BitVec.ofNat 64 mac.length) 32#64).mpr
              (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega : mac.length < 2 ^ 64)]; pm_omega)
            rw [ht] at hge32; cases hge32
          let q8 := mac.length / 8
          have hq8_pos : 1 ≤ q8 ∧ q8 ≤ 3 := by pm_omega
          have hand8 : BitVec.ofNat 64 mac.length &&& 0x7ffffffffffffff8#64 = BitVec.ofNat 64 (8 * q8) := by
            apply BitVec.eq_of_toNat_eq
            rcases (by pm_omega : mac.length = 8 ∨ mac.length = 9 ∨ mac.length = 10 ∨ mac.length = 11 ∨
              mac.length = 12 ∨ mac.length = 13 ∨ mac.length = 14 ∨ mac.length = 15 ∨
              mac.length = 16 ∨ mac.length = 17 ∨ mac.length = 18 ∨ mac.length = 19 ∨
              mac.length = 20 ∨ mac.length = 21 ∨ mac.length = 22 ∨ mac.length = 23 ∨
              mac.length = 24 ∨ mac.length = 25 ∨ mac.length = 26 ∨ mac.length = 27 ∨
              mac.length = 28 ∨ mac.length = 29 ∨ mac.length = 30 ∨ mac.length = 31) with
              h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
              (dsimp only [q8]; rw [h]; decide)
          have hB33 : ∀ (r off : Nat) (accV : BitVec 128),
              off + 8 * (r + 1) = 8 * q8 →
              reduceOr64 (accV.truncate 64) = xorOrBytes (mac.take off) (cmac.take off) 0#8 →
              ct2Reaches deps ab tailPost 33
                [.i64 (macBuf + BitVec.ofNat 64 off), .i64 (0#64 - BitVec.ofNat 64 (8 * (r + 1))),
                 .i64 (cmacBuf + BitVec.ofNat 64 off), .v128 accV,
                 .i64 (BitVec.ofNat 64 mac.length), .i64 (BitVec.ofNat 64 (8 * q8)),
                 .i64 macBuf, .i64 (BitVec.ofNat 64 decoded.length), .i64 cmacBuf,
                 .i64 ep, .i64 sckaBuf, .i64 infoBuf, .i64 dkBuf, .i64 ss0Buf,
                 .i64 (BitVec.ofNat 64 decCap), .i64 (BitVec.ofNat 64 dkCap), .i64 ct1Buf,
                 .i64 mkBuf', .i64 ct2Buf, .i64 outPtr, .i64 decBuf]
                (ptsToUninit outPtr 0x1f8 ∗ ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
                 PolyDecoderOwn m.Block (ab 0) .full dec1 ∗
                 ptsToUninit (ab 0 + 400#64) 696 ∗
                 ptsTo (ab 0 + 1096#64) .full authBs' ∗
                 ptsToU64 (ab 0 + 1144#64) .full (BitVec.ofNat 64 ct1Cap) ∗
                 ptsToUninit (ab 0 + 1152#64) 24 ∗
                 ptsToU64 (ab 0 + 1176#64) .full (BitVec.ofNat 64 cmacCap) ∗ ptsToU64 (ab 0 + 1184#64) .full cmacBuf ∗
                 ptsToU64 (ab 0 + 1192#64) .full (BitVec.ofNat 64 cmac.length) ∗
                 ptsToUninit (ab 0 + 1200#64) 1072 ∗
                 ptsToU64 (ab 0 + 2272#64) .full (BitVec.ofNat 64 infoCap) ∗
                 ptsToUninit (ab 0 + 2280#64) 48 ∗
                 ptsTo cmacBuf .full cmac ∗ ptsToUninit (cmacBuf + BitVec.ofNat 64 cmac.length) (cmacCap - cmac.length) ∗ m.Block cmacBuf cmacCap ∗
                 ptsTo sckaBuf .full scka ∗ m.Block sckaBuf 32 ∗
                 ptsTo infoBuf .full info ∗ ptsToUninit (infoBuf + BitVec.ofNat 64 info.length) (infoCap - info.length) ∗ m.Block infoBuf infoCap ∗
                 ptsTo ss0Buf .full ss0 ∗ m.Block ss0Buf 32 ∗
                 ptsTo ct1Buf .full ct12 ∗ ptsToUninit (ct1Buf + BitVec.ofNat 64 ct12.length) (ct1Cap - ct12.length) ∗ m.Block ct1Buf ct1Cap ∗
                 ptsTo dkBuf .full dk ∗ ptsToUninit (dkBuf + BitVec.ofNat 64 dk.length) (dkCap - dk.length) ∗ m.Block dkBuf dkCap ∗
                 ptsTo rkBuf' .full auth'.rootKey ∗ ptsToUninit (rkBuf' + BitVec.ofNat 64 auth'.rootKey.length) (rkCap' - auth'.rootKey.length) ∗ m.Block rkBuf' rkCap' ∗
                 ptsTo mkBuf' .full auth'.macKey ∗ ptsToUninit (mkBuf' + BitVec.ofNat 64 auth'.macKey.length) (mkCap' - auth'.macKey.length) ∗ m.Block mkBuf' mkCap' ∗
                 ptsTo macBuf .full mac ∗ m.Block macBuf mac.length ∗
                 ptsToUninit ct2Buf 128 ∗ m.Block ct2Buf 128 ∗
                 (if decCap = 0 then emp else ptsToUninit decBuf decCap ∗ m.Block decBuf decCap) ∗
                 m.Heap paCur saCur ∗ ctx ∗ roCell) tailPost := by
            intro r; induction r with
            | zero =>
              intro off accV hoff hacc
              have hm8 : off + 8 ≤ mac.length := by pm_omega
              have hc8 : off + 8 ≤ cmac.length := by pm_omega
              have hm8_len : (readSlice mac off 8).length = 8 := readSlice_length hm8
              have hc8_len : (readSlice cmac off 8).length = 8 := readSlice_length hc8
              ir_sep_rw [ptsTo_focus_slice macBuf mac off 8 hm8]
              ir_sep_rw [ptsTo_focus_slice cmacBuf cmac off 8 hc8]
              ir_enter; ir_steps; ir_branch hne8
              · exfalso; exact absurd hne8 (by decide)
              · ir_sep_rw [(ptsTo_focus_slice macBuf mac off 8 hm8).symm]
                ir_sep_rw [(ptsTo_focus_slice cmacBuf cmac off 8 hc8).symm]
                ir_enter
                have hred_eq :
                    reduceOr64 ((word64OfBytesLE (readSlice cmac off 8) 0 ^^^
                      word64OfBytesLE (readSlice mac off 8) 0) ||| accV.truncate 64) =
                      xorOrBytes (mac.take (8 * q8)) (cmac.take (8 * q8)) 0#8 := by
                  rw [reduceOr64_or, reduceOr64_xor_word64 hm8_len hc8_len, hacc, BitVec.or_comm]
                  have hsp_m : mac.take (8 * q8) = mac.take off ++ readSlice mac off 8 := by
                    unfold readSlice; rw [← hoff, List.take_add]
                  have hsp_c : cmac.take (8 * q8) = cmac.take off ++ readSlice cmac off 8 := by
                    unfold readSlice; rw [← hoff, List.take_add]
                  rw [hsp_m, hsp_c, xorOrBytes_append 0#8 (by simp; pm_omega)]
                  have h0 := (xorOrBytes_acc_or (readSlice mac off 8) (readSlice cmac off 8)
                    (xorOrBytes (mac.take off) (cmac.take off) 0#8) 0#8).symm
                  simpa using h0
                ir_branch hrem8
                · conv => arg 6; simp +zetaDelta only [evalSimd_eor64, evalSimd_orr64, bv_trunc64_zext128]
                  have hml_eq : mac.length = 8 * q8 := by
                    have heq : BitVec.ofNat 64 mac.length = BitVec.ofNat 64 (8 * q8) := by
                      simpa [AtomSep.subPState] using hrem8
                    have ht := congrArg BitVec.toNat heq
                    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by pm_omega), Nat.mod_eq_of_lt (by pm_omega)] at ht; exact ht
                  have hacc_fin :
                      (((let w := (word64OfBytesLE (readSlice cmac off 8) 0 ^^^
                            word64OfBytesLE (readSlice mac off 8) 0) ||| accV.truncate 64
                         let s32 := w ||| (w >>> 32)
                         let s16 := s32 ||| (s32 >>> 16)
                         (s16.truncate 32 ||| (s16 >>> 8).truncate 32).zeroExtend 64)).truncate 8) =
                        xorOrBytes mac cmac 0#8 := by
                    dsimp only; rw [reduceOr64_trunc8, hred_eq, ← hml_eq, List.take_length]
                    have hc_sp : cmac = cmac.take mac.length ++ cmac.drop mac.length := (List.take_append_drop _ _).symm
                    conv_rhs => rw [hc_sp]
                    have : mac = mac ++ [] := by simp
                    conv_rhs => rw [this, xorOrBytes_append 0#8 (by simp; pm_omega), xorOrBytes_nil_left]
                    simp
                  exact VDec.IR.IRReaches.conseq (by simp only [hmac_nz, ↓reduceIte]; sep_perm) (hB37 _ hacc_fin)
                · conv => arg 6; simp +zetaDelta only [evalSimd_eor64, evalSimd_orr64, bv_trunc64_zext128]
                  have hml_gt : 8 * q8 < mac.length := by
                    have hne : BitVec.ofNat 64 mac.length ≠ BitVec.ofNat 64 (8 * q8) := by
                      simpa [AtomSep.subPState] using hrem8
                    by_contra hle; exact hne (by congr 1; pm_omega)
                  exact VDec.IR.IRReaches.conseq (by sep_perm)
                    (hB35 (8 * q8) _ hml_gt hmac_nz (by rw [reduceOr64_trunc8, hred_eq]))
            | succ r' ih =>
              intro off accV hoff hacc
              have hm8 : off + 8 ≤ mac.length := by pm_omega
              have hc8 : off + 8 ≤ cmac.length := by pm_omega
              have hm8_len : (readSlice mac off 8).length = 8 := readSlice_length hm8
              have hc8_len : (readSlice cmac off 8).length = 8 := readSlice_length hc8
              ir_sep_rw [ptsTo_focus_slice macBuf mac off 8 hm8]
              ir_sep_rw [ptsTo_focus_slice cmacBuf cmac off 8 hc8]
              ir_enter; ir_steps; ir_branch hne8
              · ir_sep_rw [(ptsTo_focus_slice macBuf mac off 8 hm8).symm]
                ir_sep_rw [(ptsTo_focus_slice cmacBuf cmac off 8 hc8).symm]
                have hstep : 0#64 - BitVec.ofNat 64 (8 * (r' + 1 + 1)) + 8#64 =
                    0#64 - BitVec.ofNat 64 (8 * (r' + 1)) := by
                  have : BitVec.ofNat 64 (8 * (r' + 1 + 1)) = BitVec.ofNat 64 (8 * (r' + 1)) + 8#64 := by
                    rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by pm_omega)
                  rw [this]; bv_solve
                have hadd_m : macBuf + BitVec.ofNat 64 off + 8#64 = macBuf + BitVec.ofNat 64 (off + 8) := by
                  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
                have hadd_c : cmacBuf + BitVec.ofNat 64 off + 8#64 = cmacBuf + BitVec.ofNat 64 (off + 8) := by
                  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
                rw [hstep, hadd_m, hadd_c]
                have hacc' :
                    reduceOr64 ((VDec.IR.evalSimdThreeSameVal false false 2#2 3#5
                      (VDec.IR.evalSimdThreeSameVal false true 0#2 3#5
                        ((word64OfBytesLE (readSlice cmac off 8) 0).zeroExtend 128)
                        ((word64OfBytesLE (readSlice mac off 8) 0).zeroExtend 128) 0#128)
                      accV 0#128).truncate 64) =
                      xorOrBytes (mac.take (off + 8)) (cmac.take (off + 8)) 0#8 := by
                  simp only [evalSimd_eor64, evalSimd_orr64, bv_trunc64_zext128]
                  rw [reduceOr64_or, reduceOr64_xor_word64 hm8_len hc8_len, hacc, BitVec.or_comm]
                  have hsp_m : mac.take (off + 8) = mac.take off ++ readSlice mac off 8 := by
                    unfold readSlice; rw [List.take_add]
                  have hsp_c : cmac.take (off + 8) = cmac.take off ++ readSlice cmac off 8 := by
                    unfold readSlice; rw [List.take_add]
                  rw [hsp_m, hsp_c, xorOrBytes_append 0#8 (by simp; pm_omega)]
                  have h0 := (xorOrBytes_acc_or (readSlice mac off 8) (readSlice cmac off 8)
                    (xorOrBytes (mac.take off) (cmac.take off) 0#8) 0#8).symm
                  simpa using h0
                exact VDec.IR.IRReaches.conseq (by sep_perm) (ih (off + 8) _ (by pm_omega) hacc')
              · exfalso
                have h0 : 0#64 - BitVec.ofNat 64 (8 * (r' + 1 + 1)) + 8#64 = 0#64 :=
                  (ir_add_z_iff _ _).mp (by simpa using hne8)
                have h8 : BitVec.ofNat 64 (8 * (r' + 1 + 1)) = 8#64 := by
                  generalize BitVec.ofNat 64 (8 * (r' + 1 + 1)) = x at h0 ⊢; bv_omega
                have ht := congrArg BitVec.toNat h8
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega : 8 * (r' + 1 + 1) < 2 ^ 64)] at ht
                change 8 * (r' + 1 + 1) = 8 at ht; pm_omega
          ir_enter; ir_enter; ir_steps
          rw [hand8]
          have h33 := hB33 (q8 - 1) 0
            (VDec.IR.evalSimdInsDupVecVal true false 1#5 3#4 (BitVec.zeroExtend 128 0#64) 0#128)
            (by pm_omega) (by rw [evalSimd_insDup_b0]; simp [reduceOr64_zero])
          rw [show 8 * (q8 - 1 + 1) = 8 * q8 by pm_omega] at h33
          simp only [BitVec.add_zero] at h33
          exact VDec.IR.IRReaches.conseq (by sep_perm) h33
      · -- B22 (`1 ≤ mac.length < 8`) -> B35 -> B36
        ir_enter
        exact VDec.IR.IRReaches.conseq (by sep_perm) (hB35 0 0#64 (by pm_omega) hmac_nz (by simp))

/-! ## 5b. Ciphertext Concat, HMAC, & MAC-Input Free (`B17..B18`) -/

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2000 in
private theorem ek_ct2_b17_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (pa sa : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (tailPost : List VDec.IR.Val → SepProp)
    (dec1 : PolyDecoder) (auth' : (spqrAuthApi F).Authenticator)
    (rkCap' mkCap' decCap dkCap ct1Cap' infoCap : Nat)
    (rkBuf' mkBuf' decBuf dkBuf ct1Buf' ct2Buf macBuf ss0Buf infoBuf sckaBuf : BitVec 64)
    (scka ss0 info dk ct1Self decoded ct2 mac : List (BitVec 8))
    (hab0_bnd : (ab 0).toNat + 2328 ≤ 2 ^ 48) (hab0_al8 : (ab 0).toNat % 8 = 0) (hout_bnd : outPtr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hctl_ro_bnd : (pl.atomAddr ctLabelAtom.id).toNat + 35 ≤ 2 ^ 48)
    (hdec_ge128 : 128 ≤ decoded.length) (_hct2_eq : ct2 = decoded.take 128) (hmac_eq : mac = decoded.drop 128)
    (hct2_len : ct2.length = 128) (hmac_le32 : mac.length ≤ 32)
    (herr_fn :
      let cmac := (hmacWith F auth'.macKey (Authenticator.ctLabel ++ toBEBytes 8 ep ++ (ct1Self ++ ct2))).take 32
      (compare_prefix mac cmac != 0#8) = true → self.recv_ct2_chunk K ep chunk = .error (.err .macVerifyFailed))
    (hok_fn :
      let cmac := (hmacWith F auth'.macKey (Authenticator.ctLabel ++ toBEBytes 8 ep ++ (ct1Self ++ ct2))).take 32
      (compare_prefix mac cmac != 0#8) = false →
        ep ≠ BitVec.allOnes 64 ∧
        self.recv_ct2_chunk K ep chunk = .ok (.done (⟨⟨ep + 1#64, auth'⟩, emptyPolyDecoder 48⟩, ⟨ep, scka⟩)))
    (hrk_len' : auth'.rootKey.length = 32) (hmk_len' : auth'.macKey.length = 32)
    (hrk_le' : auth'.rootKey.length ≤ rkCap') (hrk_63' : rkCap' < 2 ^ 63) (hrk_ne' : rkBuf' ≠ 0#64) (hrk_bnd' : rkBuf'.toNat + rkCap' ≤ 2 ^ 64)
    (hmk_le' : auth'.macKey.length ≤ mkCap') (hmk_63' : mkCap' < 2 ^ 63) (hmk_ne' : mkBuf' ≠ 0#64) (hmk_bnd' : mkBuf'.toNat + mkCap' ≤ 2 ^ 64)
    (hdec_nz : decCap ≠ 0) (hdec_63 : decCap < 2 ^ 63) (hdec_ne : decBuf ≠ 0#64)
    (hdk_len : dk.length = 2400) (hdk_le : dk.length ≤ dkCap) (hdk_63 : dkCap < 2 ^ 63) (hdk_ne : dkBuf ≠ 0#64)
    (hct1_len : ct1Self.length = 960) (hcap_ge : 1088 ≤ ct1Cap') (hcap_63 : ct1Cap' < 2 ^ 63) (hbuf'_ne : ct1Buf' ≠ 0#64) (hbuf'_bnd : ct1Buf'.toNat + ct1Cap' ≤ 2 ^ 64)
    (hinfo_len : info.length = 41) (hinfo_le : info.length ≤ infoCap) (hinfo_63 : infoCap < 2 ^ 63) (hinfo_ne : infoBuf ≠ 0#64)
    (hscka_len32 : scka.length = 32) (hscka_ne : sckaBuf ≠ 0#64)
    (hss0_len : ss0.length = 32) (hss0_ne : ss0Buf ≠ 0#64)
    (hct2_ne : ct2Buf ≠ 0#64) (hmac_ok : mac.length ≠ 0 → macBuf ≠ 0#64)
    (roOther : SepProp)
    (htp : ∀ (paF saF : Nat),
      pa - ekSentCt1PhysNeed deps self ≤ paF → sa - ekSentCt1SlotsNeed deps self ≤ saF →
      (EkSentCt1RecvCt2ResOwn m.Block outPtr .full (self.recv_ct2_chunk K ep chunk) ∗
       ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
       m.Heap paF saF ∗ ctx ∗ (roOther ∗ ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel)) ⊢ tailPost [])
    (pa8 sa8 : Nat)
    (hpa8 : pa - ekSentCt1PhysNeed deps self + (optAllocPhysCost 1131 + deps.hmacPhysNeed + mallocPhysCost 32) ≤ pa8)
    (hsa8 : sa - ekSentCt1SlotsNeed deps self + (optAllocSlotsCost 1131 + deps.hmacSlotsNeed + mallocSlotsCost 32) ≤ sa8) :
    let authBs' := authBsOf rkCap' rkBuf' auth'.rootKey.length mkCap' mkBuf' auth'.macKey.length
    ct2Reaches deps ab tailPost 17
      [.i64 ct2Buf, .i64 ct1Buf', .i64 960#64, .i64 (rev64 ep),
       .i64 (BitVec.ofNat 64 mac.length), .i64 (BitVec.ofNat 64 decoded.length),
       .i64 ep, .i64 sckaBuf, .i64 infoBuf, .i64 dkBuf, .i64 macBuf,
       .i64 ss0Buf, .i64 (BitVec.ofNat 64 decCap), .i64 (BitVec.ofNat 64 dkCap),
       .i64 outPtr, .i64 decBuf]
      (ptsToUninit outPtr 0x1f8 ∗ ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
       PolyDecoderOwn m.Block (ab 0) .full dec1 ∗
       ptsToU64 (ab 0 + 400#64) .full (BitVec.ofNat 64 decCap) ∗ ptsToU64 (ab 0 + 408#64) .full decBuf ∗
       ptsToU64 (ab 0 + 416#64) .full (BitVec.ofNat 64 decoded.length) ∗
       ptsToUninit (ab 0 + 424#64) 672 ∗
       ptsTo (ab 0 + 1096#64) .full authBs' ∗
       ptsToU64 (ab 0 + 1144#64) .full (BitVec.ofNat 64 ct1Cap') ∗ ptsToU64 (ab 0 + 1152#64) .full ct1Buf' ∗
       ptsToU64 (ab 0 + 1160#64) .full 960#64 ∗
       ptsToUninit (ab 0 + 1168#64) 8 ∗ ptsToUninit (ab 0 + 1176#64) 1096 ∗
       ptsToU64 (ab 0 + 2272#64) .full (BitVec.ofNat 64 infoCap) ∗
       ptsToUninit (ab 0 + 2280#64) 48 ∗
       ptsTo sckaBuf .full scka ∗ m.Block sckaBuf 32 ∗
       ptsTo infoBuf .full info ∗ ptsToUninit (infoBuf + BitVec.ofNat 64 info.length) (infoCap - info.length) ∗ m.Block infoBuf infoCap ∗
       ptsTo ss0Buf .full ss0 ∗ m.Block ss0Buf 32 ∗
       ptsTo ct1Buf' .full ct1Self ∗ ptsToUninit (ct1Buf' + 960#64) (ct1Cap' - 960) ∗ m.Block ct1Buf' ct1Cap' ∗
       ptsTo dkBuf .full dk ∗ ptsToUninit (dkBuf + BitVec.ofNat 64 dk.length) (dkCap - dk.length) ∗ m.Block dkBuf dkCap ∗
       ptsTo rkBuf' .full auth'.rootKey ∗ ptsToUninit (rkBuf' + BitVec.ofNat 64 auth'.rootKey.length) (rkCap' - auth'.rootKey.length) ∗ m.Block rkBuf' rkCap' ∗
       ptsTo mkBuf' .full auth'.macKey ∗ ptsToUninit (mkBuf' + BitVec.ofNat 64 auth'.macKey.length) (mkCap' - auth'.macKey.length) ∗ m.Block mkBuf' mkCap' ∗
       (if mac.length = 0 then emp else ptsTo macBuf .full mac ∗ m.Block macBuf mac.length) ∗
       ptsTo ct2Buf .full ct2 ∗ m.Block ct2Buf 128 ∗
       ptsToUninit decBuf decCap ∗ m.Block decBuf decCap ∗
       m.Heap pa8 sa8 ∗ ctx ∗ roOther ∗ ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel)
      tailPost := by
  intro authBs'
  have hauth'_len : authBs'.length = 48 := by simp [authBs']
  ir_alloca_reclaim (ab 0 + 400#64) [8, 8, 8, 672]
  ir_alloca_reclaim (ab 0 + 1152#64) [8, 8, 8]
  ir_alloca_split (ab 0 + 400#64) [104, 8, 584]
  ir_alloca_split (ab 0 + 1176#64) [8, 8, 8, 8, 8, 8, 912, 24, 112]
  have hct1_rem : ptsToUninit (ct1Buf' + 960#64) (ct1Cap' - 960) =
      (ptsToUninit (ct1Buf' + 960#64) 128 ∗
       ptsToUninit ((ct1Buf' + 960#64) + 128#64) (ct1Cap' - 1088)) := by
    have h := ptsToUninit_add (addr := ct1Buf' + 960#64) (m := 128) (n := ct1Cap' - 1088) (by pm_omega)
    rw [show 128 + (ct1Cap' - 1088) = ct1Cap' - 960 by pm_omega] at h; exact h
  ir_sep_rw [hct1_rem]
  ir_alloca_split (ct1Buf' + 960#64) [16, 16, 16, 16, 16, 16, 16, 16]
  ir_sep_rw [ptsTo_128_to_8x16 ct2Buf ct2 hct2_len]
  have h32_pair : ptsTo (ab 0 + 1096#64) .full authBs' =
      (ptsTo (ab 0 + 1096#64) .full (authBs'.take 32) ∗
       ptsToU64 (ab 0 + 1128#64) .full mkBuf' ∗
       ptsToU64 (ab 0 + 1136#64) .full (BitVec.ofNat 64 auth'.macKey.length)) := by
    have h1 := ptsTo_append (addr := ab 0 + 1096#64) (dq := .full)
      (bs1 := authBs'.take 32) (bs2 := authBs'.drop 32) (by simp [hauth'_len])
    rw [List.take_append_drop, show (authBs'.take 32).length = 32 by simp [hauth'_len]] at h1
    have hd32 : authBs'.drop 32 = leBytes64 mkBuf' ++ leBytes64 (BitVec.ofNat 64 auth'.macKey.length) := by
      dsimp only [authBs']; simp only [List.append_assoc]
      have h32L : (leBytes64 (BitVec.ofNat 64 rkCap') ++ (leBytes64 rkBuf' ++
          (leBytes64 (BitVec.ofNat 64 auth'.rootKey.length) ++
           leBytes64 (BitVec.ofNat 64 mkCap')))).length = 32 := by simp
      rw [show leBytes64 (BitVec.ofNat 64 rkCap') ++ (leBytes64 rkBuf' ++
            (leBytes64 (BitVec.ofNat 64 auth'.rootKey.length) ++
             (leBytes64 (BitVec.ofNat 64 mkCap') ++ (leBytes64 mkBuf' ++
              leBytes64 (BitVec.ofNat 64 auth'.macKey.length))))) =
          (leBytes64 (BitVec.ofNat 64 rkCap') ++ (leBytes64 rkBuf' ++
            (leBytes64 (BitVec.ofNat 64 auth'.rootKey.length) ++
             leBytes64 (BitVec.ofNat 64 mkCap')))) ++
          (leBytes64 mkBuf' ++ leBytes64 (BitVec.ofNat 64 auth'.macKey.length)) by simp only [List.append_assoc],
          List.drop_left' h32L]
    have h2 := ptsTo_append (addr := (ab 0 + 1096#64) + 32#64) (dq := .full)
      (bs1 := leBytes64 mkBuf') (bs2 := leBytes64 (BitVec.ofNat 64 auth'.macKey.length)) (by simp)
    rw [AtomSep.Pure.leBytes64_length] at h2
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
    rw [hd32, h2] at h1; exact h1
  ir_sep_rw [h32_pair]
  ir_enter; ir_steps
  ir_sep_rw [h32_pair.symm]
  ir_sep_rw [(ptsTo_128_to_8x16 ct2Buf ct2 hct2_len).symm]
  have hct2_u : ptsTo ct2Buf .full ct2 ⊢ |==> ptsToUninit ct2Buf 128 := by
    simpa only [hct2_len] using ptsTo_uninit_of_full ct2Buf ct2
  ir_sep_apply hct2_u
  let ct12 := ct1Self ++ ct2
  have hct12_len : ct12.length = 1088 := by simp [ct12, hct1_len, hct2_len]
  ir_sep_rw [ptsTo_128_join_rt (ct1Buf' + 960#64) ct2 hct2_len]
  have hct12_j : (ptsTo ct1Buf' .full ct1Self ∗ ptsTo (ct1Buf' + 960#64) .full ct2) = ptsTo ct1Buf' .full ct12 := by
    have hp := ptsTo_append (addr := ct1Buf') (dq := .full) (bs1 := ct1Self) (bs2 := ct2) (by simp [hct1_len, hct2_len])
    rw [hct1_len] at hp; exact hp.symm
  ir_sep_rw [hct12_j]
  have hbe8_2 : ptsToU64 (ab 0 + 504#64) .full (rev64 ep) =
      ptsTo (ab 0 + 504#64) .full (toBEBytes 8 ep) := by
    unfold ptsToU64; rw [leBytes64_rev64_eq_u64ToBeBytes, u64ToBeBytes_eq_toBEBytes8]
  ir_sep_rw [hbe8_2]
  have hctl_len : Authenticator.ctLabel.length = 35 := by decide
  have hbe8_2_len : (toBEBytes 8 ep).length = 8 := by simp [toBEBytes]
  have hsl3_norm :
      (ptsToU64 (ab 0 + 1176#64) .full ((ekCt2Callees deps).symAddr 17) ∗ ptsToU64 (ab 0 + 1184#64) .full (BitVec.zeroExtend 64 35#32) ∗
       ptsToU64 (ab 0 + 1192#64) .full (ab 0 + 504#64) ∗ ptsToU64 (ab 0 + 1200#64) .full (BitVec.zeroExtend 64 8#32) ∗
       ptsToU64 (ab 0 + 1208#64) .full ct1Buf' ∗
       ptsToU64 (ab 0 + 1216#64) .full (960#64 + 128#64)) =
      (ptsToU64 (ab 0 + 1176#64) .full (pl.atomAddr ctLabelAtom.id) ∗
       ptsToU64 ((ab 0 + 1176#64) + 8#64) .full (BitVec.ofNat 64 Authenticator.ctLabel.length) ∗
       ptsToU64 ((ab 0 + 1176#64) + 16#64) .full (ab 0 + 504#64) ∗
       ptsToU64 ((ab 0 + 1176#64) + 24#64) .full (BitVec.ofNat 64 (toBEBytes 8 ep).length) ∗
       ptsToU64 ((ab 0 + 1176#64) + 32#64) .full ct1Buf' ∗
       ptsToU64 ((ab 0 + 1176#64) + 40#64) .full (BitVec.ofNat 64 ct12.length)) := by
    rw [show (ekCt2Callees deps).symAddr 17 = pl.atomAddr ctLabelAtom.id by
          unfold ekCt2Callees
          simp [calleeEnvOfList, spqrRecvCt2ChunkMachCFG, VDec.Lift.symAddrOfSigs,
            AtomSep.ObjLink.LinkPlacement.targetBase, ctLabelAtom]; rfl,
        show BitVec.zeroExtend 64 35#32 = BitVec.ofNat 64 Authenticator.ctLabel.length by simp [hctl_len],
        show BitVec.zeroExtend 64 8#32 = BitVec.ofNat 64 (toBEBytes 8 ep).length by simp [hbe8_2_len],
        show (960#64 + 128#64 : BitVec 64) = BitVec.ofNat 64 ct12.length by simp [hct12_len]]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_sep_rw [hsl3_norm]
  have htot1131 : Authenticator.ctLabel.length + (toBEBytes 8 ep).length + ct12.length = 1131 := by pm_omega
  ir_call (abiCallSpec 3 1 (sliceConcat3CallSpecFlat m.Heap m.Block (ab 0 + 2136#64)
    (ab 0 + 1176#64) (pl.atomAddr ctLabelAtom.id) (ab 0 + 504#64) ct1Buf'
    .full .discarded .full .full Authenticator.ctLabel (toBEBytes 8 ep) ct12 pa8 sa8 deps.concat3SN)) with rvC3
  · let macIn := Authenticator.ctLabel ++ toBEBytes 8 ep ++ ct12
    have hmi_len : macIn.length = 1131 := by simp [macIn, hctl_len, hbe8_2_len, hct12_len]
    rw [htot1131]
    set pa9 := pa8 - optAllocPhysCost 1131
    set sa9 := sa8 - optAllocSlotsCost 1131
    ir_sep_apply (Entails.trans (spqrByteVecOwn_unpack m.Block (ab 0 + 2136#64) macIn) (bupd_intro _))
    ir_exists miCap; ir_exists miBuf; ir_pure_left ⟨_, hmi_le, hmi_63, hmi_ne, hmi_bnd⟩
    have hmi_nz : miCap ≠ 0 := by pm_omega
    simp only [hmi_nz, ↓reduceIte]
    have hbe8_2_u : ptsTo (ab 0 + 504#64) .full (toBEBytes 8 ep) ⊢ |==> ptsToUninit (ab 0 + 504#64) 8 := by
      simpa only [hbe8_2_len] using ptsTo_uninit_of_full (ab 0 + 504#64) (toBEBytes 8 ep)
    ir_sep_apply hbe8_2_u
    ir_alloca_reclaim (ab 0 + 400#64) [104, 8, 584]
    ir_alloca_reclaim (ab 0 + 1176#64) [8, 8, 8]
    ir_steps
    ir_call (abiCallSpecSret 7 0 (libcruxHmacSha256CallSpec F m.Heap m.Block (ab 0 + 1176#64)
      mkBuf' miBuf .full .full auth'.macKey macIn pa9 sa9
      deps.hmacPhysNeed deps.hmacSlotsNeed deps.hmacSN))
    · ir_exists pa10; ir_exists sa10; ir_pure_left ⟨hpa10, hsa10⟩
      let cmac := (hmacWith F auth'.macKey macIn).take 32
      have hcmac_len : cmac.length = 32 := by
        rw [List.length_take, CryptoVerification.LibsignalSpqrV1.length_hmacWith]; rfl
      ir_sep_apply (Entails.trans (spqrByteVecOwn_unpack m.Block (ab 0 + 1176#64) cmac) (bupd_intro _))
      ir_exists cmacCap; ir_exists cmacBuf; ir_pure_left ⟨_, hcm_le, hcm_63, hcm_ne, hcm_bnd⟩
      have hcm_nz : cmacCap ≠ 0 := by pm_omega
      simp only [hcm_nz, ↓reduceIte, BitVec.add_assoc]
      ir_steps; ir_branch hmi_z
      · exfalso; exact hmi_nz (cap_eq_zero_of_bv hmi_63 (by simpa using hmi_z))
      · ir_sep_apply (reclaim_byteVec_buf m hmi_le hmi_63)
        ir_enter
        ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block miBuf miCap pa10 sa10 deps.deallocSN))
        · ir_alloca_reclaim (ab 0 + 1200#64) [8, 8, 8, 912, 8, 8, 8, 112]
          ir_steps
          exact VDec.IR.IRReaches.conseq (by simp only [hdec_nz, ↓reduceIte, hct12_len]; sep_perm)
            (ek_ct2_b19_cmp_ok deps outPtr selfPtr chunkPtr dqChunk
              self ep chunk pa sa ab tailPost
              dec1 auth' rkCap' mkCap' decCap dkCap ct1Cap' infoCap cmacCap
              rkBuf' mkBuf' decBuf dkBuf ct1Buf' ct2Buf macBuf ss0Buf infoBuf sckaBuf cmacBuf
              scka ss0 info dk ct12 decoded mac cmac
              (roOther ∗ ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel)
              hab0_bnd hout_bnd hdec_ge128 hmac_eq hmac_le32 hcmac_len hcm_le hcm_63 hcm_ne
              herr_fn hok_fn hrk_len' hmk_len' hrk_le' hrk_63' hrk_ne' hrk_bnd'
              hmk_le' hmk_63' hmk_ne' hmk_bnd' hdec_63 hdec_ne hdk_len hdk_le hdk_63 hdk_ne
              hct12_len (by pm_omega) hcap_63 hbuf'_ne hinfo_len hinfo_le hinfo_63 hinfo_ne
              hscka_len32 hscka_ne hss0_len hss0_ne hct2_ne hmac_ok htp
              pa10 sa10 (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega))
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        by pm_omega, by pm_omega, by pm_omega, by pm_omega,
        by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; pm_omega,
        add_ofNat_bound (ptr := ab 0) (n1 := 1176) (n2 := 24) (by pm_omega),
        by pm_omega, by pm_omega⟩
  · exact Or.inr ⟨ab 0 + 2136#64, ab 0 + 1176#64, pl.atomAddr ctLabelAtom.id, ab 0 + 504#64, ct1Buf',
      Authenticator.ctLabel, toBEBytes 8 ep, ct12, pa8, sa8, by rw [sliceConcat3CallSpecFlat_eq]⟩
  · exact ⟨rfl, rfl, rfl,
      add_ofNat_bound (ptr := ab 0) (n1 := 2136) (n2 := 24) (by pm_omega),
      add_ofNat_bound (ptr := ab 0) (n1 := 1176) (n2 := 48) (by pm_omega),
      by pm_omega,
      add_ofNat_bound (ptr := ab 0) (n1 := 504) (n2 := 8) (by pm_omega),
      by pm_omega,
      by rw [htot1131]; dsimp only [MAX_MALLOC_REQ]; pm_omega,
      by rw [htot1131]; pm_omega, by rw [htot1131]; pm_omega⟩

/-! ## 5c. Decapsulation, HKDF, Authenticator Update, & Reserve (`B10..B16/B76`) -/

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2000 in
private theorem ek_ct2_b10_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (ep : Epoch) (authSelf : Authenticator) (dkSelf ct1Self : List (BitVec 8))
    (receivingCt2 : PolyDecoder) (chunk : Chunk) (pa sa : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (tailPost : List VDec.IR.Val → SepProp)
    (dec1 : PolyDecoder) (decCap : Nat) (decBuf : BitVec 64)
    (decoded ct2 mac : List (BitVec 8))
    (wit : EkSentCt1SomeWitness F K ep authSelf dkSelf ct1Self decoded
      ((⟨⟨ep, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ :
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F)).recv_ct2_chunk K ep chunk))
    (hab0_bnd : (ab 0).toNat + 2328 ≤ 2 ^ 48) (hab0_al8 : (ab 0).toNat % 8 = 0)
    (hout_bnd : outPtr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hscka_ro_bnd : (pl.atomAddr sckaLabelAtom.id).toNat + 33 ≤ 2 ^ 48)
    (hsalt_ro_bnd : (pl.atomAddr zeroSalt32Atom.id).toNat + 32 ≤ 2 ^ 48)
    (hctl_ro_bnd : (pl.atomAddr ctLabelAtom.id).toNat + 35 ≤ 2 ^ 48)
    (hroot_max : authSelf.rootKey.length + 32 ≤ MAX_MALLOC_REQ)
    (hdec_ge128 : 128 ≤ decoded.length) (hct2_eq : ct2 = decoded.take 128) (hmac_eq : mac = decoded.drop 128)
    (hct2_len : ct2.length = 128) (hmac_le32 : mac.length ≤ 32)
    (hdk_len : dkSelf.length = 2400) (hct1_len : ct1Self.length = 960)
    (hdec_le : decoded.length ≤ decCap) (hdec_63 : decCap < 2 ^ 63) (hdec_nz : decCap ≠ 0)
    (hdec_ne : decBuf ≠ 0#64) (_hdec_bnd : decBuf.toNat + decCap ≤ 2 ^ 64)
    (htp : ∀ (paF saF : Nat),
      pa - ekSentCt1PhysNeed deps ⟨⟨ep, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ ≤ paF →
      sa - ekSentCt1SlotsNeed deps ⟨⟨ep, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ ≤ saF →
      (EkSentCt1RecvCt2ResOwn m.Block outPtr .full
        ((⟨⟨ep, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ :
          CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F)).recv_ct2_chunk K ep chunk) ∗
       ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
       m.Heap paF saF ∗ ctx ∗
       ((ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
         ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8)) ∗
        ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel)) ⊢ tailPost [])
    (macBuf ct2Buf : BitVec 64) (pa3 sa3 : Nat)
    (hmac_ok : mac.length ≠ 0 → macBuf ≠ 0#64)
    (hct2_ne : ct2Buf ≠ 0#64) (_hct2_bnd : ct2Buf.toNat + 128 ≤ 2 ^ 64)
    (hpa3 : pa - ekSentCt1PhysNeed deps ⟨⟨ep, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ +
      (mallocPhysCost 32 + optAllocPhysCost 41 + mallocPhysCost 32 +
       deps.authUpdatePhysNeed authSelf + maxUpTo reallocPhysCost 2174 +
       optAllocPhysCost 1131 + deps.hmacPhysNeed + mallocPhysCost 32) ≤ pa3)
    (hsa3 : sa - ekSentCt1SlotsNeed deps ⟨⟨ep, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ +
      (mallocSlotsCost 32 + optAllocSlotsCost 41 + mallocSlotsCost 32 +
       deps.authUpdateSlotsNeed authSelf + maxUpTo reallocSlotsCost 2174 +
       optAllocSlotsCost 1131 + deps.hmacSlotsNeed + mallocSlotsCost 32) ≤ sa3) :
    ct2Reaches deps ab tailPost 10
      [.i64 decBuf, .i64 ct2Buf, .i64 selfPtr, .i64 (BitVec.ofNat 64 decCap),
       .i64 ep, .i64 (BitVec.ofNat 64 mac.length), .i64 (BitVec.ofNat 64 decoded.length),
       .i64 macBuf, .i64 outPtr]
      (ptsToUninit outPtr 0x1f8 ∗
       AuthenticatorOwn m.Block selfPtr .full authSelf ∗
       SpqrByteVecOwn m.Block (selfPtr + 0x30#64) .full dkSelf ∗
       SpqrByteVecOwn m.Block (selfPtr + 0x48#64) .full ct1Self ∗
       ptsToU64 (selfPtr + 0x60#64) .full ep ∗
       ptsToUninit (selfPtr + 0x68#64) 400 ∗
       ChunkOwn chunkPtr dqChunk chunk ∗
       PolyDecoderOwn m.Block (ab 0) .full dec1 ∗
       ptsToU64 (ab 0 + 400#64) .full (BitVec.ofNat 64 decCap) ∗ ptsToU64 (ab 0 + 408#64) .full decBuf ∗
       ptsToU64 (ab 0 + 416#64) .full (BitVec.ofNat 64 decoded.length) ∗
       ptsToUninit (ab 0 + 424#64) 1904 ∗
       ptsTo decBuf .full decoded ∗
       ptsToUninit (decBuf + BitVec.ofNat 64 decoded.length) (decCap - decoded.length) ∗
       m.Block decBuf decCap ∗
       ptsToUninit ct2Buf 128 ∗ m.Block ct2Buf 128 ∗
       (if mac.length = 0 then emp else ptsTo macBuf .full mac ∗ m.Block macBuf mac.length) ∗
       m.Heap pa3 sa3 ∗ ctx ∗
       ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
       ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗
       ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel)
      tailPost := by
  ir_sep_apply (Entails.trans (auth_unpack_48 m.Block selfPtr authSelf) (bupd_intro _))
  ir_exists rkCap0; ir_exists mkCap0; ir_exists rkBuf0; ir_exists mkBuf0
  ir_pure_left ⟨_, hrk0_le, hrk0_63, hrk0_ne, hrk0_bnd, hmk0_le, hmk0_63, hmk0_ne, hmk0_bnd⟩
  ir_sep_apply (Entails.trans (spqrByteVecOwn_unpack m.Block (selfPtr + 0x30#64) dkSelf) (bupd_intro _))
  ir_exists dkCap; ir_exists dkBuf; ir_pure_left ⟨_, hdk_le, hdk_63, hdk_ne, hdk_bnd⟩
  ir_sep_apply (Entails.trans (spqrByteVecOwn_unpack m.Block (selfPtr + 0x48#64) ct1Self) (bupd_intro _))
  ir_exists ct1Cap; ir_exists ct1Buf; ir_pure_left ⟨_, hct1_le, hct1_63, hct1_ne, hct1_bnd⟩
  have hdk_nz : dkCap ≠ 0 := by pm_omega
  have hct1_nz : ct1Cap ≠ 0 := by pm_omega
  simp only [hdk_nz, hct1_nz, ↓reduceIte, BitVec.add_assoc]
  have hdec_sp : ptsTo decBuf .full decoded =
      (ptsTo decBuf .full ct2 ∗ ptsTo (decBuf + 128#64) .full mac) := by
    have h := ptsTo_append (addr := decBuf) (dq := .full) (bs1 := ct2) (bs2 := mac) (by pm_omega)
    rw [show ct2 ++ mac = decoded by rw [hct2_eq, hmac_eq, List.take_append_drop], hct2_len] at h; exact h
  ir_sep_rw [hdec_sp]
  ir_sep_rw [ptsTo_128_to_8x16 decBuf ct2 hct2_len]
  ir_alloca_split ct2Buf [16, 16, 16, 16, 16, 16, 16, 16]
  ir_alloca_split (ab 0 + 424#64) [672, 16, 16, 16, 16, 8, 8, 960, 16, 16, 16, 16, 16, 16, 16, 16, 8, 32, 24]
  set authBs0 := authBsOf rkCap0 rkBuf0 authSelf.rootKey.length mkCap0 mkBuf0 authSelf.macKey.length
  have hauth0_len : authBs0.length = 48 := by simp [authBs0]
  have hauth0_3x16 : ptsTo selfPtr .full authBs0 =
      (ptsTo selfPtr .full (authBs0.take 16) ∗
       ptsTo (selfPtr + 16#64) .full ((authBs0.drop 16).take 16) ∗
       ptsTo (selfPtr + 32#64) .full (authBs0.drop 32)) := by
    have h1 := ptsTo_append (addr := selfPtr) (dq := .full) (bs1 := authBs0.take 16) (bs2 := authBs0.drop 16) (by simp [hauth0_len])
    have h2 := ptsTo_append (addr := selfPtr + 16#64) (dq := .full) (bs1 := (authBs0.drop 16).take 16) (bs2 := (authBs0.drop 16).drop 16) (by simp [hauth0_len])
    rw [List.take_append_drop, show (authBs0.take 16).length = 16 by simp [hauth0_len]] at h1
    rw [List.take_append_drop, show ((authBs0.drop 16).take 16).length = 16 by simp [hauth0_len], List.drop_drop] at h2
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h2; rw [h1, h2]
  have hct1_16 : (ptsToU64 (selfPtr + 0x48#64) .full (BitVec.ofNat 64 ct1Cap) ∗
      ptsToU64 (selfPtr + 0x50#64) .full ct1Buf) =
      ptsTo (selfPtr + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 ct1Cap) ++ leBytes64 ct1Buf) := by
    change (ptsTo _ .full (leBytes64 _) ∗ ptsTo _ .full (leBytes64 _)) = _
    rw [ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_sep_rw [hauth0_3x16]; ir_sep_rw [hct1_16]
  simp only [BitVec.add_assoc]
  ir_enter; ir_steps; ir_branch hct1_ne960
  · exfalso; rw [hct1_len] at hct1_ne960; simp at hct1_ne960
  · ir_sep_rw [(ptsTo_128_to_8x16 decBuf ct2 hct2_len).symm]
    ir_sep_rw [hdec_sp.symm]
    ir_sep_apply (reclaim_byteVec_buf m hdec_le hdec_63)
    ir_sep_rw [hauth0_3x16.symm]; ir_sep_rw [hct1_16.symm]
    have hauth0_u : ptsTo selfPtr .full authBs0 ⊢ |==> ptsToUninit selfPtr 48 := by
      simpa only [hauth0_len] using ptsTo_uninit_of_full selfPtr authBs0
    ir_sep_apply hauth0_u
    ir_alloca_reclaim selfPtr [48, 8, 8, 8, 8, 8, 8, 8, 400]
    have hab_auth_j :
        (ptsTo (ab 0 + 1096#64) .full (leBytes128 (word128OfBytesLE (authBs0.take 16) 0)) ∗
         ptsTo (ab 0 + 1112#64) .full (leBytes128 (word128OfBytesLE ((authBs0.drop 16).take 16) 0)) ∗
         ptsTo (ab 0 + 1128#64) .full (leBytes128 (word128OfBytesLE (authBs0.drop 32) 0))) =
        ptsTo (ab 0 + 1096#64) .full authBs0 := by
      rw [leBytes128_eq_self _ (by simp [hauth0_len]), leBytes128_eq_self _ (by simp [hauth0_len]),
          leBytes128_eq_self _ (by simp [hauth0_len])]
      have h1 := ptsTo_append (addr := ab 0 + 1096#64) (dq := .full) (bs1 := authBs0.take 16) (bs2 := authBs0.drop 16) (by simp [hauth0_len])
      have h2 := ptsTo_append (addr := (ab 0 + 1096#64) + 16#64) (dq := .full) (bs1 := (authBs0.drop 16).take 16) (bs2 := (authBs0.drop 16).drop 16) (by simp [hauth0_len])
      rw [List.take_append_drop, show (authBs0.take 16).length = 16 by simp [hauth0_len]] at h1
      rw [List.take_append_drop, show ((authBs0.drop 16).take 16).length = 16 by simp [hauth0_len], List.drop_drop] at h2
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2; rw [h1, h2]
    have hab_ct1_sp :
        ptsTo (ab 0 + 1144#64) .full (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 ct1Cap) ++ leBytes64 ct1Buf) 0)) =
        (ptsToU64 (ab 0 + 1144#64) .full (BitVec.ofNat 64 ct1Cap) ∗ ptsToU64 (ab 0 + 1152#64) .full ct1Buf) := by
      rw [leBytes128_eq_self _ (by simp), ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; rfl
    have hct2_re :
        (ptsTo ct2Buf .full (leBytes128 (word128OfBytesLE (ct2.take 16) 0)) ∗
         ptsTo (ct2Buf + 16#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 16).take 16) 0)) ∗
         ptsTo (ct2Buf + 32#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 32).take 16) 0)) ∗
         ptsTo (ct2Buf + 48#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 48).take 16) 0)) ∗
         ptsTo (ct2Buf + 64#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 64).take 16) 0)) ∗
         ptsTo (ct2Buf + 80#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 80).take 16) 0)) ∗
         ptsTo (ct2Buf + 96#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 96).take 16) 0)) ∗
         ptsTo (ct2Buf + 112#64) .full (leBytes128 (word128OfBytesLE (ct2.drop 112) 0))) =
        ptsTo ct2Buf .full ct2 := by
      rw [leBytes128_eq_self _ (by simp [hct2_len]), leBytes128_eq_self _ (by simp [hct2_len]),
          leBytes128_eq_self _ (by simp [hct2_len]), leBytes128_eq_self _ (by simp [hct2_len]),
          leBytes128_eq_self _ (by simp [hct2_len]), leBytes128_eq_self _ (by simp [hct2_len]),
          leBytes128_eq_self _ (by simp [hct2_len]), leBytes128_eq_self _ (by simp [hct2_len]),
          ← ptsTo_128_to_8x16 ct2Buf ct2 hct2_len]
    ir_sep_rw [hab_auth_j]; ir_sep_rw [hab_ct1_sp]; ir_sep_rw [hct2_re]
    ir_sep_apply (Entails.trans (auth_pack_48_if m.Block (ab 0 + 1096#64) authSelf rkCap0 mkCap0 rkBuf0 mkBuf0
      (add_ofNat_bound (ptr := ab 0) (n1 := 1096) (n2 := 48) (by pm_omega))
      hrk0_le hrk0_63 hrk0_ne hrk0_bnd hmk0_le hmk0_63 hmk0_ne hmk0_bnd) (bupd_intro _))
    ir_enter; ir_steps
    ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full ct1Self)) with rvMc3
    · ir_sep_rw [ptsTo_128_to_8x16 ct2Buf ct2 hct2_len]
      ir_steps; ir_branch hdk_ne2400
      · exfalso; rw [hdk_len] at hdk_ne2400; simp at hdk_ne2400
      · ir_sep_rw [(ptsTo_128_to_8x16 ct2Buf ct2 hct2_len).symm]
        have hab_ct2_j := ptsTo_128_join_rt (ab 0 + 2136#64) ct2 hct2_len
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hab_ct2_j
        ir_sep_rw [hab_ct2_j]
        ir_enter; ir_branch hdk_z
        · exfalso; exact hdk_ne (by simpa using hdk_z)
        · ir_enter
          have hdk_r : ptsTo dkBuf .full dkSelf = ptsTo dkBuf .full wit.dkVec.toList := by rw [wit.hdk_eq]
          have hct1_r : ptsTo (ab 0 + 1176#64) .full ct1Self = ptsTo (ab 0 + 1176#64) .full wit.ct1Vec.toList := by rw [wit.hct1_eq]
          have hct2_r : ptsTo (ab 0 + 2136#64) .full ct2 = ptsTo (ab 0 + 2136#64) .full wit.ct2Vec.toList := by rw [wit.hct2_eq, hct2_eq]
          ir_sep_rw [hdk_r]; ir_sep_rw [hct1_r]; ir_sep_rw [hct2_r]
          ir_call (abiCallSpecSret 3 0 (mlKemDecapsCallSpec K deps.decapsSN
            dkBuf (ab 0 + 1176#64) (ab 0 + 2136#64) (ab 0 + 2272#64) .full .full .full
            wit.dkVec wit.ct1Vec wit.ct2Vec))
          · ir_sep_rw [hdk_r.symm]; ir_sep_rw [hct1_r.symm]; ir_sep_rw [hct2_r.symm]
            let ss0 := (K.decaps wit.dkVec wit.ct1Vec wit.ct2Vec).toList
            have hss0_len : ss0.length = 32 := (K.decaps wit.dkVec wit.ct1Vec wit.ct2Vec).toList_length
            ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
            · ir_steps
              ir_call (abiCallSpec 2 1 (rdlAllocSpecFlat m.Heap m.Block pa3 sa3 deps.allocSN)) with ss0Buf
              · ir_pure_left ⟨hss0_ne, _, _, hss0_bnd⟩
                simp only [show (BitVec.zeroExtend 64 32#32).toNat = 32 from rfl] at hss0_bnd ⊢
                set pa4 := pa3 - mallocPhysCost 32
                set sa4 := sa3 - mallocSlotsCost 32
                ir_steps; ir_branch hss0_z
                · exfalso; exact hss0_ne (by simpa using hss0_z)
                · have hct1_s_u : ptsTo (ab 0 + 1176#64) .full ct1Self ⊢ |==> ptsToUninit (ab 0 + 1176#64) 960 := by
                    simpa only [hct1_len] using ptsTo_uninit_of_full (ab 0 + 1176#64) ct1Self
                  have hct2_s_u : ptsTo (ab 0 + 2136#64) .full ct2 ⊢ |==> ptsToUninit (ab 0 + 2136#64) 128 := by
                    simpa only [hct2_len] using ptsTo_uninit_of_full (ab 0 + 2136#64) ct2
                  ir_sep_apply hct1_s_u; ir_sep_apply hct2_s_u
                  ir_alloca_split (ab 0 + 1176#64) [8, 8, 8, 8, 928]
                  ir_alloca_split (ab 0 + 2136#64) [8, 120]
                  ir_alloca_split ss0Buf [16, 16]
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]
                  ir_sep_rw [ptsTo_32_to_2x16 (ab 0 + 2272#64) ss0 hss0_len]
                  ir_enter; ir_steps
                  have hss0_j :
                      (ptsTo ss0Buf .full (leBytes128 (word128OfBytesLE (ss0.take 16) 0)) ∗
                       ptsTo (ss0Buf + 16#64) .full (leBytes128 (word128OfBytesLE (ss0.drop 16) 0))) =
                      ptsTo ss0Buf .full ss0 := by
                    rw [leBytes128_eq_self _ (by simp [hss0_len]), leBytes128_eq_self _ (by simp [hss0_len]),
                        ← ptsTo_32_to_2x16 ss0Buf ss0 hss0_len]
                  ir_sep_rw [hss0_j]
                  ir_sep_rw [(ptsTo_32_to_2x16 (ab 0 + 2272#64) ss0 hss0_len).symm]
                  have hss0_st_u : ptsTo (ab 0 + 2272#64) .full ss0 ⊢ |==> ptsToUninit (ab 0 + 2272#64) 32 := by
                    simpa only [hss0_len] using ptsTo_uninit_of_full (ab 0 + 2272#64) ss0
                  ir_sep_apply hss0_st_u
                  ir_alloca_split (ab 0 + 2272#64) [24, 8]
                  have hbe8_1 : ptsToU64 (ab 0 + 2136#64) .full (rev64 ep) =
                      ptsTo (ab 0 + 2136#64) .full (u64ToBeBytes ep) := by
                    unfold ptsToU64; rw [leBytes64_rev64_eq_u64ToBeBytes]
                  ir_sep_rw [hbe8_1]
                  have hscka_len : sckaKeyInfoPrefix.length = 33 := by decide
                  have hbe8_len : (u64ToBeBytes ep).length = 8 := by simp [u64ToBeBytes]
                  have hsl2_norm :
                      (ptsToU64 (ab 0 + 1176#64) .full ((ekCt2Callees deps).symAddr 15) ∗ ptsToU64 (ab 0 + 1184#64) .full (BitVec.zeroExtend 64 33#32) ∗
                       ptsToU64 (ab 0 + 1192#64) .full (ab 0 + 2136#64) ∗
                       ptsToU64 (ab 0 + 1200#64) .full (BitVec.zeroExtend 64 8#32)) =
                      (ptsToU64 (ab 0 + 1176#64) .full (pl.atomAddr sckaLabelAtom.id) ∗
                       ptsToU64 ((ab 0 + 1176#64) + 8#64) .full (BitVec.ofNat 64 sckaKeyInfoPrefix.length) ∗
                       ptsToU64 ((ab 0 + 1176#64) + 16#64) .full (ab 0 + 2136#64) ∗
                       ptsToU64 ((ab 0 + 1176#64) + 24#64) .full (BitVec.ofNat 64 (u64ToBeBytes ep).length)) := by
                    rw [show (ekCt2Callees deps).symAddr 15 = pl.atomAddr sckaLabelAtom.id by
                          unfold ekCt2Callees
                          simp [calleeEnvOfList, spqrRecvCt2ChunkMachCFG, VDec.Lift.symAddrOfSigs,
                            AtomSep.ObjLink.LinkPlacement.targetBase, sckaLabelAtom]; rfl,
                        show BitVec.zeroExtend 64 33#32 = BitVec.ofNat 64 sckaKeyInfoPrefix.length by simp [hscka_len],
                        show BitVec.zeroExtend 64 8#32 = BitVec.ofNat 64 (u64ToBeBytes ep).length by simp [hbe8_len]]
                    simp only [BitVec.add_assoc, BitVec.reduceAdd]
                  simp only [BitVec.add_assoc]
                  ir_sep_rw [hsl2_norm]
                  have htot41 : sckaKeyInfoPrefix.length + (u64ToBeBytes ep).length = 41 := by pm_omega
                  ir_call (abiCallSpec 3 1 (sliceConcat2CallSpecFlat m.Heap m.Block (ab 0 + 2272#64)
                    (ab 0 + 1176#64) (pl.atomAddr sckaLabelAtom.id) (ab 0 + 2136#64)
                    .full .discarded .full sckaKeyInfoPrefix (u64ToBeBytes ep) pa4 sa4 deps.concat2SN)) with rvC2
                  · let info := sckaKeyInfoPrefix ++ u64ToBeBytes ep
                    have hinfo_len : info.length = 41 := by simp [info, hscka_len, hbe8_len]
                    rw [htot41]
                    set pa5 := pa4 - optAllocPhysCost 41
                    set sa5 := sa4 - optAllocSlotsCost 41
                    ir_sep_apply (Entails.trans (spqrByteVecOwn_unpack m.Block (ab 0 + 2272#64) info) (bupd_intro _))
                    ir_exists infoCap; ir_exists infoBuf; ir_pure_left ⟨_, hinfo_le, hinfo_63, hinfo_ne, hinfo_bnd⟩
                    have hinfo_nz : infoCap ≠ 0 := by pm_omega
                    simp only [hinfo_nz, ↓reduceIte, BitVec.add_assoc]
                    ir_steps
                    ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
                    · ir_steps
                      ir_call (abiCallSpec 2 1 (rdlAllocZeroedSpecFlat m.Heap m.Block
                        pa5 sa5 deps.allocZeroedSN)) with sckaBuf
                      · ir_pure_left ⟨hscka_ne, _, _, hscka_bnd⟩
                        simp only [show (BitVec.zeroExtend 64 32#32).toNat = 32 from rfl] at hscka_bnd ⊢
                        set pa6 := pa5 - mallocPhysCost 32
                        set sa6 := sa5 - mallocSlotsCost 32
                        ir_steps; ir_branch hscka_z
                        · exfalso; exact hscka_ne (by simpa using hscka_z)
                        · have hscka_z_u : ptsTo sckaBuf .full (List.replicate 32 0#8) ⊢ |==> ptsToUninit sckaBuf 32 := by
                            simpa only [List.length_replicate] using ptsTo_uninit_of_full sckaBuf (List.replicate 32 0#8)
                          ir_sep_apply hscka_z_u
                          ir_enter
                          have hsalt_sym : (ekCt2Callees deps).symAddr 16 = pl.atomAddr zeroSalt32Atom.id := by
                            unfold ekCt2Callees
                            simp [calleeEnvOfList, spqrRecvCt2ChunkMachCFG, VDec.Lift.symAddrOfSigs,
                              AtomSep.ObjLink.LinkPlacement.targetBase, zeroSalt32Atom]; rfl
                          rw [hsalt_sym]
                          ir_call (abiCallSpec 8 1 (hkdfToSliceCallSpec F (m.Heap pa6 sa6) deps.hkdfSN
                            (pl.atomAddr zeroSalt32Atom.id) ss0Buf infoBuf sckaBuf .discarded .full .full
                            (List.replicate 32 0#8) ss0 info 32)) with rvHkdf
                          · let scka := hkdfToSliceUnchecked F (List.replicate 32 0#8) ss0 info 32
                            have hscka_len32 : scka.length = 32 := hkdfToSliceUnchecked_length F _ _ _ 32
                            ir_steps
                            ir_call (abiCallSpec 4 0 (authUpdateCallSpec F m.Heap m.Block (ab 0 + 1096#64) sckaBuf
                              .full authSelf ep scka pa6 sa6 (deps.authUpdatePhysNeed authSelf)
                              (deps.authUpdateSlotsNeed authSelf) deps.authUpdateSN))
                            · ir_exists pa7; ir_exists sa7; ir_pure_left ⟨hpa7, hsa7⟩
                              let auth' := authSelf.update F ep scka
                              obtain ⟨hrk_len', hmk_len'⟩ := authUpdate_lengths F authSelf ep scka
                              change auth'.rootKey.length = 32 at hrk_len'
                              change auth'.macKey.length = 32 at hmk_len'
                              ir_sep_apply (Entails.trans (auth_unpack_48 m.Block (ab 0 + 1096#64) auth') (bupd_intro _))
                              ir_exists rkCap'; ir_exists mkCap'; ir_exists rkBuf'; ir_exists mkBuf'
                              ir_pure_left ⟨_, hrk_le', hrk_63', hrk_ne', hrk_bnd', hmk_le', hmk_63', hmk_ne', hmk_bnd'⟩
                              have hrk_nz' : rkCap' ≠ 0 := by pm_omega
                              have hmk_nz' : mkCap' ≠ 0 := by pm_omega
                              simp only [hrk_nz', hmk_nz', ↓reduceIte]
                              have hbe8_u : ptsTo (ab 0 + 2136#64) .full (u64ToBeBytes ep) ⊢ |==> ptsToUninit (ab 0 + 2136#64) 8 := by
                                simpa only [hbe8_len] using ptsTo_uninit_of_full (ab 0 + 2136#64) (u64ToBeBytes ep)
                              ir_sep_apply hbe8_u
                              ir_alloca_reclaim (ab 0 + 1176#64) [8, 8, 8, 8, 928, 8, 120, 8]
                              ir_alloca_reclaim (ab 0 + 2280#64) [8, 8, 8, 24]
                              have hcall17 : ∀ (ct1Cap' : Nat) (ct1Buf' : BitVec 64) (pa8 sa8 : Nat),
                                  1088 ≤ ct1Cap' → ct1Cap' < 2 ^ 63 → ct1Buf' ≠ 0#64 → ct1Buf'.toNat + ct1Cap' ≤ 2 ^ 64 →
                                  pa7 - maxUpTo reallocPhysCost 2174 ≤ pa8 →
                                  sa7 - maxUpTo reallocSlotsCost 2174 ≤ sa8 →
                                  ct2Reaches deps ab tailPost 17
                                    [.i64 ct2Buf, .i64 ct1Buf', .i64 960#64, .i64 (rev64 ep),
                                     .i64 (BitVec.ofNat 64 mac.length), .i64 (BitVec.ofNat 64 decoded.length),
                                     .i64 ep, .i64 sckaBuf, .i64 infoBuf, .i64 dkBuf, .i64 macBuf,
                                     .i64 ss0Buf, .i64 (BitVec.ofNat 64 decCap), .i64 (BitVec.ofNat 64 dkCap),
                                     .i64 outPtr, .i64 decBuf]
                                    (ptsToUninit outPtr 0x1f8 ∗ ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
                                     PolyDecoderOwn m.Block (ab 0) .full dec1 ∗
                                     ptsToU64 (ab 0 + 400#64) .full (BitVec.ofNat 64 decCap) ∗ ptsToU64 (ab 0 + 408#64) .full decBuf ∗
                                     ptsToU64 (ab 0 + 416#64) .full (BitVec.ofNat 64 decoded.length) ∗
                                     ptsToUninit (ab 0 + 424#64) 672 ∗
                                     ptsTo (ab 0 + 1096#64) .full
                                       (authBsOf rkCap' rkBuf' auth'.rootKey.length mkCap' mkBuf' auth'.macKey.length) ∗
                                     ptsToU64 (ab 0 + 1144#64) .full (BitVec.ofNat 64 ct1Cap') ∗ ptsToU64 (ab 0 + 1152#64) .full ct1Buf' ∗
                                     ptsToU64 (ab 0 + 1160#64) .full 960#64 ∗
                                     ptsToUninit (ab 0 + 1168#64) 8 ∗ ptsToUninit (ab 0 + 1176#64) 1096 ∗
                                     ptsToU64 (ab 0 + 2272#64) .full (BitVec.ofNat 64 infoCap) ∗
                                     ptsToUninit (ab 0 + 2280#64) 48 ∗
                                     ptsTo sckaBuf .full scka ∗ m.Block sckaBuf 32 ∗
                                     ptsTo infoBuf .full info ∗ ptsToUninit (infoBuf + BitVec.ofNat 64 info.length) (infoCap - info.length) ∗ m.Block infoBuf infoCap ∗
                                     ptsTo ss0Buf .full ss0 ∗ m.Block ss0Buf 32 ∗
                                     ptsTo ct1Buf' .full ct1Self ∗ ptsToUninit (ct1Buf' + 960#64) (ct1Cap' - 960) ∗ m.Block ct1Buf' ct1Cap' ∗
                                     ptsTo dkBuf .full dkSelf ∗ ptsToUninit (dkBuf + BitVec.ofNat 64 dkSelf.length) (dkCap - dkSelf.length) ∗ m.Block dkBuf dkCap ∗
                                     ptsTo rkBuf' .full auth'.rootKey ∗ ptsToUninit (rkBuf' + BitVec.ofNat 64 auth'.rootKey.length) (rkCap' - auth'.rootKey.length) ∗ m.Block rkBuf' rkCap' ∗
                                     ptsTo mkBuf' .full auth'.macKey ∗ ptsToUninit (mkBuf' + BitVec.ofNat 64 auth'.macKey.length) (mkCap' - auth'.macKey.length) ∗ m.Block mkBuf' mkCap' ∗
                                     (if mac.length = 0 then emp else ptsTo macBuf .full mac ∗ m.Block macBuf mac.length) ∗
                                     ptsTo ct2Buf .full ct2 ∗ m.Block ct2Buf 128 ∗
                                     ptsToUninit decBuf decCap ∗ m.Block decBuf decCap ∗
                                     m.Heap pa8 sa8 ∗ ctx ∗
                                     ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
                                     ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗
                                     ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel)
                                    tailPost := fun ct1Cap' ct1Buf' pa8 sa8 hcap_ge hcap_63 hbuf'_ne hbuf'_bnd hpa8 hsa8 =>
                                VDec.IR.IRReaches.conseq (by sep_perm)
                                  (ek_ct2_b17_ok deps outPtr selfPtr chunkPtr dqChunk
                                    ⟨⟨ep, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ ep chunk pa sa ab tailPost
                                    dec1 auth' rkCap' mkCap' decCap dkCap ct1Cap' infoCap
                                    rkBuf' mkBuf' decBuf dkBuf ct1Buf' ct2Buf macBuf ss0Buf infoBuf sckaBuf
                                    scka ss0 info dkSelf ct1Self decoded ct2 mac hab0_bnd hab0_al8 hout_bnd hctl_ro_bnd
                                    hdec_ge128 hct2_eq hmac_eq hct2_len hmac_le32
                                    (by simpa only [← hct2_eq, ← hmac_eq] using wit.herr)
                                    (by simpa only [← hct2_eq, ← hmac_eq] using wit.hok)
                                    hrk_len' hmk_len' hrk_le' hrk_63' hrk_ne' hrk_bnd'
                                    hmk_le' hmk_63' hmk_ne' hmk_bnd' hdec_nz hdec_63 hdec_ne
                                    hdk_len hdk_le hdk_63 hdk_ne hct1_len hcap_ge hcap_63 hbuf'_ne hbuf'_bnd
                                    hinfo_len hinfo_le hinfo_63 hinfo_ne hscka_len32 hscka_ne hss0_len hss0_ne
                                    hct2_ne hmac_ok
                                    (ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
                                     ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8))
                                    htp pa8 sa8 (by pm_omega) (by pm_omega))
                              ir_steps; ir_branch hgrow
                              · have hcap_le1087 : ct1Cap ≤ 1087 := by
                                  have h := (ir_ls_u64_iff (BitVec.ofNat 64 ct1Cap - 960#64) 127#64).mp hgrow
                                  have hsub : (BitVec.ofNat 64 ct1Cap - 960#64).toNat = ct1Cap - 960 := by
                                    rw [BitVec.toNat_sub_of_le] <;>
                                      simp [BitVec.le_def, BitVec.toNat_ofNat] <;> pm_omega
                                  rw [hsub] at h; change ct1Cap - 960 ≤ 127 at h; pm_omega
                                let newCap := rawVecGrowCapGen 1 ct1Cap (960 + 128)
                                have hnew_ge : 1088 ≤ newCap := rawVecGrowCapGen_ge_req 1 ct1Cap 1088
                                have hnew_le : newCap ≤ 2174 := by
                                  dsimp only [newCap, rawVecGrowCapGen, VerifiedLibraries.RustStd.rawVecMinNonZeroCap]
                                  simp only [Nat.max_def]; split_ifs <;> pm_omega
                                ir_enter
                                ir_call (abiCallSpec 5 0 (doReserveGrowSpecFlat m.Heap m.Block (ab 0 + 1144#64) ct1Buf ct1Cap ct1Self pa7 sa7 deps.reallocSN))
                                · ir_exists ct1Buf'; ir_pure_left ⟨hbuf'_ne, _, _, hbuf'_bnd⟩
                                  ir_steps
                                  have hrc_p := le_maxUpTo reallocPhysCost hnew_le
                                  have hrc_s := le_maxUpTo reallocSlotsCost hnew_le
                                  simp only [Nat.one_mul, show (BitVec.zeroExtend 64 128#32).toNat = 128 from rfl,
                                    show (BitVec.zeroExtend 64 960#32).toNat = 960 from rfl] at hbuf'_bnd ⊢
                                  rw [hct1_len]
                                  exact VDec.IR.IRReaches.conseq (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
                                    (hcall17 newCap ct1Buf' (pa7 - reallocPhysCost newCap + freePhysRefund ct1Cap) (sa7 - reallocSlotsCost newCap)
                                      hnew_ge (by pm_omega) hbuf'_ne hbuf'_bnd (by pm_omega) (by pm_omega))
                                · exact ⟨ab 0 + 1144#64, ct1Buf, ct1Cap, ct1Self, pa7, sa7, by rw [doReserveGrowSpecFlat_eq]⟩
                                · exact ⟨rfl, add_ofNat_bound (ptr := ab 0) (n1 := 1144) (n2 := 16) (by pm_omega),
                                    rfl, rfl, by decide, by decide, by decide,
                                    by pm_omega, hct1_ne, by pm_omega,
                                    by simp only [Nat.one_mul, show (BitVec.zeroExtend 64 128#32).toNat = 128 from rfl, show (BitVec.zeroExtend 64 960#32).toNat = 960 from rfl]; dsimp only [MAX_MALLOC_REQ]; change newCap ≤ _; pm_omega,
                                    by simp only [Nat.one_mul, show (BitVec.zeroExtend 64 128#32).toNat = 128 from rfl, show (BitVec.zeroExtend 64 960#32).toNat = 960 from rfl]; have := le_maxUpTo reallocPhysCost hnew_le; exact Nat.le_trans this (by pm_omega),
                                    by simp only [Nat.one_mul, show (BitVec.zeroExtend 64 128#32).toNat = 128 from rfl, show (BitVec.zeroExtend 64 960#32).toNat = 960 from rfl]; have := le_maxUpTo reallocSlotsCost hnew_le; exact Nat.le_trans this (by pm_omega)⟩
                              · have hcap_ge1088 : 1088 ≤ ct1Cap := by
                                  by_contra hlt
                                  have ht := (ir_ls_u64_iff (BitVec.ofNat 64 ct1Cap - 960#64) 127#64).mpr (by
                                    rw [BitVec.toNat_sub_of_le] <;>
                                      simp [BitVec.le_def, BitVec.toNat_ofNat] <;> pm_omega)
                                  rw [ht] at hgrow; cases hgrow
                                ir_enter
                                exact VDec.IR.IRReaches.conseq (by rw [hct1_len]; sep_perm)
                                  (hcall17 ct1Cap ct1Buf pa7 sa7 hcap_ge1088 hct1_63 hct1_ne hct1_bnd (by pm_omega) (by pm_omega))
                            · exact ⟨rfl, rfl, rfl, by simp [hscka_len32],
                                by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; pm_omega,
                                add_ofNat_bound (ptr := ab 0) (n1 := 1096) (n2 := 48) (by pm_omega),
                                by pm_omega, by rw [hscka_len32]; exact hroot_max, by pm_omega, by pm_omega⟩
                          · exact ⟨rfl, by simp, rfl, by simp [hss0_len], rfl, by simp [hinfo_len], rfl, by decide,
                              by simp, by simp [hss0_len], by simp [hinfo_len], by decide,
                              by simp; pm_omega, by simp [hss0_len]; pm_omega, by simp [hinfo_len]; pm_omega, by pm_omega⟩
                      · simp only [show (BitVec.zeroExtend 64 32#32).toNat = 32 from rfl]
                        exact ⟨by decide, by decide, by decide, by decide, by pm_omega, by pm_omega⟩
                  · exact Or.inl ⟨ab 0 + 2272#64, ab 0 + 1176#64, pl.atomAddr sckaLabelAtom.id, ab 0 + 2136#64,
                      sckaKeyInfoPrefix, u64ToBeBytes ep, pa4, sa4, by rw [sliceConcat2CallSpecFlat_eq]⟩
                  · exact ⟨rfl, rfl, rfl,
                      add_ofNat_bound (ptr := ab 0) (n1 := 2272) (n2 := 24) (by pm_omega),
                      add_ofNat_bound (ptr := ab 0) (n1 := 1176) (n2 := 32) (by pm_omega),
                      by pm_omega,
                      add_ofNat_bound (ptr := ab 0) (n1 := 2136) (n2 := 8) (by pm_omega),
                      by rw [htot41]; dsimp only [MAX_MALLOC_REQ]; pm_omega,
                      by rw [htot41]; pm_omega, by rw [htot41]; pm_omega⟩
              · simp only [show (BitVec.zeroExtend 64 32#32).toNat = 32 from rfl]
                exact ⟨by decide, by decide, by decide, by decide, by pm_omega, by pm_omega⟩
          · exact ⟨rfl, rfl, rfl, rfl, by pm_omega,
              add_ofNat_bound (ptr := ab 0) (n1 := 1176) (n2 := 960) (by pm_omega),
              add_ofNat_bound (ptr := ab 0) (n1 := 2136) (n2 := 128) (by pm_omega),
              add_ofNat_bound (ptr := ab 0) (n1 := 2272) (n2 := 32) (by pm_omega)⟩
    · exact ⟨by simp [hct1_len], add_ofNat_bound (ptr := ab 0) (n1 := 1176) (n2 := 960) (by pm_omega), by change ct1Buf.toNat + 960 ≤ 2 ^ 64; pm_omega⟩

/-! ## 6. Main Theorem (`ek_sent_ct1_recv_recv_ct2_chunk_ok`) -/

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 2000 in
/-- `AbiCallOk` for `EkSentCt1Received::recv_ct2_chunk` (`ekSentCt1RecvRecvCt2ChunkAtom`). -/
public theorem ek_sent_ct1_recv_recv_ct2_chunk_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F))
    (epoch : Epoch) (chunk : Chunk)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id) ctx
      (ekSentCt1RecvRecvCt2ChunkSpec F K m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
        self epoch chunk physAvail slotsAvail
        (ekSentCt1PhysNeed deps self) (ekSentCt1SlotsNeed deps self) (ekSentCt1StackNeed deps)) := by
  have hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hro_scka : ctx ⊢ RODataAtomLoaded sckaLabelAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hro_salt : ctx ⊢ RODataAtomLoaded zeroSalt32Atom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hro_ct : ctx ⊢ RODataAtomLoaded ctLabelAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hnoVen : ∀ r ∈ ekSentCt1RecvRecvCt2ChunkAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      pl.veneerAt ekSentCt1RecvRecvCt2ChunkAtom.id r.offset = none := by
    intro r hr hk
    have hall : (ekSentCt1RecvRecvCt2ChunkAtom.relocs.all fun x =>
        !(x.kind == .call26 || x.kind == .jump26) ||
        decide (x.offset ∈ [0x50, 0x5c, 0x68, 0x94, 0xa8, 0xd8, 0xec, 0xfc, 0x110, 0x114, 0x120, 0x194,
             0x1dc, 0x1e0, 0x1ec, 0x238, 0x240, 0x24c, 0x280, 0x294, 0x31c, 0x344, 0x358,
             0x394, 0x3a0, 0x3b0, 0x4c4, 0x4dc, 0x4f8, 0x50c, 0x51c, 0x534, 0x548, 0x55c,
             0x570, 0x584, 0x594, 0x5d4, 0x5dc, 0x60c, 0x618, 0x65c, 0x670, 0x680, 0x698,
             0x6ac, 0x6c0, 0x6d0, 0x838, 0x84c, 0x870, 0x888, 0x8a4, 0x8c8, 0x8d8, 0x8e4])) = true := by
      dsimp only [ekSentCt1RecvRecvCt2ChunkAtom]; rw [spqrRecvCt2Chunk_relocs_eq]; decide
    have hr' := List.all_eq_true.mp hall r hr
    have hck : (r.kind == .call26 || r.kind == .jump26) = true := by rcases hk with h | h <;> simp [h]
    simp only [hck, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hr'
    exact hpl.ven_ek_sent_ct1 r.offset hr'
  let mcs := max 16 (max deps.addChunkSN (max deps.decodedMsgSN (ekSentCt1MidSN deps)))
  have lM : ∀ {a b : Nat}, a ≤ max a b := Nat.le_max_left _ _
  have rM : ∀ {x a b : Nat}, x ≤ b → x ≤ max a b := fun h => Nat.le_trans h (Nat.le_max_right _ _)
  have mid : ∀ {x : Nat}, x ≤ ekSentCt1MidSN deps → x ≤ mcs := fun h => rM (rM (rM h))
  let callees : CalleeEnv := ekCt2Callees deps
  have hcallees : VDec.Lift.CalleeAbiEnv onExit ekSentCt1RecvRecvCt2ChunkAtom pl ctx mcs
      spqrRecvCt2ChunkMachCFG.symSigs callees spqrRecvCt2ChunkMachCFG.sretSyms := by
    apply calleeAbiEnv_ofList; intro i sym hget
    match i with
    | 0 =>
      cases hget
      exact calleeEntryOk_abi (symId := 0) (symName := rustAllocSym) (argCount := 2) (retCount := 1) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨pa', sa', hs⟩ => ⟨_, hs, {}, mid lM, deps.alloc_ok pa' sa'⟩
    | 1 =>
      cases hget
      exact calleeEntryOk_abi (symId := 1) (symName := rustDeallocSym) (argCount := 3) (retCount := 0) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨ptr, req, pa', sa', hs⟩ => ⟨_, hs, {}, mid (rM (rM lM)), deps.dealloc_no_refund_ok ptr req pa' sa'⟩
    | 2 =>
      cases hget
      exact calleeEntryOk_abi (symId := 2) (symName := rustAllocZeroedSym) (argCount := 2) (retCount := 1) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨pa', sa', hs⟩ => ⟨_, hs, {}, mid (rM lM), deps.alloc_zeroed_ok pa' sa'⟩
    | 3 =>
      cases hget
      exact calleeEntryOk_abi (symId := 3) (symName := rustNoAllocShimSym) (argCount := 0) (retCount := 0) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ hs => ⟨_, hs, {}, Nat.zero_le _, deps.shim_ok⟩
    | 4 =>
      cases hget
      exact calleeEntryOk_abi_sret (symId := 4) (symName := extLibcruxHmacSym) (argCount := 7) (retCount := 0) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨sretP, keyP, dataP, key, data, pa', sa', hs⟩ =>
          ⟨_, hs, {}, mid (rM (rM (rM (rM (rM (rM (rM (rM (rM lM))))))))),
            deps.hmac_ok sretP keyP dataP .full .full key data pa' sa'⟩
    | 5 =>
      cases hget
      exact calleeEntryOk_abi (symId := 5) (symName := spqrAuthUpdateSym) (argCount := 4) (retCount := 0) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨selfP, kP, auth, ep', k, pa', sa', hk32, hs⟩ =>
          ⟨_, hs, {}, mid (rM (rM (rM (rM (rM (rM (rM lM))))))),
            deps.auth_update_ok selfP kP .full auth ep' k pa' sa' hk32⟩
    | 6 =>
      cases hget
      exact calleeEntryOk_abi_sret (symId := 6) (symName := extMlKemDecapsSym) (argCount := 3) (retCount := 0) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨dkP, ct1P, ct2P, sretP, dkV, ct1V, ct2V, hs⟩ =>
          ⟨_, hs, {}, mid (rM (rM (rM (rM lM)))),
            deps.decaps_ok dkP ct1P ct2P sretP .full .full .full dkV ct1V ct2V⟩
    | 7 =>
      cases hget
      exact calleeEntryOk_abi_sret (symId := 7) (symName := spqrPolyDecoderDecodedMsgSym) (argCount := 1) (retCount := 0) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨selfP, sretP, dq, dec, opt, pa', sa', hs⟩ =>
          ⟨_, hs, {}, rM (rM lM), deps.poly_decoded_msg_ok selfP sretP dq dec opt pa' sa'⟩
    | 8 =>
      cases hget
      exact calleeEntryOk_abi (symId := 8) (symName := spqrPolyDecoderAddChunkSym) (argCount := 2) (retCount := 0) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨selfP, chunkP, dq, dec, dec', chk, pa', sa', hs⟩ =>
          ⟨_, hs, {}, rM lM, deps.poly_add_chunk_ok selfP chunkP dq dec dec' chk pa' sa'⟩
    | 9 =>
      cases hget
      exact calleeEntryOk_abi (symId := 9) (symName := "memcpy") (argCount := 3) (retCount := 1) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨bs, hs⟩ => ⟨_, hs, {}, Nat.zero_le _, deps.memcpy_ok .full bs⟩
    | 10 =>
      cases hget
      exact calleeEntryOk_abi_atom (symId := 10) (calleeId := dropGlueSortedSet16Atom.id) (argCount := 1) (retCount := 0) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨ptr, sets, pa', sa', h16, hs⟩ =>
          ⟨_, hs, {}, mid (rM (rM (rM (rM (rM (rM (rM (rM (rM (Nat.le_max_right _ _)))))))))),
            deps.drop_sorted_set16_ok ptr sets pa' sa' h16⟩
    | 11 =>
      cases hget
      exact calleeEntryOk_abi_atom (symId := 11) (calleeId := spqrDoReserveAtom.id) (argCount := 5) (retCount := 0) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨selfP, oldP, oldCap, bs, pa', sa', hs⟩ =>
          ⟨_, hs, {}, mid (rM (rM (rM lM))),
            deps.do_reserve_grow_ok hpl hctx selfP oldP 1 1 oldCap bs pa' sa'⟩
    | 12 =>
      cases hget
      exact calleeEntryOk_abi_atom (symId := 12) (calleeId := hkdfToSliceAtom.id) (argCount := 8) (retCount := 1) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨pa', sa', sP, iP, nP, oP, s, ikm, info, len, hs⟩ =>
          ⟨_, hs, {}, mid (rM (rM (rM (rM (rM (rM lM)))))),
            deps.hkdf_to_slice_ok pa' sa' sP iP nP oP .discarded .full .full s ikm info len⟩
    | 13 =>
      cases hget
      exact calleeEntryOk_abi_atom (symId := 13) (calleeId := isNonZeroAtom.id) (argCount := 1) (retCount := 1) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ hs => ⟨_, hs, {}, lM, deps.is_non_zero_ok⟩
    | 14 =>
      cases hget
      exact calleeEntryOk_abi_atom (symId := 14) (calleeId := sliceConcatAtom.id) (argCount := 3) (retCount := 1) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ hspec => by
          rcases hspec with ⟨sret, slicesP, p0, p1, s0, s1, pa', sa', hs⟩ |
            ⟨sret, slicesP, p0, p1, p2, s0, s1, s2, pa', sa', hs⟩
          · exact ⟨_, hs, {}, mid (rM (rM (rM (rM (rM lM))))),
              deps.slice_concat2_ok sret slicesP p0 p1 .full .discarded .full s0 s1 pa' sa'⟩
          · exact ⟨_, hs, {}, mid (rM (rM (rM (rM (rM (rM (rM (rM lM)))))))),
              deps.slice_concat3_ok sret slicesP p0 p1 p2 .full .discarded .full .full s0 s1 s2 pa' sa'⟩
    | 15 | 16 | 17 => cases hget; exact calleeEntryOk_data
    | _ + 18 => cases hget
  apply abiCallOk_frame_ctx
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16 ekSentCt1RecvRecvCt2ChunkAtom
    spqrRecvCt2ChunkMachCFG spqrRecvCt2ChunkHints spqrRecvCt2ChunkIR callees _ 4 0 mcs
    hcode spqrRecvCt2Chunk_decompiled spqrRecvCt2Chunk_all64 rfl rfl rfl rfl {} hcallees ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (Nat.zero_le _))
  intro ab args hab
  rcases hab with ⟨hab_bnds, hab_mod⟩
  rcases hab_bnds 0 2328 rfl with ⟨_, hab0_bnd⟩
  have hab0_al8 : (ab 0).toNat % 8 = 0 := by have h := hab_mod 0 _ rfl; pm_omega
  dsimp only [USER_VA_LIMIT] at hab0_bnd
  have hab0_bnd64 : (ab 0).toNat + 2328 ≤ 2 ^ 64 := by pm_omega
  have hpack_none : ∀ {vs : List VDec.IR.Val} {P tp : List VDec.IR.Val → SepProp} {spec : AbiSpec},
      VDec.Lift.packArgsAux {} 0 4 vs = none →
      IRReaches spqrRecvCt2ChunkIR callees ab P spqrRecvCt2ChunkIR.entry vs
        ((abiCallSpec 4 0 spec).pre vs ∗ VDec.IR.allocasUninit ab spqrRecvCt2ChunkIR.allocas 0) (tailPost := tp) := by
    intro vs P tp spec hv
    simp only [abiCallSpec, VDec.Lift.abiCallPre, hv, Option.elim]
    exact IRReaches.pure_left False.elim
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩
  · exact hpack_none rfl
  · cases a0 <;> exact hpack_none rfl
  · cases a0 <;> cases a1 <;> exact hpack_none rfl
  · cases a0 <;> cases a1 <;> cases a2 <;> exact hpack_none rfl
  swap
  · cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> exact hpack_none rfl
  cases a0 with | i64 x0 => _ | _ => exact hpack_none rfl
  cases a1 with | i64 x1 => _ | _ => exact hpack_none rfl
  cases a2 with | i64 x2 => _ | _ => exact hpack_none rfl
  cases a3 with | i64 x3 => _ | _ => exact hpack_none rfl
  dsimp only [abiCallSpec, VDec.Lift.abiCallPre, VDec.Lift.packArgsAux, Option.elim,
    ekSentCt1RecvRecvCt2ChunkSpec, VDec.IR.allocasUninit, spqrRecvCt2ChunkIR]
  simp only [sepConj_emp]
  -- Extract pure hypotheses & rodata atoms
  ir_pure_left ⟨hx0, hx1, hx2, hx3, hnp, hd_wf0, hroot_or,
    hout_al, hout_bnd, hself_al, hself_bnd, hchk_bnd, hpa, hsa⟩
  change x0 = outPtr at hx0; change x1 = selfPtr at hx1; change x2 = epoch at hx2; change x3 = chunkPtr at hx3
  rw [hx0, hx1, hx2, hx3]
  have hroot_max : self.uc.auth.rootKey.length + 32 ≤ MAX_MALLOC_REQ :=
    req_le_max_of_phys_avail (Nat.le_trans (deps.auth_update_phys_ge self.uc.auth) (by dsimp only [ekSentCt1PhysNeed] at hpa; pm_omega)) hroot_or
  rcases self with ⟨⟨epSelf, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩
  obtain ⟨hep, dec1, optMsg, hadd, hmsg, hbranch⟩ := unpack_ekSentCt1_nonPanic hnp
  dsimp only [spqrPolyApi, spqrAuthApi] at *
  have hep' : epSelf = epoch := hep.symm
  subst epSelf
  let tailPost : List VDec.IR.Val → SepProp := abiCallPost
    { stackNeed := (ekSentCt1RecvRecvCt2ChunkSpec F K m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
        ⟨⟨epoch, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ epoch chunk physAvail slotsAvail
        (ekSentCt1PhysNeed deps ⟨⟨epoch, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩)
        (ekSentCt1SlotsNeed deps ⟨⟨epoch, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩)
        (ekSentCt1StackNeed deps)).stackNeed
      pre := fun rb => ctx ∗ (ekSentCt1RecvRecvCt2ChunkSpec F K m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
        ⟨⟨epoch, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ epoch chunk physAvail slotsAvail
        (ekSentCt1PhysNeed deps ⟨⟨epoch, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩)
        (ekSentCt1SlotsNeed deps ⟨⟨epoch, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩)
        (ekSentCt1StackNeed deps)).pre rb
      post := (ekSentCt1RecvRecvCt2ChunkSpec F K m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
        ⟨⟨epoch, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ epoch chunk physAvail slotsAvail
        (ekSentCt1PhysNeed deps ⟨⟨epoch, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩)
        (ekSentCt1SlotsNeed deps ⟨⟨epoch, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩)
        (ekSentCt1StackNeed deps)).post }
    [.i64 outPtr, .i64 selfPtr, .i64 epoch, .i64 chunkPtr] 0
  change IRReaches spqrRecvCt2ChunkIR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 2328 ∗ emp) 0 _ _ tailPost
  -- Extract the 3 rodata atoms from `ctx`
  ir_sep_apply (Entails.trans (rodata_3_extract hctx) (bupd_intro _))
  ir_pure_left ⟨hscka_ro_bnd, hsalt_ro_bnd, hctl_ro_bnd⟩
  set roCell : SepProp :=
    ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
    ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗
    ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel
  -- Unpack `ChunkedEkSentCt1ReceivedOwn` and relocate `receivingCt2`
  have hunpack_self :
      ChunkedEkSentCt1ReceivedOwn m.Block selfPtr .full ⟨⟨epoch, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ ⊢
        (AuthenticatorOwn m.Block selfPtr .full authSelf ∗
         SpqrByteVecOwn m.Block (selfPtr + 0x30#64) .full dkSelf ∗
         SpqrByteVecOwn m.Block (selfPtr + 0x48#64) .full ct1Self ∗
         ptsToU64 (selfPtr + 0x60#64) .full epoch ∗
         PolyDecoderOwn m.Block (selfPtr + 0x68#64) .full receivingCt2) := by
    unfold ChunkedEkSentCt1ReceivedOwn UnchunkedEkSentCt1ReceivedOwn
    dsimp only [spqrPolyApi, spqrAuthApi]
    apply pure_sepConj_elim_left; intro _
    rw [sepConj_assoc]
    apply pure_sepConj_elim_left; intro _
    sep_perm
  ir_sep_apply (Entails.trans hunpack_self (bupd_intro _))
  have hdec0_bnd := add_ofNat_bound (ptr := selfPtr) (n1 := 0x68) (n2 := 0x190) (by pm_omega)
  ir_sep_apply (Entails.trans (relocatable_polyDecoderOwn m.Block receivingCt2 (selfPtr + 0x68#64) hdec0_bnd) (bupd_intro _))
  ir_exists dec0Bs; ir_exists Hdec0; ir_pure_left ⟨hdec0_len, hdec0_rec⟩
  -- B0: check `self.uc.epoch == epoch` -> B1
  ir_enter; ir_steps; ir_branch hep_ne0
  · exfalso; simp at hep_ne0
  · -- B1: memcpy(ab 0, self+0x68, 400), add_chunk, decoded_message
    ir_alloca_split (ab 0) [400, 24, 1904]
    ir_enter
    ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full dec0Bs)) with rvMc0
    · ir_steps
      have hdec0_u : ptsTo (selfPtr + 0x68#64) .full dec0Bs ⊢ |==> ptsToUninit (selfPtr + 0x68#64) 400 := by
        simpa only [hdec0_len] using ptsTo_uninit_of_full (selfPtr + 0x68#64) dec0Bs
      ir_sep_apply hdec0_u
      ir_sep_apply (Entails.trans (hdec0_rec (ab 0) (by pm_omega)) (bupd_intro _))
      ir_call (abiCallSpec 2 0 (polyDecoderAddChunkCallSpec m.Heap m.Block (ab 0) chunkPtr dqChunk
        receivingCt2 dec1 chunk physAvail slotsAvail deps.addChunkPhysNeed deps.addChunkSlotsNeed deps.addChunkSN))
      · ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1, hwf_dec1, hpts_eq⟩
        have hd_wf1 : DecoderRecvWf dec1 := ⟨hwf_dec1, by rw [hpts_eq]; exact hd_wf0.2⟩
        ir_steps
        ir_call (abiCallSpecSret 1 0 (polyDecoderDecodedMsgCallSpec m.Heap m.Block (ab 0) (ab 0 + 400#64)
          .full dec1 optMsg pa1 sa1 (deps.decodedMsgPhysNeed dec1.ptsNeeded) (deps.decodedMsgSlotsNeed dec1.ptsNeeded)
          deps.decodedMsgSN))
        · ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2, hsa2⟩
          rw [hpts_eq] at hpa2 hsa2
          ir_steps
          cases optMsg with
          | none =>
            -- `optMsg = none` -> B6 (`stillReceiving`) -> B56 (`.ret []`)
            have hres_still :
                ((⟨⟨epoch, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ :
                  CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F)).recv_ct2_chunk K epoch chunk) =
                  .ok (.stillReceiving ⟨⟨epoch, authSelf, dkSelf, ct1Self⟩, dec1⟩) := hbranch
            dsimp only [SpqrOptByteVecOwn]
            ir_exists optTail; ir_pure_left ⟨_, hoptTail⟩
            have hopt_u : ptsTo ((ab 0 + 400#64) + 8#64) .full optTail ⊢ |==> ptsToUninit (ab 0 + 408#64) 16 := by
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              simpa only [hoptTail] using ptsTo_uninit_of_full (ab 0 + 408#64) optTail
            ir_sep_apply hopt_u
            ir_steps; ir_branch hbr_none
            · -- B6: relocate `dec1` (400B -> `ab 0 + 672`) & `auth_dk_ct1` (96B -> `ab 0 + 568`), copy `ep` (`ab 0 + 664`), memcpy 504B to `outPtr`!
              ir_alloca_reclaim (ab 0 + 400#64) [8, 16, 1904]
              ir_alloca_split (ab 0 + 400#64) [168, 16, 16, 16, 16, 16, 16, 8, 400, 1256]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              ir_sep_apply (Entails.trans (relocatable_polyDecoderOwn m.Block dec1 (ab 0) (by pm_omega)) (bupd_intro _))
              ir_exists dec1Bs; ir_exists Hdec1; ir_pure_left ⟨hdec1_len, hdec1_rec⟩
              have hrel_uc := relocatable_auth_dk_ct1 m.Block
                (⟨epoch, authSelf, dkSelf, ct1Self⟩ : CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSentCt1Received (spqrAuthApi F))
                selfPtr (by pm_omega)
              dsimp only at hrel_uc
              ir_sep_apply (Entails.trans hrel_uc (bupd_intro _))
              ir_exists uc96; ir_exists Huc; ir_pure_left ⟨huc96_len, huc96_rec⟩
              ir_enter
              ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full dec1Bs)) with rvMc1
              · ir_sep_rw [ptsTo_96_to_6x16 selfPtr uc96 huc96_len]
                ir_steps
                -- Join `ab 0 + 568..1072` into `still504 = uc96 ++ leBytes64 epoch ++ dec1Bs`!
                set still504 := uc96 ++ leBytes64 epoch ++ dec1Bs
                have h504_len : still504.length = 504 := by simp [still504, huc96_len, hdec1_len]
                have huc_j := ptsTo_96_join_rt (ab 0 + 568#64) uc96 huc96_len
                simp only [BitVec.add_assoc, BitVec.reduceAdd] at huc_j
                have h504_j :
                    (ptsTo (ab 0 + 568#64) .full uc96 ∗
                     ptsToU64 (ab 0 + 664#64) .full epoch ∗
                     ptsTo (ab 0 + 672#64) .full dec1Bs) =
                    ptsTo (ab 0 + 568#64) .full still504 := by
                  dsimp only [still504]; rw [List.append_assoc]
                  have h1 := ptsTo_append (addr := ab 0 + 568#64) (dq := .full)
                    (bs1 := uc96) (bs2 := leBytes64 epoch ++ dec1Bs) (by simp [huc96_len, hdec1_len])
                  have h2 := ptsTo_append (addr := (ab 0 + 568#64) + 96#64) (dq := .full)
                    (bs1 := leBytes64 epoch) (bs2 := dec1Bs) (by simp [hdec1_len])
                  rw [huc96_len] at h1; rw [AtomSep.Pure.leBytes64_length] at h2
                  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
                  rw [h1, h2]; rfl
                ir_sep_rw [huc_j]; ir_sep_rw [h504_j]
                ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full still504)) with rvMc2
                · ir_steps
                  -- Split `outPtr` back into `uc96` + `epoch` + `dec1Bs`
                  have hout_sp :
                      ptsTo outPtr .full still504 =
                        (ptsTo outPtr .full uc96 ∗
                         ptsToU64 (outPtr + 0x60#64) .full epoch ∗
                         ptsTo (outPtr + 0x68#64) .full dec1Bs) := by
                    dsimp only [still504]; rw [List.append_assoc]
                    have h1 := ptsTo_append (addr := outPtr) (dq := .full)
                      (bs1 := uc96) (bs2 := leBytes64 epoch ++ dec1Bs) (by simp [huc96_len, hdec1_len])
                    have h2 := ptsTo_append (addr := outPtr + 96#64) (dq := .full)
                      (bs1 := leBytes64 epoch) (bs2 := dec1Bs) (by simp [hdec1_len])
                    rw [huc96_len] at h1; rw [AtomSep.Pure.leBytes64_length] at h2
                    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
                    rw [h1, h2]; rfl
                  ir_sep_rw [hout_sp]
                  ir_sep_rw [(ptsTo_96_to_6x16 selfPtr uc96 huc96_len).symm]
                  have huc_u : ptsTo selfPtr .full uc96 ⊢ |==> ptsToUninit selfPtr 96 := by
                    simpa only [huc96_len] using ptsTo_uninit_of_full selfPtr uc96
                  ir_sep_apply huc_u
                  ir_alloca_reclaim selfPtr [96, 8, 400]
                  have h504_u : ptsTo (ab 0 + 568#64) .full still504 ⊢ |==> ptsToUninit (ab 0 + 568#64) 504 := by
                    simpa only [h504_len] using ptsTo_uninit_of_full (ab 0 + 568#64) still504
                  have hdec1_u : ptsTo (ab 0) .full dec1Bs ⊢ |==> ptsToUninit (ab 0) 400 := by
                    simpa only [hdec1_len] using ptsTo_uninit_of_full (ab 0) dec1Bs
                  ir_sep_apply h504_u; ir_sep_apply hdec1_u
                  ir_alloca_reclaim (ab 0) [400, 168, 504, 1256]
                  ir_sep_apply (Entails.trans (huc96_rec outPtr (by pm_omega)) (bupd_intro _))
                  ir_sep_apply (Entails.trans (hdec1_rec (outPtr + 0x68#64) (add_ofNat_bound (ptr := outPtr) (n1 := 0x68) (n2 := 0x190) (by pm_omega))) (bupd_intro _))
                  have hstill_pack :
                      (AuthenticatorOwn m.Block outPtr .full authSelf ∗
                       SpqrByteVecOwn m.Block (outPtr + 0x30#64) .full dkSelf ∗
                       SpqrByteVecOwn m.Block (outPtr + 0x48#64) .full ct1Self ∗
                       ptsToU64 (outPtr + 0x60#64) .full epoch ∗
                       PolyDecoderOwn m.Block (outPtr + 0x68#64) .full dec1) ⊢
                      EkSentCt1RecvCt2ResOwn m.Block outPtr .full
                        ((⟨⟨epoch, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ :
                          CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F)).recv_ct2_chunk K epoch chunk) := by
                    rw [hres_still]
                    unfold EkSentCt1RecvCt2ResOwn ChunkedEkSentCt1ReceivedOwn UnchunkedEkSentCt1ReceivedOwn
                    dsimp only [spqrPolyApi, spqrAuthApi]
                    apply pure_sepConj_intro_left hd_wf1
                    apply pure_sepConj_intro_left hout_bnd
                    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left (by pm_omega) Entails.rfl))
                    sep_perm
                  ir_sep_apply (Entails.trans hstill_pack (bupd_intro _))
                  ir_enter
                  dsimp only [tailPost, abiCallPost, VDec.Lift.packArgsAux, Option.elim, ekSentCt1RecvRecvCt2ChunkSpec]
                  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pa2))
                  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ sa2))
                  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
                    ⟨by dsimp only [ekSentCt1PhysNeed]; pm_omega, by dsimp only [ekSentCt1SlotsNeed]; pm_omega⟩ Entails.rfl))
                  sep_cancel
                · exact ⟨still504, rfl⟩
                · exact ⟨by simp [h504_len], hout_bnd, add_ofNat_bound (ptr := ab 0) (n1 := 568) (n2 := 504) (by pm_omega)⟩
              · exact ⟨dec1Bs, rfl⟩
              · exact ⟨by simp [hdec1_len], add_ofNat_bound (ptr := ab 0) (n1 := 672) (n2 := 400) (by pm_omega),
                  by change (ab 0).toNat + 400 ≤ 2 ^ 64; pm_omega⟩
            · exfalso; revert hbr_none; decide
          | some decoded =>
            -- `optMsg = some decoded`: unpack `EkSentCt1SomeWitness`!
            obtain ⟨wit⟩ := hbranch
            have hdec_ge128 : 128 ≤ decoded.length := wit.hlen_ge
            let ct2 := decoded.take 128
            let mac := decoded.drop 128
            have hct2_len : ct2.length = 128 := by simp [ct2]; pm_omega
            have hmac_len : mac.length = decoded.length - 128 := by simp [mac]
            have hmac_le32 : mac.length ≤ 32 := wit.hmac_le
            have hdec_le160 : decoded.length ≤ 160 := by pm_omega
            have hdk_len : dkSelf.length = 2400 := by rw [← wit.hdk_eq]; exact wit.dkVec.toList_length
            have hct1_len : ct1Self.length = 960 := by rw [← wit.hct1_eq]; exact wit.ct1Vec.toList_length
            -- Unpack `SpqrOptByteVecOwn (some decoded)` at `ab 0 + 400`
            ir_sep_apply (Entails.trans (spqrOptByteVecOwn_some_elim m.Block (ab 0 + 400#64) decoded) (bupd_intro _))
            ir_exists decCap; ir_exists decBuf
            ir_pure_left ⟨_, hdec_le, hdec_63, hdec_ne, hdec_bnd⟩
            have hdec_nz : decCap ≠ 0 := by pm_omega
            simp only [hdec_nz, ↓reduceIte]
            ir_steps; ir_branch hbr_niche
            · exfalso; rw [ir_add_z_iff] at hbr_niche
              exact (cap_ne_niche_words hdec_63).1 ((add_one_eq_zero_iff _).mp hbr_niche)
            · -- B2: check `128 ≤ decoded.length` -> B3 -> B7
              ir_enter; ir_steps; ir_branch hlt128
              · exfalso
                have h := (ir_cc_u64_iff (BitVec.ofNat 64 decoded.length) 128#64).mp hlt128
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega : decoded.length < 2 ^ 64)] at h; pm_omega
              · ir_enter; ir_branch hpl_ge0
                · -- B7: branch `mac.length == 0` -> B23 vs B8 -> B9 -> shared B10!
                  have hsub128 : BitVec.ofNat 64 decoded.length - 128#64 = BitVec.ofNat 64 mac.length := by
                    apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_sub_of_le] <;> simp [BitVec.le_def, BitVec.toNat_ofNat] <;> pm_omega
                  rw [hsub128]
                  -- Shared `hB10` after allocating `macBuf` (when `mac.length ≠ 0`) and `ct2Buf` (128B)
                  have htp : ∀ (paF saF : Nat),
                      physAvail - ekSentCt1PhysNeed deps ⟨⟨epoch, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ ≤ paF →
                      slotsAvail - ekSentCt1SlotsNeed deps ⟨⟨epoch, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ ≤ saF →
                      (EkSentCt1RecvCt2ResOwn m.Block outPtr .full
                        ((⟨⟨epoch, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ :
                          CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F)).recv_ct2_chunk K epoch chunk) ∗
                       ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
                       m.Heap paF saF ∗ ctx ∗
                       ((ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
                         ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8)) ∗
                        ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel)) ⊢
                      tailPost [] := by
                    intro paF saF hpaF hsaF
                    dsimp only [tailPost, abiCallPost, VDec.Lift.packArgsAux, Option.elim, ekSentCt1RecvRecvCt2ChunkSpec]
                    refine Entails.trans ?_ (sepExists_intro _ paF)
                    refine Entails.trans ?_ (sepExists_intro _ saF)
                    apply pure_sepConj_intro_left ⟨hpaF, hsaF⟩; sep_cancel
                  have hB10 : ∀ (macBuf ct2Buf : BitVec 64) (pa3 sa3 : Nat),
                      (mac.length ≠ 0 → macBuf ≠ 0#64) →
                      ct2Buf ≠ 0#64 → ct2Buf.toNat + 128 ≤ 2 ^ 64 →
                      pa2 - (maxUpTo mallocPhysCost 32 + mallocPhysCost 128) ≤ pa3 →
                      sa2 - (maxUpTo mallocSlotsCost 32 + mallocSlotsCost 128) ≤ sa3 →
                      IRReaches spqrRecvCt2ChunkIR callees ab
                        (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 2328 ∗ emp) 10
                        [.i64 decBuf, .i64 ct2Buf, .i64 selfPtr, .i64 (BitVec.ofNat 64 decCap),
                         .i64 epoch, .i64 (BitVec.ofNat 64 mac.length), .i64 (BitVec.ofNat 64 decoded.length),
                         .i64 macBuf, .i64 outPtr]
                        (ptsToUninit outPtr 0x1f8 ∗
                         AuthenticatorOwn m.Block selfPtr .full authSelf ∗
                         SpqrByteVecOwn m.Block (selfPtr + 0x30#64) .full dkSelf ∗
                         SpqrByteVecOwn m.Block (selfPtr + 0x48#64) .full ct1Self ∗
                         ptsToU64 (selfPtr + 0x60#64) .full epoch ∗
                         ptsToUninit (selfPtr + 0x68#64) 400 ∗
                         ChunkOwn chunkPtr dqChunk chunk ∗
                         PolyDecoderOwn m.Block (ab 0) .full dec1 ∗
                         ptsToU64 (ab 0 + 400#64) .full (BitVec.ofNat 64 decCap) ∗ ptsToU64 (ab 0 + 408#64) .full decBuf ∗
                         ptsToU64 (ab 0 + 416#64) .full (BitVec.ofNat 64 decoded.length) ∗
                         ptsToUninit (ab 0 + 424#64) 1904 ∗
                         ptsTo decBuf .full decoded ∗
                         ptsToUninit (decBuf + BitVec.ofNat 64 decoded.length) (decCap - decoded.length) ∗
                         m.Block decBuf decCap ∗
                         ptsToUninit ct2Buf 128 ∗ m.Block ct2Buf 128 ∗
                         (if mac.length = 0 then emp else ptsTo macBuf .full mac ∗ m.Block macBuf mac.length) ∗
                         m.Heap pa3 sa3 ∗ ctx ∗ roCell)
                        tailPost := fun macBuf ct2Buf pa3 sa3 hmac_ok hct2_ne hct2_bnd hpa3 hsa3 =>
                    VDec.IR.IRReaches.conseq (by dsimp only [roCell]; sep_perm)
                      (ek_ct2_b10_ok deps outPtr selfPtr chunkPtr dqChunk
                        epoch authSelf dkSelf ct1Self receivingCt2 chunk physAvail slotsAvail ab tailPost
                        dec1 decCap decBuf decoded ct2 mac wit hab0_bnd hab0_al8 hout_bnd
                        hscka_ro_bnd hsalt_ro_bnd hctl_ro_bnd hroot_max
                        hdec_ge128 rfl rfl hct2_len hmac_le32 hdk_len hct1_len
                        hdec_le hdec_63 hdec_nz hdec_ne hdec_bnd htp macBuf ct2Buf pa3 sa3
                        hmac_ok hct2_ne hct2_bnd
                        (by dsimp only [ekSentCt1PhysNeed] at hpa hpa1 hpa2 hpa3 ⊢; pm_omega)
                        (by dsimp only [ekSentCt1SlotsNeed] at hsa hsa1 hsa2 hsa3 ⊢; pm_omega))
                  -- B7: `mac.length == 0` -> B23 vs `mac.length ≠ 0` -> B8 -> B9
                  ir_enter; ir_steps; ir_branch hmac_z7
                  · have hmac0 : mac.length = 0 := cap_eq_zero_of_bv (by pm_omega) (by simpa using hmac_z7)
                    ir_enter
                    ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
                    · ir_steps
                      ir_call (abiCallSpec 2 1 (rdlAllocSpecFlat m.Heap m.Block pa2 sa2 deps.allocSN)) with ct2Buf
                      · ir_pure_left ⟨hct2_ne, _, _, hct2_bnd⟩
                        simp only [show (BitVec.zeroExtend 64 128#32).toNat = 128 from rfl] at hct2_bnd ⊢
                        ir_steps; ir_branch hct2_nz
                        · exact VDec.IR.IRReaches.conseq (by simp only [hmac0, ↓reduceIte, emp_sepConj]; sep_perm)
                            (hB10 1#64 ct2Buf (pa2 - mallocPhysCost 128) (sa2 - mallocSlotsCost 128)
                              (fun h => absurd hmac0 h) hct2_ne hct2_bnd (by pm_omega) (by pm_omega))
                        · exfalso; exact hct2_ne (by simpa using hct2_nz)
                      · exact ⟨pa2, sa2, by rw [rdlAllocSpecFlat_eq]⟩
                      · simp only [show (BitVec.zeroExtend 64 128#32).toNat = 128 from rfl]
                        exact ⟨by decide, by decide, by decide, by decide,
                          by dsimp only [ekSentCt1PhysNeed] at hpa hpa1 hpa2; pm_omega,
                          by dsimp only [ekSentCt1SlotsNeed] at hsa hsa1 hsa2; pm_omega⟩
                    · exact rfl
                  · have hmac_nz : mac.length ≠ 0 := fun h => by rw [h] at hmac_z7; simp at hmac_z7
                    ir_enter
                    ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
                    · ir_steps
                      ir_call (abiCallSpec 2 1 (rdlAllocSpecFlat m.Heap m.Block pa2 sa2 deps.allocSN)) with macBuf
                      · ir_pure_left ⟨hmac_ne, _, _, hmac_bnd⟩
                        have hml_nat : (BitVec.ofNat 64 mac.length).toNat = mac.length := by
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega)]
                        simp only [hml_nat] at hmac_bnd ⊢
                        set pa2b := pa2 - mallocPhysCost mac.length
                        set sa2b := sa2 - mallocSlotsCost mac.length
                        ir_steps; ir_branch hmac_null
                        · exfalso; exact hmac_ne (by simpa using hmac_null)
                        · -- B9: memcpy(macBuf, decBuf+128, mac.length), alloc(128, 1) -> ct2Buf -> hB10
                          have hdec_sp : ptsTo decBuf .full decoded =
                              (ptsTo decBuf .full ct2 ∗ ptsTo (decBuf + 128#64) .full mac) := by
                            have h := ptsTo_append (addr := decBuf) (dq := .full) (bs1 := ct2) (bs2 := mac) (by simp [ct2, mac]; pm_omega)
                            rw [List.take_append_drop, hct2_len] at h; exact h
                          ir_sep_rw [hdec_sp]
                          have hmac_u_rw : ptsToUninit macBuf mac.length = ptsToUninit macBuf (BitVec.ofNat 64 mac.length).toNat := by
                            rw [hml_nat]
                          ir_sep_rw [hmac_u_rw]
                          ir_enter
                          ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full mac)) with rvMcM
                          · ir_sep_rw [hdec_sp.symm]
                            ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
                            · ir_steps
                              ir_call (abiCallSpec 2 1 (rdlAllocSpecFlat m.Heap m.Block pa2b sa2b deps.allocSN)) with ct2Buf
                              · ir_pure_left ⟨hct2_ne, _, _, hct2_bnd⟩
                                simp only [show (BitVec.zeroExtend 64 128#32).toNat = 128 from rfl] at hct2_bnd ⊢
                                ir_steps; ir_branch hct2_null
                                · exfalso; exact hct2_ne (by simpa using hct2_null)
                                · have hmp := le_maxUpTo mallocPhysCost hmac_le32
                                  have hms := le_maxUpTo mallocSlotsCost hmac_le32
                                  exact VDec.IR.IRReaches.conseq (by simp only [hmac_nz, ↓reduceIte]; sep_perm)
                                    (hB10 macBuf ct2Buf (pa2b - mallocPhysCost 128) (sa2b - mallocSlotsCost 128)
                                      (fun _ => hmac_ne) hct2_ne hct2_bnd (by pm_omega) (by pm_omega))
                              · exact ⟨pa2b, sa2b, by rw [rdlAllocSpecFlat_eq]⟩
                              · have hmp := le_maxUpTo mallocPhysCost hmac_le32
                                have hms := le_maxUpTo mallocSlotsCost hmac_le32
                                simp only [show (BitVec.zeroExtend 64 128#32).toNat = 128 from rfl]
                                exact ⟨by decide, by decide, by decide, by decide,
                                  by dsimp only [ekSentCt1PhysNeed] at hpa hpa1 hpa2; pm_omega,
                                  by dsimp only [ekSentCt1SlotsNeed] at hsa hsa1 hsa2; pm_omega⟩
                            · exact rfl
                          · exact ⟨mac, rfl⟩
                          · simp only [hml_nat]
                            exact ⟨trivial, hmac_bnd, add_ofNat_bound (ptr := decBuf) (n1 := 128) (n2 := mac.length) (by pm_omega)⟩
                      · exact ⟨pa2, sa2, by rw [rdlAllocSpecFlat_eq]⟩
                      · have hmp := le_maxUpTo mallocPhysCost hmac_le32
                        have hms := le_maxUpTo mallocSlotsCost hmac_le32
                        have hml_nat : (BitVec.ofNat 64 mac.length).toNat = mac.length := by
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega)]
                        simp only [hml_nat, show (BitVec.zeroExtend 64 1#32).toNat = 1 from rfl]
                        exact ⟨by pm_omega, by pm_omega, by decide, by pm_omega,
                          by dsimp only [ekSentCt1PhysNeed] at hpa hpa1 hpa2; pm_omega,
                          by dsimp only [ekSentCt1SlotsNeed] at hsa hsa1 hsa2; pm_omega⟩
                    · exact rfl
                · exfalso
                  have ht := (ir_pl_u64_iff (BitVec.ofNat 64 decoded.length) 128#64).mpr (by
                    rw [BitVec.toNat_sub_of_le] <;> simp [BitVec.le_def, BitVec.toNat_ofNat] <;> pm_omega)
                  rw [ht] at hpl_ge0; cases hpl_ge0
        · exact ⟨ab 0, ab 0 + 400#64, .full, dec1, optMsg, pa1, sa1, rfl⟩
        · refine ⟨rfl, rfl, hmsg, hd_wf1, by pm_omega, by pm_omega,
            by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; pm_omega,
            add_ofNat_bound (ptr := ab 0) (n1 := 400) (n2 := 24) (by pm_omega),
            by dsimp only [ekSentCt1PhysNeed] at hpa hpa1; rw [hpts_eq]; pm_omega,
            by dsimp only [ekSentCt1SlotsNeed] at hsa hsa1; rw [hpts_eq]; pm_omega⟩
      · exact ⟨ab 0, chunkPtr, dqChunk, receivingCt2, dec1, chunk, physAvail, slotsAvail, rfl⟩
      · refine ⟨rfl, rfl, hadd, hd_wf0.1, by pm_omega, by pm_omega, hchk_bnd,
          by dsimp only [ekSentCt1PhysNeed] at hpa; pm_omega,
          by dsimp only [ekSentCt1SlotsNeed] at hsa; pm_omega⟩
    · exact ⟨dec0Bs, rfl⟩
    · exact ⟨by simp [hdec0_len], by change (ab 0).toNat + 400 ≤ 2 ^ 64; pm_omega, hdec0_bnd⟩

end LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2
