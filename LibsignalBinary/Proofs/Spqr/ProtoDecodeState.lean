/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Wire.Prost -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeLeaf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeEpoch -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeV1State -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateLoop

/-!
# SPQR v1.6.0 `spqr::decode_state` Top-Level Contract & Pure Bridges (`ProtoDecodeState`)

Proves the `0-sorry` `AbiCallOk` contracts `spqr_decode_state_atom_ok` and
`spqr_decode_state_sym_ok` (`@[fn_spec "_RNvCs9vWyNfiRYgx_4spqr12decode_state"]`) matching
`ProtoCodecDefs.spqrDecodeStateSpec` for `spqrDecodeStateAtom` / `spqrDecodeStateSym`, and exports
the pure specification bridges `decodeState_spqrDeps_eq_map_spqrDecodeState` and
`spqrDecodeState_eq_map_decodeState_spqrDeps` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeState

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails
  sepExists_elim sepExists_intro
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (memcpyAtom memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustAllocSym rustReallocSym
  rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec
)
open CryptoVerification.LibsignalSpqrV1 (PqRatchetState)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType)
open LibsignalBinary.Generated.Wire (
  rNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4pushAtom
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTReBN_EE8grow_oneCslxaXlBbp2xk_5prostAtom
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner14grow_amortizedCslxaXlBbp2xk_5prostAtom
  rNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4fromAtom
)
open LibsignalBinary.Generated.Spqr (cst8_off0Atom)
open LibsignalBinary.Proofs.Wire.Prost (
  ProstCodeCtx prostStackBytes
  prostDecodeErrorFromSym prostDecodeErrorPushSym prostRawVecGrowOneSym
  prost_decode_error_from_sym_ok prost_decode_error_push_sym_ok prost_raw_vec_grow_one_sym_ok
)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrDecodeStateSym extRustDeallocSym extGrowOneVecU8Sym
)
open LibsignalBinary.Proofs.Spqr.RawVec (
  SpqrRawVecPlacement SpqrRawVecCodeCtx rawVecGrowOneCap
  rawVecGrowOneFreshSpec rawVecGrowOneGrowSpec
  grow_one_chain_epoch_fresh_sym_ok grow_one_chain_epoch_grow_sym_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (PqRatchetStatePBOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (
  prostDecodeVarintSpec prostSkipFieldSpec prostBytesMergeSpec spqrDecodeStateSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  decodeVarintAtom skipFieldAtom bytesMergeAtom
  spqrDecodeStateAtom mergeChainParamsAtom mergeEpochDirectionAtom dropPqRatchetStateAtom
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers SpqrProtoCodecDeps)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLeaf (chainParamsCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeEpoch (epochDirectionCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (
  decodeStateCallOffs SpqrDecodeStateDeps
  decodeState_spqrDeps_eq_map_spqrDecodeState spqrDecodeState_eq_map_decodeState_spqrDeps
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1State (
  ProtoMergeV1Placement ProtoMergeV1CodeCtx ProtoMergeV1CrossROData ProtoMergeV1DropDeps
  v1MergeStackNeed merge_v1_state_atom_ok merge_v1_vec_le
)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateLoop (spqr_decode_state_deps_ok)

export LibsignalBinary.Proofs.Spqr.Defs (spqrDecodeStateSym)
export LibsignalBinary.Proofs.Spqr.ProtoMergeBase (spqrDecodeStateAtom)
export LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (
  decodeState_spqrDeps_eq_map_spqrDecodeState
  spqrDecodeState_eq_map_decodeState_spqrDeps
)

/-! ## 1. `Wire.Prost` Placement, `SpqrProtoCodecDeps` Builder, & `decode_state` Bundles -/

/-- Symbol-binding and no-veneer invariants for `Wire.Prost` error-construction atoms. -/
structure ProstErrorPlacement (pl : LinkPlacement) : Prop where
  sym_err_from : pl.symAddr prostDecodeErrorFromSym = pl.atomAddr
    rNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4fromAtom.id := by decide
  sym_err_push : pl.symAddr prostDecodeErrorPushSym = pl.atomAddr
    rNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4pushAtom.id := by decide
  sym_err_grow : pl.symAddr prostRawVecGrowOneSym = pl.atomAddr
    rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTReBN_EE8grow_oneCslxaXlBbp2xk_5prostAtom.id := by decide
  ven_from_shim : pl.veneerAt
    rNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4fromAtom.id
    0x10 = none := by decide
  ven_from_alloc : pl.veneerAt
    rNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4fromAtom.id
    0x1c = none := by decide
  ven_push_grow : pl.veneerAt
    rNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4pushAtom.id 0x68 = none := by decide
  ven_grow_ga : pl.veneerAt
    rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTReBN_EE8grow_oneCslxaXlBbp2xk_5prostAtom.id
    0x0c = none := by decide
  ven_ga_fg : pl.veneerAt
    rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner14grow_amortizedCslxaXlBbp2xk_5prostAtom.id
    0x40 = none := by decide
  ven_fg_realloc : pl.veneerAt
    rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom.id
    0x48 = none := by decide
  ven_fg_shim : pl.veneerAt
    rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom.id
    0x58 = none := by decide
  ven_fg_alloc : pl.veneerAt
    rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom.id
    0x64 = none := by decide

/-- Placement and no-veneer bundle for `spqr::decode_state` and all transitive `Spqr`/`Prost` callees. -/
structure ProtoDecodePlacement (pl : LinkPlacement) : Prop where
  v1 : ProtoMergeV1Placement pl
  rawVec : SpqrRawVecPlacement pl
  prostErr : ProstErrorPlacement pl
  ven_ds : AtomNoVeneers pl spqrDecodeStateAtom.id decodeStateCallOffs := by decide
  ven_cp : AtomNoVeneers pl mergeChainParamsAtom.id chainParamsCallOffs := by decide
  ven_ed : AtomNoVeneers pl mergeEpochDirectionAtom.id epochDirectionCallOffs := by decide
  sym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by decide
  sym_ds : pl.symAddr spqrDecodeStateSym = pl.atomAddr spqrDecodeStateAtom.id := by decide

/-- Persistent code + jump-table `.rodata` bundle for `spqr::decode_state`. -/
@[expose] def ProtoDecodeCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded spqrDecodeStateAtom pl ∗
  CodeAtomLoaded mergeChainParamsAtom pl ∗
  CodeAtomLoaded mergeEpochDirectionAtom pl ∗
  ProtoMergeV1CodeCtx pl ∗
  SpqrRawVecCodeCtx pl ∗
  ProstCodeCtx pl ∗
  CodeAtomLoaded memcpyAtom pl

instance instSepPersistentProtoDecodeCodeCtx (pl : LinkPlacement) :
    SepPersistent (ProtoDecodeCodeCtx pl) := by
  unfold ProtoDecodeCodeCtx; infer_instance

/-- Cross-module `SHF_MERGE` `.rodata` hypotheses for `spqr::decode_state`. -/
structure ProtoDecodeCrossROData (pl : LinkPlacement) (ctx : SepProp) : Prop where
  h_ro_cst8_0 : ctx ⊢ RODataAtomLoaded cst8_off0Atom pl
  v1 : ProtoMergeV1CrossROData pl ctx

/-- Parameterized leaf codec (`decode_varint`, `skip_field`, `bytes::merge`) and allocator/runtime
contracts used to assemble `SpqrProtoCodecDeps`. -/
structure ProtoDecodeLeafDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl) where
  maxWireLen : Nat
  maxVecCap : Nat
  maxEpochCap : Nat
  h_maxWireLen_lt : maxWireLen < 2 ^ 62
  h_maxWire_le_vec : maxWireLen ≤ maxVecCap
  h_maxWire_le_epoch : maxWireLen ≤ maxEpochCap
  h_maxVecCap_req : 24 * rawVecGrowOneCap maxVecCap ≤ MAX_MALLOC_REQ
  h_maxEpochCap_req : 112 * rawVecGrowOneCap maxEpochCap ≤ MAX_MALLOC_REQ
  varintPhys : Nat
  varintSlots : Nat
  varintStack : Nat
  skipPhys : Nat
  skipSlots : Nat
  skipStack : Nat
  bytesPhys : Nat
  bytesSlots : Nat
  bytesStack : Nat
  allocStack : Nat
  reallocStack : Nat
  freeStack : Nat
  decode_varint_ok : ∀ (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (pa sa : Nat), bs.length ≤ maxWireLen →
    AbiCallOk onExit (pl.atomAddr decodeVarintAtom.id) ctx
      (prostDecodeVarintSpec m.Heap m.Block bufPtrPtr slicePtr dataPtr dq bs
        pa sa varintPhys varintSlots varintStack)
  skip_field_ok : ∀ (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat),
    bs.length ≤ maxWireLen →
    AbiCallOk onExit (pl.atomAddr skipFieldAtom.id) ctx
      (prostSkipFieldSpec m.Heap m.Block wt tag depth bufPtrPtr slicePtr dataPtr dq bs
        pa sa skipPhys skipSlots skipStack)
  bytes_merge_ok : ∀ (wt : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8)) (pa sa : Nat), bs.length ≤ maxWireLen →
    AbiCallOk onExit (pl.atomAddr bytesMergeAtom.id) ctx
      (prostBytesMergeSpec m.Heap m.Block wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
        pa sa bytesPhys bytesSlots bytesStack)
  shim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec
  alloc_ok : ∀ (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa sa allocStack)
  realloc_ok : ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq pa sa : Nat),
    AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pa sa reallocStack)
  dealloc_ok : ∀ (ptr : BitVec 64) (req pa sa : Nat),
    AbiCallOk onExit (pl.symAddr extRustDeallocSym) ctx
      (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStack)
  grow_vec_fresh_ok : ∀ (selfPtr oldPtr : BitVec 64) (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr extGrowOneVecU8Sym) ctx
      (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 24 pa sa allocStack)
  grow_vec_grow_ok : ∀ (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr extGrowOneVecU8Sym) ctx
      (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 24 oldCap bs pa sa reallocStack)

/-- Parameterized `drop_glue` `AbiCallOk` contracts used by `spqr::decode_state`. -/
structure ProtoDecodeDropDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl)
    (dropPqStack dropInnerStack dropPolyEncStack dropChunkedStack : Nat) : Prop where
  drop_pq_ok : ∀ (ptr : BitVec 64) (st : PqRatchetState) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropPqRatchetStateAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x160 (PqRatchetStatePBOwn m.Block ptr .full st) pa sa dropPqStack)
  v1 : ProtoMergeV1DropDeps onExit pl ctx m dropInnerStack dropPolyEncStack dropChunkedStack

/-- Constructs `SpqrProtoCodecDeps` by wiring `Wire.Prost.prost_decode_error_{from,push}_sym_ok`
and `Wire.Prost.prost_raw_vec_grow_one_sym_ok`. -/
@[expose] def mkSpqrProtoCodecDeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (leaves : ProtoDecodeLeafDeps onExit pl ctx m)
    (hpl : ProstErrorPlacement pl)
    (hprost : ctx ⊢ ProstCodeCtx pl) :
    SpqrProtoCodecDeps onExit pl ctx m where
  maxWireLen := leaves.maxWireLen
  maxVecCap := leaves.maxVecCap
  h_maxWireLen_lt := leaves.h_maxWireLen_lt
  h_maxVecCap_req := leaves.h_maxVecCap_req
  varintPhys := leaves.varintPhys
  varintSlots := leaves.varintSlots
  varintStack := leaves.varintStack
  skipPhys := leaves.skipPhys
  skipSlots := leaves.skipSlots
  skipStack := leaves.skipStack
  bytesPhys := leaves.bytesPhys
  bytesSlots := leaves.bytesSlots
  bytesStack := leaves.bytesStack
  allocStack := leaves.allocStack
  reallocStack := leaves.reallocStack
  freeStack := leaves.freeStack
  decode_varint_ok := leaves.decode_varint_ok
  skip_field_ok := leaves.skip_field_ok
  bytes_merge_ok := leaves.bytes_merge_ok
  err_from_ok := fun kindPtr dq kindBytes pa sa =>
    prost_decode_error_from_sym_ok m.Heap m.Block kindPtr dq kindBytes pa sa leaves.allocStack
      hpl.sym_err_from
      (Entails.trans hprost (by unfold ProstCodeCtx; sep_cancel))
      hpl.ven_from_shim hpl.ven_from_alloc leaves.shim_ok (leaves.alloc_ok pa sa)
  err_push_ok := fun selfPtr dq boxPtr kindBytes cap es entry pa sa =>
    prost_decode_error_push_sym_ok m.Heap m.Block selfPtr dq boxPtr kindBytes cap es entry
      pa sa leaves.allocStack leaves.reallocStack
      hpl.sym_err_push
      (Entails.trans hprost (by unfold ProstCodeCtx; sep_cancel))
      hpl.ven_push_grow
      (prost_raw_vec_grow_one_sym_ok m.Heap m.Block boxPtr cap es
        pa sa leaves.allocStack leaves.reallocStack
        hpl.sym_err_grow
        (Entails.trans hprost (by unfold ProstCodeCtx; sep_cancel))
        (Entails.trans hprost (by unfold ProstCodeCtx; sep_cancel))
        (Entails.trans hprost (by unfold ProstCodeCtx; sep_cancel))
        hpl.ven_grow_ga hpl.ven_ga_fg hpl.ven_fg_realloc hpl.ven_fg_shim hpl.ven_fg_alloc
        leaves.shim_ok (leaves.alloc_ok pa sa)
        (fun oldPtr => leaves.realloc_ok oldPtr (prostStackBytes es) (32 * cap) pa sa))
  grow_vec_fresh_ok := leaves.grow_vec_fresh_ok
  grow_vec_grow_ok := leaves.grow_vec_grow_ok
  dealloc_ok := leaves.dealloc_ok

/-- Constructs the full `SpqrDecodeStateDeps` bundle from leaf/drop contracts and code/rodata context. -/
@[expose] def mkSpqrDecodeStateDeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (leaves : ProtoDecodeLeafDeps onExit pl ctx m)
    (dropPqStack dropInnerStack dropPolyEncStack dropChunkedStack : Nat)
    (hpl : ProtoDecodePlacement pl)
    (hctx : ctx ⊢ ProtoDecodeCodeCtx pl)
    (hro : ProtoDecodeCrossROData pl ctx)
    (hdrops : ProtoDecodeDropDeps onExit pl ctx m
      dropPqStack dropInnerStack dropPolyEncStack dropChunkedStack) :
    SpqrDecodeStateDeps onExit pl ctx m :=
  let hprost : ctx ⊢ ProstCodeCtx pl :=
    Entails.trans hctx (by unfold ProtoDecodeCodeCtx; sep_cancel)
  let hv1_ctx : ctx ⊢ ProtoMergeV1CodeCtx pl :=
    Entails.trans hctx (by unfold ProtoDecodeCodeCtx; sep_cancel)
  let hrv_ctx : ctx ⊢ SpqrRawVecCodeCtx pl :=
    Entails.trans hctx (by unfold ProtoDecodeCodeCtx; sep_cancel)
  let c_fg : ctx ⊢ CodeAtomLoaded LibsignalBinary.Generated.Spqr.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs9vWyNfiRYgx_4spqrAtom pl :=
    Entails.trans hrv_ctx (by unfold SpqrRawVecCodeCtx; sep_cancel)
  let c_ep : ctx ⊢ CodeAtomLoaded RawVec.growOneChainEpochAtom pl :=
    Entails.trans hrv_ctx (by unfold SpqrRawVecCodeCtx; sep_cancel)
  let codec := mkSpqrProtoCodecDeps leaves hpl.prostErr hprost
  { codec := codec
    maxEpochCap := leaves.maxEpochCap
    h_maxWire_le_vec := leaves.h_maxWire_le_vec
    h_maxWire_le_epoch := leaves.h_maxWire_le_epoch
    h_maxEpochCap_req := leaves.h_maxEpochCap_req
    dropPqStack := dropPqStack
    dropInnerStack := dropInnerStack
    v1MergeStack := v1MergeStackNeed codec dropInnerStack dropPolyEncStack dropChunkedStack
    h_ro_cst8_0 := hro.h_ro_cst8_0
    h_code_ds := Entails.trans hctx (by unfold ProtoDecodeCodeCtx; sep_cancel)
    h_ven_ds := hpl.ven_ds
    h_code_cp := Entails.trans hctx (by unfold ProtoDecodeCodeCtx; sep_cancel)
    h_ven_cp := hpl.ven_cp
    h_code_ed := Entails.trans hctx (by unfold ProtoDecodeCodeCtx; sep_cancel)
    h_ven_ed := hpl.ven_ed
    memcpy_ok := fun dq srcBs =>
      AbiCallOk.mono_ctx
        (Entails.trans hctx (by unfold ProtoDecodeCodeCtx; sep_cancel))
        (memcpy_uninit_sym_ok dq srcBs hpl.sym_memcpy)
    grow_epoch_fresh_ok := fun selfPtr oldPtr pa sa =>
      grow_one_chain_epoch_fresh_sym_ok m selfPtr oldPtr pa sa leaves.allocStack
        hpl.rawVec.sym_grow_epoch c_ep c_fg
        hpl.rawVec.ven_grow_epoch_fg hpl.rawVec.ven_fg_shim hpl.rawVec.ven_fg_alloc
        leaves.shim_ok (leaves.alloc_ok pa sa)
    grow_epoch_grow_ok := fun selfPtr oldPtr oldCap bs pa sa =>
      grow_one_chain_epoch_grow_sym_ok m selfPtr oldPtr oldCap bs pa sa leaves.reallocStack
        hpl.rawVec.sym_grow_epoch c_ep c_fg
        hpl.rawVec.ven_grow_epoch_fg hpl.rawVec.ven_fg_realloc
        (fun oldReq => leaves.realloc_ok oldPtr bs oldReq pa sa)
    drop_pq_ok := hdrops.drop_pq_ok
    drop_opt_inner_ok := hdrops.v1.drop_opt_inner_ok
    merge_v1_ok := fun wt msgPtr bufPtrPtr slicePtr dataPtr dq v bs pa sa hb hv =>
      merge_v1_state_atom_ok codec dropInnerStack dropPolyEncStack dropChunkedStack
        wt msgPtr bufPtrPtr slicePtr dataPtr dq v bs pa sa hpl.v1 hv1_ctx hro.v1 hdrops.v1 hb hv
    merge_v1_vec_le := merge_v1_vec_le }

/-! ## 2. Top-Level `AbiCallOk` Theorems (`spqr_decode_state_atom_ok`, `spqr_decode_state_sym_ok`) -/

/-- Atom-addressed `0-sorry` `AbiCallOk` contract for `spqr::decode_state` (`spqrDecodeStateAtom`). -/
theorem spqr_decode_state_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (leaves : ProtoDecodeLeafDeps onExit pl ctx m)
    (dropPqStack dropInnerStack dropPolyEncStack dropChunkedStack : Nat)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtoDecodePlacement pl)
    (hctx : ctx ⊢ ProtoDecodeCodeCtx pl)
    (hro : ProtoDecodeCrossROData pl ctx)
    (hdrops : ProtoDecodeDropDeps onExit pl ctx m
      dropPqStack dropInnerStack dropPolyEncStack dropChunkedStack)
    (hbs_max : bs.length ≤ leaves.maxWireLen)
    (hphys : (mkSpqrDecodeStateDeps leaves dropPqStack dropInnerStack dropPolyEncStack
      dropChunkedStack hpl hctx hro hdrops).physNeed bs.length ≤ physNeed := by omega)
    (hslots : (mkSpqrDecodeStateDeps leaves dropPqStack dropInnerStack dropPolyEncStack
      dropChunkedStack hpl hctx hro hdrops).slotsNeed bs.length ≤ slotsNeed := by omega)
    (hstack : (mkSpqrDecodeStateDeps leaves dropPqStack dropInnerStack dropPolyEncStack
      dropChunkedStack hpl hctx hro hdrops).stackNeed ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr spqrDecodeStateAtom.id) ctx
      (spqrDecodeStateSpec m.Heap m.Block vecHdrPtr sretPtr dq bs
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  let deps := mkSpqrDecodeStateDeps leaves dropPqStack dropInnerStack dropPolyEncStack
    dropChunkedStack hpl hctx hro hdrops
  refine AbiCallOk.conseq
    (spec := spqrDecodeStateSpec m.Heap m.Block vecHdrPtr sretPtr dq bs
      physAvail slotsAvail (deps.physNeed bs.length) (deps.slotsNeed bs.length) deps.stackNeed)
    hstack (fun rb => ?_) (fun _ _ => ?_)
    (spqr_decode_state_deps_ok deps vecHdrPtr sretPtr dq bs physAvail slotsAvail hbs_max)
  · dsimp only [spqrDecodeStateSpec]
    apply pure_sepConj_elim_left; rintro ⟨h1, h2, h3, h4, h5, h6, h7, hp, hs⟩
    exact pure_sepConj_intro_left
      ⟨h1, h2, h3, h4, h5, h6, h7, Nat.le_trans hphys hp, Nat.le_trans hslots hs⟩ Entails.rfl
  · dsimp only [spqrDecodeStateSpec]
    apply sepExists_elim; intro pa'
    apply sepExists_elim; intro sa'
    apply pure_sepConj_elim_left; rintro ⟨hpa', hsa'⟩
    dsimp only [deps] at hpa' hsa'
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

/-- Symbol-addressed `0-sorry` `AbiCallOk` contract for `_RNvCs9vWyNfiRYgx_4spqr12decode_state`
(`spqrDecodeStateSym`), producing `Proto.spqrDecodeState bs` in `sretPtr` (`x8`). -/
@[fn_spec "_RNvCs9vWyNfiRYgx_4spqr12decode_state"]
theorem spqr_decode_state_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (leaves : ProtoDecodeLeafDeps onExit pl ctx m)
    (dropPqStack dropInnerStack dropPolyEncStack dropChunkedStack : Nat)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtoDecodePlacement pl)
    (hctx : ctx ⊢ ProtoDecodeCodeCtx pl)
    (hro : ProtoDecodeCrossROData pl ctx)
    (hdrops : ProtoDecodeDropDeps onExit pl ctx m
      dropPqStack dropInnerStack dropPolyEncStack dropChunkedStack)
    (hbs_max : bs.length ≤ leaves.maxWireLen)
    (hphys : (mkSpqrDecodeStateDeps leaves dropPqStack dropInnerStack dropPolyEncStack
      dropChunkedStack hpl hctx hro hdrops).physNeed bs.length ≤ physNeed := by omega)
    (hslots : (mkSpqrDecodeStateDeps leaves dropPqStack dropInnerStack dropPolyEncStack
      dropChunkedStack hpl hctx hro hdrops).slotsNeed bs.length ≤ slotsNeed := by omega)
    (hstack : (mkSpqrDecodeStateDeps leaves dropPqStack dropInnerStack dropPolyEncStack
      dropChunkedStack hpl hctx hro hdrops).stackNeed ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr spqrDecodeStateSym) ctx
      (spqrDecodeStateSpec m.Heap m.Block vecHdrPtr sretPtr dq bs
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [hpl.sym_ds]
  exact spqr_decode_state_atom_ok leaves dropPqStack dropInnerStack dropPolyEncStack
    dropChunkedStack vecHdrPtr sretPtr dq bs physAvail slotsAvail physNeed slotsNeed stackNeed
    hpl hctx hro hdrops hbs_max hphys hslots hstack

end LibsignalBinary.Proofs.Spqr.ProtoDecodeState
