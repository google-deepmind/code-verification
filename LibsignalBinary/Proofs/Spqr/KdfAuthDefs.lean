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
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
public import LibsignalBinary.Proofs.Spqr.StatesDefs
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.InitApiDefs
public import LibsignalBinary.Proofs.Spqr.KdfPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfConcat -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfUpdateBase
public import LibsignalBinary.Proofs.Spqr.KdfAuthBase
public import LibsignalBinary.Proofs.Spqr.KdfAuthUpdate -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RawVecBase
import LibsignalBinary.Proofs.Spqr.KdfHmacInit
import LibsignalBinary.Proofs.Spqr.KdfHmacFin
import LibsignalBinary.Proofs.Spqr.KdfHmac
import LibsignalBinary.Proofs.Spqr.KdfExpand
import LibsignalBinary.Proofs.Spqr.KdfSlice
import LibsignalBinary.Proofs.Spqr.KdfConcat3
import LibsignalBinary.Proofs.SpqrV1.Kdf.ChainBridge

/-!
# SPQR v1.6.0 KDF & Authenticator Placement, Context, & Internal Contracts (`KdfAuthDefs`)

Shared placement (`SpqrKdfAuthPlacement`), persistent code/`.rodata` context (`SpqrKdfAuthCodeCtx`),
external runtime dependencies (`SpqrKdfAuthExtDeps`), and closed internal KDF/slice/`from_pb`
adapters for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.KdfAuthDefs

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches Reaches_ptsTo_va_bound
  ptsTo_nil ptsTo_append ptsToUninit_add ptsToUninit_zero ptsTo_uninit_of_full
  sepConj_assoc sepConj_mono sepConj_mono_right
  sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_mono bupd_sepConj
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (CALLOC_ALLZEROP_ZERO_MAX MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ MAX_HEAP_PHYS_INIT MMAP_THRESHOLD mallocPhysCost mallocSlotsCost
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memsetSpec)
open VerifiedLibraries.RustStd (
  rustAllocSym rustAllocZeroedSym rustDeallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec rdlAllocZeroedSpec
)
open CryptoGames.HMAC (ShaState)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator hkdfMaxOkmLen)
open CryptoVerification.SpqrV1.Kdf (hkdfToSliceUnchecked_eq_spqrHkdfWith)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrHkdfToVecSym spqrAuthUpdateSym spqrAuthMacHdrSym
  extMemcpySym extMemsetSym extSha256CompressSym SpqrByteVecOwn
)
open LibsignalBinary.Proofs.Spqr.RawVecBase (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (authNewAtom ptsTo_48_split_add)
open LibsignalBinary.Proofs.Spqr.StatesDefs (authFromPbCallSpec)
open LibsignalBinary.Proofs.Spqr.KdfPure (sha256CompressSpec)
open LibsignalBinary.Proofs.Spqr.KdfHmacInit (hmacNewFromSliceAtom)
open LibsignalBinary.Proofs.Spqr.KdfHmacFin (hmacFinalizeFixedAtom hmac_finalize_fixed_atom_ok)
open LibsignalBinary.Proofs.Spqr.KdfHmac (hmac_new_from_slice_atom_ok)
open LibsignalBinary.Proofs.Spqr.KdfUpdateBase (hkdfToSliceAtom hkdfToSliceSpec)
open LibsignalBinary.Proofs.Spqr.KdfExpand (hkdf_to_slice_atom_ok)
open LibsignalBinary.Proofs.Spqr.KdfSlice (
  isNonZeroAtom is_non_zero_atom_ok authFromPbAtom authFromPbSpec auth_from_pb_atom_ok
)
open LibsignalBinary.Proofs.Spqr.KdfConcat (
  sliceConcatAtom optAllocPhysCost optAllocSlotsCost sliceConcat2Spec slice_concat2_atom_ok
)
open LibsignalBinary.Proofs.Spqr.KdfConcat3 (sliceConcat3Spec slice_concat3_atom_ok)
open LibsignalBinary.Proofs.Spqr.KdfAuthBase (
  hkdfToVecAtom authMacHdrAtom lanon140Atom reaches_pull_pure_4th
)
open LibsignalBinary.Proofs.Spqr.KdfAuthUpdate (
  authUpdateAtom lanon138Atom authUpdatePhysNeed authUpdateSlotsNeed
)
open LibsignalBinary.Generated.Spqr (
  cst32_off0Atom cst32_off40Atom
  rNvNtCs9vWyNfiRYgx_4spqr4util11is_non_zeroAtom
  rNvMNtNtCs9vWyNfiRYgx_4spqr13authenticator9serializeNtB4_13Authenticator7from_pbAtom
  rNvNtCs9vWyNfiRYgx_4spqr3kdf13hkdf_to_sliceAtom
  rNvXs9_Cs4IFXlIJsW72_4hmacINtB5_4HmacNtCsdxtPBhYKizk_4sha26Sha256ENtCs32TCrVtTVzX_13crypto_common7KeyInit14new_from_sliceCs9vWyNfiRYgx_4spqrAtom
  rNvYINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256ENtCsc8n3Qfw3Ax5_6digest11FixedOutput14finalize_fixedCs9vWyNfiRYgx_4spqrAtom
)

/-! ## 1. Placement, Persistent Code/ROData Context, & External Runtime Callees -/

abbrev kdfHmacNewAtom :=
  rNvXs9_Cs4IFXlIJsW72_4hmacINtB5_4HmacNtCsdxtPBhYKizk_4sha26Sha256ENtCs32TCrVtTVzX_13crypto_common7KeyInit14new_from_sliceCs9vWyNfiRYgx_4spqrAtom
abbrev kdfHmacFinAtom :=
  rNvYINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256ENtCsc8n3Qfw3Ax5_6digest11FixedOutput14finalize_fixedCs9vWyNfiRYgx_4spqrAtom
abbrev kdfHkdfSliceAtom := rNvNtCs9vWyNfiRYgx_4spqr3kdf13hkdf_to_sliceAtom
abbrev kdfIsNonZeroAtom := rNvNtCs9vWyNfiRYgx_4spqr4util11is_non_zeroAtom
abbrev kdfAuthFromPbAtom :=
  rNvMNtNtCs9vWyNfiRYgx_4spqr13authenticator9serializeNtB4_13Authenticator7from_pbAtom

/-- Symbol-to-atom and veneer-absence placement invariants for SPQR KDF and `Authenticator`. -/
structure SpqrKdfAuthPlacement (pl : LinkPlacement) : Prop where
  sym_hkdf_to_vec : pl.symAddr spqrHkdfToVecSym = pl.atomAddr hkdfToVecAtom.id := by decide
  sym_auth_update : pl.symAddr spqrAuthUpdateSym = pl.atomAddr authUpdateAtom.id := by decide
  sym_auth_mac_hdr : pl.symAddr spqrAuthMacHdrSym = pl.atomAddr authMacHdrAtom.id := by decide
  ven_ns_mc0 : pl.veneerAt kdfHmacNewAtom.id 0x40 = none := by decide
  ven_ns_c0 : pl.veneerAt kdfHmacNewAtom.id 0x74 = none := by decide
  ven_ns_mc1 : pl.veneerAt kdfHmacNewAtom.id 0x88 = none := by decide
  ven_ns_ms : pl.veneerAt kdfHmacNewAtom.id 0xd8 = none := by decide
  ven_ns_c1 : pl.veneerAt kdfHmacNewAtom.id 0x100 = none := by decide
  ven_ns_c2 : pl.veneerAt kdfHmacNewAtom.id 0x140 = none := by decide
  ven_ns_ci : pl.veneerAt kdfHmacNewAtom.id 0x1dc = none := by decide
  ven_ns_co : pl.veneerAt kdfHmacNewAtom.id 0x21c = none := by decide
  ven_fin_ms : pl.veneerAt kdfHmacFinAtom.id 0x48 = none := by decide
  ven_fin_c1 : pl.veneerAt kdfHmacFinAtom.id 0x70 = none := by decide
  ven_fin_c2 : pl.veneerAt kdfHmacFinAtom.id 0xb0 = none := by decide
  ven_fin_c3 : pl.veneerAt kdfHmacFinAtom.id 0x100 = none := by decide
  ven_hs_ns1 : pl.veneerAt kdfHkdfSliceAtom.id 0x44 = none := by decide
  ven_hs_mc0 : pl.veneerAt kdfHkdfSliceAtom.id 0xb8 = none := by decide
  ven_hs_cp0 : pl.veneerAt kdfHkdfSliceAtom.id 0x12c = none := by decide
  ven_hs_mc1 : pl.veneerAt kdfHkdfSliceAtom.id 0x140 = none := by decide
  ven_hs_fin0 : pl.veneerAt kdfHkdfSliceAtom.id 0x178 = none := by decide
  ven_hs_ns2 : pl.veneerAt kdfHkdfSliceAtom.id 0x188 = none := by decide
  ven_hs_mc_s : pl.veneerAt kdfHkdfSliceAtom.id 0x304 = none := by decide
  ven_hs_cp_l : pl.veneerAt kdfHkdfSliceAtom.id 0x3a0 = none := by decide
  ven_hs_mc_l : pl.veneerAt kdfHkdfSliceAtom.id 0x3b4 = none := by decide
  ven_hs_mc_63 : pl.veneerAt kdfHkdfSliceAtom.id 0x3ec = none := by decide
  ven_hs_cp_63 : pl.veneerAt kdfHkdfSliceAtom.id 0x408 = none := by decide
  ven_hs_fin_b0 : pl.veneerAt kdfHkdfSliceAtom.id 0x444 = none := by decide
  ven_hs_mc_b0 : pl.veneerAt kdfHkdfSliceAtom.id 0x454 = none := by decide
  ven_hs_mc_f : pl.veneerAt kdfHkdfSliceAtom.id 0x494 = none := by decide
  ven_hs_cp_f : pl.veneerAt kdfHkdfSliceAtom.id 0x4b0 = none := by decide
  ven_hs_fin : pl.veneerAt kdfHkdfSliceAtom.id 0x4fc = none := by decide
  ven_hs_mc_o : pl.veneerAt kdfHkdfSliceAtom.id 0x50c = none := by decide
  ven_hs_mc_ge : pl.veneerAt kdfHkdfSliceAtom.id 0x5e8 = none := by decide
  ven_hs_cp_ge1 : pl.veneerAt kdfHkdfSliceAtom.id 0x604 = none := by decide
  ven_hs_cp_ge2 : pl.veneerAt kdfHkdfSliceAtom.id 0x630 = none := by decide
  ven_hs_mc_ge2 : pl.veneerAt kdfHkdfSliceAtom.id 0x648 = none := by decide
  ven_hs_mc_lt : pl.veneerAt kdfHkdfSliceAtom.id 0x6d8 = none := by decide
  ven_hs_dead_mc0 : pl.veneerAt kdfHkdfSliceAtom.id 0xdc = none := by decide
  ven_hs_dead_cp0 : pl.veneerAt kdfHkdfSliceAtom.id 0xf8 = none := by decide
  ven_hs_dead_mc1 : pl.veneerAt kdfHkdfSliceAtom.id 0x354 = none := by decide
  ven_hs_dead_cp1 : pl.veneerAt kdfHkdfSliceAtom.id 0x370 = none := by decide
  ven_hs_dead_mc2 : pl.veneerAt kdfHkdfSliceAtom.id 0x670 = none := by decide
  ven_hs_dead_cp2 : pl.veneerAt kdfHkdfSliceAtom.id 0x690 = none := by decide
  ven_hs_dead_mc3 : pl.veneerAt kdfHkdfSliceAtom.id 0x6ac = none := by decide
  ven_cat_shim : pl.veneerAt sliceConcatAtom.id 0x5c = none := by decide
  ven_cat_alloc : pl.veneerAt sliceConcatAtom.id 0x68 = none := by decide
  ven_cat_mc0 : pl.veneerAt sliceConcatAtom.id 0xa8 = none := by decide
  ven_cat_mc1 : pl.veneerAt sliceConcatAtom.id 0xe0 = none := by decide
  ven_cat_mc2 : pl.veneerAt sliceConcatAtom.id 0x11c = none := by decide
  ven_fpb_shim1 : pl.veneerAt kdfAuthFromPbAtom.id 0x28 = none := by decide
  ven_fpb_alloc1 : pl.veneerAt kdfAuthFromPbAtom.id 0x34 = none := by decide
  ven_fpb_mc1 : pl.veneerAt kdfAuthFromPbAtom.id 0x48 = none := by decide
  ven_fpb_shim2 : pl.veneerAt kdfAuthFromPbAtom.id 0x58 = none := by decide
  ven_fpb_alloc2 : pl.veneerAt kdfAuthFromPbAtom.id 0x64 = none := by decide
  ven_fpb_mc2 : pl.veneerAt kdfAuthFromPbAtom.id 0x78 = none := by decide
  ven_htv_shim : pl.veneerAt hkdfToVecAtom.id 0x54 = none := by decide
  ven_htv_allocz : pl.veneerAt hkdfToVecAtom.id 0x64 = none := by decide
  ven_htv_slice : pl.veneerAt hkdfToVecAtom.id 0xb8 = none := by decide
  ven_upd_cat1 : pl.veneerAt authUpdateAtom.id 0x40 = none := by decide
  ven_upd_cat2 : pl.veneerAt authUpdateAtom.id 0x74 = none := by decide
  ven_upd_shim0 : pl.veneerAt authUpdateAtom.id 0x80 = none := by decide
  ven_upd_allocz : pl.veneerAt authUpdateAtom.id 0x8c = none := by decide
  ven_upd_hkdf : pl.veneerAt authUpdateAtom.id 0xbc = none := by decide
  ven_upd_shim1 : pl.veneerAt authUpdateAtom.id 0xc0 = none := by decide
  ven_upd_alloc1 : pl.veneerAt authUpdateAtom.id 0xcc = none := by decide
  ven_upd_free_rk : pl.veneerAt authUpdateAtom.id 0xf0 = none := by decide
  ven_upd_shim2 : pl.veneerAt authUpdateAtom.id 0x100 = none := by decide
  ven_upd_alloc2 : pl.veneerAt authUpdateAtom.id 0x10c = none := by decide
  ven_upd_free_mk : pl.veneerAt authUpdateAtom.id 0x130 = none := by decide
  ven_upd_free_kdf : pl.veneerAt authUpdateAtom.id 0x14c = none := by decide
  ven_upd_free_info : pl.veneerAt authUpdateAtom.id 0x160 = none := by decide
  ven_upd_free_ikm : pl.veneerAt authUpdateAtom.id 0x174 = none := by decide
  ven_mh_cat : pl.veneerAt authMacHdrAtom.id 0x4c = none := by decide
  ven_mh_hmac : pl.veneerAt authMacHdrAtom.id 0x6c = none := by decide
  ven_mh_free : pl.veneerAt authMacHdrAtom.id 0x80 = none := by decide
  ven_new_shim1 : pl.veneerAt authNewAtom.id 0x1c = none := by decide
  ven_new_allocz1 : pl.veneerAt authNewAtom.id 0x28 = none := by decide
  ven_new_shim2 : pl.veneerAt authNewAtom.id 0x34 = none := by decide
  ven_new_allocz2 : pl.veneerAt authNewAtom.id 0x40 = none := by decide
  ven_new_upd : pl.veneerAt authNewAtom.id 0x6c = none := by decide
  ven_new_free : pl.veneerAt authNewAtom.id 0xa0 = none := by decide

/-- Persistent code and `.rodata` context for the SPQR KDF and `Authenticator` subsystem. -/
@[expose] def SpqrKdfAuthCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded kdfHmacNewAtom pl ∗ CodeAtomLoaded kdfHmacFinAtom pl ∗
  CodeAtomLoaded kdfHkdfSliceAtom pl ∗ CodeAtomLoaded kdfIsNonZeroAtom pl ∗
  CodeAtomLoaded kdfAuthFromPbAtom pl ∗ CodeAtomLoaded sliceConcatAtom pl ∗
  CodeAtomLoaded hkdfToVecAtom pl ∗ CodeAtomLoaded authUpdateAtom pl ∗
  CodeAtomLoaded authMacHdrAtom pl ∗ CodeAtomLoaded authNewAtom pl ∗
  RODataAtomLoaded cst32_off0Atom pl ∗ RODataAtomLoaded cst32_off40Atom pl ∗
  RODataAtomLoaded lanon138Atom pl ∗ RODataAtomLoaded lanon140Atom pl

instance instSepPersistentSpqrKdfAuthCodeCtx (pl : LinkPlacement) :
    SepPersistent (SpqrKdfAuthCodeCtx pl) := by
  unfold SpqrKdfAuthCodeCtx; infer_instance

/-- External runtime and SHA-256 compression contracts consumed by KDF/`Authenticator`. -/
structure SpqrKdfAuthExtDeps (F : ShaCompress)
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl)
    (allocSN allocZeroedSN deallocSN compressSN : Nat) where
  shim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec
  alloc_ok : ∀ pa sa : Nat,
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa allocSN)
  alloc_zeroed_ok : ∀ pa sa : Nat,
    AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa sa allocZeroedSN)
  dealloc_ok : ∀ (ptr : BitVec 64) (req pa sa : Nat),
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa deallocSN)
  memcpy_ok : ∀ (dq : Dfrac) (src : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq src)
  memset_ok : ∀ oldBs : List (BitVec 8),
    AbiCallOk onExit (pl.symAddr extMemsetSym) ctx (memsetSpec oldBs)
  compress_ok : ∀ (pa sa : Nat) (stPtr blkPtr : BitVec 64) (dqBlk : Dfrac)
    (st : ShaState) (bs : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr extSha256CompressSym) ctx
      (sha256CompressSpec F (m.Heap pa sa) stPtr blkPtr dqBlk st bs compressSN)

/-! ## 2. Context Projections, VA-Bound Extraction, & Cost Bounds -/

private theorem ctx_ns {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ SpqrKdfAuthCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded hmacNewFromSliceAtom pl :=
  Entails.trans h (by unfold SpqrKdfAuthCodeCtx kdfHmacNewAtom hmacNewFromSliceAtom; sep_cancel)
private theorem ctx_fin {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ SpqrKdfAuthCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded hmacFinalizeFixedAtom pl :=
  Entails.trans h (by unfold SpqrKdfAuthCodeCtx kdfHmacFinAtom hmacFinalizeFixedAtom; sep_cancel)
theorem ctx_hs {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ SpqrKdfAuthCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded hkdfToSliceAtom pl :=
  Entails.trans h (by unfold SpqrKdfAuthCodeCtx kdfHkdfSliceAtom hkdfToSliceAtom; sep_cancel)
private theorem ctx_inz {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ SpqrKdfAuthCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded isNonZeroAtom pl :=
  Entails.trans h (by unfold SpqrKdfAuthCodeCtx kdfIsNonZeroAtom isNonZeroAtom; sep_cancel)
private theorem ctx_fpb {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ SpqrKdfAuthCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded authFromPbAtom pl :=
  Entails.trans h (by unfold SpqrKdfAuthCodeCtx kdfAuthFromPbAtom authFromPbAtom; sep_cancel)
theorem ctx_cat {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ SpqrKdfAuthCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded sliceConcatAtom pl :=
  Entails.trans h (by unfold SpqrKdfAuthCodeCtx; sep_cancel)
theorem ctx_htv {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ SpqrKdfAuthCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded hkdfToVecAtom pl :=
  Entails.trans h (by unfold SpqrKdfAuthCodeCtx; sep_cancel)
theorem ctx_upd {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ SpqrKdfAuthCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded authUpdateAtom pl :=
  Entails.trans h (by unfold SpqrKdfAuthCodeCtx; sep_cancel)
theorem ctx_mh {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ SpqrKdfAuthCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded authMacHdrAtom pl :=
  Entails.trans h (by unfold SpqrKdfAuthCodeCtx; sep_cancel)
theorem ctx_new {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ SpqrKdfAuthCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded authNewAtom pl :=
  Entails.trans h (by unfold SpqrKdfAuthCodeCtx; sep_cancel)
theorem ctx_ro0 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ SpqrKdfAuthCodeCtx pl) :
    ctx ⊢ RODataAtomLoaded cst32_off0Atom pl :=
  Entails.trans h (by unfold SpqrKdfAuthCodeCtx; sep_cancel)
theorem ctx_ro40 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ SpqrKdfAuthCodeCtx pl) :
    ctx ⊢ RODataAtomLoaded cst32_off40Atom pl :=
  Entails.trans h (by unfold SpqrKdfAuthCodeCtx; sep_cancel)
theorem ctx_ro138 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ SpqrKdfAuthCodeCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon138Atom pl :=
  Entails.trans h (by unfold SpqrKdfAuthCodeCtx; sep_cancel)
theorem ctx_ro140 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ SpqrKdfAuthCodeCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon140Atom pl :=
  Entails.trans h (by unfold SpqrKdfAuthCodeCtx; sep_cancel)

private theorem reaches_ptsTo1_lt60 {onExit : ProcessOutcome → Prop} {pc ptr : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)} {R : SepProp} {Q : BitVec 64 → SepProp}
    (hk : bs.length < 2 ^ 60 → Reaches onExit pc (ptsTo ptr dq bs ∗ R) Q) :
    Reaches onExit pc (ptsTo ptr dq bs ∗ R) Q := by
  by_cases hnil : bs = []
  · exact hk (by subst hnil; decide)
  · exact Reaches_ptsTo_va_bound hnil fun hbnd =>
      hk (by dsimp [USER_VA_LIMIT] at hbnd; omega)

theorem reaches_ptsTo3_lt60 {onExit : ProcessOutcome → Prop} {pc p0 p1 p2 : BitVec 64}
    {d0 d1 d2 : Dfrac} {b0 b1 b2 : List (BitVec 8)} {R : SepProp} {Q : BitVec 64 → SepProp}
    (hk : b0.length < 2 ^ 60 → b1.length < 2 ^ 60 → b2.length < 2 ^ 60 →
      Reaches onExit pc (ptsTo p0 d0 b0 ∗ ptsTo p1 d1 b1 ∗ ptsTo p2 d2 b2 ∗ R) Q) :
    Reaches onExit pc (ptsTo p0 d0 b0 ∗ ptsTo p1 d1 b1 ∗ ptsTo p2 d2 b2 ∗ R) Q := by
  refine reaches_ptsTo1_lt60 fun h0 => ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ptsTo p1 d1 b1 ∗ (ptsTo p0 d0 b0 ∗ ptsTo p2 d2 b2 ∗ R)) ?_
  refine reaches_ptsTo1_lt60 fun h1 => ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ptsTo p2 d2 b2 ∗ (ptsTo p0 d0 b0 ∗ ptsTo p1 d1 b1 ∗ R)) ?_
  refine reaches_ptsTo1_lt60 fun h2 => ?_
  exact Reaches.mono_pre (by sep_perm) (hk h0 h1 h2)

theorem optAllocPhysCost_le_max (req : Nat) (hreq : req ≤ MAX_MALLOC_REQ) :
    optAllocPhysCost req ≤ optAllocPhysCost MAX_MALLOC_REQ := by
  have hmax_ge : ¬ MAX_MALLOC_REQ < MMAP_THRESHOLD := by decide
  have hmax_nz : MAX_MALLOC_REQ ≠ 0 := by decide
  have hrhs : optAllocPhysCost MAX_MALLOC_REQ =
      Arm64.Process.pageAlignUp (MAX_MALLOC_REQ + 20) + 16384 := by
    simp [optAllocPhysCost, mallocPhysCost, hmax_nz, hmax_ge]
  rw [hrhs]; unfold optAllocPhysCost
  split_ifs with hz
  · exact Nat.zero_le _
  · unfold mallocPhysCost; split_ifs with hlt
    · exact Nat.le_trans (Nat.min_le_left _ _) (by decide)
    · refine Nat.add_le_add_right ?_ 16384
      unfold Arm64.Process.pageAlignUp
      exact Nat.mul_le_mul_right PAGE_SIZE (Nat.div_le_div_right (by omega))

theorem optAllocSlotsCost_le_32 (req : Nat) : optAllocSlotsCost req ≤ 32 := by
  unfold optAllocSlotsCost mallocSlotsCost; split_ifs <;> decide

/-! ## 3. Closed `hkdf_to_slice` & Internal Slice / `from_pb` Contracts -/

theorem hkdf_to_slice_sha_closed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {compressSN : Nat}
    (shaInv : SepProp) (hpl : SpqrKdfAuthPlacement pl) (hctx : ctx ⊢ SpqrKdfAuthCodeCtx pl)
    (hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq src))
    (hmemset : ∀ oldBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr extMemsetSym) ctx (memsetSpec oldBs))
    (hcompress : ∀ (stPtr blkPtr : BitVec 64) (dqBlk : Dfrac) (st : ShaState) (bs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr extSha256CompressSym) ctx
        (sha256CompressSpec F shaInv stPtr blkPtr dqBlk st bs compressSN))
    (saltPtr ikmPtr infoPtr okmPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen : Nat) :
    AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
      (hkdfToSliceSpec F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo
        salt ikm info okmLen compressSN) :=
  hkdf_to_slice_atom_ok F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo
    salt ikm info okmLen compressSN (ctx_hs hctx)
    hpl.ven_hs_ns1 hpl.ven_hs_mc0 hpl.ven_hs_cp0 hpl.ven_hs_mc1 hpl.ven_hs_fin0 hpl.ven_hs_ns2
    hpl.ven_hs_mc_s hpl.ven_hs_cp_l hpl.ven_hs_mc_l hpl.ven_hs_mc_63 hpl.ven_hs_cp_63
    hpl.ven_hs_fin_b0 hpl.ven_hs_mc_b0 hpl.ven_hs_mc_f hpl.ven_hs_cp_f hpl.ven_hs_fin
    hpl.ven_hs_mc_o hpl.ven_hs_mc_ge hpl.ven_hs_cp_ge1 hpl.ven_hs_cp_ge2 hpl.ven_hs_mc_ge2
    hpl.ven_hs_mc_lt hpl.ven_hs_dead_mc0 hpl.ven_hs_dead_cp0 hpl.ven_hs_dead_mc1 hpl.ven_hs_dead_cp1
    hpl.ven_hs_dead_mc2 hpl.ven_hs_dead_cp2 hpl.ven_hs_dead_mc3
    (fun sret keyPtr dqK key =>
      hmac_new_from_slice_atom_ok F shaInv sret keyPtr dqK key compressSN (ctx_ns hctx) (ctx_ro40 hctx)
        hpl.ven_ns_mc0 hpl.ven_ns_c0 hpl.ven_ns_mc1 hpl.ven_ns_ms
        hpl.ven_ns_c1 hpl.ven_ns_c2 hpl.ven_ns_ci hpl.ven_ns_co
        hmemcpy hmemset hcompress)
    (fun outPtr hmacPtr key proc pend =>
      hmac_finalize_fixed_atom_ok F shaInv outPtr hmacPtr key proc pend compressSN (ctx_fin hctx)
        hpl.ven_fin_ms hpl.ven_fin_c1 hpl.ven_fin_c2 hpl.ven_fin_c3
        hmemset hcompress)
    hmemcpy hcompress

theorem hkdf_to_slice_sha_chain_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {compressSN hkdfSN : Nat}
    (shaInv : SepProp) (hsn : 1232 + compressSN ≤ hkdfSN)
    (hpl : SpqrKdfAuthPlacement pl) (hctx : ctx ⊢ SpqrKdfAuthCodeCtx pl)
    (hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq src))
    (hmemset : ∀ oldBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr extMemsetSym) ctx (memsetSpec oldBs))
    (hcompress : ∀ (stPtr blkPtr : BitVec 64) (dqBlk : Dfrac) (st : ShaState) (bs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr extSha256CompressSym) ctx
        (sha256CompressSpec F shaInv stPtr blkPtr dqBlk st bs compressSN))
    (dqSalt dqIkm dqInfo : Dfrac) (saltPtr ikmPtr infoPtr outPtr : BitVec 64)
    (salt ikm info : List (BitVec 8)) (okmLen : Nat) :
    AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
      (ChainDefs.hkdfToSliceCallSpec F shaInv dqSalt dqIkm dqInfo saltPtr ikmPtr infoPtr outPtr
        salt ikm info okmLen hkdfSN) := by
  refine AbiCallOk.conseq
    (spec := hkdfToSliceSpec F shaInv saltPtr ikmPtr infoPtr outPtr dqSalt dqIkm dqInfo
      salt ikm info okmLen compressSN)
    hsn (fun _ => ?_) (fun _ _ => ?_)
    (hkdf_to_slice_sha_closed_ok shaInv hpl hctx hmemcpy hmemset hcompress
      saltPtr ikmPtr infoPtr outPtr dqSalt dqIkm dqInfo salt ikm info okmLen)
  · dsimp only [ChainDefs.hkdfToSliceCallSpec, hkdfToSliceSpec]
    apply pure_sepConj_elim_left
    intro ⟨h0, h1, h2, h3, h4, h5, h6, h7, hokm, hsl, hil, hnl, hsb, hib, hnb, hob⟩
    exact pure_sepConj_intro_left
      ⟨h0, h1, h2, h3, h4, h5, h6, h7, hsb, hsl, hib, hil, hnb, hnl, hob, hokm⟩ (by sep_perm)
  · dsimp only [hkdfToSliceSpec, ChainDefs.hkdfToSliceCallSpec]
    rw [hkdfToSliceUnchecked_eq_spqrHkdfWith]; sep_perm

theorem hkdf_to_slice_closed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {m : MallocngIface onExit pl}
    {allocSN allocZeroedSN deallocSN compressSN : Nat}
    (hpl : SpqrKdfAuthPlacement pl) (hctx : ctx ⊢ SpqrKdfAuthCodeCtx pl)
    (hdeps : SpqrKdfAuthExtDeps F onExit pl ctx m allocSN allocZeroedSN deallocSN compressSN)
    (pa sa : Nat)
    (saltPtr ikmPtr infoPtr okmPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen : Nat) :
    AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
      (hkdfToSliceSpec F (m.Heap pa sa) saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo
        salt ikm info okmLen compressSN) :=
  hkdf_to_slice_sha_closed_ok (m.Heap pa sa) hpl hctx hdeps.memcpy_ok hdeps.memset_ok
    (hdeps.compress_ok pa sa) saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen

theorem hkdf_to_slice_recv_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {m : MallocngIface onExit pl}
    {allocSN allocZeroedSN deallocSN compressSN hkdfSN : Nat}
    (hsn : 1232 + compressSN ≤ hkdfSN)
    (hpl : SpqrKdfAuthPlacement pl) (hctx : ctx ⊢ SpqrKdfAuthCodeCtx pl)
    (hdeps : SpqrKdfAuthExtDeps F onExit pl ctx m allocSN allocZeroedSN deallocSN compressSN)
    (pa sa : Nat)
    (saltPtr ikmPtr infoPtr okmPtr : BitVec 64) (dqS dqI dqN : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen : Nat) :
    AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
      (ChunkedRecvDeps.hkdfToSliceCallSpec F (m.Heap pa sa) hkdfSN saltPtr ikmPtr infoPtr okmPtr
        dqS dqI dqN salt ikm info okmLen) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [ChunkedRecvDeps.hkdfToSliceCallSpec]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    ptsTo saltPtr dqS salt ∗ ptsTo ikmPtr dqI ikm ∗ ptsTo infoPtr dqN info ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp hkdfSN ∗
        ⌜rb.x0 = saltPtr ∧ rb.x1 = BitVec.ofNat 64 salt.length ∧
          rb.x2 = ikmPtr ∧ rb.x3 = BitVec.ofNat 64 ikm.length ∧
          rb.x4 = infoPtr ∧ rb.x5 = BitVec.ofNat 64 info.length ∧
          rb.x6 = okmPtr ∧ rb.x7 = BitVec.ofNat 64 okmLen ∧
          salt.length < 2 ^ 61 ∧ ikm.length < 2 ^ 61 ∧ info.length < 2 ^ 61 ∧
          okmLen ≤ hkdfMaxOkmLen ∧
          saltPtr.toNat + salt.length ≤ 2 ^ 64 ∧ ikmPtr.toNat + ikm.length ≤ 2 ^ 64 ∧
          infoPtr.toNat + info.length ≤ 2 ^ 64 ∧ okmPtr.toNat + okmLen ≤ 2 ^ 64⌝ ∗
        m.Heap pa sa ∗ ptsToUninit okmPtr okmLen)) ?_
  refine reaches_ptsTo3_lt60 fun hs60 hi60 hn60 => ?_
  have hclosed : AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
      (ChunkedRecvDeps.hkdfToSliceCallSpec F (m.Heap pa sa) hkdfSN saltPtr ikmPtr infoPtr okmPtr
        dqS dqI dqN salt ikm info okmLen) := by
    refine AbiCallOk.conseq
      (spec := hkdfToSliceSpec F (m.Heap pa sa) saltPtr ikmPtr infoPtr okmPtr dqS dqI dqN salt ikm info okmLen compressSN)
      hsn (fun _ => ?_) (fun _ _ => by dsimp only [ChunkedRecvDeps.hkdfToSliceCallSpec, hkdfToSliceSpec]; sep_perm)
      (hkdf_to_slice_closed_ok hpl hctx hdeps pa sa saltPtr ikmPtr infoPtr okmPtr dqS dqI dqN salt ikm info okmLen)
    dsimp only [ChunkedRecvDeps.hkdfToSliceCallSpec, hkdfToSliceSpec]
    apply pure_sepConj_elim_left
    intro ⟨h0, h1, h2, h3, h4, h5, h6, h7, _, _, _, hokm, hsb, hib, hnb, hob⟩
    exact pure_sepConj_intro_left
      ⟨h0, h1, h2, h3, h4, h5, h6, h7, hsb, hs60, hib, hi60, hnb, hn60, hob, hokm⟩ (by sep_perm)
  exact Reaches.mono_pre (by dsimp only [ChunkedRecvDeps.hkdfToSliceCallSpec]; sep_perm)
    (hclosed rb hkdfSN hsp (Nat.le_refl _))

theorem hkdf_to_slice_chain_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {m : MallocngIface onExit pl}
    {allocSN allocZeroedSN deallocSN compressSN hkdfSN : Nat}
    (hsn : 1232 + compressSN ≤ hkdfSN)
    (hpl : SpqrKdfAuthPlacement pl) (hctx : ctx ⊢ SpqrKdfAuthCodeCtx pl)
    (hdeps : SpqrKdfAuthExtDeps F onExit pl ctx m allocSN allocZeroedSN deallocSN compressSN)
    (pa sa : Nat)
    (dqSalt dqIkm dqInfo : Dfrac) (saltPtr ikmPtr infoPtr outPtr : BitVec 64)
    (salt ikm info : List (BitVec 8)) (okmLen : Nat) :
    AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
      (ChainDefs.hkdfToSliceCallSpec F (m.Heap pa sa) dqSalt dqIkm dqInfo saltPtr ikmPtr infoPtr outPtr
        salt ikm info okmLen hkdfSN) := by
  refine AbiCallOk.conseq
    (spec := hkdfToSliceSpec F (m.Heap pa sa) saltPtr ikmPtr infoPtr outPtr dqSalt dqIkm dqInfo
      salt ikm info okmLen compressSN)
    hsn (fun _ => ?_) (fun _ _ => ?_)
    (hkdf_to_slice_closed_ok hpl hctx hdeps pa sa saltPtr ikmPtr infoPtr outPtr
      dqSalt dqIkm dqInfo salt ikm info okmLen)
  · dsimp only [ChainDefs.hkdfToSliceCallSpec, hkdfToSliceSpec]
    apply pure_sepConj_elim_left
    intro ⟨h0, h1, h2, h3, h4, h5, h6, h7, hokm, hsl, hil, hnl, hsb, hib, hnb, hob⟩
    exact pure_sepConj_intro_left
      ⟨h0, h1, h2, h3, h4, h5, h6, h7, hsb, hsl, hib, hil, hnb, hnl, hob, hokm⟩ (by sep_perm)
  · dsimp only [hkdfToSliceSpec, ChainDefs.hkdfToSliceCallSpec]
    rw [hkdfToSliceUnchecked_eq_spqrHkdfWith]; sep_perm

theorem is_non_zero_recv_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ SpqrKdfAuthCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr kdfIsNonZeroAtom.id) ctx ChunkedRecvDeps.isNonZeroCallSpec :=
  is_non_zero_atom_ok (ctx_inz hctx)

theorem slice_concat2_recv_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {m : MallocngIface onExit pl}
    {allocSN allocZeroedSN deallocSN compressSN concat2SN : Nat}
    (hsn : 96 + allocSN ≤ concat2SN)
    (hpl : SpqrKdfAuthPlacement pl) (hctx : ctx ⊢ SpqrKdfAuthCodeCtx pl)
    (hdeps : SpqrKdfAuthExtDeps F onExit pl ctx m allocSN allocZeroedSN deallocSN compressSN)
    (sret slicesPtr p0 p1 : BitVec 64) (dqArr dq0 dq1 : Dfrac)
    (s0 s1 : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr sliceConcatAtom.id) ctx
      (ChunkedRecvDeps.sliceConcat2CallSpec m.Heap m.Block sret slicesPtr p0 p1
        dqArr dq0 dq1 s0 s1 pa sa concat2SN) :=
  AbiCallOk.conseq
    (spec := sliceConcat2Spec m.Heap m.Block sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1 pa sa allocSN)
    hsn (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (slice_concat2_atom_ok m sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1 pa sa allocSN
      (ctx_cat hctx) hpl.ven_cat_shim hpl.ven_cat_alloc hpl.ven_cat_mc0 hpl.ven_cat_mc1
      hdeps.shim_ok (hdeps.alloc_ok pa sa) hdeps.memcpy_ok)

theorem slice_concat2_chain_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {m : MallocngIface onExit pl}
    {allocSN allocZeroedSN deallocSN compressSN concatSN : Nat}
    (hsn : 96 + allocSN ≤ concatSN)
    (hpl : SpqrKdfAuthPlacement pl) (hctx : ctx ⊢ SpqrKdfAuthCodeCtx pl)
    (hdeps : SpqrKdfAuthExtDeps F onExit pl ctx m allocSN allocZeroedSN deallocSN compressSN)
    (dq0 dq1 : Dfrac) (outVecPtr slicesPtr p0 p1 : BitVec 64)
    (bs0 bs1 : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr sliceConcatAtom.id) ctx
      (ChainDefs.sliceConcat2CallSpec m.Heap m.Block dq0 dq1 outVecPtr slicesPtr p0 p1
        bs0 bs1 pa sa concatSN) := by
  refine AbiCallOk.conseq
    (spec := sliceConcat2Spec m.Heap m.Block outVecPtr slicesPtr p0 p1
      .full dq0 dq1 bs0 bs1 pa sa allocSN)
    hsn (fun _ => ?_) (fun _ _ => Entails.rfl)
    (slice_concat2_atom_ok m outVecPtr slicesPtr p0 p1 .full dq0 dq1 bs0 bs1 pa sa allocSN
      (ctx_cat hctx) hpl.ven_cat_shim hpl.ven_cat_alloc hpl.ven_cat_mc0 hpl.ven_cat_mc1
      hdeps.shim_ok (hdeps.alloc_ok pa sa) hdeps.memcpy_ok)
  dsimp only [ChainDefs.sliceConcat2CallSpec, sliceConcat2Spec, KdfConcat.sliceConcat2ExactSpec]
  apply pure_sepConj_elim_left
  intro ⟨h0, h1, h2, _, _, ho24, _, _, hs32, hmx, hp0, hp1, hp, hs⟩
  exact pure_sepConj_intro_left ⟨h0, h1, h2, ho24, hs32, hp0, hp1, hmx, hp, hs⟩ Entails.rfl

theorem slice_concat3_recv_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {m : MallocngIface onExit pl}
    {allocSN allocZeroedSN deallocSN compressSN concat3SN : Nat}
    (hsn : 96 + allocSN ≤ concat3SN)
    (hpl : SpqrKdfAuthPlacement pl) (hctx : ctx ⊢ SpqrKdfAuthCodeCtx pl)
    (hdeps : SpqrKdfAuthExtDeps F onExit pl ctx m allocSN allocZeroedSN deallocSN compressSN)
    (sret slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac)
    (s0 s1 s2 : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr sliceConcatAtom.id) ctx
      (ChunkedRecvDeps.sliceConcat3CallSpec m.Heap m.Block sret slicesPtr p0 p1 p2
        dqArr dq0 dq1 dq2 s0 s1 s2 pa sa concat3SN) :=
  AbiCallOk.conseq
    (spec := sliceConcat3Spec m.Heap m.Block sret slicesPtr p0 p1 p2
      dqArr dq0 dq1 dq2 s0 s1 s2 pa sa allocSN)
    hsn (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (slice_concat3_atom_ok m sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2 pa sa allocSN
      (ctx_cat hctx) hpl.ven_cat_shim hpl.ven_cat_alloc
      hpl.ven_cat_mc0 hpl.ven_cat_mc1 hpl.ven_cat_mc2
      hdeps.shim_ok (hdeps.alloc_ok pa sa) hdeps.memcpy_ok)

theorem auth_from_pb_call_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {m : MallocngIface onExit pl}
    {allocSN allocZeroedSN deallocSN compressSN physNeed slotsNeed stackNeed : Nat}
    (hpl : SpqrKdfAuthPlacement pl) (hctx : ctx ⊢ SpqrKdfAuthCodeCtx pl)
    (hdeps : SpqrKdfAuthExtDeps F onExit pl ctx m allocSN allocZeroedSN deallocSN compressSN)
    (outPtr pbPtr : BitVec 64) (dq : Dfrac) (pb : ProtoAuthenticator) (pa sa : Nat)
    (hrk : pb.rootKey.length ≤ MAX_MALLOC_REQ) (hmk : pb.macKey.length ≤ MAX_MALLOC_REQ)
    (hpn : optAllocPhysCost pb.rootKey.length + optAllocPhysCost pb.macKey.length ≤ physNeed)
    (hsln : optAllocSlotsCost pb.rootKey.length + optAllocSlotsCost pb.macKey.length ≤ slotsNeed)
    (hsn : 64 + allocSN ≤ stackNeed) :
    AbiCallOk onExit (pl.atomAddr kdfAuthFromPbAtom.id) ctx
      (authFromPbCallSpec m.Heap m.Block outPtr pbPtr dq pb pa sa physNeed slotsNeed stackNeed) := by
  refine AbiCallOk.conseq
    (spec := authFromPbSpec m.Heap m.Block outPtr pbPtr dq pb pa sa allocSN)
    hsn (fun rb => ?_) (fun rb rv => ?_)
    (auth_from_pb_atom_ok m outPtr pbPtr dq pb pa sa allocSN (ctx_fpb hctx)
      hpl.ven_fpb_shim1 hpl.ven_fpb_alloc1 hpl.ven_fpb_mc1
      hpl.ven_fpb_shim2 hpl.ven_fpb_alloc2 hpl.ven_fpb_mc2
      hdeps.shim_ok hdeps.alloc_ok hdeps.memcpy_ok)
  · unfold authFromPbCallSpec authFromPbSpec
    apply pure_sepConj_elim_left; intro ⟨h0, h1, ho48, _, hp, hs⟩
    exact pure_sepConj_intro_left
      ⟨h0, h1, ho48, hrk, hmk, Nat.le_trans hpn hp, Nat.le_trans hsln hs⟩ Entails.rfl
  · unfold authFromPbSpec authFromPbCallSpec
    let cP := optAllocPhysCost pb.rootKey.length + optAllocPhysCost pb.macKey.length
    let cS := optAllocSlotsCost pb.rootKey.length + optAllocSlotsCost pb.macKey.length
    refine Entails.trans ?_ (sepExists_intro _ (pa - cP))
    refine Entails.trans ?_ (sepExists_intro _ (sa - cS))
    exact pure_sepConj_intro_left ⟨by dsimp only [cP]; omega, by dsimp only [cS]; omega⟩ Entails.rfl

/-! ## 4. Shared Helpers for `Authenticator::mac_hdr` & `Authenticator::new` -/

@[expose] def authNewPhysNeed (rk : List (BitVec 8)) : Nat :=
  if 32 + rk.length ≤ MAX_MALLOC_REQ then
    2 * mallocPhysCost 32 + authUpdatePhysNeed (32 + rk.length)
  else MAX_HEAP_PHYS_INIT + 1

@[expose] def authNewSlotsNeed (rk : List (BitVec 8)) : Nat :=
  2 * mallocSlotsCost 32 + authUpdateSlotsNeed (32 + rk.length)

theorem reaches_open_budget_5th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D R : SepProp} {P : Nat → Nat → SepProp} {Q : BitVec 64 → SepProp}
    (h : ∀ pa sa : Nat, Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ P pa sa ∗ R) Q) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ (∃ₛ pa sa : Nat, P pa sa) ∗ R) Q := by
  have heq : (A ∗ B ∗ C ∗ D ∗ (∃ₛ pa sa : Nat, P pa sa) ∗ R) =
      (∃ₛ pa sa : Nat, A ∗ B ∗ C ∗ D ∗ P pa sa ∗ R) := by
    simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  rw [heq]; apply Reaches.exists_left; intro pa; apply Reaches.exists_left; intro sa
  exact h pa sa

theorem pack_zero32_vec {block : BitVec 64 → Nat → SepProp} {hdrPtr bufPtr : BitVec 64}
    (hhdr24 : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + 32 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full 32#64 ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
     ptsToU64 (hdrPtr + 16#64) .full 32#64 ∗ ptsTo bufPtr .full (List.replicate 32 0#8) ∗
     block bufPtr 32) ⊢ SpqrByteVecOwn block hdrPtr .full (List.replicate 32 0) := by
  unfold SpqrByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ 32)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  have hrep : (List.replicate 32 (0 : BitVec 8)) = List.replicate 32 0#8 := rfl
  rw [show (List.replicate 32 (0 : BitVec 8)).length = 32 from List.length_replicate]
  refine pure_sepConj_intro_left ⟨hhdr24, Nat.le_refl 32, by decide, hne, hbnd⟩ ?_
  simp only [show ¬ (32 : Nat) = 0 by decide, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, hrep]
  sep_cancel

theorem unpack_rootKey_vec (block : BitVec 64 → Nat → SepProp)
    (vecPtr : BitVec 64) (rk : List (BitVec 8)) {A B C D R : SepProp} {pc : BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : BitVec 64 → SepProp}
    (hk : ∀ (rkCap : Nat) (rkPtr : BitVec 64),
      rk.length ≤ rkCap → rkCap < 2 ^ 63 → rkPtr ≠ 0#64 → rkPtr.toNat + rk.length ≤ 2 ^ 64 →
      Reaches onExit pc
        (A ∗ B ∗ C ∗ D ∗ ptsToU64 vecPtr .full (BitVec.ofNat 64 rkCap) ∗
          ptsTo (vecPtr + 8#64) .full (leBytes64 rkPtr ++ leBytes64 (BitVec.ofNat 64 rk.length)) ∗
          ptsTo rkPtr .full rk ∗
          (if rkCap = 0 then emp
           else ptsToUninit (rkPtr + BitVec.ofNat 64 rk.length) (rkCap - rk.length) ∗
             block rkPtr rkCap) ∗ R) Q) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ SpqrByteVecOwn block vecPtr .full rk ∗ R) Q := by
  unfold SpqrByteVecOwn
  simp only [↓reduceIte, AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  apply Reaches.exists_left; intro rkCap; apply Reaches.exists_left; intro rkPtr
  refine Reaches.mono_pre (by sep_perm : _ ⊢ (A ∗ B) ∗ C ∗ D ∗
    ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ rk.length ≤ rkCap ∧ rkCap < 2 ^ 63 ∧
      rkPtr ≠ 0#64 ∧ rkPtr.toNat + rkCap ≤ 2 ^ 64⌝ ∗
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 rkCap) ∗
      (ptsToU64 (vecPtr + 8#64) .full rkPtr ∗
       ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 rk.length)) ∗
      (if rkCap = 0 then emp else ptsTo rkPtr .full rk ∗
        (ptsToUninit (rkPtr + BitVec.ofNat 64 rk.length) (rkCap - rk.length) ∗ block rkPtr rkCap)) ∗ R)) ?_
  refine reaches_pull_pure_4th fun ⟨_, hle, hc63, hne, hcb⟩ => ?_
  have hp := ptsToU64_pair_eq (vecPtr + 8#64) rkPtr (BitVec.ofNat 64 rk.length)
  rw [show (vecPtr + 8#64) + 8#64 = vecPtr + 16#64 by rw [BitVec.add_assoc]; rfl] at hp
  refine Reaches.mono_pre ?_ (hk rkCap rkPtr hle hc63 hne (by omega))
  sep_rw [hp]
  by_cases hz : rkCap = 0
  · have hnil : rk = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [hz, hnil, ↓reduceIte, ptsTo_nil]; sep_perm
  · simp only [hz, ↓reduceIte]; sep_perm

theorem ptsTo_48_from_32_16_at (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 48) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ∗
     ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE bs 32))) = ptsTo p .full bs := by
  have h0 := ptsTo_48_split_add p 0#64 h
  simp only [BitVec.add_zero, BitVec.zero_add] at h0
  have h1 : (leBytes128 (word128OfBytesLE bs 0)).length = 16 := rfl
  have h2 : (leBytes128 (word128OfBytesLE bs 16)).length = 16 := rfl
  rw [ptsTo_append (addr := p) (by rw [h1, h2]; decide), h1, sepConj_assoc, ← h0]

theorem uninit48_of_3x16 (p : BitVec 64) (b0 b1 b2 : List (BitVec 8))
    (h0 : b0.length = 16) (h1 : b1.length = 16) (h2 : b2.length = 16) :
    (ptsTo p .full b0 ∗ ptsTo (p + 16#64) .full b1 ∗ ptsTo (p + 32#64) .full b2) ⊢
      |==> ptsToUninit p 48 := by
  refine Entails.trans (sepConj_mono (h0 ▸ ptsTo_uninit_of_full p b0)
    (sepConj_mono (h1 ▸ ptsTo_uninit_of_full (p + 16#64) b1)
      (h2 ▸ ptsTo_uninit_of_full (p + 32#64) b2))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _))
    (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
  have hm1 : (ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16) =
      ptsToUninit (p + 16#64) 32 := by
    rw [show p + 32#64 = (p + 16#64) + BitVec.ofNat 64 16 by rw [BitVec.add_assoc]; rfl,
        ← ptsToUninit_add (by decide : 16 + 16 ≤ 2 ^ 64)]
  rw [hm1, show p + 16#64 = p + BitVec.ofNat 64 16 from rfl,
      ← ptsToUninit_add (by decide : 16 + 32 ≤ 2 ^ 64)]
  exact Entails.rfl

theorem uninit24_of_hdr (p w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full (leBytes64 w1 ++ leBytes64 w2)) ⊢
      |==> ptsToUninit p 24 := by
  have h0 : (leBytes64 w0).length = 8 := rfl
  have h1 : (leBytes64 w1 ++ leBytes64 w2).length = 16 := rfl
  refine Entails.trans (sepConj_mono (h0 ▸ ptsTo_uninit_of_full p (leBytes64 w0))
    (h1 ▸ ptsTo_uninit_of_full (p + 8#64) (leBytes64 w1 ++ leBytes64 w2))) ?_
  refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
  rw [show p + 8#64 = p + BitVec.ofNat 64 8 from rfl,
      ← ptsToUninit_add (by decide : 8 + 16 ≤ 2 ^ 64)]
  exact Entails.rfl

theorem dup2d_32_bytes :
    leBytes128 0x0000000000000020_0000000000000020#128 = leBytes64 32#64 ++ leBytes64 32#64 := by
  decide

end LibsignalBinary.Proofs.Spqr.KdfAuthDefs
