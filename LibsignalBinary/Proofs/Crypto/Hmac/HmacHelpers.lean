/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlShims
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlAllocZeroed
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.HaclPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.HaclApiBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.HaclApi -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
meta import ProofLib.SymExec.Stepper
meta import GeneratedLean.CryptoAtoms

/-!
# Placement, Specifications, Helpers, & Outer-Hash Tail for `libcrux_hmac::hmac` (`Crypto.Hmac.HmacHelpers`)

Defines `LibcruxHmacPlacement`, `LibcruxHmacCtx` (`SepPersistent`), `EncodeTagOpt`,
`libcruxHmacSha256Spec` (plus `Vec<u8>` slice-prefix variant), pure bit/SIMD lemmas, and the
shared outer-SHA-256 + deallocation + `Vec<u8>` epilogue segment (`+0x06f0 → +0x08ec`) for
`_RNvCshkD2QSGMpml_12libcrux_hmac4hmac` (`Algorithm::Sha256`, `LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk Reaches CalleeSavedPreserved
  StackBelow regsOwn ptsTo ptsToU64 ptsToUninit Entails
  ptsTo_append ptsTo_uninit_of_full sepConj_mono_left sepConj_mono_right
  sepExists_intro pure_sepConj_intro_left pers_dup bupd_intro
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.HMAC (ShaState sha256IV toBEBytes chunks64 sha256With hmacWith)
open VerifiedLibraries.MuslRust (memcpyAtom)
open VerifiedLibraries.Mallocng (
  freeBlockBudgetSpec freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30
)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (
  rustAllocSym rustDeallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open LibsignalBinary.Generated.Crypto (
  rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl11sha256_initAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl21sha256_update_nblocksAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_finishAtom
  libcrux_hmac_cst16_off80Atom
  libcrux_hmac_cst16_off90Atom
  libcrux_sha2_cst16_offe0Atom
  libcrux_sha2_cst16_offf0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math (sha256CompressState)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclPure (
  shaStateBytes length_shaStateBytes chunks64_of_length_lt chunks64_exact_one
  sha256With_length hmacWith_length haclUpdateLastState
  libcruxHmacKeyBlock libcruxHmacKeyBlock_length
  libcruxHmacInnerPure libcruxHmacInnerPure_eq_sha256With
  libcruxHmacPure libcruxHmacPure_eq_hmacWith
)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclApiBase (
  HaclSha256Placement HaclSha256LoadedCtx roDataAtomLoaded_of_eq_addr
  ubfm_beq_self setWidth32_64 ubfm32_lsr_eq word64_readSlice_pair_lo word64_readSlice_pair_hi
  bytes32_chunks2 bytes64_chunks4
  haclSha256InitSpec_frameX16 haclSha256InitSpec_frameX30 hacl_sha256_init_sym_ok
  haclSha256FinishSpec_frameX16 haclSha256FinishSpec_frameX30 hacl_sha256_finish_sym_ok
  haclSha256FinishUninitSpec_frameX16 haclSha256FinishUninitSpec_frameX30
  hacl_sha256_finish_uninit_sym_ok
  haclSha256UpdateNblocksSpec_frameX16 haclSha256UpdateNblocksSpec_frameX30
  hacl_sha256_update_nblocks_sym_ok
)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclApi (
  mov_w_eq haclSha256UpdateLastSpec_frameX16 haclSha256UpdateLastSpec_frameX30
  hacl_sha256_update_last_sym_ok
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30
  haclSha256InitSpec_frameX16 haclSha256InitSpec_frameX30
  haclSha256FinishSpec_frameX16 haclSha256FinishSpec_frameX30
  haclSha256FinishUninitSpec_frameX16 haclSha256FinishUninitSpec_frameX30
  haclSha256UpdateNblocksSpec_frameX16 haclSha256UpdateNblocksSpec_frameX30
  haclSha256UpdateLastSpec_frameX16 haclSha256UpdateLastSpec_frameX30

/-! ## 1. Symbol, Static Placement Invariants, & Persistent Context -/

/-- Mangled symbol name for `libcrux_hmac::hmac`. -/
@[expose] def libcruxHmacSym : String :=
  "_RNvCshkD2QSGMpml_12libcrux_hmac4hmac"

/-- Static symbol-to-atom and veneer-absence placement facts for `libcrux_hmac::hmac`
(`Algorithm::Sha256` execution path) and its 6 `libcrux_sha2::hacl` callees. -/
structure LibcruxHmacPlacement (pl : LinkPlacement) : Prop where
  hacl : HaclSha256Placement pl := by exact {}
  sym_libcrux_hmac : pl.symAddr libcruxHmacSym = pl.atomAddr rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id := by decide
  ven_shim_key : pl.veneerAt rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id 0x0fc = none := by decide
  ven_alloc_zeroed_key : pl.veneerAt rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id 0x108 = none := by decide
  ven_memcpy_key : pl.veneerAt rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id 0x134 = none := by decide
  ven_hash256_key : pl.veneerAt rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id 0x33c = none := by decide
  ven_shim_ipad : pl.veneerAt rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id 0x340 = none := by decide
  ven_alloc_ipad : pl.veneerAt rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id 0x34c = none := by decide
  ven_shim_opad : pl.veneerAt rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id 0x37c = none := by decide
  ven_alloc_opad : pl.veneerAt rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id 0x388 = none := by decide
  ven_inner_nblocks_ipad : pl.veneerAt rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id 0x41c = none := by decide
  ven_inner_nblocks_data : pl.veneerAt rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id 0x434 = none := by decide
  ven_inner_last : pl.veneerAt rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id 0x6ec = none := by decide
  ven_inner_finish : pl.veneerAt rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id 0x700 = none := by decide
  ven_outer_init : pl.veneerAt rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id 0x70c = none := by decide
  ven_outer_nblocks_opad : pl.veneerAt rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id 0x724 = none := by decide
  ven_outer_nblocks_empty : pl.veneerAt rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id 0x73c = none := by decide
  ven_outer_last : pl.veneerAt rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id 0x758 = none := by decide
  ven_outer_finish : pl.veneerAt rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id 0x76c = none := by decide
  ven_dealloc_opad : pl.veneerAt rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id 0x77c = none := by decide
  ven_dealloc_ipad : pl.veneerAt rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id 0x78c = none := by decide
  ven_dealloc_key : pl.veneerAt rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id 0x79c = none := by decide
  ven_shim_out : pl.veneerAt rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id 0x7a0 = none := by decide
  ven_alloc_out : pl.veneerAt rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id 0x7ac = none := by decide

/-- Persistent loaded code and `.rodata.cst16` IV atoms for `libcrux_hmac::hmac` (`Algorithm::Sha256`)
and its `libcrux_sha2::hacl` SHA-256 callees. -/
@[expose] def LibcruxHmacCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom pl ∗
  RODataAtomLoaded libcrux_hmac_cst16_off80Atom pl ∗
  RODataAtomLoaded libcrux_hmac_cst16_off90Atom pl ∗
  HaclSha256LoadedCtx pl

instance (pl : LinkPlacement) : SepPersistent (LibcruxHmacCtx pl) := by
  unfold LibcruxHmacCtx; infer_instance

/-- Derive `LibcruxHmacCtx pl` from `CodeAtomLoaded rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom pl ∗
HaclSha256LoadedCtx pl` whenever the linker merges the identical 16-byte SHA-256 IV constants
(`SHF_MERGE`). -/
theorem libcruxHmacCtx_of_merged_cst16 {pl : LinkPlacement}
    (h80 : pl.atomAddr libcrux_hmac_cst16_off80Atom.id = pl.atomAddr libcrux_sha2_cst16_offe0Atom.id)
    (h90 : pl.atomAddr libcrux_hmac_cst16_off90Atom.id = pl.atomAddr libcrux_sha2_cst16_offf0Atom.id) :
    (CodeAtomLoaded rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom pl ∗ HaclSha256LoadedCtx pl) ⊢
      LibcruxHmacCtx pl := by
  unfold LibcruxHmacCtx
  refine sepConj_mono_right _ ?_
  have he0 : HaclSha256LoadedCtx pl ⊢ RODataAtomLoaded libcrux_hmac_cst16_off80Atom pl :=
    Entails.trans (by unfold HaclSha256LoadedCtx; sep_cancel) (roDataAtomLoaded_of_eq_addr h80)
  have hf0 : HaclSha256LoadedCtx pl ⊢ RODataAtomLoaded libcrux_hmac_cst16_off90Atom pl :=
    Entails.trans (by unfold HaclSha256LoadedCtx; sep_cancel) (roDataAtomLoaded_of_eq_addr h90)
  refine Entails.trans (Entails.of_eq (pers_dup (HaclSha256LoadedCtx pl))) ?_
  refine Entails.trans (sepConj_mono_left _ he0) (sepConj_mono_right _ ?_)
  refine Entails.trans (Entails.of_eq (pers_dup (HaclSha256LoadedCtx pl))) ?_
  exact sepConj_mono_left _ hf0

/-! ## 2. `Option<usize>` ABI Encoding, Resource Budgets, & `AbiSpec`s -/

/-- Rust AArch64 register ABI for `tag_len: Option<usize>` in `(rb.x5, rb.x6)`:
`tst w5, #0x1; mov w8, #32; csel x27, x6, x8, ne`. -/
@[expose] def EncodeTagOpt (tagOpt : Option (BitVec 64)) (x5 x6 : BitVec 64) : Prop :=
  match tagOpt with
  | none => x5.truncate 32 &&& 1#32 = 0#32
  | some n => x5.truncate 32 &&& 1#32 = 1#32 ∧ x6 = n

/-- Returned `Vec<u8>` length (`min(tag_len.unwrap_or(32), 32)`) stored at `[sret + 16]`. -/
@[expose] def hmacTagOutLen : Option (BitVec 64) → Nat
  | none => 32
  | some n => Nat.min n.toNat 32

@[simp] theorem hmacTagOutLen_none : hmacTagOutLen none = 32 := rfl
@[simp] theorem hmacTagOutLen_some32 : hmacTagOutLen (some 32#64) = 32 := rfl
theorem hmacTagOutLen_le_32 (tagOpt : Option (BitVec 64)) : hmacTagOutLen tagOpt ≤ 32 := by
  cases tagOpt <;> simp [hmacTagOutLen]

/-- Peak physical-memory budget consumed across `key_buf` (64 B), `ipad` (64 B), `opad` (64 B),
and the returned 32-byte tag `Vec<u8>` allocation. -/
@[expose] def hmacPhysCost : Nat :=
  3 * mallocPhysCost 64 + mallocPhysCost 32

/-- Peak `mallocng` VMA-slot budget consumed across the four allocations in `libcrux_hmac::hmac`. -/
@[expose] def hmacSlotsCost : Nat :=
  3 * mallocSlotsCost 64 + mallocSlotsCost 32

/-- Stack frame requirement (`224` B local frame + maximum callee stack across HACL SHA-256 and
allocator shims). -/
@[expose] def hmacStackNeed (callocStack mallocStack freeStack : Nat) : Nat :=
  224 + Nat.max 480 (Nat.max (Nat.max 48 callocStack) (Nat.max mallocStack freeStack))

theorem freePhysRefund_64 : freePhysRefund 64 = 0 := by decide

/-- `AbiSpec` for `_RNvCshkD2QSGMpml_12libcrux_hmac4hmac` on the `Algorithm::Sha256` path
(`rb.x0.truncate 8 = 0#8`, `key.length < 2 ^ 32`, `data.length < 2 ^ 32`, arbitrary
`tagOpt : Option (BitVec 64)` via `(rb.x5, rb.x6)`, and `sret` pointer in `rb.x8`).
Writes the `Vec<u8>` header `(cap = 32, ptr = outPtr, len = hmacTagOutLen tagOpt)` to `sretPtr`,
where `outPtr` holds the full 32-byte `hmacWith sha256CompressState key data` (whose first
`hmacTagOutLen tagOpt` bytes are `(hmacWith sha256CompressState key data).take (hmacTagOutLen tagOpt)`). -/
@[expose] def libcruxHmacSha256Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
    (dataPtr : BitVec 64) (dqData : Dfrac) (data : List (BitVec 8)) (tagOpt : Option (BitVec 64))
    (physAvail slotsAvail callocStack mallocStack freeStack : Nat) : AbiSpec where
  stackNeed := hmacStackNeed callocStack mallocStack freeStack
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = 0#8 ∧ rb.x1 = keyPtr ∧ rb.x2.toNat = key.length ∧ key.length < 2 ^ 32 ∧
      keyPtr.toNat + key.length ≤ 2 ^ 64 ∧ rb.x3 = dataPtr ∧ rb.x4.toNat = data.length ∧ data.length < 2 ^ 32 ∧
      dataPtr.toNat + data.length ≤ 2 ^ 64 ∧ EncodeTagOpt tagOpt rb.x5 rb.x6 ∧
      rb.x8 = sretPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      hmacPhysCost ≤ physAvail ∧ hmacSlotsCost ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ outPtr : BitVec 64,
      ⌜outPtr ≠ 0#64 ∧ outPtr.toNat % 16 = 0 ∧ outPtr.toNat + 32 ≤ USER_VA_LIMIT ∧ outPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToU64 sretPtr .full 32#64 ∗ ptsToU64 (sretPtr + 8#64) .full outPtr ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (hmacTagOutLen tagOpt)) ∗
      ptsTo outPtr .full (hmacWith sha256CompressState key data) ∗ block outPtr 32 ∗
      ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗
      heap (physAvail - hmacPhysCost) (slotsAvail - hmacSlotsCost)

theorem libcruxHmacSha256Spec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8)) (dataPtr : BitVec 64) (dqData : Dfrac)
    (data : List (BitVec 8)) (tagOpt : Option (BitVec 64)) (physAvail slotsAvail callocStack mallocStack freeStack : Nat) :
    (libcruxHmacSha256Spec heap block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
      physAvail slotsAvail callocStack mallocStack freeStack).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem libcruxHmacSha256Spec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8)) (dataPtr : BitVec 64) (dqData : Dfrac)
    (data : List (BitVec 8)) (tagOpt : Option (BitVec 64)) (physAvail slotsAvail callocStack mallocStack freeStack : Nat) :
    (libcruxHmacSha256Spec heap block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
      physAvail slotsAvail callocStack mallocStack freeStack).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Standard `Vec<u8>` active-prefix / uninit-tail variant of `libcruxHmacSha256Spec`. -/
@[expose] def libcruxHmacSha256VecSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
    (dataPtr : BitVec 64) (dqData : Dfrac) (data : List (BitVec 8)) (tagOpt : Option (BitVec 64))
    (physAvail slotsAvail callocStack mallocStack freeStack : Nat) : AbiSpec where
  stackNeed := hmacStackNeed callocStack mallocStack freeStack
  pre := (libcruxHmacSha256Spec heap block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
    physAvail slotsAvail callocStack mallocStack freeStack).pre
  post := fun _ _ =>
    let outLen := hmacTagOutLen tagOpt
    ∃ₛ outPtr : BitVec 64,
      ⌜outPtr ≠ 0#64 ∧ outPtr.toNat % 16 = 0 ∧ outPtr.toNat + 32 ≤ USER_VA_LIMIT ∧ outPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToU64 sretPtr .full 32#64 ∗ ptsToU64 (sretPtr + 8#64) .full outPtr ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 outLen) ∗
      ptsTo outPtr .full ((hmacWith sha256CompressState key data).take outLen) ∗
      ptsToUninit (outPtr + BitVec.ofNat 64 outLen) (32 - outLen) ∗ block outPtr 32 ∗
      ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗
      heap (physAvail - hmacPhysCost) (slotsAvail - hmacSlotsCost)

theorem libcruxHmacSha256VecSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8)) (dataPtr : BitVec 64) (dqData : Dfrac)
    (data : List (BitVec 8)) (tagOpt : Option (BitVec 64)) (physAvail slotsAvail callocStack mallocStack freeStack : Nat) :
    (libcruxHmacSha256VecSpec heap block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
      physAvail slotsAvail callocStack mallocStack freeStack).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem libcruxHmacSha256VecSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8)) (dataPtr : BitVec 64) (dqData : Dfrac)
    (data : List (BitVec 8)) (tagOpt : Option (BitVec 64)) (physAvail slotsAvail callocStack mallocStack freeStack : Nat) :
    (libcruxHmacSha256VecSpec heap block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
      physAvail slotsAvail callocStack mallocStack freeStack).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 3. Pure BitVec, Niche, Block-Split, & NEON `eor v.16b` Helpers -/

theorem ptsTo_pair64 (addr : BitVec 64) (a b : BitVec 64) (_h : addr.toNat + 16 ≤ 2 ^ 64) :
    ptsTo addr .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) := by
  unfold ptsToU64
  rw [ptsTo_append (by simp [Carbon.Pure.leBytes64_length]), Carbon.Pure.leBytes64_length]

theorem hmac_cst16_iv_eq :
    leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off80Atom.bytes 0) ++
      leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off90Atom.bytes 0) =
      shaStateBytes sha256IV := by decide

theorem lsr32_eq_zero_of_lt32 {x : BitVec 64} {n : Nat} (hx : x.toNat = n) (hn : n < 2 ^ 32) :
    x >>> 32 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_zero, hx, Nat.shiftRight_eq_div_pow]; omega

theorem ubfm32_lsl_eq (w : BitVec 32) (s : Nat) :
    ((w.setWidth 64 <<< s).setWidth 32) = w <<< s := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]
  by_cases hs : i < s <;> simp [hi, hs, show i < 64 by omega, show i - s < 64 by omega, show i - s < 32 by omega]

theorem keyNiche_bit0_false {x : BitVec 64} :
    ((512#64 ||| (x <<< 32)).truncate 32 &&& 1#32) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  interval_cases i <;> simp

theorem keyNiche_lsr32 {x : BitVec 64} {n : Nat} (hx : x.toNat = n) (hn : n < 2 ^ 32) :
    (512#64 ||| (x <<< 32)) >>> 32 = x := by
  have hbits : (512#64 ||| (x <<< 32)) >>> 32 = (x <<< 32) >>> 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  rw [hbits]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, hx,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega

theorem dataNiche_bit0_false {x : BitVec 64} :
    ((x <<< 32).truncate 32 &&& 1#32) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    hi, decide_true, Bool.true_and]
  interval_cases i <;> simp

theorem keyNiche_lsb0 {x : BitVec 64} :
    (512#64 ||| (x <<< 32)).getLsbD 0 = false ∧
      ((512#64 ||| (x <<< 32)).truncate 32).getLsbD 0 = false := by simp

theorem dataNiche_lsb0 {x : BitVec 64} :
    (x <<< 32).getLsbD 0 = false ∧ ((x <<< 32).truncate 32).getLsbD 0 = false := by simp

theorem tagOpt_lsb0 {tagOpt : Option (BitVec 64)} {x5 x6 : BitVec 64}
    (_htag : EncodeTagOpt tagOpt x5 x6) :
    (if (x5.truncate 32).getLsbD 0 then x6 else 32#64) =
      (if (x5.truncate 32 &&& 1#32) != 0#32 then x6 else 32#64) ∧
    (if x5.getLsbD 0 then x6 else 32#64) =
      (if (x5.truncate 32 &&& 1#32) != 0#32 then x6 else 32#64) := by
  have h1 : (x5.truncate 32).getLsbD 0 = x5.getLsbD 0 := by simp
  have h2 : ((x5.truncate 32 &&& 1#32) != 0#32) = (x5.truncate 32).getLsbD 0 :=
    Carbon.and_bit0_bne_zero_32 (x5.truncate 32)
  rw [h2, h1]; exact ⟨rfl, rfl⟩

theorem dataNiche_lsr32 {x : BitVec 64} {n : Nat} (hx : x.toNat = n) (hn : n < 2 ^ 32) :
    (x <<< 32) >>> 32 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, hx,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega

theorem tagSel_val {tagOpt : Option (BitVec 64)} {x5 x6 : BitVec 64}
    (htag : EncodeTagOpt tagOpt x5 x6) :
    let cond := (x5.truncate 32 &&& 1#32) != 0#32
    let x27 := if cond then x6 else 32#64
    (if decide (x27 < 32#64) then x27 else 32#64) = BitVec.ofNat 64 (hmacTagOutLen tagOpt) := by
  dsimp only
  cases tagOpt with
  | none =>
    dsimp only [EncodeTagOpt, hmacTagOutLen] at htag ⊢
    rw [htag]; rfl
  | some n =>
    rcases htag with ⟨hb, hx6⟩; rw [hx6, hb]
    dsimp only [hmacTagOutLen, Nat.min_def]
    change (if decide (n < 32#64) then n else 32#64) = BitVec.ofNat 64 (if n.toNat ≤ 32 then n.toNat else 32)
    by_cases hlt : n.toNat < 32
    · have hbv : decide (n < 32#64) = true := decide_eq_true (by rw [BitVec.lt_def]; exact hlt)
      have hle : n.toNat ≤ 32 := Nat.le_of_lt hlt
      simp [hbv, hle]
    · have hbv : decide (n < 32#64) = false := decide_eq_false (by rw [BitVec.lt_def]; change ¬(n.toNat < 32); exact hlt)
      by_cases heq32 : n.toNat = 32
      · have hn32 : n = 32#64 := BitVec.eq_of_toNat_eq heq32
        subst hn32; rfl
      · have hnot : ¬(n.toNat ≤ 32) := by omega
        simp [hbv, hnot]

private theorem leBytes64_xor_rep8 (v c : BitVec 64) (b : BitVec 8)
    (hc : ∀ s : Fin 8, c.extractLsb' (8 * s.val) 8 = b) :
    leBytes64 (v ^^^ c) = (leBytes64 v).map (· ^^^ b) := by
  unfold leBytes64
  have hex (k : Fin 8) : (v ^^^ c).extractLsb' (8 * k.val) 8 = v.extractLsb' (8 * k.val) 8 ^^^ b := by
    rw [← hc k]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_xor,
        BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']; simp [hi]
  exact congrArg₂ List.cons (hex ⟨0, by omega⟩) (congrArg₂ List.cons (hex ⟨1, by omega⟩)
    (congrArg₂ List.cons (hex ⟨2, by omega⟩) (congrArg₂ List.cons (hex ⟨3, by omega⟩)
    (congrArg₂ List.cons (hex ⟨4, by omega⟩) (congrArg₂ List.cons (hex ⟨5, by omega⟩)
    (congrArg₂ List.cons (hex ⟨6, by omega⟩) (congrArg₂ List.cons (hex ⟨7, by omega⟩) rfl)))))))

private theorem leBytes128_xor_rep16 (v c : BitVec 128) (b : BitVec 8)
    (hc0 : ∀ s : Fin 8, (c.extractLsb' 0 64).extractLsb' (8 * s.val) 8 = b)
    (hc1 : ∀ s : Fin 8, (c.extractLsb' 64 64).extractLsb' (8 * s.val) 8 = b) :
    leBytes128 (v ^^^ c) = (leBytes128 v).map (· ^^^ b) := by
  unfold leBytes128
  have hx (off : Nat) : (v ^^^ c).extractLsb' off 64 = v.extractLsb' off 64 ^^^ c.extractLsb' off 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_xor,
        BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']; simp [hi]
  rw [hx 0, hx 64, List.map_append, leBytes64_xor_rep8 _ _ b hc0, leBytes64_xor_rep8 _ _ b hc1]

theorem bytes64_xor_ipad {bs : List (BitVec 8)} (h : bs.length = 64) :
    (leBytes128 (word128OfBytesLE bs 0 ^^^ 0x36363636363636363636363636363636#128) ++
     leBytes128 (word128OfBytesLE bs 16 ^^^ 0x36363636363636363636363636363636#128)) ++
    (leBytes128 (word128OfBytesLE bs 32 ^^^ 0x36363636363636363636363636363636#128) ++
     leBytes128 (word128OfBytesLE bs 48 ^^^ 0x36363636363636363636363636363636#128)) =
    bs.map (· ^^^ 0x36#8) := by
  have hc0 : ∀ s : Fin 8, ((0x36363636363636363636363636363636#128 : BitVec 128).extractLsb' 0 64).extractLsb' (8 * s.val) 8 = 0x36#8 := by decide
  have hc1 : ∀ s : Fin 8, ((0x36363636363636363636363636363636#128 : BitVec 128).extractLsb' 64 64).extractLsb' (8 * s.val) 8 = 0x36#8 := by decide
  rw [leBytes128_xor_rep16 _ _ 0x36#8 hc0 hc1, leBytes128_xor_rep16 _ _ 0x36#8 hc0 hc1,
      leBytes128_xor_rep16 _ _ 0x36#8 hc0 hc1, leBytes128_xor_rep16 _ _ 0x36#8 hc0 hc1]
  conv_rhs => rw [bytes64_chunks4 bs h]
  simp only [List.map_append, List.append_assoc]

theorem bytes64_xor_opad {bs : List (BitVec 8)} (h : bs.length = 64) :
    (leBytes128 (word128OfBytesLE bs 0 ^^^ 0x5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c#128) ++
     leBytes128 (word128OfBytesLE bs 16 ^^^ 0x5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c#128)) ++
    (leBytes128 (word128OfBytesLE bs 32 ^^^ 0x5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c#128) ++
     leBytes128 (word128OfBytesLE bs 48 ^^^ 0x5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c#128)) =
    bs.map (· ^^^ 0x5c#8) := by
  have hc0 : ∀ s : Fin 8, ((0x5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c#128 : BitVec 128).extractLsb' 0 64).extractLsb' (8 * s.val) 8 = 0x5c#8 := by decide
  have hc1 : ∀ s : Fin 8, ((0x5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c#128 : BitVec 128).extractLsb' 64 64).extractLsb' (8 * s.val) 8 = 0x5c#8 := by decide
  rw [leBytes128_xor_rep16 _ _ 0x5c#8 hc0 hc1, leBytes128_xor_rep16 _ _ 0x5c#8 hc0 hc1,
      leBytes128_xor_rep16 _ _ 0x5c#8 hc0 hc1, leBytes128_xor_rep16 _ _ 0x5c#8 hc0 hc1]
  conv_rhs => rw [bytes64_chunks4 bs h]
  simp only [List.map_append, List.append_assoc]

private theorem bv32_and_63_toNat (v : BitVec 32) : (v &&& 0x3f#32).toNat = v.toNat % 64 := by
  have hsh : v &&& 0x3f#32 = (v <<< 26) >>> 26 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  rw [hsh]; simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega

/-- Non-empty `data` block/remainder arithmetic (`+0x03d4..+0x0418`): for `1 ≤ L < 2 ^ 32`,
`nblk = 64 * ((L - 1) / 64)` (`< L`) and `remLen = L - nblk` (`1 ≤ remLen ≤ 64`). -/
theorem hmac_nonempty_nblk_arith {L : Nat} (hpos : 0 < L) (hlt32 : L < 2 ^ 32) :
    let w8  : BitVec 32 := BitVec.ofNat 32 L
    let w12 : BitVec 32 := w8 >>> 6
    let w9  : BitVec 32 := w12 - 1#32
    let c_hs : Bool := decide (1#32 ≤ w12)
    let w10 : BitVec 32 := w8 &&& 0x3f#32
    let c_eq : Bool := w10 == 0#32
    let cond : Bool := c_hs && c_eq
    let w12' : BitVec 32 := if cond then w9 else w12
    let w25  : BitVec 32 := w12' <<< 6
    let w8_sub : BitVec 32 := w8 - (w9 <<< 6)
    let w26  : BitVec 32 := if cond then w8_sub else w10
    let nblk : Nat := 64 * ((L - 1) / 64)
    w25 = BitVec.ofNat 32 nblk ∧
    w26 = BitVec.ofNat 32 (L - nblk) ∧
    nblk < L ∧ 1 ≤ L - nblk ∧ L - nblk ≤ 64 := by
  dsimp only
  have hw8 : (BitVec.ofNat 32 L).toNat = L := Nat.mod_eq_of_lt hlt32
  have hlsr : (BitVec.ofNat 32 L >>> 6).toNat = L / 64 := by
    rw [BitVec.toNat_ushiftRight, hw8, Nat.shiftRight_eq_div_pow]
  have hand : (BitVec.ofNat 32 L &&& 0x3f#32).toNat = L % 64 := by
    rw [bv32_and_63_toNat, hw8]
  have hdec : decide (1#32 ≤ BitVec.ofNat 32 L >>> 6) = decide (1 ≤ L / 64) :=
    decide_eq_decide.mpr (by rw [BitVec.le_def, hlsr]; rfl)
  have hnblk_lt : 64 * ((L - 1) / 64) < L := by omega
  have hrem_lo : 1 ≤ L - 64 * ((L - 1) / 64) := by omega
  have hrem_hi : L - 64 * ((L - 1) / 64) ≤ 64 := by omega
  by_cases hrem : L % 64 = 0
  · have hge1 : 1 ≤ L / 64 := by omega
    have hmask : (BitVec.ofNat 32 L &&& 0x3f#32 == 0#32) = true :=
      beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by rw [hand, hrem]; rfl))
    have hsub1 : ((BitVec.ofNat 32 L >>> 6) - 1#32).toNat = L / 64 - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hlsr]; exact hge1), hlsr]; rfl
    have hshl : (((BitVec.ofNat 32 L >>> 6) - 1#32) <<< 6).toNat = (L / 64 - 1) * 64 := by
      rw [BitVec.toNat_shiftLeft, hsub1, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨?_, ?_, hnblk_lt, hrem_lo, hrem_hi⟩
    · rw [hdec]; simp only [hge1, decide_true, hmask, Bool.and_self, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq; rw [hshl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hdec]; simp only [hge1, decide_true, hmask, Bool.and_self, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hw8, hshl]; omega),
          hw8, hshl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · have hmask : (BitVec.ofNat 32 L &&& 0x3f#32 == 0#32) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have htn := congrArg BitVec.toNat heq; rw [hand] at htn; exact hrem htn
    have hdm0 := Nat.div_add_mod L 64; have hlt0 := Nat.mod_lt L (by decide : 0 < 64)
    have hdm1 := Nat.div_add_mod (L - 1) 64; have hlt1 := Nat.mod_lt (L - 1) (by decide : 0 < 64)
    have hdiv_eq : L / 64 = (L - 1) / 64 := by omega
    refine ⟨?_, ?_, hnblk_lt, hrem_lo, hrem_hi⟩
    · simp only [hmask, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, hlsr, hdiv_eq, Nat.shiftLeft_eq, Nat.mul_comm, BitVec.toNat_ofNat]
    · simp only [hmask, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      have hrem_eq : L - 64 * ((L - 1) / 64) = L % 64 := by omega
      rw [hand, hrem_eq, BitVec.toNat_ofNat]; symm; exact Nat.mod_eq_of_lt (by omega)

/-! ## 4. Shared Frame Invariants & Outer-SHA-256 / Dealloc / `Vec<u8>` Tail (`+0x06f0 → +0x08ec`) -/

structure HmacUpperSaved (rb0 rb : MachineRegs) : Prop where
  x28_eq : rb.x28 = rb0.x28 := by rfl
  d8_eq  : rb.simd.v8.truncate 64  = rb0.simd.v8.truncate 64  := by rfl
  d9_eq  : rb.simd.v9.truncate 64  = rb0.simd.v9.truncate 64  := by rfl
  d10_eq : rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 := by rfl
  d11_eq : rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 := by rfl
  d12_eq : rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 := by rfl
  d13_eq : rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 := by rfl
  d14_eq : rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 := by rfl
  d15_eq : rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64 := by rfl

theorem HmacUpperSaved.trans {a b c : MachineRegs}
    (h1 : HmacUpperSaved a b) (h2 : HmacUpperSaved b c) : HmacUpperSaved a c :=
  { x28_eq := h2.x28_eq.trans h1.x28_eq
    d8_eq := h2.d8_eq.trans h1.d8_eq, d9_eq := h2.d9_eq.trans h1.d9_eq
    d10_eq := h2.d10_eq.trans h1.d10_eq, d11_eq := h2.d11_eq.trans h1.d11_eq
    d12_eq := h2.d12_eq.trans h1.d12_eq, d13_eq := h2.d13_eq.trans h1.d13_eq
    d14_eq := h2.d14_eq.trans h1.d14_eq, d15_eq := h2.d15_eq.trans h1.d15_eq }

theorem HmacUpperSaved.of_cs {a b : MachineRegs}
    (h : CalleeSavedPreserved a b) : HmacUpperSaved a b :=
  { x28_eq := h.x28_eq, d8_eq := h.d8_eq, d9_eq := h.d9_eq, d10_eq := h.d10_eq, d11_eq := h.d11_eq
    d12_eq := h.d12_eq, d13_eq := h.d13_eq, d14_eq := h.d14_eq, d15_eq := h.d15_eq }

theorem HmacUpperSaved.step_cs {rb0 rb rbPre rbRet : MachineRegs}
    (h0 : HmacUpperSaved rb0 rb) (hcs : CalleeSavedPreserved rbPre rbRet)
    (hx28 : rbPre.x28 = rb0.x28 := by first | rfl | exact h0.x28_eq)
    (hd8 : rbPre.simd.v8 = rb.simd.v8 := by rfl) (hd9 : rbPre.simd.v9 = rb.simd.v9 := by rfl)
    (hd10 : rbPre.simd.v10 = rb.simd.v10 := by rfl) (hd11 : rbPre.simd.v11 = rb.simd.v11 := by rfl)
    (hd12 : rbPre.simd.v12 = rb.simd.v12 := by rfl) (hd13 : rbPre.simd.v13 = rb.simd.v13 := by rfl)
    (hd14 : rbPre.simd.v14 = rb.simd.v14 := by rfl) (hd15 : rbPre.simd.v15 = rb.simd.v15 := by rfl) :
    HmacUpperSaved rb0 rbRet :=
  { x28_eq := hcs.x28_eq.trans hx28
    d8_eq := hcs.d8_eq.trans ((congrArg (BitVec.truncate 64) hd8).trans h0.d8_eq)
    d9_eq := hcs.d9_eq.trans ((congrArg (BitVec.truncate 64) hd9).trans h0.d9_eq)
    d10_eq := hcs.d10_eq.trans ((congrArg (BitVec.truncate 64) hd10).trans h0.d10_eq)
    d11_eq := hcs.d11_eq.trans ((congrArg (BitVec.truncate 64) hd11).trans h0.d11_eq)
    d12_eq := hcs.d12_eq.trans ((congrArg (BitVec.truncate 64) hd12).trans h0.d12_eq)
    d13_eq := hcs.d13_eq.trans ((congrArg (BitVec.truncate 64) hd13).trans h0.d13_eq)
    d14_eq := hcs.d14_eq.trans ((congrArg (BitVec.truncate 64) hd14).trans h0.d14_eq)
    d15_eq := hcs.d15_eq.trans ((congrArg (BitVec.truncate 64) hd15).trans h0.d15_eq) }

@[expose] def hmacSavedCallee (sp : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsToUninit (sp + 32#64) 32 ∗
  ptsToUninit (sp + 96#64) 32 ∗
  ptsTo (sp + 128#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsToU64 (sp + 144#64) .full rb0.x27 ∗
  ptsToUninit (sp + 152#64) 8 ∗
  ptsTo (sp + 160#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (sp + 176#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (sp + 192#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (sp + 208#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

theorem max_malloc_ge_64 : 64 ≤ MAX_MALLOC_REQ := by dsimp only [MAX_MALLOC_REQ]; omega
theorem max_malloc_ge_32 : 32 ≤ MAX_MALLOC_REQ := by dsimp only [MAX_MALLOC_REQ]; omega

set_option maxHeartbeats 400000 in
private theorem hmac_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (rb0 rbE : MachineRegs) (sp sretPtr outPtr keyPtr dataPtr tagCand : BitVec 64)
    (dqKey dqData : Dfrac) (key data : List (BitVec 8))
    (tagOpt : Option (BitVec 64)) (outerSt : ShaState)
    (physAvail slotsAvail callocStack mallocStack freeStack p3 s3 : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom pl)
    (hsp_def : sp = rb0.sp - 224#64) (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp224 : 224 ≤ rb0.sp.toNat)
    (hsret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (htag_cand : (if decide (tagCand < 32#64) then tagCand else 32#64) =
      BitVec.ofNat 64 (hmacTagOutLen tagOpt))
    (hout_nz : outPtr ≠ 0#64) (hout_al : outPtr.toNat % 16 = 0)
    (hout_va : outPtr.toNat + 32 ≤ USER_VA_LIMIT) (hout_bnd : outPtr.toNat + 32 ≤ 2 ^ 64)
    (hp_eq : p3 - mallocPhysCost 32 = physAvail - hmacPhysCost)
    (hs_eq : s3 - mallocSlotsCost 32 = slotsAvail - hmacSlotsCost)
    (hrbE_sp : rbE.sp = sp) (hrbE_0 : rbE.x0 = outPtr) (hrbE_19 : rbE.x19 = sretPtr)
    (hrbE_27 : rbE.x27 = tagCand) (hup13 : HmacUpperSaved rb0 rbE) :
    let remStack := Nat.max 480 (Nat.max (Nat.max 48 callocStack) (Nat.max mallocStack freeStack))
    Reaches onExit (pl.atomAddr rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id + 0x7b4#64)
      (ctx ∗ regsOwn rbE ∗ StackBelow sp remStack ∗
       ptsToUninit outPtr 32 ∗ block outPtr 32 ∗
       heap (p3 - mallocPhysCost 32) (s3 - mallocSlotsCost 32) ∗
       ptsTo (sp + 64#64) .full (shaStateBytes outerSt) ∗
       ptsTo sp .full (hmacWith sha256CompressState key data) ∗
       ptsToUninit sretPtr 24 ∗ ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗
       hmacSavedCallee sp rb0)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (hmacStackNeed callocStack mallocStack freeStack) ∗
        (libcruxHmacSha256Spec heap block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
          physAvail slotsAvail callocStack mallocStack freeStack).post rb0 rb') := by
  intro remStack
  have hsp_sub : sp.toNat = rb0.sp.toNat - 224 := by
    rw [hsp_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 224 ≤ rb0.sp.toNat; exact hsp224)]; rfl
  have hsp_al : sp.toNat % 16 = 0 := by omega
  have hbnd_sp : sp.toNat + 224 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hrbE_eq : rbE = { rbE with sp := sp, x0 := outPtr, x19 := sretPtr, x27 := tagCand, x28 := rb0.x28 } := by
    have hx28 := hup13.x28_eq; cases rbE; dsimp only at hrbE_sp hrbE_0 hrbE_19 hrbE_27 hx28
    subst hrbE_sp hrbE_0 hrbE_19 hrbE_27 hx28; rfl
  rw [hrbE_eq]; norm_regs
  have htag_len : (hmacWith sha256CompressState key data).length = 32 := hmacWith_length sha256CompressState key data
  generalize htagBs : hmacWith sha256CompressState key data = tagBs at htag_len ⊢
  rw [bytes32_chunks2 tagBs htag_len]; unfold hmacSavedCallee; sym_steps
  rw [← bytes32_chunks2 tagBs htag_len, show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 from rfl,
      htag_cand, ptsTo_pair64 sretPtr 32#64 outPtr (by omega), hp_eq, hs_eq]
  sep_rw [ptsTo_uninit_of_full sp tagBs, ptsTo_uninit_of_full (sp + 64#64) (shaStateBytes outerSt)]
  rw [htag_len, length_shaStateBytes, ← htagBs]; subst hsp_def; sym_stack_free
  rw [show remStack + 224 = hmacStackNeed callocStack mallocStack freeStack by
    dsimp only [hmacStackNeed, remStack]; omega]
  have hp_out : outPtr ≠ 0#64 ∧ outPtr.toNat % 16 = 0 ∧ outPtr.toNat + 32 ≤ USER_VA_LIMIT ∧ outPtr.toNat + 32 ≤ 2 ^ 64 :=
    ⟨hout_nz, hout_al, hout_va, hout_bnd⟩
  refine Reaches.ret rfl ?_ (by
    dsimp only [libcruxHmacSha256Spec]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ outPtr)))
    change _ ⊢ _ ∗ (_ ∗ (_ ∗ _ ∗ _ ∗ ptsTo (sretPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 (hmacTagOutLen tagOpt))) ∗ _))
    exact Entails.trans (pure_sepConj_intro_left hp_out Entails.rfl) (by sep_frame))
  exact { sp_eq := by dsimp only; bv_omega, d8_eq := hup13.d8_eq, d9_eq := hup13.d9_eq, d10_eq := hup13.d10_eq,
          d11_eq := hup13.d11_eq, d12_eq := hup13.d12_eq, d13_eq := hup13.d13_eq, d14_eq := hup13.d14_eq, d15_eq := hup13.d15_eq }

set_option maxHeartbeats 400000 in
theorem hmac_step3_outer_and_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (rb0 rb2 : MachineRegs) (sp sretPtr keyPtr dataPtr keyBufPtr ipadPtr opadPtr tagCand : BitVec 64)
    (dqKey dqData : Dfrac) (key data : List (BitVec 8))
    (tagOpt : Option (BitVec 64)) (innerSt : ShaState)
    (physAvail slotsAvail callocStack mallocStack freeStack : Nat)
    (hpl : LibcruxHmacPlacement pl) (hhmac : ctx ⊢ LibcruxHmacCtx pl)
    (hmemcpy_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ p s, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block p s mallocStack))
    (hdealloc : ∀ ptr req p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block ptr req p s freeStack))
    (hsp_def : sp = rb0.sp - 224#64) (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hsp224 : 224 ≤ rb0.sp.toNat)
    (_hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (htag_cand : (if decide (tagCand < 32#64) then tagCand else 32#64) =
      BitVec.ofNat 64 (hmacTagOutLen tagOpt))
    (hphys : hmacPhysCost ≤ physAvail) (hslots : hmacSlotsCost ≤ slotsAvail)
    (hk_nz : keyBufPtr ≠ 0#64) (_hk_bnd : keyBufPtr.toNat + 64 ≤ 2 ^ 64)
    (hi_nz : ipadPtr ≠ 0#64) (hi_bnd : ipadPtr.toNat + 64 ≤ 2 ^ 64)
    (ho_nz : opadPtr ≠ 0#64) (ho_bnd : opadPtr.toNat + 64 ≤ 2 ^ 64)
    (hinner_eq : innerSt.toList.flatMap (toBEBytes 4) =
      libcruxHmacInnerPure sha256CompressState
        ((libcruxHmacKeyBlock sha256CompressState key).map (· ^^^ 0x36#8)) data)
    (hrb2_sp : rb2.sp = sp) (hrb2_up : HmacUpperSaved rb0 rb2)
    (hrb2_19 : rb2.x19 = sretPtr) (hrb2_22 : rb2.x22 = keyBufPtr)
    (hrb2_23 : rb2.x23 = ipadPtr) (hrb2_24 : rb2.x24 = opadPtr)
    (hrb2_27 : rb2.x27 = tagCand) :
    let k₀ := libcruxHmacKeyBlock sha256CompressState key
    let ipad := k₀.map (· ^^^ 0x36#8)
    let opad := k₀.map (· ^^^ 0x5c#8)
    let remStack := Nat.max 480 (Nat.max (Nat.max 48 callocStack) (Nat.max mallocStack freeStack))
    let p3 := physAvail - mallocPhysCost 64 - mallocPhysCost 64 - mallocPhysCost 64
    let s3 := slotsAvail - mallocSlotsCost 64 - mallocSlotsCost 64 - mallocSlotsCost 64
    Reaches onExit
      (pl.atomAddr rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id + 0x6f0#64)
      (ctx ∗ regsOwn rb2 ∗ StackBelow sp remStack ∗
       ptsToUninit sp 32 ∗ ptsTo (sp + 64#64) .full (shaStateBytes innerSt) ∗
       ptsTo keyBufPtr .full k₀ ∗ block keyBufPtr 64 ∗
       ptsTo ipadPtr .full ipad ∗ block ipadPtr 64 ∗
       ptsTo opadPtr .full opad ∗ block opadPtr 64 ∗
       ptsToUninit sretPtr 24 ∗ ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗
       heap p3 s3 ∗ hmacSavedCallee sp rb0)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (hmacStackNeed callocStack mallocStack freeStack) ∗
        (libcruxHmacSha256Spec heap block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
          physAvail slotsAvail callocStack mallocStack freeStack).post rb0 rb') := by
  intro k₀ ipad opad remStack p3 s3
  have hcode : ctx ⊢ CodeAtomLoaded rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom pl :=
    Entails.trans hhmac (by unfold LibcruxHmacCtx; sep_cancel)
  have hhacl : ctx ⊢ HaclSha256LoadedCtx pl :=
    Entails.trans hhmac (by unfold LibcruxHmacCtx; sep_cancel)
  have hcode_init : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl11sha256_initAtom pl :=
    Entails.trans hhacl (by unfold HaclSha256LoadedCtx; sep_cancel)
  have hcode_upd : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom pl :=
    Entails.trans hhacl (by unfold HaclSha256LoadedCtx; sep_cancel)
  have hcode_nb : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl21sha256_update_nblocksAtom pl :=
    Entails.trans hhacl (by unfold HaclSha256LoadedCtx; sep_cancel)
  have hcode_fin : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_finishAtom pl :=
    Entails.trans hhacl (by unfold HaclSha256LoadedCtx; sep_cancel)
  have hven_if := hpl.ven_inner_finish; have hven_oi := hpl.ven_outer_init
  have hven_on1 := hpl.ven_outer_nblocks_opad; have hven_on2 := hpl.ven_outer_nblocks_empty
  have hven_ol := hpl.ven_outer_last; have hven_of := hpl.ven_outer_finish
  have hven_do := hpl.ven_dealloc_opad; have hven_di := hpl.ven_dealloc_ipad
  have hven_dk := hpl.ven_dealloc_key; have hven_so := hpl.ven_shim_out
  have hven_ao := hpl.ven_alloc_out
  have hsp_sub : sp.toNat = rb0.sp.toNat - 224 := by
    rw [hsp_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 224 ≤ rb0.sp.toNat; exact hsp224)]; rfl
  have hsp_al : sp.toNat % 16 = 0 := by omega
  have hbnd_sp : sp.toNat + 224 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hbnd_sp64 : (sp + 64#64).toNat + 32 ≤ 2 ^ 64 := by
    have h64 : (64#64 : BitVec 64).toNat = 64 := rfl
    rw [BitVec.toNat_add, h64, Nat.mod_eq_of_lt (by omega)]; omega
  have hrem_st : 480 ≤ remStack ∧ mallocStack ≤ remStack ∧ freeStack ≤ remStack := by
    dsimp only [remStack, Nat.max_def]; split_ifs <;> refine ⟨by omega, by omega, by omega⟩
  have hk0_len : k₀.length = 64 := libcruxHmacKeyBlock_length sha256CompressState key
  have hipad_len : ipad.length = 64 := by dsimp only [ipad]; rw [List.length_map, hk0_len]
  have hopad_len : opad.length = 64 := by dsimp only [opad]; rw [List.length_map, hk0_len]
  have hrb2_eq : rb2 =
      { rb2 with
        sp := sp, x19 := sretPtr, x22 := keyBufPtr, x23 := ipadPtr, x24 := opadPtr,
        x27 := tagCand, x28 := rb0.x28 } := by
    have hx28 := hrb2_up.x28_eq
    cases rb2; dsimp only at hrb2_sp hrb2_19 hrb2_22 hrb2_23 hrb2_24 hrb2_27 hx28
    subst hrb2_sp hrb2_19 hrb2_22 hrb2_23 hrb2_24 hrb2_27 hx28; rfl
  rw [hrb2_eq]; norm_regs
  sym_steps
  have hcall_ifin := hacl_sha256_finish_sym_ok (onExit := onExit) (sp + 64#64) .full innerSt
    ipadPtr ipad hpl.hacl.sym_sha256_finish hcode_fin
  have hpure_ifin :
      sp + 64#64 = sp + 64#64 ∧ 8 ≤ (8#64 : BitVec 64).toNat ∧ (sp + 64#64).toNat + 32 ≤ 2 ^ 64 ∧
        ipadPtr = ipadPtr ∧ 32 ≤ (64#64 : BitVec 64).toNat ∧ 32 ≤ ipad.length ∧
        ipadPtr.toNat + ipad.length ≤ 2 ^ 64 :=
    ⟨rfl, by decide, hbnd_sp64, rfl, by decide, by omega, by omega⟩
  sym_call hcall_ifin
  let inner := libcruxHmacInnerPure sha256CompressState ipad data
  have hinner_len : inner.length = 32 := by
    dsimp only [inner]; rw [libcruxHmacInnerPure_eq_sha256With _ _ _ hipad_len, sha256With_length]
  rw [hinner_eq]
  have hup3 := hrb2_up.step_cs hcs
  sym_steps
  have hcall_oinit := hacl_sha256_init_sym_ok (onExit := onExit) (sp + 64#64)
    (shaStateBytes innerSt) hpl.hacl.sym_sha256_init hcode_init
  have hpure_oinit :
      sp + 64#64 = sp + 64#64 ∧ 8 ≤ (8#64 : BitVec 64).toNat ∧
        (shaStateBytes innerSt).length = 32 ∧ (sp + 64#64).toNat + 32 ≤ 2 ^ 64 :=
    ⟨rfl, by decide, length_shaStateBytes innerSt, hbnd_sp64⟩
  sym_call hcall_oinit
  have hup4 := hup3.step_cs hcs
  sym_steps
  have hcall_onb1 := hacl_sha256_update_nblocks_sym_ok (onExit := onExit) 64 opadPtr .full opad
    (sp + 64#64) sha256IV hpl.hacl.sym_sha256_update_nblocks hcode_nb hcode_upd
    hpl.hacl.ven_nblocks_update
  have hpure_onb1 :
      64 < 2 ^ 32 ∧ (64#64 : BitVec 64).truncate 32 = BitVec.ofNat 32 64 ∧
        opadPtr = opadPtr ∧ (64#64 : BitVec 64).toNat = opad.length ∧ 64 ≤ opad.length ∧
        opad.length + 64 < 2 ^ 64 ∧ opadPtr.toNat + opad.length ≤ 2 ^ 64 ∧
        sp + 64#64 = sp + 64#64 ∧ 8 ≤ (8#64 : BitVec 64).toNat ∧ (sp + 64#64).toNat + 32 ≤ 2 ^ 64 :=
    ⟨by decide, rfl, rfl, hopad_len.symm, by omega, by omega, by omega, rfl, by decide, hbnd_sp64⟩
  sym_call hcall_onb1
  have hopad_fold : (chunks64 (opad.take (64 * (64 / 64)))).foldl sha256CompressState sha256IV =
      sha256CompressState sha256IV opad := by
    rw [show 64 * (64 / 64) = 64 by rfl, List.take_of_length_le (by omega),
        chunks64_exact_one opad hopad_len, List.foldl_cons, List.foldl_nil]
  rw [hopad_fold]
  have hup5 := hup4.step_cs hcs
  sym_steps
  try (conv => arg 3; simp +failIfUnchanged only [mov_w_eq])
  have hipad_nil : ptsTo ipadPtr .full (inner ++ ipad.drop 32) =
      (ptsTo ipadPtr .full [] ∗ ptsTo ipadPtr .full (inner ++ ipad.drop 32)) := by
    conv_lhs => rw [show inner ++ ipad.drop 32 = [] ++ (inner ++ ipad.drop 32) from rfl]
    rw [ptsTo_append (by simp [hinner_len, hipad_len]), List.length_nil]; simp
  sep_rw [hipad_nil]
  have hcall_onb2 := hacl_sha256_update_nblocks_sym_ok (onExit := onExit) 0 ipadPtr .full []
    (sp + 64#64) (sha256CompressState sha256IV opad)
    hpl.hacl.sym_sha256_update_nblocks hcode_nb hcode_upd hpl.hacl.ven_nblocks_update
  have hpure_onb2 :
      0 < 2 ^ 32 ∧ (0#64 : BitVec 64).truncate 32 = BitVec.ofNat 32 0 ∧
        ipadPtr = ipadPtr ∧ (0#64 : BitVec 64).toNat = ([] : List (BitVec 8)).length ∧
        0 ≤ ([] : List (BitVec 8)).length ∧ ([] : List (BitVec 8)).length + 64 < 2 ^ 64 ∧
        ipadPtr.toNat + ([] : List (BitVec 8)).length ≤ 2 ^ 64 ∧
        sp + 64#64 = sp + 64#64 ∧ 8 ≤ (8#64 : BitVec 64).toNat ∧ (sp + 64#64).toNat + 32 ≤ 2 ^ 64 :=
    ⟨by decide, rfl, rfl, rfl, by omega, by decide, by simp; have := ipadPtr.isLt; omega,
     rfl, by decide, hbnd_sp64⟩
  sym_call hcall_onb2
  rw [show (chunks64 (([] : List (BitVec 8)).take (64 * (0 / 64)))).foldl sha256CompressState
        (sha256CompressState sha256IV opad) = sha256CompressState sha256IV opad by
        rw [List.take_nil, chunks64_of_length_lt (by decide), List.foldl_nil]]
  sep_rw [← hipad_nil]
  have hup6 := hup5.step_cs hcs
  have hcomb_len : (inner ++ ipad.drop 32).length = 64 := by
    rw [List.length_append, hinner_len, List.length_drop, hipad_len]
  sym_steps
  have hcall_olast := hacl_sha256_update_last_sym_ok (onExit := onExit) 96 32 ipadPtr .full
    (inner ++ ipad.drop 32) (sp + 64#64) (sha256CompressState sha256IV opad)
    hpl.hacl hhacl hmemcpy_code hsym_memcpy
  have hpure_olast :
      (96#64 : BitVec 64).toNat = 96 ∧ 32 ≤ 64 ∧ (32#64 : BitVec 64).truncate 32 = BitVec.ofNat 32 32 ∧
        ipadPtr = ipadPtr ∧ (64#64 : BitVec 64).toNat = (inner ++ ipad.drop 32).length ∧
        32 ≤ (inner ++ ipad.drop 32).length ∧ ipadPtr.toNat + (inner ++ ipad.drop 32).length ≤ 2 ^ 64 ∧
        sp + 64#64 = sp + 64#64 ∧ 8 ≤ (8#64 : BitVec 64).toNat ∧ (sp + 64#64).toNat + 32 ≤ 2 ^ 64 :=
    ⟨rfl, by omega, rfl, rfl, hcomb_len.symm, by omega, by omega, rfl, by decide, hbnd_sp64⟩
  sym_call hcall_olast
  have htake_inner : (inner ++ ipad.drop 32).take 32 = inner := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rw [htake_inner]
  let outerSt := haclUpdateLastState sha256CompressState 96 inner (sha256CompressState sha256IV opad)
  have hup7 := hup6.step_cs hcs
  sym_steps
  have hcall_ofin := hacl_sha256_finish_uninit_sym_ok (onExit := onExit) (sp + 64#64) .full
    outerSt sp hpl.hacl.sym_sha256_finish hcode_fin
  have hpure_ofin :
      sp + 64#64 = sp + 64#64 ∧ 8 ≤ (8#64 : BitVec 64).toNat ∧ (sp + 64#64).toNat + 32 ≤ 2 ^ 64 ∧
        sp = sp ∧ 32 ≤ (32#64 : BitVec 64).toNat ∧ sp.toNat + 32 ≤ 2 ^ 64 :=
    ⟨rfl, by decide, hbnd_sp64, rfl, by decide, by omega⟩
  sym_call hcall_ofin
  have htag_eq : outerSt.toList.flatMap (toBEBytes 4) = hmacWith sha256CompressState key data := by
    change libcruxHmacPure sha256CompressState key data = _
    exact libcruxHmacPure_eq_hmacWith key data
  rw [htag_eq]
  have hup8 := hup7.step_cs hcs
  sep_rw [ptsTo_uninit_of_full opadPtr opad]; rw [hopad_len]
  sym_steps
  have hd_opad := hdealloc opadPtr 64 p3 s3
  have hpure_do : opadPtr = opadPtr ∧ opadPtr ≠ 0#64 := ⟨rfl, ho_nz⟩
  sym_call hd_opad
  rw [freePhysRefund_64, Nat.add_zero]
  have hup9 := hup8.step_cs hcs
  sep_rw [ptsTo_uninit_of_full ipadPtr (inner ++ ipad.drop 32)]; rw [hcomb_len]
  sym_steps
  have hd_ipad := hdealloc ipadPtr 64 p3 s3
  have hpure_di : ipadPtr = ipadPtr ∧ ipadPtr ≠ 0#64 := ⟨rfl, hi_nz⟩
  sym_call hd_ipad
  rw [freePhysRefund_64, Nat.add_zero]
  have hup10 := hup9.step_cs hcs
  sep_rw [ptsTo_uninit_of_full keyBufPtr k₀]; rw [hk0_len]
  sym_steps
  have hd_key := hdealloc keyBufPtr 64 p3 s3
  have hpure_dk : keyBufPtr = keyBufPtr ∧ keyBufPtr ≠ 0#64 := ⟨rfl, hk_nz⟩
  sym_call hd_key
  rw [freePhysRefund_64, Nat.add_zero]
  have hup11 := hup10.step_cs hcs
  sym_call hshim
  have hup12 := hup11.step_cs hcs
  sym_steps
  have halloc32 := halloc p3 s3
  have hpure_a32 :
      1 ≤ (32#64 : BitVec 64).toNat ∧ (32#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
        (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (32#64 : BitVec 64).toNat ∧
        mallocPhysCost (32#64 : BitVec 64).toNat ≤ p3 ∧
        mallocSlotsCost (32#64 : BitVec 64).toNat ≤ s3 := by
    change 1 ≤ 32 ∧ 32 ≤ MAX_MALLOC_REQ ∧ 1 ≤ 16 ∧ 1 ≤ 32 ∧
      mallocPhysCost 32 ≤ p3 ∧ mallocSlotsCost 32 ≤ s3
    refine ⟨by omega, max_malloc_ge_32, by omega, by omega, ?_, ?_⟩
    · dsimp only [p3, hmacPhysCost] at hphys ⊢; omega
    · dsimp only [s3, hmacSlotsCost] at hslots ⊢; omega
  sym_call halloc32
  apply Reaches.assert_pure
    (φ := rb_ret.x0 ≠ 0#64 ∧ rb_ret.x0.toNat % 16 = 0 ∧
      rb_ret.x0.toNat + (32#64 : BitVec 64).toNat ≤ USER_VA_LIMIT ∧
      rb_ret.x0.toNat + (32#64 : BitVec 64).toNat ≤ 2 ^ 64)
    (by sep_cancel)
  rintro ⟨hout_nz, hout_al, hout_va, hout_bnd⟩
  sym_branch hbr_oom_out
  · exfalso; rw [beq_iff_eq] at hbr_oom_out; exact hout_nz hbr_oom_out
  · rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 from rfl]
    have hup13 := hup12.step_cs hcs
    have hp_eq : p3 - mallocPhysCost 32 = physAvail - hmacPhysCost := by dsimp only [p3, hmacPhysCost]; omega
    have hs_eq : s3 - mallocSlotsCost 32 = slotsAvail - hmacSlotsCost := by dsimp only [s3, hmacSlotsCost]; omega
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn _ ∗ StackBelow sp remStack ∗ ptsToUninit rb_ret.x0 32 ∗ block rb_ret.x0 32 ∗
        heap (p3 - mallocPhysCost 32) (s3 - mallocSlotsCost 32) ∗ ptsTo (sp + 64#64) .full (shaStateBytes outerSt) ∗
        ptsTo sp .full (hmacWith sha256CompressState key data) ∗ ptsToUninit sretPtr 24 ∗
        ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗ hmacSavedCallee sp rb0)
      (by sep_frame) ?_
    exact hmac_epilogue heap block rb0 _ sp sretPtr rb_ret.x0 keyPtr dataPtr tagCand dqKey dqData
      key data tagOpt outerSt physAvail slotsAvail callocStack mallocStack freeStack p3 s3
      hcode hsp_def hsp0_al hsp224 hsret_bnd htag_cand hout_nz hout_al hout_va hout_bnd
      hp_eq hs_eq rfl rfl rfl rfl
      { d8_eq := hup13.d8_eq, d9_eq := hup13.d9_eq, d10_eq := hup13.d10_eq, d11_eq := hup13.d11_eq,
        d12_eq := hup13.d12_eq, d13_eq := hup13.d13_eq, d14_eq := hup13.d14_eq, d15_eq := hup13.d15_eq }

end LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers
