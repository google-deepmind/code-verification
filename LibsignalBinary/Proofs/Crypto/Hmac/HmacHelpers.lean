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
import ProofLib.IPM

/-!
# Placement, Specifications, & Pure Helpers for `libcrux_hmac::hmac` (`Crypto.Hmac.HmacHelpers`)

Defines `LibcruxHmacPlacement`, `LibcruxHmacCtx` (`SepPersistent`), `EncodeTagOpt`,
`libcruxHmacSha256Spec`, and `libcruxHmacSha256VecSpec` for `_RNvCshkD2QSGMpml_12libcrux_hmac4hmac`
(`Algorithm::Sha256`, `LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers

open Arm64
open AtomSep (
  SepProp SepPersistent Dfrac AbiSpec ptsTo ptsToU64 ptsToUninit Entails
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.HMAC (hmacWith)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost freePhysRefund)
open LibsignalBinary.Generated.Crypto (
  rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom
  libcrux_hmac_cst16_off80Atom
  libcrux_hmac_cst16_off90Atom
  libcrux_sha2_cst16_offe0Atom
  libcrux_sha2_cst16_offf0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math (sha256CompressState)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclApiBase (
  HaclSha256Placement HaclSha256LoadedCtx roDataAtomLoaded_of_eq_addr
)

/-! ## 1. Symbol, Static Placement Invariants, & Persistent Context -/

/-- Mangled symbol name for `libcrux_hmac::hmac`. -/
@[expose] def libcruxHmacSym : String :=
  "_RNvCshkD2QSGMpml_12libcrux_hmac4hmac"

/-- Static symbol-to-atom and veneer-absence placement facts for `libcrux_hmac::hmac`
(`Algorithm::Sha256` execution path) and its `libcrux_sha2::hacl` callees. -/
structure LibcruxHmacPlacement (pl : LinkPlacement) : Prop where
  hacl : HaclSha256Placement pl := by exact {}
  sym_libcrux_hmac : pl.symAddr libcruxHmacSym = pl.atomAddr rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id := by decide
  no_veneer : ∀ off, pl.veneerAt rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id off = none := by intro _; rfl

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
  iStart as [#hcode #hhacl]
  have he0 : HaclSha256LoadedCtx pl ⊢ RODataAtomLoaded libcrux_hmac_cst16_off80Atom pl :=
    Entails.trans (by unfold HaclSha256LoadedCtx; sep_cancel) (roDataAtomLoaded_of_eq_addr h80)
  have hf0 : HaclSha256LoadedCtx pl ⊢ RODataAtomLoaded libcrux_hmac_cst16_off90Atom pl :=
    Entails.trans (by unfold HaclSha256LoadedCtx; sep_cancel) (roDataAtomLoaded_of_eq_addr h90)
  iDestruct (he0) with [#hhacl] as #hro80
  iDestruct (hf0) with [#hhacl] as #hro90
  unfold LibcruxHmacCtx
  iFrame!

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

/-- `AbiSpec` for `_RNvCshkD2QSGMpml_12libcrux_hmac4hmac` on the `Algorithm::Sha256` path. -/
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

end LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers
