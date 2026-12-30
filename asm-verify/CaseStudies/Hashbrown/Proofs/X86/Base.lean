/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Spec.Core
public import CaseStudies.Hashbrown.Generated.HashbrownX86Atoms
public import CaseStudies.Hashbrown.Proofs.Pure.Defs
public import CaseStudies.Hashbrown.Proofs.X86.SwissTable16
public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import ProofLib.X86.Lowering.Cert

import ProofLib.X86.Sep.Tactics

/-!
# Shared x86-64 Separation-Logic Foundations for `CaseStudies.Hashbrown` (`CaseStudies.Hashbrown.Proofs.X86.Base`)

Defines layout-generic (zero `*Placement.lean` imports) x86-64 foundations for the `Hashbrown`
verification campaign:
1. Calling convention helpers (`sysv6Cc`, `sysv6Ret2Cc`),
2. Atom and symbol abbreviations for all x86-64 `hashbrown_verified`, alloc-shim, CLI, and stderr
   atoms,
3. `U64Map` header and 16-byte SSE2 backing-table spatial ownership (`RawMapHdr`, `rawMapHdrOwn`,
   `BucketSlotOwn`, `TableBucketsOwn`, `TableBackingOwn`, `U64MapOwn`) plus uninit split/join
   lemmas for `drop`, `clear`, and `with_capacity`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.X86

open AtomSep (Dfrac)
open _root_.X86.ObjLink (CodeAtom ObjDataAtom LinkPlacement)
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open CaseStudies.Hashbrown.Pure
open scoped X86.SepNotation

/-! ## 1. Calling Conventions (`sysv6Cc`, `sysv6Ret2Cc`) -/

/-- Standard 6-argument System V AMD64 calling convention (`rdi..r9 -> rax`, matching `ccSysv6`). -/
@[expose] def sysv6Cc : CallConv X86Loc :=
  mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9] [.gpr .rax]
    (List.replicate 6 (.int .w64)) [.int .w64]

/-- 6-argument System V AMD64 calling convention returning `(rax, rdx)` (matching `ccSysv6Ret2`). -/
@[expose] def sysv6Ret2Cc : CallConv X86Loc :=
  mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9] [.gpr .rax, .gpr .rdx]
    (List.replicate 6 (.int .w64)) [.int .w64, .int .w64]

theorem lookup_sysv6Cc : x86CallConvTable.lookup ccSysv6 = some sysv6Cc :=
  lookup_ccSysv6

theorem lookup_cert_sysv6Cc : x86CertCallConvTable.lookup ccSysv6 = some sysv6Cc := by
  rfl

theorem lookup_cert_sysv6Ret2Cc : x86CertCallConvTable.lookup ccSysv6Ret2 = some sysv6Ret2Cc := by
  rfl

/-! ## 2. Atom & Symbol Abbreviations -/

-- `hashbrown_verified` code & `.rodata` atoms
abbrev reserveRehashAtom : CodeAtom :=
  rINvMs6_NtCsdEy6oEZRVJs_9hashbrown3rawINtB6_8RawTableTyyEE14reserve_rehashNCINvNtB8_3map11make_hasheryyNtCs9dx4rxz5byR_18hashbrown_verified13FxBuildHasherE0EB1FAtom
abbrev hbClearAtom : CodeAtom := hashbrown_clearAtom
abbrev hbContainsKeyAtom : CodeAtom := hashbrown_contains_keyAtom
abbrev hbDropAtom : CodeAtom := hashbrown_dropAtom
abbrev hbGetAtom : CodeAtom := hashbrown_getAtom
abbrev hbInsertAtom : CodeAtom := hashbrown_insertAtom
abbrev hbIsEmptyAtom : CodeAtom := hashbrown_is_emptyAtom
abbrev hbLenAtom : CodeAtom := hashbrown_lenAtom
abbrev hbNewAtom : CodeAtom := hashbrown_newAtom
abbrev hbRemoveAtom : CodeAtom := hashbrown_removeAtom
abbrev hbWithCapacityAtom : CodeAtom := hashbrown_with_capacityAtom
abbrev hbEmptyCtrlDataAtom : ObjDataAtom := cst16_off10Atom
abbrev hbNewTemplateDataAtom : ObjDataAtom := lanon_9f2b42248cf3c7d99ddac8b49d1cb42e_1Atom

-- `hashbrown_cli_alloc_shim` code atoms
abbrev rustAllocShimAtom : CodeAtom := rNvCs1njKG4L9aB3_7_rustc12_rust_allocAtom
abbrev rustDeallocShimAtom : CodeAtom := rNvCs1njKG4L9aB3_7_rustc14_rust_deallocAtom
abbrev rustReallocShimAtom : CodeAtom := rNvCs1njKG4L9aB3_7_rustc14_rust_reallocAtom
abbrev rustAllocZeroedShimAtom : CodeAtom := rNvCs1njKG4L9aB3_7_rustc19_rust_alloc_zeroedAtom
abbrev rustNoAllocShimAtom : CodeAtom :=
  rNvCs1njKG4L9aB3_7_rustc35_rust_no_alloc_shim_is_unstable_v2Atom

-- `hashbrown_cli_bin` code atoms
abbrev langStartAtom : CodeAtom :=
  rINvNtCsiaXzZB6mOEP_3std2rt10lang_startNtNtB4_7process8ExitCodeECsbrTBXTtLVdp_13hashbrown_cliAtom
abbrev backtraceAtom : CodeAtom :=
  rINvNtNtCsiaXzZB6mOEP_3std3sys9backtrace28_rust_begin_short_backtraceFENtNtB6_7process8ExitCodeB19_ECsbrTBXTtLVdp_13hashbrown_cliAtom
abbrev langStartClosureAtom : CodeAtom :=
  rNCINvNtCsiaXzZB6mOEP_3std2rt10lang_startNtNtB6_7process8ExitCodeE0CsbrTBXTtLVdp_13hashbrown_cliAtom
abbrev langStartVtableShimAtom : CodeAtom :=
  rNSNvYNCINvNtCsiaXzZB6mOEP_3std2rt10lang_startNtNtBb_7process8ExitCodeE0INtNtNtCs9L9tuJX2du2_4core3ops8function6FnOnceuE9call_once6vtableCsbrTBXTtLVdp_13hashbrown_cliAtom
abbrev printBoolAtom : CodeAtom := rNvCsbrTBXTtLVdp_13hashbrown_cli10print_boolAtom
abbrev stripPrefixAtom : CodeAtom := rNvCsbrTBXTtLVdp_13hashbrown_cli12strip_prefixAtom
abbrev parseCommandAtom : CodeAtom := rNvCsbrTBXTtLVdp_13hashbrown_cli13parse_commandAtom
abbrev splitOnceSpaceAtom : CodeAtom := rNvCsbrTBXTtLVdp_13hashbrown_cli16split_once_spaceAtom
abbrev parseDecimalU64Atom : CodeAtom := rNvCsbrTBXTtLVdp_13hashbrown_cli17parse_decimal_u64Atom
abbrev rustMainAtom : CodeAtom := rNvCsbrTBXTtLVdp_13hashbrown_cli4mainAtom
abbrev bytesEqAtom : CodeAtom := rNvCsbrTBXTtLVdp_13hashbrown_cli8bytes_eqAtom
abbrev printU64Atom : CodeAtom := rNvCsbrTBXTtLVdp_13hashbrown_cli9print_u64Atom

-- `std_stderr` code & data atoms
abbrev stderrWriteAllAtom : CodeAtom :=
  rNvXso_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_6StderrNtB7_5Write9write_allAtom
abbrev stderrRefWriteAllAtom : CodeAtom :=
  rNvXsp_NtNtCsiaXzZB6mOEP_3std2io5stdioRNtB5_6StderrNtB7_5Write9write_allAtom
abbrev unixStderrWriteAllAtom : CodeAtom :=
  rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBaAtom
abbrev stderrInstanceDataAtom : ObjDataAtom :=
  rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio6stderr8INSTANCEAtom

-- Symbol names
abbrev reserveRehashSym : String :=
  "_RINvMs6_NtCsdEy6oEZRVJs_9hashbrown3rawINtB6_8RawTableTyyEE14reserve_rehashNCINvNtB8_3map11make_hasheryyNtCs9dx4rxz5byR_18hashbrown_verified13FxBuildHasherE0EB1F_"
abbrev rustAllocSym : String := "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc"
abbrev rustDeallocSym : String := "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
abbrev rustReallocSym : String := "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc"
abbrev rustAllocZeroedSym : String := "_RNvCs1njKG4L9aB3_7___rustc19___rust_alloc_zeroed"
abbrev rustNoAllocShimSym : String :=
  "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"
abbrev rdlAllocSym : String := "_RNvCs1njKG4L9aB3_7___rustc11___rdl_alloc"
abbrev rdlDeallocSym : String := "_RNvCs1njKG4L9aB3_7___rustc13___rdl_dealloc"
abbrev rdlReallocSym : String := "_RNvCs1njKG4L9aB3_7___rustc13___rdl_realloc"
abbrev rdlAllocZeroedSym : String := "_RNvCs1njKG4L9aB3_7___rustc18___rdl_alloc_zeroed"
abbrev stderrWriteAllSym : String :=
  "_RNvXso_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_6StderrNtB7_5Write9write_all"
abbrev stderrRefWriteAllSym : String :=
  "_RNvXsp_NtNtCsiaXzZB6mOEP_3std2io5stdioRNtB5_6StderrNtB7_5Write9write_all"
abbrev printSym : String := "_RNvNtNtCsiaXzZB6mOEP_3std2io5stdio6__print"
abbrev langStartInternalSym : String := "_RNvNtCsiaXzZB6mOEP_3std2rt19lang_start_internal"

/-! ## 3. `U64Map` Spatial Representation (`U64MapOwn`) -/

/-- 32-byte stack/memory header of `hashbrown::HashMap<u64, u64, FxBuildHasher>`:
    `+0x00`: `ctrl`, `+0x08`: `bucketMask`, `+0x10`: `growthLeft`, `+0x18`: `items`. -/
structure RawMapHdr where
  ctrl : BitVec 64
  bucketMask : BitVec 64
  growthLeft : BitVec 64
  items : BitVec 64
  deriving DecidableEq, Repr

/-- Ownership of the 32-byte `U64Map` header at `mapPtr` as 4 contiguous `u64` words. -/
@[expose] def rawMapHdrOwn (mapPtr : BitVec 64) (dq : Dfrac) (h : RawMapHdr) : X86.SepProp :=
  X86.ptsToU64 mapPtr dq h.ctrl ∗
  X86.ptsToU64 (mapPtr + 8#64) dq h.bucketMask ∗
  X86.ptsToU64 (mapPtr + 16#64) dq h.growthLeft ∗
  X86.ptsToU64 (mapPtr + 24#64) dq h.items

/-- Convert a full 32-byte header into `ptsToUninit mapPtr 32` (for `hashbrown_drop`). -/
theorem rawMapHdrOwn_to_uninit (mapPtr : BitVec 64) (h : RawMapHdr) :
    rawMapHdrOwn mapPtr .full h ⊢ |==> X86.ptsToUninit mapPtr 32 := by
  unfold rawMapHdrOwn X86.ptsToU64
  have h1 : X86.ptsTo mapPtr .full (AsmCore.leBytes64 h.ctrl) ⊢ |==> X86.ptsToUninit mapPtr 8 := by
    have hl : (AsmCore.leBytes64 h.ctrl).length = 8 := by simp [AsmCore.leBytes64]
    simpa [hl] using X86.ptsTo_to_uninit mapPtr (AsmCore.leBytes64 h.ctrl)
  have h2 : X86.ptsTo (mapPtr + 8#64) .full (AsmCore.leBytes64 h.bucketMask) ⊢
      |==> X86.ptsToUninit (mapPtr + 8#64) 8 := by
    have hl : (AsmCore.leBytes64 h.bucketMask).length = 8 := by simp [AsmCore.leBytes64]
    simpa [hl] using X86.ptsTo_to_uninit (mapPtr + 8#64) (AsmCore.leBytes64 h.bucketMask)
  have h3 : X86.ptsTo (mapPtr + 16#64) .full (AsmCore.leBytes64 h.growthLeft) ⊢
      |==> X86.ptsToUninit (mapPtr + 16#64) 8 := by
    have hl : (AsmCore.leBytes64 h.growthLeft).length = 8 := by simp [AsmCore.leBytes64]
    simpa [hl] using X86.ptsTo_to_uninit (mapPtr + 16#64) (AsmCore.leBytes64 h.growthLeft)
  have h4 : X86.ptsTo (mapPtr + 24#64) .full (AsmCore.leBytes64 h.items) ⊢
      |==> X86.ptsToUninit (mapPtr + 24#64) 8 := by
    have hl : (AsmCore.leBytes64 h.items).length = 8 := by simp [AsmCore.leBytes64]
    simpa [hl] using X86.ptsTo_to_uninit (mapPtr + 24#64) (AsmCore.leBytes64 h.items)
  have hjoin : X86.ptsToUninit mapPtr 32 =
      (X86.ptsToUninit mapPtr 8 ∗ X86.ptsToUninit (mapPtr + 8#64) 8 ∗
       X86.ptsToUninit (mapPtr + 16#64) 8 ∗ X86.ptsToUninit (mapPtr + 24#64) 8) := by
    rw [show (32 : Nat) = 8 + 24 from rfl, X86.ptsToUninit_add (by omega)]
    rw [show (24 : Nat) = 8 + 16 from rfl, X86.ptsToUninit_add (by omega)]
    rw [show (16 : Nat) = 8 + 8 from rfl, X86.ptsToUninit_add (by omega)]
    simp only [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
      show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl]
  rw [hjoin]
  refine X86.Entails.trans (X86.sepConj_mono h1 (X86.sepConj_mono h2 (X86.sepConj_mono h3 h4))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _)) (X86.bupd_sepConj _ _)

/-- Address `ctrl - 16 * (idx + 1)` of `(u64, u64)` bucket slot `idx` (`0 ≤ idx < buckets`). -/
@[expose] def bucketSlotAddr (ctrl : BitVec 64) (idx : Nat) : BitVec 64 :=
  ctrl - BitVec.ofNat 64 (16 * (idx + 1))

/-- Ownership of a single 16-byte `(u64, u64)` bucket slot at `addr`. -/
@[expose] def BucketSlotOwn (addr : BitVec 64) : Pure.BucketEntry → X86.SepProp
  | .full k v => X86.ptsTo addr .full (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v)
  | .empty => X86.ptsToUninit addr 16
  | .deleted => X86.ptsToUninit addr 16

theorem bucketSlotOwn_to_uninit (addr : BitVec 64) (e : Pure.BucketEntry) :
    BucketSlotOwn addr e ⊢ |==> X86.ptsToUninit addr 16 := by
  cases e with
  | empty => exact X86.bupd_intro _
  | deleted => exact X86.bupd_intro _
  | full k v =>
    dsimp only [BucketSlotOwn]
    have hl : (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v).length = 16 := by
      simp [AsmCore.leBytes64]
    simpa [hl] using X86.ptsTo_to_uninit addr (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v)

/-- Ownership of the first `n` bucket slots `0 .. n - 1` (`[ctrl - 16*n, ctrl)`). -/
@[expose] def TableBucketsPrefixOwn (ctrl : BitVec 64) (entries : List Pure.BucketEntry) :
    Nat → X86.SepProp
  | 0 => X86.emp
  | n + 1 =>
    TableBucketsPrefixOwn ctrl entries n ∗
    BucketSlotOwn (bucketSlotAddr ctrl n) (entries[n]?.getD .empty)

/-- Ownership of all `entries.length` bucket slots `[ctrl - 16 * buckets, ctrl)`. -/
@[expose] def TableBucketsOwn (ctrl : BitVec 64) (entries : List Pure.BucketEntry) : X86.SepProp :=
  TableBucketsPrefixOwn ctrl entries entries.length

/-- Collapse all `n` bucket slots into one contiguous `ptsToUninit (ctrl - 16*n) (16*n)`. -/
theorem tableBucketsPrefixOwn_to_uninit (ctrl : BitVec 64) (entries : List Pure.BucketEntry) :
    ∀ n : Nat, 16 * n ≤ 2 ^ 64 →
      TableBucketsPrefixOwn ctrl entries n ⊢
        |==> X86.ptsToUninit (ctrl - BitVec.ofNat 64 (16 * n)) (16 * n)
  | 0, _ => by
    simp only [TableBucketsPrefixOwn, Nat.mul_zero, X86.ptsToUninit_zero]
    exact X86.bupd_intro _
  | n + 1, hle => by
    simp only [TableBucketsPrefixOwn]
    have ih := tableBucketsPrefixOwn_to_uninit ctrl entries n (by omega)
    have hslot := bucketSlotOwn_to_uninit (bucketSlotAddr ctrl n) (entries[n]?.getD .empty)
    refine X86.Entails.trans (X86.sepConj_mono ih hslot) ?_
    refine X86.Entails.trans (X86.bupd_sepConj _ _) ?_
    refine X86.bupd_mono ?_
    have hsplit : X86.ptsToUninit (ctrl - BitVec.ofNat 64 (16 * (n + 1))) (16 * (n + 1)) =
        (X86.ptsToUninit (ctrl - BitVec.ofNat 64 (16 * (n + 1))) 16 ∗
         X86.ptsToUninit ((ctrl - BitVec.ofNat 64 (16 * (n + 1))) + 16#64) (16 * n)) := by
      rw [show 16 * (n + 1) = 16 + 16 * n by omega]
      exact X86.ptsToUninit_add (by omega)
    have haddr : (ctrl - BitVec.ofNat 64 (16 * (n + 1))) + 16#64 = ctrl - BitVec.ofNat 64 (16 * n) := by
      have h16 : BitVec.ofNat 64 (16 * (n + 1)) = BitVec.ofNat 64 (16 * n) + 16#64 := by
        rw [show 16 * (n + 1) = 16 * n + 16 by omega, BitVec.ofNat_add]
      rw [h16]; bv_omega
    rw [hsplit, haddr]
    dsimp only [bucketSlotAddr]
    sep_perm

/-- Build `TableBucketsPrefixOwn ctrl (List.replicate m .empty) n` from `ptsToUninit (ctrl - 16*n) (16*n)`. -/
theorem tableBucketsPrefixOwn_of_uninit (ctrl : BitVec 64) (m : Nat) :
    ∀ n : Nat, 16 * n ≤ 2 ^ 64 →
      X86.ptsToUninit (ctrl - BitVec.ofNat 64 (16 * n)) (16 * n) ⊢
        TableBucketsPrefixOwn ctrl (List.replicate m .empty) n
  | 0, _ => by
    simp only [TableBucketsPrefixOwn, Nat.mul_zero, X86.ptsToUninit_zero]
    exact X86.Entails.rfl
  | n + 1, hle => by
    simp only [TableBucketsPrefixOwn]
    have hget : ((List.replicate m Pure.BucketEntry.empty)[n]?.getD .empty) = .empty := by
      rw [List.getElem?_replicate]; split <;> rfl
    rw [hget]
    dsimp only [BucketSlotOwn, bucketSlotAddr]
    have hsplit : X86.ptsToUninit (ctrl - BitVec.ofNat 64 (16 * (n + 1))) (16 * (n + 1)) =
        (X86.ptsToUninit (ctrl - BitVec.ofNat 64 (16 * (n + 1))) 16 ∗
         X86.ptsToUninit ((ctrl - BitVec.ofNat 64 (16 * (n + 1))) + 16#64) (16 * n)) := by
      rw [show 16 * (n + 1) = 16 + 16 * n by omega]
      exact X86.ptsToUninit_add (by omega)
    have haddr : (ctrl - BitVec.ofNat 64 (16 * (n + 1))) + 16#64 = ctrl - BitVec.ofNat 64 (16 * n) := by
      have h16 : BitVec.ofNat 64 (16 * (n + 1)) = BitVec.ofNat 64 (16 * n) + 16#64 := by
        rw [show 16 * (n + 1) = 16 * n + 16 by omega, BitVec.ofNat_add]
      rw [h16]; bv_omega
    rw [hsplit, haddr]
    refine X86.Entails.trans (by sep_perm) (X86.sepConj_mono_left _ (tableBucketsPrefixOwn_of_uninit ctrl m n (by omega)))

/-- Collapse all bucket slots of an allocated table to `ptsToUninit (ctrl - 16 * entries.length) (16 * entries.length)`. -/
theorem tableBucketsOwn_to_uninit (ctrl : BitVec 64) (entries : List Pure.BucketEntry)
    (hle : 16 * entries.length ≤ 2 ^ 64) :
    TableBucketsOwn ctrl entries ⊢
      |==> X86.ptsToUninit (ctrl - BitVec.ofNat 64 (16 * entries.length)) (16 * entries.length) :=
  tableBucketsPrefixOwn_to_uninit ctrl entries entries.length hle

/-- Convert all bucket slots of an allocated table to `List.replicate entries.length .empty` (for `clear`). -/
theorem tableBucketsOwn_clear (ctrl : BitVec 64) (entries : List Pure.BucketEntry)
    (hle : 16 * entries.length ≤ 2 ^ 64) :
    TableBucketsOwn ctrl entries ⊢
      |==> TableBucketsOwn ctrl (List.replicate entries.length .empty) := by
  refine X86.Entails.trans (tableBucketsOwn_to_uninit ctrl entries hle) (X86.bupd_mono ?_)
  unfold TableBucketsOwn
  rw [List.length_replicate]
  exact tableBucketsPrefixOwn_of_uninit ctrl entries.length entries.length hle

/-- Backing heap ownership & pointer geometry for x86-64 SSE2 `entries` (`Group::WIDTH = 16`)
    matching header `h`:
    - Unallocated (`entries = []`): `bucketMask = 0`, `growthLeft = 0`, `items = 0`, and `ctrl`
      points to a persistent 16-byte `0xff` static empty control group (`ctrl.toNat + 16 ≤ 2^64`).
    - Allocated (`entries.length = buckets = 2^k ≥ 4`): `allocBase = ctrl - 16 * buckets` is
      non-null, 16-byte aligned, within `X86_USER_VA_LIMIT`, backed by
      `block allocBase (17 * buckets + 16)`, `TableBucketsOwn ctrl entries`, and
      `[ctrl, ctrl + buckets + 16)` holding `mirrorCtrlBytes16 buckets (entries.map ctrlByte)`. -/
@[expose] def TableBackingOwn (block : BitVec 64 → Nat → X86.SepProp) (h : RawMapHdr)
    (entries : List Pure.BucketEntry) : X86.SepProp :=
  if entries.isEmpty then
    ⌜entries = [] ∧
      h.bucketMask = 0#64 ∧
      h.growthLeft = 0#64 ∧
      h.items = 0#64 ∧
      h.ctrl ≠ 0#64 ∧
      h.ctrl.toNat % 16 = 0 ∧
      h.ctrl.toNat + 16 ≤ 2 ^ 64⌝ ∗
    X86.ptsTo h.ctrl .discarded (List.replicate 16 Pure.TAG_EMPTY)
  else
    let buckets := entries.length
    let allocBase := h.ctrl - BitVec.ofNat 64 (16 * buckets)
    let req := tableAllocBytes16 buckets
    ⌜h.bucketMask = BitVec.ofNat 64 (buckets - 1) ∧
      allocBase ≠ 0#64 ∧
      allocBase.toNat % 16 = 0 ∧
      h.ctrl.toNat = allocBase.toNat + 16 * buckets ∧
      allocBase.toNat + req ≤ X86.X86_USER_VA_LIMIT.toNat ∧
      allocBase.toNat + req ≤ 2 ^ 64⌝ ∗
    block allocBase req ∗
    TableBucketsOwn h.ctrl entries ∗
    X86.ptsTo h.ctrl .full (mirrorCtrlBytes16 buckets (entries.map Pure.BucketEntry.ctrlByte))

/-- Complete representation predicate for a valid x86-64 `U64Map` at `mapPtr` refining logical
    bucket list `entries` and association list `m` (`CliMap`). -/
@[expose] def U64MapOwn (block : BitVec 64 → Nat → X86.SepProp) (mapPtr : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap) : X86.SepProp :=
  ∃ₛ h : RawMapHdr,
    ⌜mapPtr ≠ 0#64 ∧
      mapPtr.toNat % 8 = 0 ∧
      mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
      SwissTableInv16 entries h.growthLeft.toNat h.items.toNat ∧
      Pure.RefinesAssocMap entries m⌝ ∗
    rawMapHdrOwn mapPtr .full h ∗
    TableBackingOwn block h entries

end CaseStudies.Hashbrown.X86
