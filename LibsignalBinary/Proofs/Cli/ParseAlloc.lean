/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.AutoCliEngine -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims

/-!
# `libsignal_cli` `RawVecInner`, `grow_one`, & `ToOwned` Contracts (`Cli.ParseAlloc`)

Proves `0-sorry` unified `CliAllocIface` contracts (covering both standard `MallocngIface` and
amortized `.gib2` `DeserHeap0` pool heaps) plus `MallocngIface` wrappers for:
1. `<RawVecInner>::finish_grow` (`cliFinishGrowAtom`, `45i`) and
   `<RawVecInner>::reserve::do_reserve_and_handle` (`cliDoReserveAtom`, `35i`),
2. `<RawVec<(String, Vec<u8>)>>::grow_one` (`growOneDirEntryAtom`, `26i`, `elemSize = 48`),
3. `<RawVecInner>::try_allocate_in` (`cliTryAllocateInAtom`, `47i`, non-OOM fresh),
4. `<str as ToOwned>::to_owned` (`strToOwnedAtom`, `25i`),
in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseAlloc

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac MachineRegs StackBelow SepProp SepPersistent Entails Reaches
  emp ptsTo ptsToU64 ptsToUninit ptsTo_append ptsToUninit_zero
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc bupd_intro bupd_mono
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memcpy_uninit_sym_ok
)
open VerifiedLibraries.RustStd (
  rustAllocSym rustReallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  finishGrowFreshSpec finishGrowReallocSpec doReserveFreshSpec doReserveGrowSpec
  rawVecMinNonZeroCap rawVecGrowCapGen rawVecGrowCapGen_pos
  rawVecGrowCapGen_ge_req rawVecGrowCapGen_ge_double
)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  unifiedRdlAllocSpec unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
  rust_realloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  CliParsePlacement CliParseLoadedCtx growOneDirEntrySym
)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (
  CliAllocIface cliRdlReallocSpec cliRdlReallocSpec_frameX16 cliRdlReallocSpec_frameX30
  umulh_eq_zero_of_lt_pow63 mul_toNat_of_lt_pow63 not_isize_max_sub_align_lt
)
open LibsignalBinary.Generated.Cli (
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs1I412x8Eqqt_13libsignal_cliAtom
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtom
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTNtNtB7_6string6StringINtNtB7_3vec3VechEEE8grow_oneCs1I412x8Eqqt_13libsignal_cliAtom
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner15try_allocate_inCs1I412x8Eqqt_13libsignal_cliAtom
  rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
  cliRdlReallocSpec_frameX16 cliRdlReallocSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

abbrev cliFinishGrowAtom :=
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs1I412x8Eqqt_13libsignal_cliAtom
abbrev cliDoReserveAtom :=
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtom
abbrev growOneDirEntryAtom :=
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTNtNtB7_6string6StringINtNtB7_3vec3VechEEE8grow_oneCs1I412x8Eqqt_13libsignal_cliAtom
abbrev cliTryAllocateInAtom :=
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner15try_allocate_inCs1I412x8Eqqt_13libsignal_cliAtom
abbrev strToOwnedAtom :=
  rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom

/-! ## 1. Shared Framing & BitVec Helpers -/

private theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by decide

theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post := by
  have h : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) = (⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest)) := by sep_perm
  rw [h]; exact Reaches.pure_left hk

theorem ptsToU64_pair_eq (addr v0 v1 : BitVec 64) :
    (ptsToU64 addr .full v0 ∗ ptsToU64 (addr + 8#64) .full v1) =
      ptsTo addr .full (leBytes64 v0 ++ leBytes64 v1) := by
  have h0 : (leBytes64 v0).length = 8 := by simp [leBytes64]
  have h1 : (leBytes64 v1).length = 8 := by simp [leBytes64]
  have happ := ptsTo_append (addr := addr) (dq := .full)
    (bs1 := leBytes64 v0) (bs2 := leBytes64 v1) (by rw [h0, h1]; decide)
  rw [h0] at happ; exact happ.symm

private theorem sp_out_no_wrap {sp : BitVec 64} (h64 : 64 ≤ sp.toNat) :
    ((sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := by
  have hsp_lt := sp.isLt
  have hsub : (sp - 64#64).toNat = sp.toNat - 64 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h64)]; rfl
  rw [BitVec.toNat_add, hsub, show (8#64 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv_max_if {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (if BitVec.ofNat 64 y < BitVec.ofNat 64 x then BitVec.ofNat 64 x else BitVec.ofNat 64 y) =
      BitVec.ofNat 64 (Nat.max x y) := by
  have hlt_iff : (BitVec.ofNat 64 y < BitVec.ofNat 64 x) ↔ y < x := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  by_cases hlt : y < x
  · simp [hlt_iff.mpr hlt, Nat.max_eq_left (Nat.le_of_lt hlt)]
  · simp [show ¬ (BitVec.ofNat 64 y < BitVec.ofNat 64 x) from fun h => hlt (hlt_iff.mp h),
      Nat.max_eq_right (Nat.le_of_not_lt hlt)]

private theorem minCap_bv_eq {elemSize : Nat} (hsz_lt : elemSize < 2 ^ 64) :
    (if (BitVec.ofNat 64 elemSize == 1#64) = true then
      BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)
     else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)) =
      BitVec.ofNat 64 (rawVecMinNonZeroCap elemSize) := by
  by_cases h1 : elemSize = 1
  · subst h1; rfl
  · have hne : BitVec.ofNat 64 elemSize ≠ 1#64 := by
      intro heq; have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt] at ht; exact h1 ht
    simp [rawVecMinNonZeroCap, h1, beq_eq_false_iff_ne.mpr hne]

private theorem grow_cap_eval_gen {elemSize oldCap : Nat} {x1 x2 : BitVec 64}
    (hsz : 1 ≤ elemSize)
    (hmax : elemSize * rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) ≤ MAX_MALLOC_REQ) :
    let minCap := BitVec.ofNat 64 (rawVecMinNonZeroCap elemSize)
    let sum := x2 + x1
    let dbl := (BitVec.ofNat 64 oldCap) <<< 1
    let m1 := if decide (dbl < sum) = true then sum else dbl
    (if decide (minCap < m1) = true then m1 else minCap) =
      BitVec.ofNat 64 (rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat)) := by
  have hlt63 := max_malloc_req_lt_pow63
  have hcap_le : rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) ≤
      elemSize * rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) := by
    simpa using Nat.mul_le_mul_right (rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat)) hsz
  have hcap_lt : rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) < 2 ^ 64 := by omega
  have hsum_lt : x1.toNat + x2.toNat < 2 ^ 64 := by
    have := rawVecGrowCapGen_ge_req elemSize oldCap (x1.toNat + x2.toNat); omega
  have hdbl_lt : 2 * oldCap < 2 ^ 64 := by
    have := rawVecGrowCapGen_ge_double elemSize oldCap (x1.toNat + x2.toNat); omega
  have hsum_eq : x2 + x1 = BitVec.ofNat 64 (x1.toNat + x2.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_comm x2.toNat x1.toNat, Nat.mod_eq_of_lt hsum_lt]
  have hdbl_eq : (BitVec.ofNat 64 oldCap) <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : oldCap < 2 ^ 64), Nat.shiftLeft_eq]
    have hmul2 : oldCap * 2 ^ 1 = 2 * oldCap := by omega
    rw [hmul2, Nat.mod_eq_of_lt hdbl_lt]
  dsimp only; simp only [decide_eq_true_eq, hsum_eq, hdbl_eq]
  rw [bv_max_if hsum_lt hdbl_lt]
  have hm1_lt : Nat.max (x1.toNat + x2.toNat) (2 * oldCap) < 2 ^ 64 := by unfold Nat.max; omega
  have hmin_lt : rawVecMinNonZeroCap elemSize < 2 ^ 64 := by
    unfold rawVecMinNonZeroCap; split <;> decide
  rw [bv_max_if hm1_lt hmin_lt]; rfl

private theorem grow_cap_reg_fresh {elemSize : Nat} {x1 x2 : BitVec 64}
    (hsz : 1 ≤ elemSize)
    (hmax : elemSize * rawVecGrowCapGen elemSize 0 (x1.toNat + x2.toNat) ≤ MAX_MALLOC_REQ) :
    (let minCap := if (BitVec.ofNat 64 elemSize == 1#64) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)
      else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)
     let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then 0#64
       else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     let m1 := if decide (dbl < x2 + x1) = true then x2 + x1 else dbl
     if decide (minCap < m1) = true then m1 else minCap) =
      BitVec.ofNat 64 (rawVecGrowCapGen elemSize 0 (x1.toNat + x2.toNat)) := by
  have hlt63 := max_malloc_req_lt_pow63
  have helem_le : elemSize ≤ elemSize * rawVecGrowCapGen elemSize 0 (x1.toNat + x2.toNat) := by
    simpa using Nat.mul_le_mul_left elemSize (rawVecGrowCapGen_pos elemSize 0 (x1.toNat + x2.toNat))
  dsimp only; rw [minCap_bv_eq (by omega)]; exact grow_cap_eval_gen (oldCap := 0) hsz hmax

private theorem grow_cap_reg_grow {elemSize oldCap : Nat} {x1 x2 : BitVec 64}
    (hsz : 1 ≤ elemSize)
    (hmax : elemSize * rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) ≤ MAX_MALLOC_REQ) :
    (let minCap := if (BitVec.ofNat 64 elemSize == 1#64) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)
      else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)
     let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
        BitVec.ofNat 64 oldCap <<< 1
       else (BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     let m1 := if decide (dbl < x2 + x1) = true then x2 + x1 else dbl
     if decide (minCap < m1) = true then m1 else minCap) =
      BitVec.ofNat 64 (rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat)) := by
  have hlt63 := max_malloc_req_lt_pow63
  have helem_le : elemSize ≤ elemSize * rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) := by
    simpa using Nat.mul_le_mul_left elemSize (rawVecGrowCapGen_pos elemSize oldCap (x1.toNat + x2.toNat))
  dsimp only; rw [minCap_bv_eq (by omega)]; exact grow_cap_eval_gen (oldCap := oldCap) hsz hmax

private def mkMallocngCliAlloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpl : CliParsePlacement pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : CliAllocIface onExit pl ctx :=
  CliAllocIface.ofMallocng m m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) m.freeStackNeed
    (fun pa sa => rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm)
    (fun ptr bs oldReq pa sa => rust_realloc_in_runtime_ctx m ptr bs oldReq pa sa hpl.runtime hrt hm)
    (fun ptr req pa sa => rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)

/-! ## 2. Unified `CliAllocIface` Specs & Proofs for `RawVecInner::{finish_grow, do_reserve_and_handle}` -/

@[expose] def unifiedFinishGrowFreshSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx)
    (outPtr : BitVec 64) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + A.allocStackNeed
  pre := fun rb =>
    let newReq := rb.x5.toNat * rb.x3.toNat
    let align := rb.x4.toNat
    ⌜rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = 0#64 ∧
      1 ≤ newReq ∧ newReq ≤ A.maxReq ∧ align ≤ 16 ∧ align ≤ newReq ∧
      A.allocPhys newReq ≤ physAvail ∧ A.allocSlots newReq ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 24 ∗ A.Heap physAvail slotsAvail
  post := fun rb rb' =>
    let newReq := rb.x5.toNat * rb.x3.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗
    ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
    ptsToUninit newPtr newReq ∗ A.Block newPtr newReq ∗
    A.Heap (physAvail - A.allocPhys newReq) (slotsAvail - A.allocSlots newReq)

#derive_abi_frames unifiedFinishGrowFreshSpec

@[expose] def unifiedFinishGrowReallocSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + A.reallocStackNeed
  pre := fun rb =>
    let oldReq := rb.x5.toNat * rb.x1.toNat
    let newReq := rb.x5.toNat * rb.x3.toNat
    let align := rb.x4.toNat
    ⌜rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 ≠ 0#64 ∧
      rb.x2 = oldPtr ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧
      1 ≤ newReq ∧ newReq ≤ A.maxReq ∧ align ≤ 16 ∧ align ≤ newReq ∧
      A.reallocPhys newReq ≤ physAvail ∧ A.reallocSlots newReq ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 24 ∗ ptsTo oldPtr .full bs ∗
    ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    A.Block oldPtr oldReq ∗ A.Heap physAvail slotsAvail
  post := fun rb rb' =>
    let oldReq := rb.x5.toNat * rb.x1.toNat
    let newReq := rb.x5.toNat * rb.x3.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗
    ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
    ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    A.Block newPtr newReq ∗
    A.Heap (physAvail - A.reallocPhys newReq + A.freeRefund oldReq) (slotsAvail - A.reallocSlots newReq)

#derive_abi_frames unifiedFinishGrowReallocSpec

attribute [local simp]
  unifiedFinishGrowFreshSpec_frameX16 unifiedFinishGrowFreshSpec_frameX30
  unifiedFinishGrowReallocSpec_frameX16 unifiedFinishGrowReallocSpec_frameX30

theorem cli_finish_grow_fresh_code_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (outPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr cliFinishGrowAtom.id) ctx
      (unifiedFinishGrowFreshSpec A outPtr physAvail slotsAvail) := by
  have hven_shim := hno_ven cliFinishGrowAtom.id 0x68
  have hven_alloc := hno_ven cliFinishGrowAtom.id 0x74
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl_rt hrt
  have halloc := A.alloc_ok physAvail slotsAvail
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [unifiedFinishGrowFreshSpec]
  refine reaches_pure_4th fun ⟨hx0, hout24, hx1, hn1, hnMax, hal16, halNew, hpa, hsa⟩ => ?_
  subst hx0
  have hlt63 : rb.x5.toNat * rb.x3.toNat < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hnMax A.maxReq_le) max_malloc_req_lt_pow63
  have humulh := umulh_eq_zero_of_lt_pow63 hlt63
  have hmul_tn := mul_toNat_of_lt_pow63 hlt63
  have hmul_bv : rb.x5 * rb.x3 = BitVec.ofNat 64 (rb.x5.toNat * rb.x3.toNat) := by
    apply BitVec.eq_of_toNat_eq; rw [hmul_tn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sym_stack_alloc 48; sym_steps
  sym_branch hbr_umulh
  · exfalso; rw [humulh] at hbr_umulh; simp at hbr_umulh
  · sym_steps; sym_branch hbr_isize
    · exfalso; simp only [decide_eq_true_eq] at hbr_isize
      exact not_isize_max_sub_align_lt (hmul_tn ▸ Nat.le_trans hnMax A.maxReq_le) hal16 hbr_isize
    · sym_branch hbr_old0
      · sym_branch hbr_new0
        · exfalso; simp only [beq_iff_eq] at hbr_new0
          have hz : (rb.x5 * rb.x3).toNat = 0 := by rw [hbr_new0]; rfl
          omega
        · sym_call hshim; sym_steps
          have hpure_a :
              1 ≤ (rb.x5 * rb.x3).toNat ∧ (rb.x5 * rb.x3).toNat ≤ A.maxReq ∧
              rb.x4.toNat ≤ 16 ∧ rb.x4.toNat ≤ (rb.x5 * rb.x3).toNat ∧
              A.allocPhys (rb.x5 * rb.x3).toNat ≤ physAvail ∧
              A.allocSlots (rb.x5 * rb.x3).toNat ≤ slotsAvail := by
            rw [hmul_tn]; exact ⟨hn1, hnMax, hal16, halNew, hpa, hsa⟩
          sym_call halloc
          sym_open_inv as ⟨hnew_ne, hnew_al, hnew_va, hnew_bnd⟩
          rw [hmul_tn] at hnew_va hnew_bnd ⊢
          sym_branch hbr_nz
          · have huninit24 : ptsToUninit rb.x0 24 =
                (ptsToUninit rb.x0 8 ∗ ptsToUninit (rb.x0 + 8#64) 16) :=
              AtomSep.ptsToUninit_add (m := 8) (n := 16) (by decide)
            rw [huninit24]; sym_steps; sym_stack_free; rw [hmul_bv]; sym_ret
          · exfalso; exact hnew_ne (bne_eq_false_iff_eq.mp hbr_nz)
      · exfalso; simp [hx1] at hbr_old0

theorem cli_finish_grow_fresh_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (outPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr cliFinishGrowAtom.id) ctx
      (unifiedFinishGrowFreshSpec A outPtr physAvail slotsAvail) :=
  cli_finish_grow_fresh_code_gen_ok A outPtr physAvail slotsAvail hpl.runtime hpl.no_veneers
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)) hrt

theorem cli_finish_grow_realloc_code_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (outPtr oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl) :
    AbiCallOk onExit (pl.atomAddr cliFinishGrowAtom.id) ctx
      (unifiedFinishGrowReallocSpec A outPtr oldPtr bs physAvail slotsAvail) := by
  have hven_realloc := hno_ven cliFinishGrowAtom.id 0x58
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [unifiedFinishGrowReallocSpec]
  refine reaches_pure_4th fun ⟨hx0, hout24, hx1_ne, hx2, hold_nz, hbsOld, holdNew, hn1, hnMax,
      hal16, halNew, hpa, hsa⟩ => ?_
  subst hx0 hx2
  have hlt63 : rb.x5.toNat * rb.x3.toNat < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hnMax A.maxReq_le) max_malloc_req_lt_pow63
  have humulh := umulh_eq_zero_of_lt_pow63 hlt63
  have hmul_tn := mul_toNat_of_lt_pow63 hlt63
  have hold_tn := mul_toNat_of_lt_pow63 (by omega : rb.x5.toNat * rb.x1.toNat < 2 ^ 63)
  have hmul_bv : rb.x5 * rb.x3 = BitVec.ofNat 64 (rb.x5.toNat * rb.x3.toNat) := by
    apply BitVec.eq_of_toNat_eq; rw [hmul_tn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrealloc := A.realloc_ok rb.x2 bs (rb.x5.toNat * rb.x1.toNat) physAvail slotsAvail
  sym_stack_alloc 48; sym_steps
  sym_branch hbr_umulh
  · exfalso; rw [humulh] at hbr_umulh; simp at hbr_umulh
  · sym_steps; sym_branch hbr_isize
    · exfalso; simp only [decide_eq_true_eq] at hbr_isize
      exact not_isize_max_sub_align_lt (hmul_tn ▸ Nat.le_trans hnMax A.maxReq_le) hal16 hbr_isize
    · sym_branch hbr_old0
      · exfalso; exact hx1_ne (beq_iff_eq.mp hbr_old0)
      · sym_steps
        have hpure_r :
            rb.x2 = rb.x2 ∧ (rb.x5 * rb.x1).toNat = rb.x5.toNat * rb.x1.toNat ∧
            rb.x4.toNat ≤ 16 ∧ rb.x4.toNat ≤ (rb.x5 * rb.x3).toNat ∧
            rb.x2 ≠ 0#64 ∧ bs.length ≤ rb.x5.toNat * rb.x1.toNat ∧
            rb.x5.toNat * rb.x1.toNat ≤ (rb.x5 * rb.x3).toNat ∧
            1 ≤ (rb.x5 * rb.x3).toNat ∧ (rb.x5 * rb.x3).toNat ≤ A.maxReq ∧
            A.reallocPhys (rb.x5 * rb.x3).toNat ≤ physAvail ∧
            A.reallocSlots (rb.x5 * rb.x3).toNat ≤ slotsAvail := by
          rw [hmul_tn, hold_tn]
          exact ⟨rfl, rfl, hal16, halNew, hold_nz, hbsOld, holdNew, hn1, hnMax, hpa, hsa⟩
        sym_call hrealloc
        sym_open_inv as ⟨hnew_ne, hnew_al, hnew_va, hnew_bnd⟩
        rw [hmul_tn] at hnew_va hnew_bnd ⊢
        sym_branch hbr_nz
        · have huninit24 : ptsToUninit rb.x0 24 =
              (ptsToUninit rb.x0 8 ∗ ptsToUninit (rb.x0 + 8#64) 16) :=
            AtomSep.ptsToUninit_add (m := 8) (n := 16) (by decide)
          rw [huninit24]; sym_steps; sym_stack_free; rw [hmul_bv]; sym_ret
        · exfalso; exact hnew_ne (bne_eq_false_iff_eq.mp hbr_nz)

theorem cli_finish_grow_realloc_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (outPtr oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr cliFinishGrowAtom.id) ctx
      (unifiedFinishGrowReallocSpec A outPtr oldPtr bs physAvail slotsAvail) :=
  cli_finish_grow_realloc_code_gen_ok A outPtr oldPtr bs physAvail slotsAvail hpl.no_veneers
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))

@[expose] def unifiedDoReserveFreshSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 112 + A.allocStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize ∧
      1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
      newReq ≤ A.maxReq ∧ A.allocPhys newReq ≤ physAvail ∧ A.allocSlots newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ A.Heap physAvail slotsAvail
  post := fun rb _ =>
    let newCap := rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newReq ∗ A.Block newPtr newReq ∗
      A.Heap (physAvail - A.allocPhys newReq) (slotsAvail - A.allocSlots newReq)

#derive_abi_frames unifiedDoReserveFreshSpec

@[expose] def unifiedDoReserveGrowSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 112 + A.reallocStackNeed
  pre := fun rb =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize ∧
      1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
      1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldReq ∧
      newReq ≤ A.maxReq ∧ A.reallocPhys newReq ≤ physAvail ∧ A.reallocSlots newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    A.Block oldPtr oldReq ∗ A.Heap physAvail slotsAvail
  post := fun rb _ =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗ ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      A.Block newPtr newReq ∗
      A.Heap (physAvail - A.reallocPhys newReq + A.freeRefund oldReq) (slotsAvail - A.reallocSlots newReq)

#derive_abi_frames unifiedDoReserveGrowSpec

theorem cli_do_reserve_fresh_code_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize physAvail slotsAvail : Nat)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl)
    (hfg_code : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (unifiedDoReserveFreshSpec A selfPtr oldPtr elemAlign elemSize physAvail slotsAvail) := by
  have hven_fg := hno_ven cliDoReserveAtom.id 0x54
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [unifiedDoReserveFreshSpec]
  refine reaches_pure_4th fun ⟨hx0, _hself16, hx3, hx4, hsz1, hal16, halLeSz, hreqMax, hpa, hsa⟩ => ?_
  subst hx0
  have hlt63 := max_malloc_req_lt_pow63
  have hreqMaxM : elemSize * rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat) ≤ MAX_MALLOC_REQ :=
    Nat.le_trans hreqMax A.maxReq_le
  have hpos := rawVecGrowCapGen_pos elemSize 0 (rb.x1.toNat + rb.x2.toNat)
  have hcap_le : rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat) ≤
      elemSize * rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat) := by
    simpa using Nat.mul_le_mul_right (rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat)) hsz1
  have helem_le : elemSize ≤ elemSize * rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat) := by
    simpa using Nat.mul_le_mul_left elemSize hpos
  have hsum_le := rawVecGrowCapGen_ge_req elemSize 0 (rb.x1.toNat + rb.x2.toNat)
  have hsz_tn : (BitVec.ofNat 64 elemSize).toNat = elemSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hal_tn : (BitVec.ofNat 64 elemAlign).toNat = elemAlign := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcap_tn : (BitVec.ofNat 64 (rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat))).toNat =
      rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 0#64 oldPtr)]
  sym_stack_alloc 64; sym_steps
  sym_branch hbr_ovf
  · exfalso; simp only [decide_eq_true_eq] at hbr_ovf; omega
  · sym_steps; rw [hx4, grow_cap_reg_fresh hsz1 hreqMaxM, hx3]
    have hsretBnd := sp_out_no_wrap hsp_bound
    have hmul_eq : (BitVec.ofNat 64 elemSize).toNat *
        (BitVec.ofNat 64 (rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat))).toNat =
        elemSize * rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat) := by rw [hsz_tn, hcap_tn]
    have h1_fg : 1 ≤ (BitVec.ofNat 64 elemSize).toNat *
        (BitVec.ofNat 64 (rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat))).toNat := by
      rw [hmul_eq]; exact Nat.le_trans hsz1 helem_le
    have hmax_fg : (BitVec.ofNat 64 elemSize).toNat *
        (BitVec.ofNat 64 (rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat))).toNat ≤ A.maxReq := by
      rwa [hmul_eq]
    have hal_fg : (BitVec.ofNat 64 elemAlign).toNat ≤ 16 := by rwa [hal_tn]
    have hal_le_fg : (BitVec.ofNat 64 elemAlign).toNat ≤
        (BitVec.ofNat 64 elemSize).toNat *
        (BitVec.ofNat 64 (rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat))).toNat := by
      rw [hal_tn, hmul_eq]; exact Nat.le_trans halLeSz helem_le
    have hp_fg : A.allocPhys ((BitVec.ofNat 64 elemSize).toNat *
        (BitVec.ofNat 64 (rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat))).toNat) ≤ physAvail := by
      rwa [hmul_eq]
    have hs_fg : A.allocSlots ((BitVec.ofNat 64 elemSize).toNat *
        (BitVec.ofNat 64 (rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat))).toNat) ≤ slotsAvail := by
      rwa [hmul_eq]
    have hfg := cli_finish_grow_fresh_code_gen_ok A ((rb.sp - 64#64) + 8#64) physAvail slotsAvail
      hpl_rt hno_ven hfg_code hrt
    sym_call hfg; rw [hmul_eq]; sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
    refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb_ret.x0)); sep_frame

theorem cli_do_reserve_fresh_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (unifiedDoReserveFreshSpec A selfPtr oldPtr elemAlign elemSize physAvail slotsAvail) :=
  cli_do_reserve_fresh_code_gen_ok A selfPtr oldPtr elemAlign elemSize physAvail slotsAvail
    hpl.runtime hpl.no_veneers
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)) hrt

theorem cli_do_reserve_grow_code_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl)
    (hfg_code : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (unifiedDoReserveGrowSpec A selfPtr oldPtr elemAlign elemSize oldCap bs physAvail slotsAvail) := by
  have hven_fg := hno_ven cliDoReserveAtom.id 0x54
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [unifiedDoReserveGrowSpec]
  refine reaches_pure_4th fun ⟨hx0, _hself16, hx3, hx4, hsz1, hal16, halLeSz, hold1, holdNe,
      hbsOld, hreqMax, hpa, hsa⟩ => ?_
  subst hx0
  have hlt63 := max_malloc_req_lt_pow63
  have hreqMaxM : elemSize * rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat) ≤ MAX_MALLOC_REQ :=
    Nat.le_trans hreqMax A.maxReq_le
  have hpos := rawVecGrowCapGen_pos elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
  have hcap_le : rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat) ≤
      elemSize * rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat) := by
    simpa using Nat.mul_le_mul_right (rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)) hsz1
  have helem_le : elemSize ≤ elemSize * rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat) := by
    simpa using Nat.mul_le_mul_left elemSize hpos
  have hsum_le := rawVecGrowCapGen_ge_req elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
  have hdbl_le := rawVecGrowCapGen_ge_double elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
  have hsz_tn : (BitVec.ofNat 64 elemSize).toNat = elemSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hal_tn : (BitVec.ofNat 64 elemAlign).toNat = elemAlign := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hold_tn : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcap_tn : (BitVec.ofNat 64 (rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat))).toNat =
      rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have holdBvNe : BitVec.ofNat 64 oldCap ≠ 0#64 := by
    intro hz; have ht := congrArg BitVec.toNat hz; rw [hold_tn] at ht; change oldCap = 0 at ht; omega
  have hmo : (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat = elemSize * oldCap := by
    rw [hsz_tn, hold_tn]
  have hmn : (BitVec.ofNat 64 elemSize).toNat *
      (BitVec.ofNat 64 (rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat))).toNat =
      elemSize * rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat) := by rw [hsz_tn, hcap_tn]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 oldCap) oldPtr)]
  sym_stack_alloc 64; sym_steps
  sym_branch hbr_ovf
  · exfalso; simp only [decide_eq_true_eq] at hbr_ovf; omega
  · sym_steps; rw [hx4, grow_cap_reg_grow hsz1 hreqMaxM, hx3]
    have hsretBnd := sp_out_no_wrap hsp_bound
    have hbs_fg : bs.length ≤ (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat := by
      rwa [hmo]
    have hle_fg : (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat ≤
        (BitVec.ofNat 64 elemSize).toNat *
        (BitVec.ofNat 64 (rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat))).toNat := by
      rw [hmo, hmn]; exact Nat.mul_le_mul_left elemSize (by omega)
    have h1_fg : 1 ≤ (BitVec.ofNat 64 elemSize).toNat *
        (BitVec.ofNat 64 (rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat))).toNat := by
      rw [hmn]; exact Nat.le_trans hsz1 helem_le
    have hmax_fg : (BitVec.ofNat 64 elemSize).toNat *
        (BitVec.ofNat 64 (rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat))).toNat ≤ A.maxReq := by
      rwa [hmn]
    have hal_fg : (BitVec.ofNat 64 elemAlign).toNat ≤ 16 := by rwa [hal_tn]
    have hal_le_fg : (BitVec.ofNat 64 elemAlign).toNat ≤
        (BitVec.ofNat 64 elemSize).toNat *
        (BitVec.ofNat 64 (rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat))).toNat := by
      rw [hal_tn, hmn]; exact Nat.le_trans halLeSz helem_le
    have hp_fg : A.reallocPhys ((BitVec.ofNat 64 elemSize).toNat *
        (BitVec.ofNat 64 (rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat))).toNat) ≤ physAvail := by
      rwa [hmn]
    have hs_fg : A.reallocSlots ((BitVec.ofNat 64 elemSize).toNat *
        (BitVec.ofNat 64 (rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat))).toNat) ≤ slotsAvail := by
      rwa [hmn]
    sep_rw [Entails.of_eq (show A.Block oldPtr (elemSize * oldCap) =
      A.Block oldPtr ((BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat) by rw [hmo])]
    sep_rw [Entails.of_eq (show ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (elemSize * oldCap - bs.length) =
      ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length)
        ((BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat - bs.length) by rw [hmo])]
    have hfg := cli_finish_grow_realloc_code_gen_ok A ((rb.sp - 64#64) + 8#64) oldPtr bs
      physAvail slotsAvail hno_ven hfg_code
    sym_call hfg; rw [hmo, hmn]; sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
    refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb_ret.x0)); sep_frame

theorem cli_do_reserve_grow_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (unifiedDoReserveGrowSpec A selfPtr oldPtr elemAlign elemSize oldCap bs physAvail slotsAvail) :=
  cli_do_reserve_grow_code_gen_ok A selfPtr oldPtr elemAlign elemSize oldCap bs physAvail slotsAvail
    hpl.no_veneers
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))

theorem cli_finish_grow_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliFinishGrowAtom.id) ctx
      (finishGrowFreshSpec m.Heap m.Block outPtr physAvail slotsAvail m.mallocStackNeed) :=
  cli_finish_grow_fresh_gen_ok (mkMallocngCliAlloc m hpl hrt hm) outPtr physAvail slotsAvail hpl hctx hrt

theorem cli_finish_grow_realloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliFinishGrowAtom.id) ctx
      (finishGrowReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) :=
  cli_finish_grow_realloc_gen_ok (mkMallocngCliAlloc m hpl hrt hm) outPtr oldPtr bs physAvail slotsAvail hpl hctx

theorem cli_do_reserve_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (doReserveFreshSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize
        physAvail slotsAvail m.mallocStackNeed) :=
  cli_do_reserve_fresh_gen_ok (mkMallocngCliAlloc m hpl hrt hm) selfPtr oldPtr elemAlign elemSize
    physAvail slotsAvail hpl hctx hrt

theorem cli_do_reserve_grow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (doReserveGrowSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize oldCap bs
        physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) :=
  cli_do_reserve_grow_gen_ok (mkMallocngCliAlloc m hpl hrt hm) selfPtr oldPtr elemAlign elemSize
    oldCap bs physAvail slotsAvail hpl hctx

/-! ## 3. `<RawVec<(String, Vec<u8>)>>::grow_one` (`growOneDirEntryAtom`, `48` B, `align = 8`) -/

@[expose] def rawVecGrowOneCap (oldCap : Nat) : Nat := Nat.max (2 * oldCap) 4

@[expose] def unifiedRawVecGrowOneFreshSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx)
    (selfPtr oldPtr : BitVec 64) (elemSize physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 112 + A.allocStackNeed
  pre := fun rb =>
    let newReq := elemSize * 4
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ newReq ≤ A.maxReq ∧
      A.allocPhys newReq ≤ physAvail ∧ A.allocSlots newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ A.Heap physAvail slotsAvail
  post := fun _ _ =>
    let newReq := elemSize * 4
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full 4#64 ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newReq ∗ A.Block newPtr newReq ∗
      A.Heap (physAvail - A.allocPhys newReq) (slotsAvail - A.allocSlots newReq)

#derive_abi_frames unifiedRawVecGrowOneFreshSpec

@[expose] def unifiedRawVecGrowOneGrowSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx)
    (selfPtr oldPtr : BitVec 64) (elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 112 + A.reallocStackNeed
  pre := fun rb =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowOneCap oldCap
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧
      bs.length ≤ oldReq ∧ newReq ≤ A.maxReq ∧
      A.reallocPhys newReq ≤ physAvail ∧ A.reallocSlots newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    A.Block oldPtr oldReq ∗ A.Heap physAvail slotsAvail
  post := fun _ _ =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowOneCap oldCap
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      A.Block newPtr newReq ∗
      A.Heap (physAvail - A.reallocPhys newReq + A.freeRefund oldReq) (slotsAvail - A.reallocSlots newReq)

#derive_abi_frames unifiedRawVecGrowOneGrowSpec

@[expose] def rawVecGrowOneFreshSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (elemSize physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + allocStackNeed
  pre := fun rb =>
    let newReq := elemSize * 4
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ newReq ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost newReq ≤ physAvail ∧ mallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    let newReq := elemSize * 4
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full 4#64 ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newReq ∗ block newPtr newReq ∗
      heap (physAvail - mallocPhysCost newReq) (slotsAvail - mallocSlotsCost newReq)

#derive_abi_frames rawVecGrowOneFreshSpec

@[expose] def rawVecGrowOneGrowSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + reallocStackNeed
  pre := fun rb =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowOneCap oldCap
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧
      bs.length ≤ oldReq ∧ newReq ≤ MAX_MALLOC_REQ ∧
      reallocPhysCost newReq ≤ physAvail ∧ reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowOneCap oldCap
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block newPtr newReq ∗
      heap (physAvail - reallocPhysCost newReq + freePhysRefund oldReq) (slotsAvail - reallocSlotsCost newReq)

#derive_abi_frames rawVecGrowOneGrowSpec

private theorem grow_one_cap_reg {oldCap : Nat}
    (hmax : 48 * rawVecGrowOneCap oldCap ≤ MAX_MALLOC_REQ) :
    (let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then BitVec.ofNat 64 oldCap <<< 1
      else (BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     if decide (4#64 < dbl) = true then dbl else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)) =
      BitVec.ofNat 64 (rawVecGrowOneCap oldCap) := by
  have hlt := max_malloc_req_lt_pow63
  have hdbl_lt : 2 * oldCap < 2 ^ 64 := by
    have : 2 * oldCap ≤ rawVecGrowOneCap oldCap := Nat.le_max_left _ _; omega
  have hdbl_eq : (BitVec.ofNat 64 oldCap) <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  dsimp only; simp only [decide_eq_true_eq, hdbl_eq]; exact bv_max_if hdbl_lt (by decide)

private theorem movw_8 : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 := rfl
private theorem movw_48 : BitVec.zeroExtend 64 (BitVec.truncate 32 48#64) = 48#64 := rfl
private theorem cap0_reg :
    (if decide (4#64 < if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then 0#64
        else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1) = true then
      if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then 0#64
      else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)) = 4#64 := rfl

theorem grow_one_dir_entry_fresh_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr growOneDirEntryAtom.id) ctx
      (unifiedRawVecGrowOneFreshSpec A selfPtr oldPtr 48 physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded growOneDirEntryAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hven_fg := hpl.no_veneers growOneDirEntryAtom.id 0x38
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [unifiedRawVecGrowOneFreshSpec]
  refine reaches_pure_4th fun ⟨hx0, _hself16, hreqMax, hphys, hslots⟩ => ?_
  subst hx0; sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 0#64 oldPtr)]
  sym_stack_alloc 64; sym_steps; rw [cap0_reg, movw_8, movw_48]
  have hsretBnd := sp_out_no_wrap hsp_bound
  have h1_fg : 1 ≤ (48#64 : BitVec 64).toNat * (4#64 : BitVec 64).toNat := by decide
  have hmax_fg : (48#64 : BitVec 64).toNat * (4#64 : BitVec 64).toNat ≤ A.maxReq := hreqMax
  have h8_fg : (8#64 : BitVec 64).toNat ≤ 16 := by decide
  have h8_le : (8#64 : BitVec 64).toNat ≤ (48#64 : BitVec 64).toNat * (4#64 : BitVec 64).toNat := by decide
  have hp_fg : A.allocPhys ((48#64 : BitVec 64).toNat * (4#64 : BitVec 64).toNat) ≤ physAvail := hphys
  have hs_fg : A.allocSlots ((48#64 : BitVec 64).toNat * (4#64 : BitVec 64).toNat) ≤ slotsAvail := hslots
  have hfg := cli_finish_grow_fresh_gen_ok A ((rb.sp - 64#64) + 8#64) physAvail slotsAvail hpl hctx hrt
  sym_call hfg; sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb_ret.x0)); sep_frame

theorem grow_one_dir_entry_grow_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr growOneDirEntryAtom.id) ctx
      (unifiedRawVecGrowOneGrowSpec A selfPtr oldPtr 48 oldCap bs physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded growOneDirEntryAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hven_fg := hpl.no_veneers growOneDirEntryAtom.id 0x38
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [unifiedRawVecGrowOneGrowSpec]
  refine reaches_pure_4th fun ⟨hx0, _hself16, hold1, holdNe, hbsOld, hreqMax, hphys, hslots⟩ => ?_
  subst hx0
  have hreqMaxM : 48 * rawVecGrowOneCap oldCap ≤ MAX_MALLOC_REQ := Nat.le_trans hreqMax A.maxReq_le
  have hlt := max_malloc_req_lt_pow63
  have hc_ge4 : 4 ≤ rawVecGrowOneCap oldCap := Nat.le_max_right _ _
  have hc_ge2 : 2 * oldCap ≤ rawVecGrowOneCap oldCap := Nat.le_max_left _ _
  have ho : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat = rawVecGrowOneCap oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have holdBvNe : BitVec.ofNat 64 oldCap ≠ 0#64 := by
    intro hz; have ht := congrArg BitVec.toNat hz; rw [ho] at ht; change oldCap = 0 at ht; omega
  have hmo : (48#64 : BitVec 64).toNat * (BitVec.ofNat 64 oldCap).toNat = 48 * oldCap := by
    change 48 * _ = _; rw [ho]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 oldCap) oldPtr)]
  sym_stack_alloc 64; sym_steps
  rw [grow_one_cap_reg hreqMaxM, movw_8, movw_48]
  have hsretBnd := sp_out_no_wrap hsp_bound
  have hbs_fg : bs.length ≤ 48 * (BitVec.ofNat 64 oldCap).toNat := by rwa [ho]
  have hle_fg : 48 * (BitVec.ofNat 64 oldCap).toNat ≤
      48 * (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat := by
    rw [ho, hc]; exact Nat.mul_le_mul_left 48 (by omega)
  have h1_fg : 1 ≤ 48 * (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat := by rw [hc]; omega
  have hmax_fg : 48 * (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat ≤ A.maxReq := by rwa [hc]
  have h8_fg : 8 ≤ 48 * (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat := by rw [hc]; omega
  have hp_fg : A.reallocPhys (48 * (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat) ≤ physAvail := by rwa [hc]
  have hs_fg : A.reallocSlots (48 * (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat) ≤ slotsAvail := by rwa [hc]
  sep_rw [Entails.of_eq (show A.Block oldPtr (48 * oldCap) =
    A.Block oldPtr ((48#64 : BitVec 64).toNat * (BitVec.ofNat 64 oldCap).toNat) by rw [hmo])]
  sep_rw [Entails.of_eq (show ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (48 * oldCap - bs.length) =
    ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length)
      ((48#64 : BitVec 64).toNat * (BitVec.ofNat 64 oldCap).toNat - bs.length) by rw [hmo])]
  have hfg := cli_finish_grow_realloc_gen_ok A ((rb.sp - 64#64) + 8#64) oldPtr bs
    physAvail slotsAvail hpl hctx
  sym_call hfg; rw [ho, hc]; sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb_ret.x0)); sep_frame

theorem grow_one_dir_entry_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr growOneDirEntryAtom.id) ctx
      (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 48 physAvail slotsAvail m.mallocStackNeed) :=
  grow_one_dir_entry_fresh_gen_ok (mkMallocngCliAlloc m hpl hrt hm) selfPtr oldPtr physAvail slotsAvail
    hpl hctx hrt

theorem grow_one_dir_entry_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx
      (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 48 physAvail slotsAvail m.mallocStackNeed) := by
  rw [hpl.sym_grow_one_dir_entry]
  exact grow_one_dir_entry_fresh_atom_ok m selfPtr oldPtr physAvail slotsAvail hpl hctx hrt hm

theorem grow_one_dir_entry_grow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr growOneDirEntryAtom.id) ctx
      (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 48 oldCap bs
        physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) :=
  grow_one_dir_entry_grow_gen_ok (mkMallocngCliAlloc m hpl hrt hm) selfPtr oldPtr oldCap bs
    physAvail slotsAvail hpl hctx

theorem grow_one_dir_entry_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx
      (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 48 oldCap bs
        physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) := by
  rw [hpl.sym_grow_one_dir_entry]
  exact grow_one_dir_entry_grow_atom_ok m selfPtr oldPtr oldCap bs physAvail slotsAvail hpl hctx hrt hm

/-! ## 4. `<RawVecInner>::try_allocate_in` (`cliTryAllocateInAtom`, `47i`) -/

@[expose] def cliTryAllocateInFreshSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (cap elemAlign elemSize physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + allocStackNeed
  pre := fun rb =>
    let req := elemSize * cap
    ⌜rb.x0 = sretPtr ∧
      rb.x1 = BitVec.ofNat 64 cap ∧
      rb.x2 = BitVec.ofNat 64 elemAlign ∧
      rb.x3 = BitVec.ofNat 64 elemSize ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      cap < 2 ^ 63 ∧ elemSize < 2 ^ 63 ∧
      (elemAlign = 1 ∨ elemAlign = 2 ∨ elemAlign = 4 ∨ elemAlign = 8 ∨ elemAlign = 16) ∧
      elemAlign ≤ req ∧
      1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost req ≤ physAvail ∧
      mallocSlotsCost req ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let req := elemSize * cap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧
        newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + req ≤ USER_VA_LIMIT ∧
        newPtr.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToU64 sretPtr .full 0#64 ∗
      ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (sretPtr + 16#64) .full newPtr ∗
      ptsToUninit newPtr req ∗
      block newPtr req ∗
      heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req)

#derive_abi_frames cliTryAllocateInFreshSpec

theorem cli_try_allocate_in_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64)
    (cap elemAlign elemSize physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliTryAllocateInAtom.id) ctx
      (cliTryAllocateInFreshSpec m.Heap m.Block sretPtr cap elemAlign elemSize
        physAvail slotsAvail m.mallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliTryAllocateInAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hven40 := hpl.no_veneers cliTryAllocateInAtom.id 0x40
  have hven4c := hpl.no_veneers cliTryAllocateInAtom.id 0x4c
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hrt
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [cliTryAllocateInFreshSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hx3, hsret24, hcap63, hsz63, halignOk,
      halignLe, hreq1, hreqMax, hphys, hslots⟩ => ?_
  subst hx0
  have hlt63 : elemSize * cap < 2 ^ 63 := Nat.lt_of_le_of_lt hreqMax max_malloc_req_lt_pow63
  have hsz_tn : (BitVec.ofNat 64 elemSize).toNat = elemSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcap_tn : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm_eq : BitVec.ofNat 64 elemSize * BitVec.ofNat 64 cap = BitVec.ofNat 64 (elemSize * cap) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, hsz_tn, hcap_tn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hreq_tn : (BitVec.ofNat 64 (elemSize * cap)).toNat = elemSize * cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hal_le16 : elemAlign ≤ 16 := by omega
  have hal_tn : (BitVec.ofNat 64 elemAlign).toNat = elemAlign := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have humulh : (((BitVec.ofNat 64 elemSize).zeroExtend 128 * (BitVec.ofNat 64 cap).zeroExtend 128) >>> 64).truncate 64 = 0#64 :=
    umulh_eq_zero_of_lt_pow63 (by rw [hsz_tn, hcap_tn]; exact hlt63)
  sym_stack_alloc 48; sym_steps; rw [hx1, hx2, hx3]
  sym_branch hbr_hi
  · rw [humulh] at hbr_hi; exact absurd hbr_hi (by decide)
  · sym_steps; rw [hm_eq]
    sym_branch hbr_max
    · exfalso; simp only [decide_eq_true_eq] at hbr_max
      exact not_isize_max_sub_align_lt (by rw [hreq_tn]; exact hreqMax) (by rw [hal_tn]; exact hal_le16) hbr_max
    · sym_branch hbr_z
      · exfalso
        have hz : (BitVec.ofNat 64 (elemSize * cap)).toNat = 0 := by rw [beq_iff_eq.mp hbr_z]; rfl
        omega
      · sym_steps; sym_call hshim; sym_steps
        have hpure_alloc :
            1 ≤ (BitVec.ofNat 64 (elemSize * cap)).toNat ∧
              (BitVec.ofNat 64 (elemSize * cap)).toNat ≤ MAX_MALLOC_REQ ∧
              (BitVec.ofNat 64 elemAlign).toNat ≤ 16 ∧
              (BitVec.ofNat 64 elemAlign).toNat ≤ (BitVec.ofNat 64 (elemSize * cap)).toNat ∧
              mallocPhysCost (BitVec.ofNat 64 (elemSize * cap)).toNat ≤ physAvail ∧
              mallocSlotsCost (BitVec.ofNat 64 (elemSize * cap)).toNat ≤ slotsAvail := by
          rw [hreq_tn, hal_tn]; exact ⟨hreq1, hreqMax, hal_le16, halignLe, hphys, hslots⟩
        sym_call halloc
        sym_open_inv as ⟨hnew_ne, hnew_al, hnew_va, hnew_bnd⟩
        rw [hreq_tn] at hnew_va hnew_bnd ⊢
        sym_branch hbr_oom
        · exfalso; exact hnew_ne (beq_iff_eq.mp hbr_oom)
        · have huninit24 : ptsToUninit rb.x0 24 =
              (ptsToUninit rb.x0 8 ∗ ptsToUninit (rb.x0 + 8#64) 16) :=
            AtomSep.ptsToUninit_add (m := 8) (n := 16) (by decide)
          rw [huninit24]; sym_steps; sym_stack_free; sym_ret
          have hp16 : ptsTo (rb.x0 + 8#64) .full
              (leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 rb_ret.x0) =
              (ptsToU64 (rb.x0 + 8#64) .full (BitVec.ofNat 64 cap) ∗
               ptsToU64 (rb.x0 + 16#64) .full rb_ret.x0) := by
            have h := (ptsToU64_pair_eq (rb.x0 + 8#64) (BitVec.ofNat 64 cap) rb_ret.x0).symm
            rwa [show (rb.x0 + 8#64) + 8#64 = rb.x0 + 16#64 by bv_omega] at h
          refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb_ret.x0))
          refine Entails.trans ?_ (bupd_intro _)
          rw [hp16]
          exact pure_sepConj_intro_left ⟨hnew_ne, hnew_al, hnew_va, hnew_bnd⟩ (by sep_frame)

/-! ## 5. `<str as ToOwned>::to_owned` (`strToOwnedAtom`, `25i`) -/

@[expose] def unifiedStrToOwnedSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx)
    (sretPtr srcPtr : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + A.allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      1 ≤ bs.length ∧ bs.length ≤ A.maxReq ∧
      A.allocPhys bs.length ≤ physAvail ∧ A.allocSlots bs.length ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo srcPtr dqSrc bs ∗ A.Heap physAvail slotsAvail
  post := fun _ _ =>
    RustVecU8Own A.Block sretPtr .full bs ∗ ptsTo srcPtr dqSrc bs ∗
    A.Heap (physAvail - A.allocPhys bs.length) (slotsAvail - A.allocSlots bs.length)

#derive_abi_frames unifiedStrToOwnedSpec

@[expose] def strToOwnedSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      1 ≤ bs.length ∧ bs.length ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost bs.length ≤ physAvail ∧ mallocSlotsCost bs.length ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo srcPtr dqSrc bs ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    RustVecU8Own block sretPtr .full bs ∗ ptsTo srcPtr dqSrc bs ∗
    heap (physAvail - mallocPhysCost bs.length) (slotsAvail - mallocSlotsCost bs.length)

#derive_abi_frames strToOwnedSpec

theorem str_to_owned_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (sretPtr srcPtr : BitVec 64) (dqSrc : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr strToOwnedAtom.id) ctx
      (unifiedStrToOwnedSpec A sretPtr srcPtr dqSrc bs physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded strToOwnedAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hven1c := hpl.no_veneers strToOwnedAtom.id 0x1c
  have hven28 := hpl.no_veneers strToOwnedAtom.id 0x28
  have hven3c := hpl.no_veneers strToOwnedAtom.id 0x3c
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hrt
  have halloc := A.alloc_ok physAvail slotsAvail
  have hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc bs) :=
    AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dqSrc bs hpl.sym_memcpy)
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [unifiedStrToOwnedSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hsret24, hsrcBnd, hbs1, hbsMax, hphys, hslots⟩ => ?_
  subst hx0 hx1
  have hbs63 : bs.length < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hbsMax A.maxReq_le) max_malloc_req_lt_pow63
  have hbs_tn : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sym_stack_alloc 48; sym_steps; rw [hx2]
  sym_call hshim; sym_steps
  have hpure_alloc :
      1 ≤ (BitVec.ofNat 64 bs.length).toNat ∧
        (BitVec.ofNat 64 bs.length).toNat ≤ A.maxReq ∧
        (1#64 : BitVec 64).toNat ≤ 16 ∧
        (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 bs.length).toNat ∧
        A.allocPhys (BitVec.ofNat 64 bs.length).toNat ≤ physAvail ∧
        A.allocSlots (BitVec.ofNat 64 bs.length).toNat ≤ slotsAvail := by
    rw [hbs_tn]; exact ⟨hbs1, hbsMax, by decide, hbs1, hphys, hslots⟩
  sym_call halloc
  sym_open_inv as ⟨hnew_ne, _, _, hnew_bnd⟩
  obtain ⟨bufPtr, hbuf⟩ : ∃ bufPtr, rb_ret.x0 = bufPtr := ⟨rb_ret.x0, rfl⟩
  rw [hbuf] at hnew_ne hnew_bnd ⊢; rw [hbs_tn] at hnew_bnd ⊢
  sym_branch hbr_oom
  · exfalso; exact hnew_ne (beq_iff_eq.mp hbr_oom)
  · sym_steps
    have hmc0 : bs.length = (BitVec.ofNat 64 bs.length).toNat := hbs_tn.symm
    have hmc1 : bufPtr.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by rwa [hbs_tn]
    have hmc2 : rb.x1.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by rwa [hbs_tn]
    rw [show ptsToUninit bufPtr bs.length =
      ptsToUninit bufPtr (BitVec.ofNat 64 bs.length).toNat by rw [hbs_tn]]
    sym_call hmemcpy
    have huninit24 : ptsToUninit rb.x0 24 =
        (ptsToUninit rb.x0 16 ∗ ptsToUninit (rb.x0 + 16#64) 8) :=
      AtomSep.ptsToUninit_add (m := 16) (n := 8) (by decide)
    rw [huninit24]; sym_steps; sym_stack_free; sym_ret
    have hnz : bs.length ≠ 0 := by omega
    have hp16 : ptsTo rb.x0 .full (leBytes64 (BitVec.ofNat 64 bs.length) ++ leBytes64 bufPtr) =
        (ptsToU64 rb.x0 .full (BitVec.ofNat 64 bs.length) ∗
         ptsToU64 (rb.x0 + 8#64) .full bufPtr) :=
      (ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 bs.length) bufPtr).symm
    refine Entails.trans ?_ (bupd_intro _)
    rw [hp16]
    have hvec : (ptsToU64 rb.x0 .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (rb.x0 + 8#64) .full bufPtr ∗
        ptsTo (rb.x0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        ptsTo bufPtr .full bs ∗ A.Block bufPtr bs.length) ⊢
        RustVecU8Own A.Block rb.x0 .full bs := by
      unfold RustVecU8Own
      refine Entails.trans ?_ (sepExists_intro _ bs.length)
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      simp only [hnz, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
      exact pure_sepConj_intro_left ⟨hsret24, Nat.le_refl _, hbs63, hnew_ne, hnew_bnd⟩ (by sep_cancel)
    sep_rw [hvec]; sep_frame

theorem str_to_owned_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr srcPtr : BitVec 64) (dqSrc : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr strToOwnedAtom.id) ctx
      (strToOwnedSpec m.Heap m.Block sretPtr srcPtr dqSrc bs physAvail slotsAvail m.mallocStackNeed) :=
  str_to_owned_gen_ok (mkMallocngCliAlloc m hpl hrt hm) sretPtr srcPtr dqSrc bs physAvail slotsAvail
    hpl hctx hrt

end LibsignalBinary.Proofs.Cli.ParseAlloc
