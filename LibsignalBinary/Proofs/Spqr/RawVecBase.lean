/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `RawVecInner::{finish_grow, do_reserve_and_handle}` (`LibsignalBinary.Proofs.Spqr.RawVecBase`)

Proves `0-sorry` `AbiCallOk` (`Reaches`) contracts for the `spqr` crate's shared `RawVecInner`
allocation helpers in `LibsignalBinary`:
1. `RawVecInner::finish_grow` (`spqrFinishGrowAtom`) — fresh and realloc growth;
2. `RawVecInner::do_reserve_and_handle` (`spqrDoReserveAtom`) — fresh and realloc growth.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.RawVecBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Entails
  emp ptsTo ptsToU64 ptsToUninit Reaches
  sepExists_intro bupd_mono false_elim sepConj_assoc ptsTo_append
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (
  rustAllocSym rustReallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec
  finishGrowFreshSpec finishGrowReallocSpec
  doReserveFreshSpec doReserveGrowSpec
  rawVecMinNonZeroCap rawVecGrowCapGen rawVecGrowCapGen_ge_req rawVecGrowCapGen_ge_double
  rawVecGrowCapGen_pos
)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  unifiedRdlAllocSpec unifiedRdlReallocSpec
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
  unifiedRdlReallocSpec_frameX16 unifiedRdlReallocSpec_frameX30
)
open LibsignalBinary.Generated.Spqr (
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs9vWyNfiRYgx_4spqrAtom
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs9vWyNfiRYgx_4spqrAtom
)

abbrev spqrFinishGrowAtom :=
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs9vWyNfiRYgx_4spqrAtom
abbrev spqrDoReserveAtom :=
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs9vWyNfiRYgx_4spqrAtom

/-! ## 1. Shared Arithmetic & Separation-Logic Helpers -/

theorem max_malloc_req_lt_pow64 : MAX_MALLOC_REQ < 2 ^ 64 := by
  dsimp [MAX_MALLOC_REQ]; omega

private theorem umulh_eq_zero_of_le_max {a b : BitVec 64}
    (h : a.toNat * b.toNat ≤ MAX_MALLOC_REQ) :
    (((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64) = 0#64 := by
  have hlt64 : a.toNat * b.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt h max_malloc_req_lt_pow64
  apply BitVec.eq_of_toNat_eq
  have ha : (a.zeroExtend 128).toNat = a.toNat := by have := a.isLt; simp; omega
  have hb : (b.zeroExtend 128).toNat = b.toNat := by have := b.isLt; simp; omega
  have hprod : (a.zeroExtend 128 * b.zeroExtend 128).toNat = a.toNat * b.toNat := by
    rw [BitVec.toNat_mul, ha, hb, Nat.mod_eq_of_lt (by omega)]
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hprod]; omega

private theorem mul_eq_ofNat_of_le_max {a b : BitVec 64}
    (h : a.toNat * b.toNat ≤ MAX_MALLOC_REQ) :
    a * b = BitVec.ofNat 64 (a.toNat * b.toNat) := by
  have hlt64 : a.toNat * b.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt h max_malloc_req_lt_pow64
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]

private theorem mul_toNat_of_le_max {a b : BitVec 64}
    (h : a.toNat * b.toNat ≤ MAX_MALLOC_REQ) :
    (a * b).toNat = a.toNat * b.toNat := by
  have hlt64 : a.toNat * b.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt h max_malloc_req_lt_pow64
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hlt64]

private theorem not_isize_max_sub_align_lt {sz align : BitVec 64}
    (hsz : sz.toNat ≤ MAX_MALLOC_REQ) (ha : align.toNat ≤ 16) :
    ¬ (0x8000000000000000#64 - align < sz) := by
  rw [BitVec.lt_def]
  have hsz62 : sz.toNat ≤ 2 ^ 62 := by dsimp [MAX_MALLOC_REQ] at hsz; omega
  have hle := VerifiedLibraries.RustStd.Pure.size_le_isize_max_sub_align hsz62 ha
  have hofNat : BitVec.ofNat 64 align.toNat = align := by simp
  rw [hofNat] at hle; omega

private theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (hf : R ⊢ ⌜False⌝) :
    Reaches onExit pc R post :=
  Reaches.mono_pre (Entails.trans hf (false_elim (⌜False⌝ ∗ emp))) (Reaches.pure_left False.elim)

theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post := by
  have h : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) = (⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest)) := by sep_perm
  rw [h]; exact Reaches.pure_left hk

theorem sp_out_no_wrap {sp : BitVec 64} (h64 : 64 ≤ sp.toNat) :
    ((sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := by
  have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
  have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
  have hsub : (sp - 64#64).toNat = sp.toNat - 64 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h64)]; rfl
  have hadd : ((sp - 64#64) + 8#64).toNat = (sp.toNat - 64) + 8 := by
    rw [BitVec.toNat_add, hsub, h8]
    exact Nat.mod_eq_of_lt (by omega)
  omega

theorem ptsToU64_pair_eq (addr a b : BitVec 64) :
    (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) =
      ptsTo addr .full (leBytes64 a ++ leBytes64 b) := by
  have hlen1 : (leBytes64 a).length = 8 := by simp [leBytes64]
  have hlen2 : (leBytes64 b).length = 8 := by simp [leBytes64]
  have happ := ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b)
    (by rw [hlen1, hlen2]; decide)
  rw [hlen1] at happ
  exact happ.symm

theorem out_pair_eq (sp newPtr reqBv : BitVec 64) (R : SepProp) :
    (ptsToU64 (sp - 64#64 + 16#64) .full newPtr ∗
      (ptsToU64 (sp - 64#64 + 24#64) .full reqBv ∗ R)) =
      (ptsTo (sp - 64#64 + 16#64) .full (leBytes64 newPtr ++ leBytes64 reqBv) ∗ R) := by
  rw [← sepConj_assoc]
  have ha : sp - 64#64 + 24#64 = (sp - 64#64 + 16#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha, ptsToU64_pair_eq]

theorem bupd_post_ptr {ctx : SepProp} {selfPtr newPtr capBv : BitVec 64}
    {newReq : Nat} {tail : BitVec 64 → SepProp}
    (h : (ctx ∗ ptsToU64 selfPtr .full capBv ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗ tail newPtr) ⊢
      |==> (⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
        ptsToU64 selfPtr .full capBv ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗ tail newPtr)) :
    (ctx ∗ ptsToU64 selfPtr .full capBv ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗ tail newPtr) ⊢
    |==> (∃ₛ p : BitVec 64,
      ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + newReq ≤ USER_VA_LIMIT ∧ p.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full capBv ∗ ptsToU64 (selfPtr + 8#64) .full p ∗ tail p) :=
  Entails.trans h (bupd_mono (sepExists_intro
    (fun p =>
      ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + newReq ≤ USER_VA_LIMIT ∧ p.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full capBv ∗ ptsToU64 (selfPtr + 8#64) .full p ∗ tail p) newPtr))

theorem bv_max_if {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (if BitVec.ofNat 64 y < BitVec.ofNat 64 x then BitVec.ofNat 64 x else BitVec.ofNat 64 y) =
      BitVec.ofNat 64 (Nat.max x y) := by
  have hlt_iff : (BitVec.ofNat 64 y < BitVec.ofNat 64 x) ↔ y < x := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  by_cases hlt : y < x
  · simp [hlt_iff.mpr hlt, Nat.max_eq_left (Nat.le_of_lt hlt)]
  · simp [show ¬ (BitVec.ofNat 64 y < BitVec.ofNat 64 x) from fun h => hlt (hlt_iff.mp h),
      Nat.max_eq_right (Nat.le_of_not_lt hlt)]

/-! ## 2. `RawVecInner::finish_grow` (`spqrFinishGrowAtom`) -/

attribute [local simp]
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
  unifiedRdlReallocSpec_frameX16 unifiedRdlReallocSpec_frameX30

/-- Parametric fresh-allocation contract for `RawVecInner::finish_grow` (`rfl`-equal to
`finishGrowFreshSpec` at `(MAX_MALLOC_REQ, mallocPhysCost, mallocSlotsCost)`). -/
@[expose] def finishGrowFreshUnifiedSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (outPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + allocStackNeed
  pre := fun rb =>
    let newReq := rb.x5.toNat * rb.x3.toNat
    let align := rb.x4.toNat
    ⌜rb.x0 = outPtr ∧
      outPtr.toNat + 24 ≤ 2 ^ 64 ∧
      rb.x1 = 0#64 ∧
      1 ≤ newReq ∧
      newReq ≤ maxReq ∧
      align ≤ 16 ∧
      align ≤ newReq ∧
      allocPhys newReq ≤ physAvail ∧
      allocSlots newReq ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 24 ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let newReq := rb.x5.toNat * rb.x3.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧
      newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
      newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsToU64 outPtr .full 0#64 ∗
    ptsToU64 (outPtr + 8#64) .full newPtr ∗
    ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
    ptsToUninit newPtr newReq ∗
    block newPtr newReq ∗
    heap (physAvail - allocPhys newReq) (slotsAvail - allocSlots newReq)

theorem finishGrowFreshUnifiedSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (outPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat) :
    (finishGrowFreshUnifiedSpec heap block maxReq allocPhys allocSlots
      outPtr physAvail slotsAvail allocStackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem finishGrowFreshUnifiedSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (outPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat) :
    (finishGrowFreshUnifiedSpec heap block maxReq allocPhys allocSlots
      outPtr physAvail slotsAvail allocStackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Parametric growth contract for `RawVecInner::finish_grow` (`rfl`-equal to
`finishGrowReallocSpec` at `(MAX_MALLOC_REQ, reallocPhysCost, reallocSlotsCost, freePhysRefund)`). -/
@[expose] def finishGrowReallocUnifiedSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + reallocStackNeed
  pre := fun rb =>
    let oldReq := rb.x5.toNat * rb.x1.toNat
    let newReq := rb.x5.toNat * rb.x3.toNat
    let align := rb.x4.toNat
    ⌜rb.x0 = outPtr ∧
      outPtr.toNat + 24 ≤ 2 ^ 64 ∧
      rb.x1 ≠ 0#64 ∧
      rb.x2 = oldPtr ∧
      oldPtr ≠ 0#64 ∧
      bs.length ≤ oldReq ∧
      oldReq ≤ newReq ∧
      1 ≤ newReq ∧
      newReq ≤ maxReq ∧
      align ≤ 16 ∧
      align ≤ newReq ∧
      reallocPhys newReq ≤ physAvail ∧
      reallocSlots newReq ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 24 ∗
    ptsTo oldPtr .full bs ∗
    ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let oldReq := rb.x5.toNat * rb.x1.toNat
    let newReq := rb.x5.toNat * rb.x3.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧
      newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
      newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsToU64 outPtr .full 0#64 ∗
    ptsToU64 (outPtr + 8#64) .full newPtr ∗
    ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
    ptsTo newPtr .full bs ∗
    ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    block newPtr newReq ∗
    heap (physAvail - reallocPhys newReq + freeRefund oldReq)
      (slotsAvail - reallocSlots newReq)

theorem finishGrowReallocUnifiedSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (maxReq : Nat) (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) :
    (finishGrowReallocUnifiedSpec heap block maxReq reallocPhys reallocSlots freeRefund
      outPtr oldPtr bs physAvail slotsAvail reallocStackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem finishGrowReallocUnifiedSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (maxReq : Nat) (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) :
    (finishGrowReallocUnifiedSpec heap block maxReq reallocPhys reallocSlots freeRefund
      outPtr oldPtr bs physAvail slotsAvail reallocStackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem spqr_finish_grow_fresh_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ)
    (allocPhys allocSlots : Nat → Nat)
    (outPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap block maxReq allocPhys allocSlots physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrFinishGrowAtom.id) ctx
      (finishGrowFreshUnifiedSpec heap block maxReq allocPhys allocSlots
        outPtr physAvail slotsAvail allocStackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [finishGrowFreshUnifiedSpec]
  refine reaches_pure_4th
    fun ⟨hx0, hout24, hx1, hnew1, hnewMax, halign16, halignNew, hphys, hslots⟩ => ?_
  subst hx0
  have hnewMaxM : rb.x5.toNat * rb.x3.toNat ≤ MAX_MALLOC_REQ := Nat.le_trans hnewMax hmaxReq_le
  have humulh := umulh_eq_zero_of_le_max hnewMaxM
  have hmul_toNat := mul_toNat_of_le_max hnewMaxM
  have hmul_eq := mul_eq_ofNat_of_le_max hnewMaxM
  sym_stack_alloc 48
  sym_steps
  sym_branch hbr_umulh
  · exfalso; rw [humulh] at hbr_umulh; simp at hbr_umulh
  · sym_steps
    sym_branch hbr_isize
    · exfalso; simp at hbr_isize
      exact not_isize_max_sub_align_lt (by rw [hmul_toNat]; exact hnewMaxM) halign16 hbr_isize
    · sym_branch hbr_old0
      · sym_branch hbr_new0
        · exfalso; simp at hbr_new0; rw [hbr_new0] at hmul_toNat
          change 0 = rb.x5.toNat * rb.x3.toNat at hmul_toNat; omega
        · sym_call hshim
          sym_steps
          have hpure_alloc :
              1 ≤ (rb.x5 * rb.x3).toNat ∧
                (rb.x5 * rb.x3).toNat ≤ maxReq ∧
                rb.x4.toNat ≤ 16 ∧
                rb.x4.toNat ≤ (rb.x5 * rb.x3).toNat ∧
                allocPhys (rb.x5 * rb.x3).toNat ≤ physAvail ∧
                allocSlots (rb.x5 * rb.x3).toNat ≤ slotsAvail := by
            rw [hmul_toNat]
            exact ⟨hnew1, hnewMax, halign16, halignNew, hphys, hslots⟩
          sym_call halloc
          sym_branch hbr_nonnull
          · sym_steps
            sym_stack_free
            rw [hmul_toNat, hmul_eq]
            sym_ret
          · simp only [bne_eq_false_iff_eq] at hbr_nonnull
            simp only [hbr_nonnull, ne_eq, not_true_eq_false, false_and]
            exact reaches_contradict_false (by sep_cancel)
      · exfalso; simp [hx1] at hbr_old0

theorem spqr_finish_grow_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (outPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrFinishGrowAtom.id) ctx
      (finishGrowFreshSpec m.Heap m.Block outPtr physAvail slotsAvail allocStackNeed) :=
  spqr_finish_grow_fresh_unified_atom_ok m.Heap m.Block MAX_MALLOC_REQ (Nat.le_refl _)
    mallocPhysCost mallocSlotsCost outPtr physAvail slotsAvail allocStackNeed
    hcode hven_shim hven_alloc hshim halloc

theorem spqr_finish_grow_realloc_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ)
    (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (unifiedRdlReallocSpec heap block maxReq reallocPhys reallocSlots freeRefund
        oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrFinishGrowAtom.id) ctx
      (finishGrowReallocUnifiedSpec heap block maxReq reallocPhys reallocSlots freeRefund
        outPtr oldPtr bs physAvail slotsAvail reallocStackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [finishGrowReallocUnifiedSpec]
  refine reaches_pure_4th
    fun ⟨hx0, hout24, hx1_ne, hx2, hold_ne, hbsOld, holdNew, hnew1, hnewMax, halign16, halignNew, hphys, hslots⟩ => ?_
  subst hx0 hx2
  have hnewMaxM : rb.x5.toNat * rb.x3.toNat ≤ MAX_MALLOC_REQ := Nat.le_trans hnewMax hmaxReq_le
  have humulh := umulh_eq_zero_of_le_max hnewMaxM
  have hmul_toNat := mul_toNat_of_le_max hnewMaxM
  have hmul_eq := mul_eq_ofNat_of_le_max hnewMaxM
  sym_stack_alloc 48
  sym_steps
  sym_branch hbr_umulh
  · exfalso; rw [humulh] at hbr_umulh; simp at hbr_umulh
  · sym_steps
    sym_branch hbr_isize
    · exfalso; simp at hbr_isize
      exact not_isize_max_sub_align_lt (by rw [hmul_toNat]; exact hnewMaxM) halign16 hbr_isize
    · sym_branch hbr_old0
      · exfalso; simp at hbr_old0; exact hx1_ne hbr_old0
      · sym_steps
        have hpure_realloc :
            rb.x2 ≠ 0#64 ∧
              rb.x4.toNat ≤ 16 ∧
              rb.x4.toNat ≤ (rb.x5 * rb.x3).toNat ∧
              bs.length ≤ rb.x5.toNat * rb.x1.toNat ∧
              rb.x5.toNat * rb.x1.toNat ≤ (rb.x5 * rb.x3).toNat ∧
              1 ≤ (rb.x5 * rb.x3).toNat ∧
              (rb.x5 * rb.x3).toNat ≤ maxReq ∧
              reallocPhys (rb.x5 * rb.x3).toNat ≤ physAvail ∧
              reallocSlots (rb.x5 * rb.x3).toNat ≤ slotsAvail := by
          rw [hmul_toNat]
          exact ⟨hold_ne, halign16, halignNew, hbsOld, holdNew, hnew1, hnewMax, hphys, hslots⟩
        have hcall_realloc := hrealloc (rb.x5.toNat * rb.x1.toNat)
        sym_call hcall_realloc
        sym_branch hbr_nonnull
        · sym_steps
          sym_stack_free
          rw [hmul_toNat, hmul_eq]
          sym_ret
        · simp only [bne_eq_false_iff_eq] at hbr_nonnull
          simp only [hbr_nonnull, ne_eq, not_true_eq_false, false_and]
          exact reaches_contradict_false (by sep_cancel)

theorem spqr_finish_grow_realloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrFinishGrowAtom.id) ctx
      (finishGrowReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail reallocStackNeed) :=
  spqr_finish_grow_realloc_unified_atom_ok m.Heap m.Block MAX_MALLOC_REQ (Nat.le_refl _)
    reallocPhysCost reallocSlotsCost freePhysRefund outPtr oldPtr bs
    physAvail slotsAvail reallocStackNeed hcode hven_realloc hrealloc

/-! ## 3. `RawVecInner::do_reserve_and_handle` (`spqrDoReserveAtom`) -/

private theorem newCap_le_newReq {elemSize oldCap req : Nat} (hsz : 1 ≤ elemSize) :
    rawVecGrowCapGen elemSize oldCap req ≤ elemSize * rawVecGrowCapGen elemSize oldCap req := by
  simpa using Nat.mul_le_mul_right (rawVecGrowCapGen elemSize oldCap req) hsz

private theorem elemSize_le_newReq {elemSize oldCap req : Nat} :
    elemSize ≤ elemSize * rawVecGrowCapGen elemSize oldCap req := by
  simpa using Nat.mul_le_mul_left elemSize (rawVecGrowCapGen_pos elemSize oldCap req)

private theorem cap_lt_pow64 {elemSize oldCap req : Nat} (hsz : 1 ≤ elemSize)
    (hmax : elemSize * rawVecGrowCapGen elemSize oldCap req ≤ MAX_MALLOC_REQ) :
    rawVecGrowCapGen elemSize oldCap req < 2 ^ 64 := by
  have hle := Nat.le_trans (newCap_le_newReq hsz) hmax
  dsimp [MAX_MALLOC_REQ] at hle; omega

private theorem elemSize_lt_pow64 {elemSize oldCap req : Nat}
    (hmax : elemSize * rawVecGrowCapGen elemSize oldCap req ≤ MAX_MALLOC_REQ) :
    elemSize < 2 ^ 64 := by
  have hle := Nat.le_trans elemSize_le_newReq hmax
  dsimp [MAX_MALLOC_REQ] at hle; omega

private theorem req_sum_lt_pow64 {elemSize oldCap a b : Nat} (hsz : 1 ≤ elemSize)
    (hmax : elemSize * rawVecGrowCapGen elemSize oldCap (a + b) ≤ MAX_MALLOC_REQ) :
    a + b < 2 ^ 64 := by
  have := cap_lt_pow64 hsz hmax; have := rawVecGrowCapGen_ge_req elemSize oldCap (a + b); omega

private theorem oldCap_dbl_lt_pow64 {elemSize oldCap req : Nat} (hsz : 1 ≤ elemSize)
    (hmax : elemSize * rawVecGrowCapGen elemSize oldCap req ≤ MAX_MALLOC_REQ) :
    2 * oldCap < 2 ^ 64 := by
  have := cap_lt_pow64 hsz hmax; have := rawVecGrowCapGen_ge_double elemSize oldCap req; omega

private theorem minCap_bv_eq {elemSize : Nat} (hsz_lt : elemSize < 2 ^ 64) :
    (if (BitVec.ofNat 64 elemSize == 1#64) = true then
      BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)
     else
      BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)) =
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
    let m2 := if decide (minCap < m1) = true then m1 else minCap
    m2 = BitVec.ofNat 64 (rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat)) := by
  have hsum_lt : x1.toNat + x2.toNat < 2 ^ 64 := req_sum_lt_pow64 hsz hmax
  have hdbl_lt : 2 * oldCap < 2 ^ 64 := oldCap_dbl_lt_pow64 hsz hmax
  have hsum_eq : x2 + x1 = BitVec.ofNat 64 (x1.toNat + x2.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_comm x2.toNat x1.toNat,
      Nat.mod_eq_of_lt hsum_lt]
  have hdbl_eq : (BitVec.ofNat 64 oldCap) <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show oldCap < 2 ^ 64 by omega), Nat.shiftLeft_eq,
      show oldCap * 2 ^ 1 = 2 * oldCap by omega, Nat.mod_eq_of_lt hdbl_lt]
  dsimp only
  simp only [decide_eq_true_eq, hsum_eq, hdbl_eq]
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
  dsimp only
  rw [minCap_bv_eq (elemSize_lt_pow64 hmax)]
  exact grow_cap_eval_gen (oldCap := 0) hsz hmax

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
  dsimp only
  rw [minCap_bv_eq (elemSize_lt_pow64 hmax)]
  exact grow_cap_eval_gen (oldCap := oldCap) hsz hmax

attribute [local simp]
  finishGrowFreshUnifiedSpec_frameX16 finishGrowFreshUnifiedSpec_frameX30
  finishGrowReallocUnifiedSpec_frameX16 finishGrowReallocUnifiedSpec_frameX30

/-- Parametric fresh-allocation contract for `RawVecInner::do_reserve_and_handle` (`rfl`-equal to
`doReserveFreshSpec` at `(MAX_MALLOC_REQ, mallocPhysCost, mallocSlotsCost)`). -/
@[expose] def doReserveFreshUnifiedSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize : Nat)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + allocStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize ∧
      1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
      newReq ≤ maxReq ∧
      allocPhys newReq ≤ physAvail ∧
      allocSlots newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    heap physAvail slotsAvail
  post := fun rb _rb' =>
    let newCap := rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newReq ∗ block newPtr newReq ∗
      heap (physAvail - allocPhys newReq) (slotsAvail - allocSlots newReq)

theorem doReserveFreshUnifiedSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize physAvail slotsAvail allocStackNeed : Nat) :
    (doReserveFreshUnifiedSpec heap block maxReq allocPhys allocSlots selfPtr oldPtr
      elemAlign elemSize physAvail slotsAvail allocStackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem doReserveFreshUnifiedSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize physAvail slotsAvail allocStackNeed : Nat) :
    (doReserveFreshUnifiedSpec heap block maxReq allocPhys allocSlots selfPtr oldPtr
      elemAlign elemSize physAvail slotsAvail allocStackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Parametric growth contract for `RawVecInner::do_reserve_and_handle` (`rfl`-equal to
`doReserveGrowSpec` at `(MAX_MALLOC_REQ, reallocPhysCost, reallocSlotsCost, freePhysRefund)`). -/
@[expose] def doReserveGrowUnifiedSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + reallocStackNeed
  pre := fun rb =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize ∧
      1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
      1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldReq ∧
      newReq ≤ maxReq ∧
      reallocPhys newReq ≤ physAvail ∧
      reallocSlots newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗ heap physAvail slotsAvail
  post := fun rb _rb' =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗ ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block newPtr newReq ∗
      heap (physAvail - reallocPhys newReq + freeRefund oldReq)
        (slotsAvail - reallocSlots newReq)

theorem doReserveGrowUnifiedSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (maxReq : Nat) (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) :
    (doReserveGrowUnifiedSpec heap block maxReq reallocPhys reallocSlots freeRefund selfPtr oldPtr
      elemAlign elemSize oldCap bs physAvail slotsAvail reallocStackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem doReserveGrowUnifiedSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (maxReq : Nat) (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) :
    (doReserveGrowUnifiedSpec heap block maxReq reallocPhys reallocSlots freeRefund selfPtr oldPtr
      elemAlign elemSize oldCap bs physAvail slotsAvail reallocStackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem spqr_do_reserve_fresh_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ)
    (allocPhys allocSlots : Nat → Nat)
    (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrDoReserveAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt spqrDoReserveAtom.id 0x54 = none)
    (hven_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap block maxReq allocPhys allocSlots physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
      (doReserveFreshUnifiedSpec heap block maxReq allocPhys allocSlots selfPtr oldPtr
        elemAlign elemSize physAvail slotsAvail allocStackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [doReserveFreshUnifiedSpec]
  refine reaches_pure_4th
    fun ⟨hx0, _hself16, hx3, hx4, hsz1, halign16, halignSz, hreqMax, hphys, hslots⟩ => ?_
  subst hx0
  let newCap := rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat)
  let newReq := elemSize * newCap
  have hreqMaxM : elemSize * rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat) ≤ MAX_MALLOC_REQ :=
    Nat.le_trans hreqMax hmaxReq_le
  have hsum_lt : rb.x1.toNat + rb.x2.toNat < 2 ^ 64 := req_sum_lt_pow64 hsz1 hreqMaxM
  have hcap_lt64 : newCap < 2 ^ 64 := cap_lt_pow64 hsz1 hreqMaxM
  have hsz_lt64 : elemSize < 2 ^ 64 := elemSize_lt_pow64 hreqMaxM
  have halign_lt64 : elemAlign < 2 ^ 64 := by omega
  have hreq_pos : 1 ≤ newReq := Nat.le_trans hsz1 elemSize_le_newReq
  have halign_le_req : elemAlign ≤ newReq := Nat.le_trans halignSz elemSize_le_newReq
  have hcap_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
  have hsz_toNat : (BitVec.ofNat 64 elemSize).toNat = elemSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt64]
  have halign_toNat : (BitVec.ofNat 64 elemAlign).toNat = elemAlign := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt halign_lt64]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 0#64 oldPtr)]
  sym_stack_alloc 64
  sym_steps
  sym_branch hbr_ovf
  · exfalso; simp at hbr_ovf; omega
  · sym_steps
    rw [hx3, hx4, grow_cap_reg_fresh hsz1 hreqMaxM]
    have hout_bound : ((rb.sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := sp_out_no_wrap hsp_bound
    have hmul_new : (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat = newReq := by
      rw [hsz_toNat, hcap_toNat]
    have hpure_fg :
        True ∧ (rb.sp - 64#64 + 8#64).toNat ≤ 18446744073709551592 ∧ True ∧
          1 ≤ (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat ∧
          (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat ≤ maxReq ∧
          (BitVec.ofNat 64 elemAlign).toNat ≤ 16 ∧
          (BitVec.ofNat 64 elemAlign).toNat ≤ (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat ∧
          allocPhys ((BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat) ≤ physAvail ∧
          allocSlots ((BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat) ≤ slotsAvail := by
      rw [hmul_new, halign_toNat]
      exact ⟨trivial, by omega, trivial, hreq_pos, hreqMax, halign16, halign_le_req, hphys, hslots⟩
    have hfg := spqr_finish_grow_fresh_unified_atom_ok heap block maxReq hmaxReq_le
      allocPhys allocSlots ((rb.sp - 64#64) + 8#64)
      physAvail slotsAvail allocStackNeed hcode_fg hven_shim hven_alloc hshim halloc
    sym_call hfg
    dsimp only [newReq, newCap] at hmul_new
    rw [hmul_new, out_pair_eq]
    sym_steps
    sym_stack_free
    rw [← ptsToU64_pair_eq]
    sym_ret
    refine bupd_post_ptr (tail := fun p => ptsToUninit p newReq ∗ block p newReq ∗
      heap (physAvail - allocPhys newReq) (slotsAvail - allocSlots newReq)) ?_
    sep_frame

theorem spqr_do_reserve_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrDoReserveAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt spqrDoReserveAtom.id 0x54 = none)
    (hven_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
      (doReserveFreshSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize
        physAvail slotsAvail allocStackNeed) :=
  spqr_do_reserve_fresh_unified_atom_ok m.Heap m.Block MAX_MALLOC_REQ (Nat.le_refl _)
    mallocPhysCost mallocSlotsCost selfPtr oldPtr elemAlign elemSize
    physAvail slotsAvail allocStackNeed hcode hcode_fg hven_fg hven_shim hven_alloc hshim halloc

theorem spqr_do_reserve_grow_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ)
    (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrDoReserveAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt spqrDoReserveAtom.id 0x54 = none)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (unifiedRdlReallocSpec heap block maxReq reallocPhys reallocSlots freeRefund
        oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
      (doReserveGrowUnifiedSpec heap block maxReq reallocPhys reallocSlots freeRefund
        selfPtr oldPtr elemAlign elemSize oldCap bs physAvail slotsAvail reallocStackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [doReserveGrowUnifiedSpec]
  refine reaches_pure_4th
    fun ⟨hx0, _hself16, hx3, hx4, hsz1, halign16, halignSz, _hold1, hold_ne, hbsOld, hreqMax, hphys, hslots⟩ => ?_
  subst hx0
  let oldReq := elemSize * oldCap
  let newCap := rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
  let newReq := elemSize * newCap
  have hreqMaxM : elemSize * rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat) ≤ MAX_MALLOC_REQ :=
    Nat.le_trans hreqMax hmaxReq_le
  have hsum_lt : rb.x1.toNat + rb.x2.toNat < 2 ^ 64 := req_sum_lt_pow64 hsz1 hreqMaxM
  have hold_lt64 : oldCap < 2 ^ 64 := by have := oldCap_dbl_lt_pow64 hsz1 hreqMaxM; omega
  have hcap_lt64 : newCap < 2 ^ 64 := cap_lt_pow64 hsz1 hreqMaxM
  have hsz_lt64 : elemSize < 2 ^ 64 := elemSize_lt_pow64 hreqMaxM
  have halign_lt64 : elemAlign < 2 ^ 64 := by omega
  have hreq_pos : 1 ≤ newReq := Nat.le_trans hsz1 elemSize_le_newReq
  have halign_le_req : elemAlign ≤ newReq := Nat.le_trans halignSz elemSize_le_newReq
  have hold_le_new : oldCap ≤ newCap := by
    have := rawVecGrowCapGen_ge_double elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
    dsimp [newCap]; omega
  have holdReq_le_newReq : oldReq ≤ newReq := Nat.mul_le_mul_left elemSize hold_le_new
  have hold_toNat : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt64]
  have hcap_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
  have hsz_toNat : (BitVec.ofNat 64 elemSize).toNat = elemSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt64]
  have halign_toNat : (BitVec.ofNat 64 elemAlign).toNat = elemAlign := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt halign_lt64]
  have hold_bv_ne : BitVec.ofNat 64 oldCap ≠ 0#64 := by
    intro heq; have ht := congrArg BitVec.toNat heq; rw [hold_toNat] at ht
    change oldCap = 0 at ht; omega
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 oldCap) oldPtr)]
  sym_stack_alloc 64
  sym_steps
  sym_branch hbr_ovf
  · exfalso; simp at hbr_ovf; omega
  · sym_steps
    rw [hx3, hx4, grow_cap_reg_grow hsz1 hreqMaxM]
    have hout_bound : ((rb.sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := sp_out_no_wrap hsp_bound
    have hmul_old : (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat = oldReq := by
      rw [hsz_toNat, hold_toNat]
    have hmul_new : (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat = newReq := by
      rw [hsz_toNat, hcap_toNat]
    have hpure_fg :
        True ∧ (rb.sp - 64#64 + 8#64).toNat ≤ 18446744073709551592 ∧ BitVec.ofNat 64 oldCap ≠ 0#64 ∧
          True ∧ oldPtr ≠ 0#64 ∧
          bs.length ≤ (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat ∧
          (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat ≤
            (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat ∧
          1 ≤ (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat ∧
          (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat ≤ maxReq ∧
          (BitVec.ofNat 64 elemAlign).toNat ≤ 16 ∧
          (BitVec.ofNat 64 elemAlign).toNat ≤ (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat ∧
          reallocPhys ((BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat) ≤ physAvail ∧
          reallocSlots ((BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat) ≤ slotsAvail := by
      rw [hmul_old, hmul_new, halign_toNat]
      exact ⟨trivial, by omega, hold_bv_ne, trivial, hold_ne, hbsOld, holdReq_le_newReq,
        hreq_pos, hreqMax, halign16, halign_le_req, hphys, hslots⟩
    have hblk_eq : block oldPtr oldReq =
        block oldPtr ((BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat) := by
      rw [hmul_old]
    have huninit_eq : ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) =
        ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length)
          ((BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat - bs.length) := by
      rw [hmul_old]
    sep_rw [Entails.of_eq hblk_eq]
    sep_rw [Entails.of_eq huninit_eq]
    have hfg := spqr_finish_grow_realloc_unified_atom_ok heap block maxReq hmaxReq_le
      reallocPhys reallocSlots freeRefund ((rb.sp - 64#64) + 8#64) oldPtr bs
      physAvail slotsAvail reallocStackNeed hcode_fg hven_realloc hrealloc
    sym_call hfg
    dsimp only [oldReq, newReq, newCap] at hmul_old hmul_new
    rw [hmul_old, hmul_new, out_pair_eq]
    sym_steps
    sym_stack_free
    rw [← ptsToU64_pair_eq]
    sym_ret
    refine bupd_post_ptr (tail := fun p =>
      ptsTo p .full bs ∗ ptsToUninit (p + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block p newReq ∗ heap (physAvail - reallocPhys newReq + freeRefund oldReq)
        (slotsAvail - reallocSlots newReq)) ?_
    sep_frame

theorem spqr_do_reserve_grow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrDoReserveAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt spqrDoReserveAtom.id 0x54 = none)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
      (doReserveGrowSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize oldCap bs
        physAvail slotsAvail reallocStackNeed) :=
  spqr_do_reserve_grow_unified_atom_ok m.Heap m.Block MAX_MALLOC_REQ (Nat.le_refl _)
    reallocPhysCost reallocSlotsCost freePhysRefund selfPtr oldPtr elemAlign elemSize oldCap bs
    physAvail slotsAvail reallocStackNeed hcode hcode_fg hven_fg hven_realloc hrealloc

end LibsignalBinary.Proofs.Spqr.RawVecBase
