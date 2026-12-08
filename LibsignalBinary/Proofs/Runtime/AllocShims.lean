/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Runtime.Spec
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
import VerifiedLibraries.RustStd.Proofs.Alloc.FinishGrow

/-!
# Allocator Shims, `RawVec::grow_one`, and `String::clone` (`LibsignalBinary.Proofs.Runtime.AllocShims`)

Verifies the `RuntimeAtoms` heap/collection primitives over `VerifiedLibraries.Mallocng` and
`VerifiedLibraries.RustStd` ([LibsignalBinary](../../../README.md)):
1. `__rust_no_alloc_shim_is_unstable_v2`, `__rust_alloc`, `__rust_dealloc` (general + block),
   `__rust_realloc`, and `__rust_alloc_zeroed`,
2. `alloc_cli` `RawVecInner<u8>::finish_grow` (fresh + realloc),
3. `RawVec<u8>::grow_one` (fresh + realloc),
4. `RawVec<Vec<u8>>::grow_one` and ICF-aliased `RawVec<String>::grow_one` (fresh + realloc),
5. `<String as Clone>::clone` (`len = 0` empty fast path + `1 ≤ len` `memcpy` path).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.AllocShims

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails Dfrac MachineRegs AbiCallOk Reaches
  CodeAtomLoaded StackBelow regsOwn ptsTo ptsToU64 ptsToUninit emp false_elim
  pure_sepConj_elim_left pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.Mallocng (MallocngIface freeBudgetSpec freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (
  rustAllocSym rustDeallocSym rustReallocSym rustAllocZeroedSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec rdlAllocZeroedSpec callocNonOomSpec
  rust_no_alloc_shim_sym_ok rust_alloc_shim_ok rust_dealloc_shim_ok rust_dealloc_block_shim_ok
  rust_realloc_shim_ok rust_alloc_zeroed_shim_ok
  finish_grow_fresh_atom_ok finish_grow_realloc_atom_ok)
open LibsignalBinary.Generated.Runtime (
  rNvCs1njKG4L9aB3_7_rustc12_rust_allocAtom
  rNvCs1njKG4L9aB3_7_rustc14_rust_deallocAtom
  rNvCs1njKG4L9aB3_7_rustc14_rust_reallocAtom
  rNvCs1njKG4L9aB3_7_rustc19_rust_alloc_zeroedAtom
  rNvCs1njKG4L9aB3_7_rustc35_rust_no_alloc_shim_is_unstable_v2Atom
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVechE8grow_oneB7Atom
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3stdAtom
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom
  rNvXs4_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom)
open LibsignalBinary.Proofs.Runtime.Defs (
  growOneU8Sym growOneVecU8Sym growOneStringSym stringCloneSym
  rawVecGrowOneU8Cap rawVecGrowOne24Cap
  finishGrowU8FreshSpec finishGrowU8ReallocSpec
  rawVecGrowOneU8FreshSpec rawVecGrowOneU8ReallocSpec
  rawVecGrowOne24FreshSpec rawVecGrowOne24ReallocSpec
  stringCloneEmptySpec stringCloneNonemptySpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)

/-! ## 1. Pure Arithmetic & Framing Helpers -/

private theorem max_malloc_req_lt_pow63 :
    VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ < 2 ^ 63 := by
  dsimp [VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ]
  omega

private theorem getLsbD_63_false_of_lt {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).getLsbD 63 = false := by
  rw [BitVec.getLsbD_ofNat]
  simp [Nat.testBit_lt_two_pow hn]

private theorem getLsbD_63_false_of_toNat_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    x.getLsbD 63 = false := by
  have heq : x = BitVec.ofNat 64 x.toNat := by simp
  rw [heq]
  exact getLsbD_63_false_of_lt hx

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

private theorem rawVecGrowOneU8Cap_bounds (oldCap : Nat) :
    8 ≤ rawVecGrowOneU8Cap oldCap ∧ 2 * oldCap ≤ rawVecGrowOneU8Cap oldCap := by
  dsimp only [rawVecGrowOneU8Cap, Nat.max]
  omega

private theorem rawVecGrowOne24Cap_bounds (oldCap : Nat) :
    4 ≤ rawVecGrowOne24Cap oldCap ∧ 2 * oldCap ≤ rawVecGrowOne24Cap oldCap := by
  dsimp only [rawVecGrowOne24Cap, Nat.max]
  omega

private theorem grow_one_u8_cap_reg {oldCap : Nat} (hmax : rawVecGrowOneU8Cap oldCap < 2 ^ 63) :
    (let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
        BitVec.ofNat 64 oldCap <<< 1
      else (BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     if decide (8#64 < dbl) = true then dbl else BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)) =
      BitVec.ofNat 64 (rawVecGrowOneU8Cap oldCap) := by
  have hb := rawVecGrowOneU8Cap_bounds oldCap
  have hdbl_lt : 2 * oldCap < 2 ^ 64 := by omega
  have hdbl_eq : (BitVec.ofNat 64 oldCap) <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  change (if decide (8#64 < (BitVec.ofNat 64 oldCap <<< 1)) = true
          then BitVec.ofNat 64 oldCap <<< 1 else 8#64) = _
  simp only [decide_eq_true_eq, hdbl_eq]
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv_max_if hdbl_lt (by omega)]
  rfl

private theorem grow_one_24_cap_reg {oldCap : Nat} (hmax : rawVecGrowOne24Cap oldCap < 2 ^ 63) :
    (let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
        BitVec.ofNat 64 oldCap <<< 1
      else (BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     if decide (4#64 < dbl) = true then dbl else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)) =
      BitVec.ofNat 64 (rawVecGrowOne24Cap oldCap) := by
  have hb := rawVecGrowOne24Cap_bounds oldCap
  have hdbl_lt : 2 * oldCap < 2 ^ 64 := by omega
  have hdbl_eq : (BitVec.ofNat 64 oldCap) <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  change (if decide (4#64 < (BitVec.ofNat 64 oldCap <<< 1)) = true
          then BitVec.ofNat 64 oldCap <<< 1 else 4#64) = _
  simp only [decide_eq_true_eq, hdbl_eq]
  rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv_max_if hdbl_lt (by omega)]
  rfl

private theorem sp64_sret_props {sp : BitVec 64} (hsp_al : sp.toNat % 16 = 0)
    (h64 : 64 ≤ sp.toNat) :
    ((sp - 64#64) + 8#64) ≠ 0#64 ∧
    ((sp - 64#64) + 8#64).toNat % 8 = 0 ∧
    ((sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := by
  have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
  have hsub : (sp - 64#64).toNat = sp.toNat - 64 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 64 ≤ sp.toNat; exact h64)]
    rfl
  have hadd : ((sp - 64#64) + 8#64).toNat = (sp.toNat - 64) + 8 := by
    rw [BitVec.toNat_add, hsub]
    change (sp.toNat - 64 + 8) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨fun heq => ?_, by omega, by omega⟩
  have hz : ((sp - 64#64) + 8#64).toNat = 0 := by rw [heq]; rfl
  omega

private theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

private theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hf : R ⊢ ⌜False⌝) : Reaches onExit pc R post :=
  Reaches.mono_pre (Entails.trans hf (false_elim (⌜False⌝ ∗ emp))) (Reaches.pure_left False.elim)

/-! ## 2. The 5 Crate-Local Allocator Shims (`cli_alloc_shim`) -/

theorem rust_no_alloc_shim_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec :=
  rust_no_alloc_shim_sym_ok hpl.sym_rust_no_alloc_shim
    (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))

theorem rust_alloc_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed) :=
  rust_alloc_shim_ok m physAvail slotsAvail
    hpl.sym_rust_alloc hpl.sym_rdl_alloc
    (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    hm (by decide) (by decide) (by decide) hpl.ven_rust_alloc hpl.ven_rdl_alloc

theorem rust_dealloc_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (refund physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBudgetSpec m.Heap m.Block refund physAvail slotsAvail m.freeStackNeed) :=
  rust_dealloc_shim_ok m refund physAvail slotsAvail
    hpl.sym_rust_dealloc hpl.sym_rdl_dealloc
    (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    hm (by decide) (by decide) (by decide) hpl.ven_rust_dealloc hpl.ven_rdl_dealloc

theorem rust_dealloc_block_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (req physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec m.Heap m.Block ptr req physAvail slotsAvail m.freeStackNeed) :=
  rust_dealloc_block_shim_ok m ptr req physAvail slotsAvail
    hpl.sym_rust_dealloc hpl.sym_rdl_dealloc
    (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    hm (by decide) (by decide) (by decide) hpl.ven_rust_dealloc hpl.ven_rdl_dealloc

theorem rust_realloc_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8))
    (oldReq physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block ptr bs oldReq physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) :=
  rust_realloc_shim_ok m ptr bs oldReq physAvail slotsAvail
    hpl.sym_rust_realloc hpl.sym_rdl_realloc
    (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    hm (by decide) (by decide) (by decide) hpl.ven_rust_realloc hpl.ven_rdl_realloc

theorem rust_alloc_zeroed_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq physAvail slotsAvail callocStack : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hcalloc : AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec heap block maxReq physAvail slotsAvail callocStack)) :
    AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail (Nat.max 48 callocStack)) :=
  rust_alloc_zeroed_shim_ok heap block maxReq physAvail slotsAvail callocStack
    hpl.sym_rust_alloc_zeroed hpl.sym_rdl_alloc_zeroed
    (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    (by decide) (by decide) (by decide) hpl.ven_rust_alloc_zeroed hpl.ven_rdl_alloc_zeroed
    hcalloc

/-! ## 3. `alloc_cli` `RawVecInner<u8>::finish_grow` (`finish_growB7Atom`) -/

theorem finish_grow_u8_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr : BitVec 64)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : RuntimePlacement pl)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id)
      ctx
      (finishGrowU8FreshSpec m.Heap m.Block outPtr physAvail slotsAvail allocStackNeed) := by
  have hven_shim := hpl.ven_finish_grow_b7_shim
  have hven_alloc := hpl.ven_finish_grow_b7_alloc
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [finishGrowU8FreshSpec]
  refine reaches_pure_4th
    fun ⟨hx0, hout_nz, hout_al, hout_bnd, hx1, hnew1, hnewMax, hphys, hslots⟩ => ?_
  subst hx0
  have hlt63 : rb.x3.toNat < 2 ^ 63 := Nat.lt_of_le_of_lt hnewMax max_malloc_req_lt_pow63
  have hx3_ofNat : BitVec.ofNat 64 rb.x3.toNat = rb.x3 := by simp
  sym_stack_alloc 32
  sym_steps
  sym_branch hbr_bit63
  · exfalso
    rw [getLsbD_63_false_of_toNat_lt hlt63] at hbr_bit63
    exact Bool.false_ne_true hbr_bit63
  · sym_steps
    sym_branch hbr_old0
    · sym_branch hbr_new0
      · exfalso
        simp only [beq_iff_eq] at hbr_new0
        have hz : rb.x3.toNat = 0 := by rw [hbr_new0]; rfl
        omega
      · sym_call hshim
        sym_steps
        have halign1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
        have hpure_alloc :
            1 ≤ rb.x3.toNat ∧
              rb.x3.toNat ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
              (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
              (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ rb.x3.toNat ∧
              VerifiedLibraries.Mallocng.Pure.mallocPhysCost rb.x3.toNat ≤ physAvail ∧
              VerifiedLibraries.Mallocng.Pure.mallocSlotsCost rb.x3.toNat ≤ slotsAvail := by
          rw [halign1]
          exact ⟨hnew1, hnewMax, by omega, hnew1, hphys, hslots⟩
        sym_call halloc
        sym_branch hbr_nz
        · sym_steps
          sym_stack_free
          rw [hx3_ofNat]
          sym_ret
          sym_pack_post [rb_ret.x0]
        · simp only [bne_eq_false_iff_eq] at hbr_nz
          simp only [hbr_nz, ne_eq, not_true_eq_false, false_and]
          exact reaches_contradict_false (by sep_cancel)
    · exfalso
      simp [hx1] at hbr_old0

theorem finish_grow_u8_realloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hpl : RuntimePlacement pl)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom pl)
    (hrealloc :
      ∀ oldReq : Nat,
        AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
          (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail
            reallocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id)
      ctx
      (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail
        reallocStackNeed) := by
  have hven_realloc := hpl.ven_finish_grow_b7_realloc
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [finishGrowU8ReallocSpec]
  refine reaches_pure_4th
    fun ⟨hx0, hout_nz, hout_al, hout_bnd, hx1_ne, hx2, hold_nz, hbsOld, holdNew,
      hnew1, hnewMax, hphys, hslots⟩ => ?_
  subst hx0 hx2
  have hlt63 : rb.x3.toNat < 2 ^ 63 := Nat.lt_of_le_of_lt hnewMax max_malloc_req_lt_pow63
  have hx3_ofNat : BitVec.ofNat 64 rb.x3.toNat = rb.x3 := by simp
  sym_stack_alloc 32
  sym_steps
  sym_branch hbr_bit63
  · exfalso
    rw [getLsbD_63_false_of_toNat_lt hlt63] at hbr_bit63
    exact Bool.false_ne_true hbr_bit63
  · sym_steps
    sym_branch hbr_old0
    · exfalso
      simp only [beq_iff_eq] at hbr_old0
      exact hx1_ne hbr_old0
    · sym_steps
      have halign1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
      have hpure_realloc :
          rb.x2 ≠ 0#64 ∧
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ rb.x3.toNat ∧
            bs.length ≤ rb.x1.toNat ∧
            rb.x1.toNat ≤ rb.x3.toNat ∧
            1 ≤ rb.x3.toNat ∧
            rb.x3.toNat ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
            VerifiedLibraries.Mallocng.Pure.reallocPhysCost rb.x3.toNat ≤ physAvail ∧
            VerifiedLibraries.Mallocng.Pure.reallocSlotsCost rb.x3.toNat ≤ slotsAvail := by
        rw [halign1]
        exact ⟨hold_nz, by omega, hnew1, hbsOld, holdNew, hnew1, hnewMax, hphys, hslots⟩
      have hcall_realloc := hrealloc rb.x1.toNat
      sym_call hcall_realloc
      sym_branch hbr_nz
      · sym_steps
        sym_stack_free
        rw [hx3_ofNat]
        sym_ret
        sym_pack_post [rb_ret.x0]
      · simp only [bne_eq_false_iff_eq] at hbr_nz
        simp only [hbr_nz, ne_eq, not_true_eq_false, false_and]
        exact reaches_contradict_false (by sep_cancel)

theorem finish_grow_u8_fresh_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id)
      ctx
      (finishGrowU8FreshSpec m.Heap m.Block outPtr physAvail slotsAvail m.mallocStackNeed) :=
  finish_grow_u8_fresh_atom_ok m outPtr physAvail slotsAvail m.mallocStackNeed hpl
    (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    (rust_no_alloc_shim_in_runtime_ctx hpl hctx)
    (rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl hctx hm)

theorem finish_grow_u8_realloc_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id)
      ctx
      (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) :=
  finish_grow_u8_realloc_atom_ok m outPtr oldPtr bs physAvail slotsAvail
    (Nat.max 64 m.reallocStackNeed) hpl
    (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    (fun oldReq => rust_realloc_in_runtime_ctx m oldPtr bs oldReq physAvail slotsAvail hpl hctx hm)

/-! ## 4. `RawVec<u8>::grow_one` (`grow_oneB7Atom`) -/

theorem grow_one_u8_fresh_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr growOneU8Sym) ctx
      (rawVecGrowOneU8FreshSpec m.Heap m.Block selfPtr oldPtr physAvail slotsAvail
        m.mallocStackNeed) := by
  rw [hpl.sym_grow_one_u8]
  have hcode :
      ctx ⊢ CodeAtomLoaded
        rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVechE8grow_oneB7Atom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven := hpl.ven_grow_one_u8_fg
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [rawVecGrowOneU8FreshSpec]
  refine reaches_pure_4th fun ⟨hx0, hself_nz, hself_al, hself_bnd, hphys, hslots⟩ => ?_
  subst hx0
  apply Reaches.assert_pure (φ := 64 ≤ rb.sp.toNat) (by
    have hsb : StackBelow rb.sp (96 + m.mallocStackNeed) ⊢
        ⌜64 ≤ rb.sp.toNat⌝ ∗ StackBelow rb.sp (96 + m.mallocStackNeed) := by
      unfold StackBelow
      refine pure_sepConj_elim_left fun hbnd => ?_
      exact pure_sepConj_intro_left (by omega) (pure_sepConj_intro_left hbnd Entails.rfl)
    sep_rw [hsb]
    sep_frame)
  intro h64'
  have ⟨hsret_nz, hsret_al, hsret_bnd⟩ := sp64_sret_props hsp h64'
  have hfg := finish_grow_u8_fresh_in_runtime_ctx m ((rb.sp - 64#64) + 8#64)
    physAvail slotsAvail hpl hctx hm
  sym_stack_alloc 64
  sym_steps
  norm_regs
  have hmax8 : 8 ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ := by
    dsimp [VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ]; omega
  sym_call hfg
  sym_open_inv as ⟨newPtr⟩
  sym_steps
  sym_stack_free
  sym_ret
  sym_pack_post [newPtr]

theorem grow_one_u8_realloc_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr growOneU8Sym) ctx
      (rawVecGrowOneU8ReallocSpec m.Heap m.Block selfPtr oldPtr oldCap bs physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) := by
  rw [hpl.sym_grow_one_u8]
  have hcode :
      ctx ⊢ CodeAtomLoaded
        rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVechE8grow_oneB7Atom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven := hpl.ven_grow_one_u8_fg
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [rawVecGrowOneU8ReallocSpec]
  refine reaches_pure_4th
    fun ⟨hx0, hself_nz, hself_al, hself_bnd, hold_pos, hold_nz, hbsOld,
      hnewMax, hphys, hslots⟩ => ?_
  subst hx0
  apply Reaches.assert_pure (φ := 64 ≤ rb.sp.toNat) (by
    have hsb : StackBelow rb.sp (96 + Nat.max 64 m.reallocStackNeed) ⊢
        ⌜64 ≤ rb.sp.toNat⌝ ∗ StackBelow rb.sp (96 + Nat.max 64 m.reallocStackNeed) := by
      unfold StackBelow
      refine pure_sepConj_elim_left fun hbnd => ?_
      exact pure_sepConj_intro_left (by omega) (pure_sepConj_intro_left hbnd Entails.rfl)
    sep_rw [hsb]
    sep_frame)
  intro h64'
  have ⟨hsret_nz, hsret_al, hsret_bnd⟩ := sp64_sret_props hsp h64'
  have hb := rawVecGrowOneU8Cap_bounds oldCap
  have hnew_lt63 : rawVecGrowOneU8Cap oldCap < 2 ^ 63 :=
    Nat.lt_of_le_of_lt hnewMax max_malloc_req_lt_pow63
  have hold_lt64 : oldCap < 2 ^ 64 := by omega
  have hold_toNat : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt64]
  have hnew_toNat : (BitVec.ofNat 64 (rawVecGrowOneU8Cap oldCap)).toNat =
      rawVecGrowOneU8Cap oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hold_ne0 : BitVec.ofNat 64 oldCap ≠ 0#64 := by
    intro hz
    have h0 : (BitVec.ofNat 64 oldCap).toNat = 0 := by rw [hz]; rfl
    rw [hold_toNat] at h0
    omega
  have hfg := finish_grow_u8_realloc_in_runtime_ctx m ((rb.sp - 64#64) + 8#64)
    oldPtr bs physAvail slotsAvail hpl hctx hm
  have hreg_cap := grow_one_u8_cap_reg hnew_lt63
  sym_stack_alloc 64
  sym_steps
  rw [hreg_cap]
  have hpure_fg :
      ((rb.sp - 64#64) + 8#64) = (rb.sp - 64#64) + 8#64 ∧
      ((rb.sp - 64#64) + 8#64) ≠ 0#64 ∧
      ((rb.sp - 64#64) + 8#64).toNat % 8 = 0 ∧
      ((rb.sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 ∧
      BitVec.ofNat 64 oldCap ≠ 0#64 ∧
      oldPtr = oldPtr ∧
      oldPtr ≠ 0#64 ∧
      bs.length ≤ (BitVec.ofNat 64 oldCap).toNat ∧
      (BitVec.ofNat 64 oldCap).toNat ≤ (BitVec.ofNat 64 (rawVecGrowOneU8Cap oldCap)).toNat ∧
      1 ≤ (BitVec.ofNat 64 (rawVecGrowOneU8Cap oldCap)).toNat ∧
      (BitVec.ofNat 64 (rawVecGrowOneU8Cap oldCap)).toNat ≤
        VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
      VerifiedLibraries.Mallocng.Pure.reallocPhysCost
        (BitVec.ofNat 64 (rawVecGrowOneU8Cap oldCap)).toNat ≤ physAvail ∧
      VerifiedLibraries.Mallocng.Pure.reallocSlotsCost
        (BitVec.ofNat 64 (rawVecGrowOneU8Cap oldCap)).toNat ≤ slotsAvail := by
    rw [hold_toNat, hnew_toNat]
    exact ⟨rfl, hsret_nz, hsret_al, hsret_bnd, hold_ne0, rfl, hold_nz,
      hbsOld, by omega, by omega, hnewMax, hphys, hslots⟩
  sep_rw [Entails.of_eq (show m.Block oldPtr oldCap =
      m.Block oldPtr (BitVec.ofNat 64 oldCap).toNat by rw [hold_toNat])]
  sep_rw [Entails.of_eq (show ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) =
      ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length)
        ((BitVec.ofNat 64 oldCap).toNat - bs.length) by rw [hold_toNat])]
  sym_call hfg
  sym_open_inv as ⟨newPtr⟩
  sym_steps
  sym_stack_free
  rw [hold_toNat, hnew_toNat] at *
  sym_ret
  sym_pack_post [newPtr]

/-! ## 5. `RawVec<Vec<u8>>::grow_one` & `RawVec<String>::grow_one` (`std_cli:8`) -/

theorem grow_one_24_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3stdAtom.id)
      ctx
      (rawVecGrowOne24FreshSpec m.Heap m.Block selfPtr oldPtr physAvail slotsAvail
        m.mallocStackNeed) := by
  have hcode :
      ctx ⊢ CodeAtomLoaded
        rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3stdAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven := hpl.ven_grow_one_std_fg
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [rawVecGrowOne24FreshSpec]
  refine reaches_pure_4th fun ⟨hx0, hself_nz, hself_al, hself_bnd, hphys, hslots⟩ => ?_
  subst hx0
  apply Reaches.assert_pure (φ := 64 ≤ rb.sp.toNat) (by
    have hsb : StackBelow rb.sp (112 + m.mallocStackNeed) ⊢
        ⌜64 ≤ rb.sp.toNat⌝ ∗ StackBelow rb.sp (112 + m.mallocStackNeed) := by
      unfold StackBelow
      refine pure_sepConj_elim_left fun hbnd => ?_
      exact pure_sepConj_intro_left (by omega) (pure_sepConj_intro_left hbnd Entails.rfl)
    sep_rw [hsb]
    sep_frame)
  intro h64'
  have ⟨_, _, hsret_bnd⟩ := sp64_sret_props hsp h64'
  have hfg0 := finish_grow_fresh_atom_ok m ((rb.sp - 64#64) + 8#64)
    physAvail slotsAvail m.mallocStackNeed
    (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    hpl.ven_finish_grow_std_shim
    hpl.ven_finish_grow_std_alloc
    (rust_no_alloc_shim_in_runtime_ctx hpl hctx)
    (rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl hctx hm)
  rw [← hpl.alias_finish_grow_std] at hfg0
  sym_stack_alloc 64
  sym_steps
  norm_regs
  have hmax96 : 96 ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ := by
    dsimp [VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ]; omega
  have hw54 :
      (BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)).toNat *
        (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)).toNat = 96 := rfl
  have hw4 : (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat = 8 := rfl
  have hpure_fg :
      ((rb.sp - 64#64) + 8#64) = (rb.sp - 64#64) + 8#64 ∧
      ((rb.sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 ∧
      (0#64 : BitVec 64) = 0#64 ∧
      1 ≤ (BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)).toNat *
            (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)).toNat ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)).toNat *
        (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)).toNat ≤
        VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤
        (BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)).toNat *
          (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)).toNat ∧
      VerifiedLibraries.Mallocng.Pure.mallocPhysCost
        ((BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)).toNat *
          (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)).toNat) ≤ physAvail ∧
      VerifiedLibraries.Mallocng.Pure.mallocSlotsCost
        ((BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)).toNat *
          (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)).toNat) ≤ slotsAvail := by
    rw [hw54, hw4]
    exact ⟨rfl, hsret_bnd, rfl, by omega, hmax96, by omega, by omega, hphys, hslots⟩
  sym_call hfg0
  sym_steps
  sym_stack_free
  rw [hw54] at *
  sym_ret
  sym_pack_post [rb_ret.x0]
  exact hpure.1

theorem grow_one_24_realloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3stdAtom.id)
      ctx
      (rawVecGrowOne24ReallocSpec m.Heap m.Block selfPtr oldPtr oldCap bs physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) := by
  have hcode :
      ctx ⊢ CodeAtomLoaded
        rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3stdAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven := hpl.ven_grow_one_std_fg
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [rawVecGrowOne24ReallocSpec]
  refine reaches_pure_4th
    fun ⟨hx0, hself_nz, hself_al, hself_bnd, hold_pos, hold_nz, hbsOld,
      hnewMax, hphys, hslots⟩ => ?_
  subst hx0
  apply Reaches.assert_pure (φ := 64 ≤ rb.sp.toNat) (by
    have hsb : StackBelow rb.sp (112 + Nat.max 64 m.reallocStackNeed) ⊢
        ⌜64 ≤ rb.sp.toNat⌝ ∗ StackBelow rb.sp (112 + Nat.max 64 m.reallocStackNeed) := by
      unfold StackBelow
      refine pure_sepConj_elim_left fun hbnd => ?_
      exact pure_sepConj_intro_left (by omega) (pure_sepConj_intro_left hbnd Entails.rfl)
    sep_rw [hsb]
    sep_frame)
  intro h64'
  have ⟨_, _, hsret_bnd⟩ := sp64_sret_props hsp h64'
  have hb := rawVecGrowOne24Cap_bounds oldCap
  have hreq_lt63 : 24 * rawVecGrowOne24Cap oldCap < 2 ^ 63 :=
    Nat.lt_of_le_of_lt hnewMax max_malloc_req_lt_pow63
  have hnew_lt63 : rawVecGrowOne24Cap oldCap < 2 ^ 63 := by omega
  have hold_lt64 : oldCap < 2 ^ 64 := by omega
  have hold_toNat : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt64]
  have hnew_toNat : (BitVec.ofNat 64 (rawVecGrowOne24Cap oldCap)).toNat =
      rawVecGrowOne24Cap oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hold_ne0 : BitVec.ofNat 64 oldCap ≠ 0#64 := by
    intro hz
    have h0 : (BitVec.ofNat 64 oldCap).toNat = 0 := by rw [hz]; rfl
    rw [hold_toNat] at h0
    omega
  have hfg0 := finish_grow_realloc_atom_ok m ((rb.sp - 64#64) + 8#64) oldPtr bs
    physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)
    (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    hpl.ven_finish_grow_std_realloc
    (fun oldReq => rust_realloc_in_runtime_ctx m oldPtr bs oldReq physAvail slotsAvail hpl hctx hm)
  rw [← hpl.alias_finish_grow_std] at hfg0
  have hreg_cap := grow_one_24_cap_reg hnew_lt63
  sym_stack_alloc 64
  sym_steps
  rw [hreg_cap]
  have hw4 : (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat = 8 := rfl
  have hw5 : (BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)).toNat = 24 := rfl
  have hpure_fg :
      ((rb.sp - 64#64) + 8#64) = (rb.sp - 64#64) + 8#64 ∧
      ((rb.sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 ∧
      BitVec.ofNat 64 oldCap ≠ 0#64 ∧
      oldPtr = oldPtr ∧
      oldPtr ≠ 0#64 ∧
      bs.length ≤
        (BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)).toNat *
          (BitVec.ofNat 64 oldCap).toNat ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)).toNat *
        (BitVec.ofNat 64 oldCap).toNat ≤
        (BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)).toNat *
          (BitVec.ofNat 64 (rawVecGrowOne24Cap oldCap)).toNat ∧
      1 ≤
        (BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)).toNat *
          (BitVec.ofNat 64 (rawVecGrowOne24Cap oldCap)).toNat ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)).toNat *
        (BitVec.ofNat 64 (rawVecGrowOne24Cap oldCap)).toNat ≤
        VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤
        (BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)).toNat *
          (BitVec.ofNat 64 (rawVecGrowOne24Cap oldCap)).toNat ∧
      VerifiedLibraries.Mallocng.Pure.reallocPhysCost
        ((BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)).toNat *
          (BitVec.ofNat 64 (rawVecGrowOne24Cap oldCap)).toNat) ≤ physAvail ∧
      VerifiedLibraries.Mallocng.Pure.reallocSlotsCost
        ((BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)).toNat *
          (BitVec.ofNat 64 (rawVecGrowOne24Cap oldCap)).toNat) ≤ slotsAvail := by
    rw [hw4, hw5, hold_toNat, hnew_toNat]
    exact ⟨rfl, hsret_bnd, hold_ne0, rfl, hold_nz, hbsOld, by omega, by omega,
      hnewMax, by omega, by omega, hphys, hslots⟩
  (conv => arg 3; rw [show 24 * oldCap = (BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)).toNat *
      (BitVec.ofNat 64 oldCap).toNat by rw [hw5, hold_toNat]])
  sym_call hfg0
  sym_steps
  sym_stack_free
  rw [hw5, hold_toNat, hnew_toNat] at *
  sym_ret
  sym_pack_post [rb_ret.x0]

theorem grow_one_vec_u8_fresh_in_runtime_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr growOneVecU8Sym) ctx
      (rawVecGrowOne24FreshSpec m.Heap m.Block selfPtr oldPtr physAvail slotsAvail
        m.mallocStackNeed) := by
  rw [hpl.sym_grow_one_vec_u8]
  exact grow_one_24_fresh_atom_ok m selfPtr oldPtr physAvail slotsAvail hpl hctx hm

theorem grow_one_vec_u8_realloc_in_runtime_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr growOneVecU8Sym) ctx
      (rawVecGrowOne24ReallocSpec m.Heap m.Block selfPtr oldPtr oldCap bs physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) := by
  rw [hpl.sym_grow_one_vec_u8]
  exact grow_one_24_realloc_atom_ok m selfPtr oldPtr oldCap bs physAvail slotsAvail hpl hctx hm

theorem grow_one_string_fresh_in_runtime_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr growOneStringSym) ctx
      (rawVecGrowOne24FreshSpec m.Heap m.Block selfPtr oldPtr physAvail slotsAvail
        m.mallocStackNeed) := by
  rw [hpl.sym_grow_one_string]
  exact grow_one_24_fresh_atom_ok m selfPtr oldPtr physAvail slotsAvail hpl hctx hm

theorem grow_one_string_realloc_in_runtime_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr growOneStringSym) ctx
      (rawVecGrowOne24ReallocSpec m.Heap m.Block selfPtr oldPtr oldCap bs physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) := by
  rw [hpl.sym_grow_one_string]
  exact grow_one_24_realloc_atom_ok m selfPtr oldPtr oldCap bs physAvail slotsAvail hpl hctx hm

/-! ## 6. `<String as Clone>::clone` (`alloc_cli:9`) -/

@[local simp]
private theorem readSlice_zero_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold AtomSep.Pure.readSlice leBytes64
  rfl

@[local simp]
private theorem readSlice_zero_leBytes64_pair_append (a b : BitVec 64) (rest : List (BitVec 8)) :
    AtomSep.Pure.readSlice (leBytes64 a ++ (leBytes64 b ++ rest)) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold AtomSep.Pure.readSlice leBytes64
  rfl

private theorem ptsTo_leBytes64_pair (addr a b : BitVec 64) :
    ptsTo addr .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) := by
  have hlen : (leBytes64 a).length = 8 := rfl
  have hbnd : (leBytes64 a).length + (leBytes64 b).length ≤ 2 ^ 64 := by
    have h2 : (leBytes64 b).length = 8 := rfl
    omega
  rw [AtomSep.ptsTo_append hbnd, hlen]
  rfl

theorem string_clone_empty_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (srcPtr sretPtr : BitVec 64) (dqHdr : Dfrac)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr stringCloneSym) ctx
      (stringCloneEmptySpec srcPtr sretPtr dqHdr) := by
  rw [hpl.sym_string_clone]
  have hcode :
      ctx ⊢ CodeAtomLoaded
        rNvXs4_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [stringCloneEmptySpec]
  refine reaches_pure_4th
    fun ⟨hx0, hx8, hsrc_nz, hsrc_al, hsrc_bnd, hsret_nz, hsret_al, hsret_bnd⟩ => ?_
  subst hx0 hx8
  sym_stack_alloc 48
  sym_steps 13
  norm_regs
  sym_stack_free
  sym_ret

theorem string_clone_nonempty_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (srcPtr srcBufPtr sretPtr : BitVec 64)
    (dqHdr dqBuf : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr stringCloneSym) ctx
      (stringCloneNonemptySpec m.Heap m.Block srcPtr srcBufPtr sretPtr dqHdr dqBuf bs
        physAvail slotsAvail m.mallocStackNeed) := by
  rw [hpl.sym_string_clone]
  have hcode :
      ctx ⊢ CodeAtomLoaded
        rNvXs4_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven_shim := hpl.ven_string_clone_shim
  have hven_alloc := hpl.ven_string_clone_alloc
  have hven_memcpy := hpl.ven_string_clone_memcpy
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl hctx
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl hctx hm
  have hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqBuf bs) :=
    AbiCallOk.mono_ctx (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
      (memcpy_uninit_sym_ok dqBuf bs hpl.sym_memcpy)
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [stringCloneNonemptySpec]
  refine reaches_pure_4th
    fun ⟨hx0, hx8, hsrc_nz, hsrc_al, hsrc_bnd, hsret_nz, hsret_al, hsret_bnd,
      hbuf_nz, hbuf_bnd, hn1, hnMax, hphys, hslots⟩ => ?_
  subst hx0 hx8
  have hn_lt64 : bs.length < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hnMax max_malloc_req_lt_pow63) (by omega)
  have hn_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt64]
  have hn_ne0 : BitVec.ofNat 64 bs.length ≠ 0#64 := by
    intro hz
    have h0 : (BitVec.ofNat 64 bs.length).toNat = 0 := by rw [hz]; rfl
    rw [hn_toNat] at h0
    omega
  sym_stack_alloc 48
  sym_steps
  sym_branch hbr_len0
  · exfalso
    simp only [beq_iff_eq] at hbr_len0
    exact hn_ne0 hbr_len0
  · sym_steps
    sym_call hshim
    sym_steps
    have halign1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
    have hpure_alloc :
        1 ≤ (BitVec.ofNat 64 bs.length).toNat ∧
          (BitVec.ofNat 64 bs.length).toNat ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤
            (BitVec.ofNat 64 bs.length).toNat ∧
          VerifiedLibraries.Mallocng.Pure.mallocPhysCost (BitVec.ofNat 64 bs.length).toNat ≤
            physAvail ∧
          VerifiedLibraries.Mallocng.Pure.mallocSlotsCost (BitVec.ofNat 64 bs.length).toNat ≤
            slotsAvail := by
      rw [hn_toNat, halign1]
      exact ⟨hn1, hnMax, by omega, hn1, hphys, hslots⟩
    sym_call halloc
    sym_branch hbr_oom
    · simp only [beq_iff_eq] at hbr_oom
      simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
      exact reaches_contradict_false (by sep_cancel)
    · sym_steps
      rw [hn_toNat]
      let allocPtr := rb_ret.x0
      apply Reaches.assert_pure
        (φ := rb_ret.x0 ≠ 0#64 ∧
          rb_ret.x0.toNat % 16 = 0 ∧
          rb_ret.x0.toNat + bs.length ≤ USER_VA_LIMIT ∧
          rb_ret.x0.toNat + bs.length ≤ 2 ^ 64)
        (by sep_frame)
      rintro ⟨hnew_nz, hnew_al, hnew_va, hnew_bnd⟩
      have hpure_memcpy :
          bs.length = (BitVec.ofNat 64 bs.length).toNat ∧
            rb_ret.x0.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 ∧
            srcBufPtr.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by
        rw [hn_toNat]
        exact ⟨rfl, hnew_bnd, hbuf_bnd⟩
      sym_call hmemcpy
      sym_steps 5
      norm_regs
      sym_stack_free
      sym_ret
      sym_pack_post [allocPtr]
      dsimp only [allocPtr]
      rw [ptsTo_leBytes64_pair]
      sep_frame

end LibsignalBinary.Proofs.Runtime.AllocShims
