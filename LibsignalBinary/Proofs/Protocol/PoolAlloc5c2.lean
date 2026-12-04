/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims

/-!
# Pooled `RawVecInner::finish_grow` & `do_reserve_and_handle` (`Protocol.PoolAlloc5c2`)

Part of [LibsignalBinary](../../../README.md).

Proves `.gib2` pooled contracts on `DeserHeap0` for `protoFinishGrowAtom` / `stdFinishGrowAtom`
and `protoDoReserveAtom` (`u8` elements).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc5c2

open Arm64 (BitfieldOp USER_VA_LIMIT leBytes64)
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails GName AbiSpec AbiCallOk Reaches
  bupd_mono emp ptsTo ptsTo_append ptsToU64 ptsToUninit regsOwn sepExists_intro
  false_elim)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (MallocngPlacement MallocngBlock mkMallocngIfaceGib2)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rustNoAllocShimSpec_frameX16
  rustNoAllocShimSpec_frameX30 rawVecGrowCapGen
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.AllocGrow (protoFinishGrowAtom protoDoReserveAtom)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (rust_alloc_deserHeap0_sym_ok
  rust_realloc_deserHeap0_sym_ok)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30

abbrev stdFinishGrowAtom :=
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom

theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D : SepProp} {φ : Prop} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A ∗ B ∗ C ∗ D) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ D)) post :=
  Reaches.mono_pre (P' := ⌜φ⌝ ∗ (A ∗ B ∗ C ∗ D)) (by sep_perm) (Reaches.pure_left h)

theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp} (h : P ⊢ ⌜False⌝) : Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans h (false_elim (⌜False⌝ ∗ emp))) (Reaches.pure_left False.elim)

theorem sp64_sret_props {sp : BitVec 64} (hsp : sp.toNat % 16 = 0) (h64 : 64 ≤ sp.toNat) :
    (sp - 64#64) + 8#64 ≠ 0#64 ∧
    ((sp - 64#64) + 8#64).toNat % 8 = 0 ∧
    ((sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := by
  have hlt := sp.isLt
  have hsub : (sp - 64#64).toNat = sp.toNat - 64 := BitVec.toNat_sub_of_le (BitVec.le_def.mpr h64)
  have hadd : ((sp - 64#64) + 8#64).toNat = sp.toNat - 56 := by
    rw [BitVec.toNat_add, hsub]; change (sp.toNat - 64 + 8) % 2 ^ 64 = sp.toNat - 56
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨?_, by omega, by omega⟩
  intro hz; have h0 : ((sp - 64#64) + 8#64).toNat = 0 := by rw [hz]; rfl
  omega

theorem ptsToU64_pair_eq (p w0 w1 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1) =
      ptsTo p .full (leBytes64 w0 ++ leBytes64 w1) := by
  have happ := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0) (bs2 := leBytes64 w1)
    (by simp)
  simpa [ptsToU64] using happ.symm

private theorem umulh_eq_zero_of_le_1g {a b : BitVec 64} (h : a.toNat * b.toNat ≤ 2 ^ 30) :
    (((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  have ha : (a.zeroExtend 128).toNat = a.toNat := by have := a.isLt; simp; omega
  have hb : (b.zeroExtend 128).toNat = b.toNat := by have := b.isLt; simp; omega
  have hprod : (a.zeroExtend 128 * b.zeroExtend 128).toNat = a.toNat * b.toNat := by
    rw [BitVec.toNat_mul, ha, hb, Nat.mod_eq_of_lt (by omega)]
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hprod]; omega

private theorem mul_toNat_of_le_1g {a b : BitVec 64} (h : a.toNat * b.toNat ≤ 2 ^ 30) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]

private theorem not_isize_max_sub_align_lt {sz align : BitVec 64}
    (hsz : sz.toNat ≤ 2 ^ 30) (ha : align.toNat ≤ 16) :
    ¬ (0x8000000000000000#64 - align < sz) := by
  rw [BitVec.lt_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change align.toNat ≤ 2 ^ 63; omega)]
  change ¬ (2 ^ 63 - align.toNat < sz.toNat); omega

theorem bv_max_if {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if BitVec.ofNat 64 b < BitVec.ofNat 64 a then BitVec.ofNat 64 a else BitVec.ofNat 64 b) =
      BitVec.ofNat 64 (Nat.max a b) := by
  have hlt_iff : (BitVec.ofNat 64 b < BitVec.ofNat 64 a) ↔ b < a := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt ha]
  split
  · next h => exact congrArg (BitVec.ofNat 64) (by have := hlt_iff.mp h; unfold Nat.max; omega)
  · next h =>
    have hnlt : ¬ b < a := fun hba => h (hlt_iff.mpr hba)
    exact congrArg (BitVec.ofNat 64) (by unfold Nat.max; omega)

/-! ## 1. Pooled `RawVecInner::finish_grow` (`protoFinishGrowAtom` & `stdFinishGrowAtom`) -/

@[expose] def finishGrowPoolFreshSpec (γ : GName) (pl : LinkPlacement) (outPtr : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor newReq remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 48 + 4880
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = 0#64 ∧
      rb.x5.toNat * rb.x3.toNat = newReq ∧ 1 ≤ newReq ∧ newReq ≤ 2 ^ 30 ∧
      (rb.x4 = 1#64 ∨ rb.x4 = 8#64) ∧ rb.x4.toNat ≤ newReq ∧
      poolAllocPhys newReq ≤ remPhys ∧ poolAllocSlots6400 newReq ≤ remSlots6400⌝ ∗
    ptsToUninit outPtr 24 ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 outPtr .full 0#64 ∗
      ptsToU64 (outPtr + 8#64) .full newPtr ∗
      ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
      ptsToUninit newPtr newReq ∗ MallocngBlock γ newPtr newReq ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys newReq) (remSlots6400 - poolAllocSlots6400 newReq)

@[simp] theorem finishGrowPoolFreshSpec_frameX16 (γ : GName) (pl : LinkPlacement)
    (outPtr : BitVec 64) (gid0 ma0 m0 paFloor saFloor newReq remPhys remSlots6400 : Nat) :
    (finishGrowPoolFreshSpec γ pl outPtr gid0 ma0 m0 paFloor saFloor newReq
      remPhys remSlots6400).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem finishGrowPoolFreshSpec_frameX30 (γ : GName) (pl : LinkPlacement)
    (outPtr : BitVec 64) (gid0 ma0 m0 paFloor saFloor newReq remPhys remSlots6400 : Nat) :
    (finishGrowPoolFreshSpec γ pl outPtr gid0 ma0 m0 paFloor saFloor newReq
      remPhys remSlots6400).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def finishGrowPoolReallocSpec (γ : GName) (pl : LinkPlacement)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 48 + 4960
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 ≠ 0#64 ∧ rb.x2 = oldPtr ∧ oldPtr ≠ 0#64 ∧
      rb.x5.toNat * rb.x1.toNat = oldReq ∧ rb.x5.toNat * rb.x3.toNat = newReq ∧
      bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧ 1 ≤ newReq ∧ newReq ≤ 2 ^ 30 ∧
      (rb.x4 = 1#64 ∨ rb.x4 = 8#64) ∧ rb.x4.toNat ≤ newReq ∧
      poolAllocPhys newReq ≤ remPhys ∧ poolAllocSlots6400 newReq ≤ remSlots6400⌝ ∗
    ptsToUninit outPtr 24 ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    MallocngBlock γ oldPtr oldReq ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 outPtr .full 0#64 ∗
      ptsToU64 (outPtr + 8#64) .full newPtr ∗
      ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      MallocngBlock γ newPtr newReq ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys newReq) (remSlots6400 - poolAllocSlots6400 newReq)

@[simp] theorem finishGrowPoolReallocSpec_frameX16 (γ : GName) (pl : LinkPlacement)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat) :
    (finishGrowPoolReallocSpec γ pl outPtr oldPtr bs gid0 ma0 m0 paFloor saFloor oldReq newReq
      remPhys remSlots6400).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem finishGrowPoolReallocSpec_frameX30 (γ : GName) (pl : LinkPlacement)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat) :
    (finishGrowPoolReallocSpec γ pl outPtr oldPtr bs gid0 ma0 m0 paFloor saFloor oldReq newReq
      remPhys remSlots6400).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

set_option hygiene false in
local macro "prove_fg_pool_fresh" : tactic => `(tactic| {
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hplR hrt
  have halloc := rust_alloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplR hrt hm gid0 ma0 m0 paFloor saFloor newReq remPhys remSlots6400
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [finishGrowPoolFreshSpec]
  refine reaches_pure_4th fun ⟨hx0, hout24, hx1, hmul, hn1, hn1g, hal4, halNew, hpa, hsa⟩ => ?_
  subst hx0
  have humulh : (((rb.x5.zeroExtend 128 * rb.x3.zeroExtend 128) >>> 64).truncate 64) = 0#64 :=
    umulh_eq_zero_of_le_1g (hmul ▸ hn1g)
  have hmul_tn : (rb.x5 * rb.x3).toNat = newReq := (mul_toNat_of_le_1g (hmul ▸ hn1g)).trans hmul
  have hmul_bv : rb.x5 * rb.x3 = BitVec.ofNat 64 newReq := by
    apply BitVec.eq_of_toNat_eq; rw [hmul_tn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hal16 : rb.x4.toNat ≤ 16 := by rcases hal4 with hx4 | hx4 <;> rw [hx4] <;> decide
  sym_stack_alloc 48; sym_steps
  sym_branch hbr_umulh
  · exfalso; rw [humulh] at hbr_umulh; simp at hbr_umulh
  · sym_steps; sym_branch hbr_isize
    · exfalso; simp only [decide_eq_true_eq] at hbr_isize
      exact not_isize_max_sub_align_lt (hmul_tn ▸ hn1g) hal16 hbr_isize
    · sym_branch hbr_old0
      · sym_branch hbr_new0
        · exfalso; simp only [beq_iff_eq] at hbr_new0
          have hz : (rb.x5 * rb.x3).toNat = 0 := by rw [hbr_new0]; rfl
          omega
        · sym_call hshim; sym_steps
          sym_call halloc
          sym_branch hbr_nz
          · sym_steps; sym_stack_free; rw [hmul_bv]; sym_ret
            refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb_ret.x0)); sep_frame
          · simp only [bne_eq_false_iff_eq] at hbr_nz
            simp only [hbr_nz, ne_eq, not_true_eq_false, false_and]
            exact reaches_contradict_false (by sep_cancel)
      · exfalso; simp [hx1] at hbr_old0 })

set_option hygiene false in
local macro "prove_fg_pool_realloc" : tactic => `(tactic| {
  have hrealloc := rust_realloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplR hrt hm oldPtr bs gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [finishGrowPoolReallocSpec]
  refine reaches_pure_4th fun ⟨hx0, hout24, hx1_ne, hx2, hold_nz, hmOld, hmNew,
    hbsOld, holdNew, hn1, hn1g, hal4, halNew, hpa, hsa⟩ => ?_
  subst hx0 hx2
  have humulh : (((rb.x5.zeroExtend 128 * rb.x3.zeroExtend 128) >>> 64).truncate 64) = 0#64 :=
    umulh_eq_zero_of_le_1g (hmNew ▸ hn1g)
  have hmul_tn : (rb.x5 * rb.x3).toNat = newReq := (mul_toNat_of_le_1g (hmNew ▸ hn1g)).trans hmNew
  have hold_tn : (rb.x5 * rb.x1).toNat = oldReq :=
    (mul_toNat_of_le_1g (by omega : rb.x5.toNat * rb.x1.toNat ≤ 2 ^ 30)).trans hmOld
  have hmul_bv : rb.x5 * rb.x3 = BitVec.ofNat 64 newReq := by
    apply BitVec.eq_of_toNat_eq; rw [hmul_tn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hal16 : rb.x4.toNat ≤ 16 := by rcases hal4 with hx4 | hx4 <;> rw [hx4] <;> decide
  sym_stack_alloc 48; sym_steps
  sym_branch hbr_umulh
  · exfalso; rw [humulh] at hbr_umulh; simp at hbr_umulh
  · sym_steps; sym_branch hbr_isize
    · exfalso; simp only [decide_eq_true_eq] at hbr_isize
      exact not_isize_max_sub_align_lt (hmul_tn ▸ hn1g) hal16 hbr_isize
    · sym_branch hbr_old0
      · exfalso; simp only [beq_iff_eq] at hbr_old0; exact hx1_ne hbr_old0
      · sym_steps
        sym_call hrealloc
        sym_branch hbr_nz
        · sym_steps; sym_stack_free; rw [hmul_bv]; sym_ret
          refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb_ret.x0)); sep_frame
        · simp only [bne_eq_false_iff_eq] at hbr_nz
          simp only [hbr_nz, ne_eq, not_true_eq_false, false_and]
          exact reaches_contradict_false (by sep_cancel) })

theorem proto_finish_grow_pool_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (outPtr : BitVec 64) (gid0 ma0 m0 paFloor saFloor newReq remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    AbiCallOk onExit (pl.atomAddr protoFinishGrowAtom.id) ctx
      (finishGrowPoolFreshSpec γ pl outPtr gid0 ma0 m0 paFloor saFloor newReq
        remPhys remSlots6400) := by
  have hplR := hpl.runtime
  have hcode : ctx ⊢ CodeAtomLoaded protoFinishGrowAtom pl :=
    Entails.trans halloc_ctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  have hven_shim := hpl.no_veneers protoFinishGrowAtom.id 0x68
  have hven_alloc := hpl.no_veneers protoFinishGrowAtom.id 0x74
  prove_fg_pool_fresh

theorem std_finish_grow_pool_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (outPtr : BitVec 64) (gid0 ma0 m0 paFloor saFloor newReq remPhys remSlots6400 : Nat)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    AbiCallOk onExit (pl.atomAddr stdFinishGrowAtom.id) ctx
      (finishGrowPoolFreshSpec γ pl outPtr gid0 ma0 m0 paFloor saFloor newReq
        remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded stdFinishGrowAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven_shim := hplR.ven_finish_grow_std_shim
  have hven_alloc := hplR.ven_finish_grow_std_alloc
  prove_fg_pool_fresh

theorem proto_finish_grow_pool_realloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    AbiCallOk onExit (pl.atomAddr protoFinishGrowAtom.id) ctx
      (finishGrowPoolReallocSpec γ pl outPtr oldPtr bs gid0 ma0 m0 paFloor saFloor oldReq newReq
        remPhys remSlots6400) := by
  have hplR := hpl.runtime
  have hcode : ctx ⊢ CodeAtomLoaded protoFinishGrowAtom pl :=
    Entails.trans halloc_ctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  have hven_realloc := hpl.no_veneers protoFinishGrowAtom.id 0x58
  prove_fg_pool_realloc

theorem std_finish_grow_pool_realloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    AbiCallOk onExit (pl.atomAddr stdFinishGrowAtom.id) ctx
      (finishGrowPoolReallocSpec γ pl outPtr oldPtr bs gid0 ma0 m0 paFloor saFloor oldReq newReq
        remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded stdFinishGrowAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven_realloc := hplR.ven_finish_grow_std_realloc
  prove_fg_pool_realloc

/-! ## 2. Pooled `do_reserve_and_handle` (`protoDoReserveAtom`, `u8` Elements) -/

private theorem grow_cap_u8_fresh_reg {x1 x2 : BitVec 64}
    (hsum : x1.toNat + x2.toNat ≤ 2 ^ 30) :
    (let minCap := if (1#64 == 1#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)
       else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)
     let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then 0#64
       else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     let m1 := if decide (dbl < x2 + x1) = true then x2 + x1 else dbl
     if decide (minCap < m1) = true then m1 else minCap) =
      BitVec.ofNat 64 (rawVecGrowCapGen 1 0 (x1.toNat + x2.toNat)) := by
  have hadd : x2 + x1 = BitVec.ofNat 64 (x1.toNat + x2.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have h1eq : (1#64 == 1#64) = true := rfl
  have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true := rfl
  have hm8 : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = BitVec.ofNat 64 8 := rfl
  have hz0 : (0#64 : BitVec 64) = BitVec.ofNat 64 0 := rfl
  dsimp only; rw [h1eq, hubfm]
  simp only [↓reduceIte, decide_eq_true_eq, hadd, hm8]
  rw [hz0, bv_max_if (by omega) (by decide), bv_max_if (Nat.max_lt.mpr ⟨by omega, by decide⟩) (by decide)]
  rfl

private theorem grow_cap_u8_grow_reg {oldCap : Nat} {x1 x2 : BitVec 64}
    (hcap : 2 * oldCap ≤ 2 ^ 30) (hsum : x1.toNat + x2.toNat ≤ 2 ^ 30) :
    (let minCap := if (1#64 == 1#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)
       else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)
     let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
         BitVec.ofNat 64 oldCap <<< 1
       else (BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     let m1 := if decide (dbl < x2 + x1) = true then x2 + x1 else dbl
     if decide (minCap < m1) = true then m1 else minCap) =
      BitVec.ofNat 64 (rawVecGrowCapGen 1 oldCap (x1.toNat + x2.toNat)) := by
  have hadd : x2 + x1 = BitVec.ofNat 64 (x1.toNat + x2.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hdbl : BitVec.ofNat 64 oldCap <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have h1eq : (1#64 == 1#64) = true := rfl
  have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true := rfl
  have hm8 : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = BitVec.ofNat 64 8 := rfl
  dsimp only; rw [h1eq, hubfm]
  simp only [↓reduceIte, decide_eq_true_eq, hadd, hdbl, hm8]
  rw [bv_max_if (by omega) (by omega), bv_max_if (Nat.max_lt.mpr ⟨by omega, by omega⟩) (by decide)]
  rfl

@[expose] def doReservePoolFreshU8Spec (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor newCap remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 112 + 4880
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ rb.x3 = 1#64 ∧ rb.x4 = 1#64 ∧
      rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 30 ∧
      rawVecGrowCapGen 1 0 (rb.x1.toNat + rb.x2.toNat) = newCap ∧ newCap ≤ 2 ^ 30 ∧
      poolAllocPhys newCap ≤ remPhys ∧ poolAllocSlots6400 newCap ≤ remSlots6400⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newCap ∗ MallocngBlock γ newPtr newCap ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys newCap) (remSlots6400 - poolAllocSlots6400 newCap)

@[simp] theorem doReservePoolFreshU8Spec_frameX16 (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64) (gid0 ma0 m0 paFloor saFloor newCap remPhys remSlots6400 : Nat) :
    (doReservePoolFreshU8Spec γ pl selfPtr oldPtr gid0 ma0 m0 paFloor saFloor newCap
      remPhys remSlots6400).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem doReservePoolFreshU8Spec_frameX30 (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64) (gid0 ma0 m0 paFloor saFloor newCap remPhys remSlots6400 : Nat) :
    (doReservePoolFreshU8Spec γ pl selfPtr oldPtr gid0 ma0 m0 paFloor saFloor newCap
      remPhys remSlots6400).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem proto_do_reserve_pool_fresh_u8_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (selfPtr oldPtr : BitVec 64) (gid0 ma0 m0 paFloor saFloor newCap remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    AbiCallOk onExit (pl.atomAddr protoDoReserveAtom.id) ctx
      (doReservePoolFreshU8Spec γ pl selfPtr oldPtr gid0 ma0 m0 paFloor saFloor newCap
        remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded protoDoReserveAtom pl :=
    Entails.trans halloc_ctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  have hven_fg := hpl.no_veneers protoDoReserveAtom.id 0x54
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [doReservePoolFreshU8Spec]
  refine reaches_pure_4th fun ⟨hx0, hself16, hx3, hx4, hsum1g, hcap_eq, hcap1g, hpa, hsa⟩ => ?_
  subst hx0
  have hge8 : 8 ≤ newCap := by
    rw [← hcap_eq]; exact Nat.le_max_right _ _
  have hcap_tn : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 0#64 oldPtr)]
  sym_stack_alloc 64; sym_steps
  sym_branch hbr_ovf
  · exfalso; simp at hbr_ovf; omega
  · sym_steps
    rw [hx4, grow_cap_u8_fresh_reg hsum1g, hcap_eq, hx3]
    obtain ⟨_, _, hsret_bnd⟩ := sp64_sret_props hsp hsp_bound
    have hm1 : (1#64 : BitVec 64).toNat * (BitVec.ofNat 64 newCap).toNat = newCap := by
      change 1 * _ = _; rw [hcap_tn, Nat.one_mul]
    have ha1 : (1#64 : BitVec 64) = 1#64 ∨ (1#64 : BitVec 64) = 8#64 := Or.inl rfl
    have ha1_le : (1#64 : BitVec 64).toNat ≤ newCap := by change 1 ≤ newCap; omega
    have hfg := proto_finish_grow_pool_fresh_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ ((rb.sp - 64#64) + 8#64) gid0 ma0 m0 paFloor saFloor newCap
      remPhys remSlots6400 hpl halloc_ctx hrt hm
    sym_call hfg
    sym_open_inv as ⟨newPtr, hnew_nz, hnew_al, hnew_va, hnew_bnd⟩
    sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
    refine Entails.trans ?_ (bupd_mono (sepExists_intro _ newPtr)); sep_frame

@[expose] def doReservePoolGrowU8Spec (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldCap newCap remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 112 + 4960
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ rb.x3 = 1#64 ∧ rb.x4 = 1#64 ∧
      1 ≤ oldCap ∧ 2 * oldCap ≤ 2 ^ 30 ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldCap ∧
      rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 30 ∧
      rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat) = newCap ∧ newCap ≤ 2 ^ 30 ∧
      poolAllocPhys newCap ≤ remPhys ∧ poolAllocSlots6400 newCap ≤ remSlots6400⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
    MallocngBlock γ oldPtr oldCap ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
      MallocngBlock γ newPtr newCap ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys newCap) (remSlots6400 - poolAllocSlots6400 newCap)

@[simp] theorem doReservePoolGrowU8Spec_frameX16 (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldCap newCap remPhys remSlots6400 : Nat) :
    (doReservePoolGrowU8Spec γ pl selfPtr oldPtr bs gid0 ma0 m0 paFloor saFloor oldCap newCap
      remPhys remSlots6400).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem doReservePoolGrowU8Spec_frameX30 (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldCap newCap remPhys remSlots6400 : Nat) :
    (doReservePoolGrowU8Spec γ pl selfPtr oldPtr bs gid0 ma0 m0 paFloor saFloor oldCap newCap
      remPhys remSlots6400).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem proto_do_reserve_pool_grow_u8_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldCap newCap remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    AbiCallOk onExit (pl.atomAddr protoDoReserveAtom.id) ctx
      (doReservePoolGrowU8Spec γ pl selfPtr oldPtr bs gid0 ma0 m0 paFloor saFloor oldCap newCap
        remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded protoDoReserveAtom pl :=
    Entails.trans halloc_ctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  have hven_fg := hpl.no_veneers protoDoReserveAtom.id 0x54
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [doReservePoolGrowU8Spec]
  refine reaches_pure_4th fun ⟨hx0, hself16, hx3, hx4, hold1, hold2_1g, hold_nz, hbs_le,
    hsum1g, hcap_eq, hcap1g, hpa, hsa⟩ => ?_
  subst hx0
  have hold_le_new : oldCap ≤ newCap := by
    rw [← hcap_eq]
    exact Nat.le_trans (by omega : oldCap ≤ 2 * oldCap)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
  have hge8 : 8 ≤ newCap := by
    rw [← hcap_eq]; exact Nat.le_max_right _ _
  have hold_tn : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcap_tn : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hold_ne0 : BitVec.ofNat 64 oldCap ≠ 0#64 := by
    intro hz; have h0 := congrArg BitVec.toNat hz; rw [hold_tn] at h0; change oldCap = 0 at h0; omega
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 oldCap) oldPtr)]
  sym_stack_alloc 64; sym_steps
  sym_branch hbr_ovf
  · exfalso; simp at hbr_ovf; omega
  · sym_steps
    rw [hx4, grow_cap_u8_grow_reg hold2_1g hsum1g, hcap_eq, hx3]
    obtain ⟨_, _, hsret_bnd⟩ := sp64_sret_props hsp hsp_bound
    have hm_old : (1#64 : BitVec 64).toNat * (BitVec.ofNat 64 oldCap).toNat = oldCap := by
      change 1 * _ = _; rw [hold_tn, Nat.one_mul]
    have hm_new : (1#64 : BitVec 64).toNat * (BitVec.ofNat 64 newCap).toNat = newCap := by
      change 1 * _ = _; rw [hcap_tn, Nat.one_mul]
    have ha1 : (1#64 : BitVec 64) = 1#64 ∨ (1#64 : BitVec 64) = 8#64 := Or.inl rfl
    have ha1_le : (1#64 : BitVec 64).toNat ≤ newCap := by change 1 ≤ newCap; omega
    have hfg := proto_finish_grow_pool_realloc_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ ((rb.sp - 64#64) + 8#64) oldPtr bs gid0 ma0 m0 paFloor saFloor oldCap newCap
      remPhys remSlots6400 hpl halloc_ctx hrt hm
    sym_call hfg
    sym_open_inv as ⟨newPtr, hnew_nz, hnew_al, hnew_va, hnew_bnd⟩
    sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
    refine Entails.trans ?_ (bupd_mono (sepExists_intro _ newPtr)); sep_frame

end LibsignalBinary.Proofs.Protocol.PoolAlloc5c2
