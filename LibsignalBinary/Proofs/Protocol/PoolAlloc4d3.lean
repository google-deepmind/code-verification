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
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4d2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims

/-!
# `RawVecInner::finish_grow` & `do_reserve_and_handle` (`u8`) over `DeserPoolHeap` (`Protocol.PoolAlloc4d3`)

Part of [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc4d3

open Arm64 (USER_VA_LIMIT leBytes64)
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk AbiSpec MachineRegs Reaches Dfrac GName SepProp SepPersistent Entails emp
  ptsTo ptsToU64 ptsToUninit ptsTo_append ptsTo_nil bupd_mono sepExists_intro
  StackBelow regsOwn false_elim sepConj_assoc)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (MallocngPlacement mkMallocngIfaceGib2 MallocngBlock)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rawVecGrowCapGen rawVecGrowCapGen_ge_req rawVecGrowCapGen_ge_double rawVecGrowCapGen_pos
  rawVecGrowCapGen_le_of_bounds rawVecMinNonZeroCap)
open VerifiedLibraries.RustStd.Pure (size_le_isize_max_sub_align)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.AllocGrow (protoFinishGrowAtom protoDoReserveAtom)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4c1 (DeserPoolHeap)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (DeserAllocBudgetOk allocRemW allocRemCnt
  allocLiveMp allocRemMp allocLiveMc allocRemMc rust_alloc_deser_ok)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d2 (DeserReallocBudgetOk reallocRemSlack
  reallocLiveMp reallocRemMp reallocLiveMc reallocRemMc vecStepRemSlack
  vecStepLiveMp vecStepRemMp vecStepLiveMc vecStepRemMc rust_realloc_deser_ok)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30

private theorem max_req_lt_pow64 : MAX_MALLOC_REQ < 2 ^ 64 := by dsimp [MAX_MALLOC_REQ]; omega

private theorem umulh_zero {a b : BitVec 64} (h : a.toNat * b.toNat ≤ MAX_MALLOC_REQ) :
    (((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64) = 0#64 := by
  have hlt64 : a.toNat * b.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt h max_req_lt_pow64
  apply BitVec.eq_of_toNat_eq
  have ha : (a.zeroExtend 128).toNat = a.toNat := by have := a.isLt; simp; omega
  have hb : (b.zeroExtend 128).toNat = b.toNat := by have := b.isLt; simp; omega
  have hprod : (a.zeroExtend 128 * b.zeroExtend 128).toNat = a.toNat * b.toNat := by
    rw [BitVec.toNat_mul, ha, hb, Nat.mod_eq_of_lt (by omega)]
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hprod]; omega

private theorem mul_eq_ofNat {a b : BitVec 64} (h : a.toNat * b.toNat ≤ MAX_MALLOC_REQ) :
    a * b = BitVec.ofNat 64 (a.toNat * b.toNat) := by
  have hlt64 : a.toNat * b.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt h max_req_lt_pow64
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]

private theorem mul_toNat_eq {a b : BitVec 64} (h : a.toNat * b.toNat ≤ MAX_MALLOC_REQ) :
    (a * b).toNat = a.toNat * b.toNat := by
  have hlt64 : a.toNat * b.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt h max_req_lt_pow64
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hlt64]

private theorem not_isize_lt {sz align : BitVec 64}
    (hsz : sz.toNat ≤ MAX_MALLOC_REQ) (ha : align.toNat ≤ 16) :
    ¬ (0x8000000000000000#64 - align < sz) := by
  rw [BitVec.lt_def]
  have hsz62 : sz.toNat ≤ 2 ^ 62 := by dsimp [MAX_MALLOC_REQ] at hsz; omega
  have hle := size_le_isize_max_sub_align hsz62 ha
  have hofNat : BitVec.ofNat 64 align.toNat = align := by simp
  rw [hofNat] at hle; omega

private theorem reaches_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (hf : R ⊢ ⌜False⌝) :
    Reaches onExit pc R post :=
  Reaches.mono_pre (Entails.trans hf (false_elim (⌜False⌝ ∗ emp))) (Reaches.pure_left False.elim)

private theorem bv_max_if_u8 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (if BitVec.ofNat 64 y < BitVec.ofNat 64 x then BitVec.ofNat 64 x else BitVec.ofNat 64 y) =
      BitVec.ofNat 64 (Nat.max x y) := by
  have hlt_iff : (BitVec.ofNat 64 y < BitVec.ofNat 64 x) ↔ y < x := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  split
  · next h => exact congrArg (BitVec.ofNat 64) (by have := hlt_iff.mp h; unfold Nat.max; omega)
  · next h =>
    have hnlt : ¬ y < x := fun hyx => h (hlt_iff.mpr hyx)
    exact congrArg (BitVec.ofNat 64) (by unfold Nat.max; omega)

private theorem grow_cap_reg_u8_grow {oldCap : Nat} {x1 x2 : BitVec 64}
    (hmax : rawVecGrowCapGen 1 oldCap (x1.toNat + x2.toNat) ≤ 4194304) :
    (let minCap := if (1#64 == 1#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)
       else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)
     let dbl := if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM && decide True) = true then
        BitVec.ofNat 64 oldCap <<< 1
       else (BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     let m1 := if decide (dbl < x2 + x1) = true then x2 + x1 else dbl
     if decide (minCap < m1) = true then m1 else minCap) =
      BitVec.ofNat 64 (rawVecGrowCapGen 1 oldCap (x1.toNat + x2.toNat)) := by
  have hge_req := rawVecGrowCapGen_ge_req 1 oldCap (x1.toNat + x2.toNat)
  have hge_dbl := rawVecGrowCapGen_ge_double 1 oldCap (x1.toNat + x2.toNat)
  have hsum_lt : x1.toNat + x2.toNat < 2 ^ 64 := by omega
  have hdbl_lt : 2 * oldCap < 2 ^ 64 := by omega
  have hoc_lt : oldCap < 2 ^ 64 := by omega
  have hsum_eq : x2 + x1 = BitVec.ofNat 64 (x1.toNat + x2.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_comm x2.toNat x1.toNat,
      Nat.mod_eq_of_lt hsum_lt]
  have hdbl_eq : (BitVec.ofNat 64 oldCap <<< 1) = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt hoc_lt, Nat.mul_comm, Nat.mod_eq_of_lt hdbl_lt]
  have h1eq : (1#64 == 1#64) = true := rfl
  have hubfm : (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM && decide True) = true := rfl
  dsimp only
  rw [h1eq, hubfm]
  simp only [↓reduceIte, decide_eq_true_eq, hsum_eq, hdbl_eq]
  have h8 : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = BitVec.ofNat 64 8 := rfl
  have hm1_lt : Nat.max (x1.toNat + x2.toNat) (2 * oldCap) < 2 ^ 64 := by
    have hle_m := Nat.le_max_left (Nat.max (x1.toNat + x2.toNat) (2 * oldCap)) (rawVecMinNonZeroCap 1)
    dsimp [rawVecGrowCapGen] at hmax
    simp only [Nat.max_def] at hle_m hmax ⊢
    omega
  rw [h8, bv_max_if_u8 hsum_lt hdbl_lt, bv_max_if_u8 hm1_lt (by omega)]
  rfl

private theorem sp_out_no_wrap {sp : BitVec 64} (h64 : 64 ≤ sp.toNat) :
    ((sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := by
  have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
  have hsub : (sp - 64#64).toNat = sp.toNat - 64 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 64 ≤ sp.toNat; exact h64)]; rfl
  have hadd : ((sp - 64#64) + 8#64).toNat = (sp.toNat - 64) + 8 := by
    rw [BitVec.toNat_add, hsub]
    exact Nat.mod_eq_of_lt (by change sp.toNat - 64 + 8 < 2 ^ 64; omega)
  omega

private theorem ptsToU64_pair_eq (addr a b : BitVec 64) :
    (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) =
      ptsTo addr .full (leBytes64 a ++ leBytes64 b) := by
  have happ := ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b)
    (by simp)
  simpa [ptsToU64] using happ.symm

private theorem out_pair_eq (sp newPtr capBv : BitVec 64) (R : SepProp) :
    (ptsToU64 (sp - 64#64 + 16#64) .full newPtr ∗
      (ptsToU64 (sp - 64#64 + 24#64) .full capBv ∗ R)) =
      (ptsTo (sp - 64#64 + 16#64) .full (leBytes64 newPtr ++ leBytes64 capBv) ∗ R) := by
  rw [← sepConj_assoc]
  have ha : sp - 64#64 + 24#64 = (sp - 64#64 + 16#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha, ptsToU64_pair_eq]

private theorem bupd_post_ptr {ctx : SepProp} {block : BitVec 64 → Nat → SepProp}
    {heapPost : SepProp} {selfPtr newPtr : BitVec 64} {newCap : Nat}
    (h : (ctx ∗ ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
        ptsToU64 (selfPtr + 8#64) .full newPtr ∗ ptsToUninit newPtr newCap ∗
        block newPtr newCap ∗ heapPost) ⊢
      |==> (⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
        ptsToU64 (selfPtr + 8#64) .full newPtr ∗ ptsToUninit newPtr newCap ∗
        block newPtr newCap ∗ heapPost)) :
    (ctx ∗ ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗ ptsToUninit newPtr newCap ∗
      block newPtr newCap ∗ heapPost) ⊢
    |==> (∃ₛ p : BitVec 64,
      ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + newCap ≤ USER_VA_LIMIT ∧ p.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full p ∗ ptsToUninit p newCap ∗
      block p newCap ∗ heapPost) :=
  Entails.trans h (bupd_mono (sepExists_intro
    (fun p =>
      ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + newCap ≤ USER_VA_LIMIT ∧ p.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full p ∗ ptsToUninit p newCap ∗
      block p newCap ∗ heapPost)
    newPtr))

@[expose] def finishGrowStepSpec (oldCap newCap : Nat) (outPtr oldPtr : BitVec 64)
    (block : BitVec 64 → Nat → SepProp) (heapIn heapOut : SepProp) (stackSub : Nat) : AbiSpec where
  stackNeed := 48 + stackSub
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧
      rb.x1 = BitVec.ofNat 64 oldCap ∧ rb.x2 = oldPtr ∧
      rb.x3 = BitVec.ofNat 64 newCap ∧ rb.x4 = 1#64 ∧ rb.x5 = 1#64 ∧
      1 ≤ newCap ∧ newCap ≤ 4194304 ∧ oldCap ≤ newCap ∧ (oldCap = 0 ∨ oldPtr ≠ 0#64)⌝ ∗
    ptsToUninit outPtr 24 ∗
    (if oldCap = 0 then emp else ptsToUninit oldPtr oldCap ∗ block oldPtr oldCap) ∗
    heapIn
  post := fun _ rb' =>
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
    ptsToU64 outPtr .full 0#64 ∗
    ptsToU64 (outPtr + 8#64) .full newPtr ∗
    ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newCap) ∗
    ptsToUninit newPtr newCap ∗ block newPtr newCap ∗ heapOut

@[simp] theorem finishGrowStepSpec_frameX16 (oldCap newCap : Nat) (outPtr oldPtr : BitVec 64)
    (block : BitVec 64 → Nat → SepProp) (heapIn heapOut : SepProp) (stackSub : Nat) :
    (finishGrowStepSpec oldCap newCap outPtr oldPtr block heapIn heapOut stackSub).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem finishGrowStepSpec_frameX30 (oldCap newCap : Nat) (outPtr oldPtr : BitVec 64)
    (block : BitVec 64 → Nat → SepProp) (heapIn heapOut : SepProp) (stackSub : Nat) :
    (finishGrowStepSpec oldCap newCap outPtr oldPtr block heapIn heapOut stackSub).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem proto_finish_grow_fresh_deser_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (outPtr oldPtr : BitVec 64) (newCap : Nat)
    (gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc : Nat)
    (hb : DeserAllocBudgetOk newCap paFloor saFloor remW remCnt remMp remMc) :
    AbiCallOk onExit (pl.atomAddr protoFinishGrowAtom.id) ctx
      (finishGrowStepSpec 0 newCap outPtr oldPtr (MallocngBlock γ)
        (DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
          remW remCnt remSlack liveMp remMp liveMc remMc 0 0)
        (DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
          (allocRemW remW newCap) (allocRemCnt remCnt newCap) remSlack
          (allocLiveMp liveMp newCap) (allocRemMp remMp newCap)
          (allocLiveMc liveMc newCap) (allocRemMc remMc newCap) 0 0) 4880) := by
  have hcode : ctx ⊢ CodeAtomLoaded protoFinishGrowAtom pl :=
    Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  have hv68 := hpl.no_veneers protoFinishGrowAtom.id 0x68
  have hv74 := hpl.no_veneers protoFinishGrowAtom.id 0x74
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have halloc := rust_alloc_deser_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hpl.runtime hrt hm newCap gid0 uCap wCap maxExtra paFloor saFloor
    remW remCnt remSlack liveMp remMp liveMc remMc
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [finishGrowStepSpec]
  have hite0 :
      (if (0 : Nat) = 0 then emp else ptsToUninit oldPtr 0 ∗ MallocngBlock γ oldPtr 0) = emp :=
    rfl
  rw [hite0, Carbon.emp_sepConj]
  refine Reaches.mono_pre (P' :=
      ⌜rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = 0#64 ∧ rb.x2 = oldPtr ∧
        rb.x3 = BitVec.ofNat 64 newCap ∧ rb.x4 = 1#64 ∧ rb.x5 = 1#64 ∧
        1 ≤ newCap ∧ newCap ≤ 4194304 ∧ 0 ≤ newCap ∧ (0 = 0 ∨ oldPtr ≠ 0#64)⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (48 + 4880) ∗ ptsToUninit outPtr 24 ∗
        DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
          remW remCnt remSlack liveMp remMp liveMc remMc 0 0))
    (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hout24, hx1, _, hx3, hx4, hx5, h1, h4m, _, _⟩ => ?_)
  subst hx0
  have hnc_toNat : rb.x3.toNat = newCap := by
    rw [hx3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmax : rb.x5.toNat * rb.x3.toNat ≤ MAX_MALLOC_REQ := by
    rw [hx5, hnc_toNat]; dsimp [MAX_MALLOC_REQ]; omega
  have humulh := umulh_zero hmax
  have hmul_toNat : (rb.x5 * rb.x3).toNat = newCap := by
    rw [mul_toNat_eq hmax, hx5]; simp [hnc_toNat]
  have hmul_eq : rb.x5 * rb.x3 = BitVec.ofNat 64 newCap := by
    rw [hx5, hx3, BitVec.one_mul]
  sym_stack_alloc 48
  sym_steps; sym_branch hbr_umulh
  · exfalso; rw [humulh] at hbr_umulh; simp at hbr_umulh
  · sym_steps; sym_branch hbr_isize
    · exfalso; simp at hbr_isize
      exact not_isize_lt (by rw [hmul_toNat]; dsimp [MAX_MALLOC_REQ]; omega)
        (by rw [hx4]; decide) hbr_isize
    · sym_branch hbr_old0
      · sym_branch hbr_new0
        · exfalso; simp at hbr_new0; rw [hbr_new0] at hmul_toNat; change 0 = newCap at hmul_toNat; omega
        · sym_call hshim
          sym_steps
          have hpure_a : (rb.x5 * rb.x3).toNat = newCap ∧ rb.x4.toNat ≤ 16 ∧
              rb.x4.toNat ≤ newCap ∧ DeserAllocBudgetOk newCap paFloor saFloor remW remCnt remMp remMc := by
            rw [hmul_toNat, hx4]; exact ⟨rfl, by decide, by change 1 ≤ newCap; omega, hb⟩
          sym_call halloc
          sym_branch hbr_nn
          · sym_steps; sym_stack_free; rw [hmul_eq]; sym_ret
          · simp only [bne_eq_false_iff_eq] at hbr_nn
            simp only [hbr_nn, ne_eq, not_true_eq_false, false_and]
            exact reaches_false (by sep_cancel)
      · exfalso; simp [hx1] at hbr_old0

private theorem proto_finish_grow_realloc_deser_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (outPtr oldPtr : BitVec 64) (oldCap newCap : Nat) (hc0 : oldCap ≠ 0)
    (gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc : Nat)
    (hb : DeserReallocBudgetOk oldCap newCap paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc) :
    AbiCallOk onExit (pl.atomAddr protoFinishGrowAtom.id) ctx
      (finishGrowStepSpec oldCap newCap outPtr oldPtr (MallocngBlock γ)
        (DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
          remW remCnt remSlack liveMp remMp liveMc remMc 0 0)
        (DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
          (allocRemW remW newCap) (allocRemCnt remCnt newCap) (reallocRemSlack remSlack newCap)
          (reallocLiveMp liveMp oldCap newCap) (reallocRemMp remMp oldCap newCap)
          (reallocLiveMc liveMc oldCap newCap) (reallocRemMc remMc oldCap newCap) 0 0) 4960) := by
  have hcode : ctx ⊢ CodeAtomLoaded protoFinishGrowAtom pl :=
    Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  have hv58 := hpl.no_veneers protoFinishGrowAtom.id 0x58
  have hrealloc := rust_realloc_deser_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hpl.runtime hrt hm oldPtr [] oldCap newCap gid0 uCap wCap maxExtra paFloor saFloor
    remW remCnt remSlack liveMp remMp liveMc remMc
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [finishGrowStepSpec]
  have hite_ne :
      (if oldCap = 0 then emp else ptsToUninit oldPtr oldCap ∗ MallocngBlock γ oldPtr oldCap) =
        (ptsToUninit oldPtr oldCap ∗ MallocngBlock γ oldPtr oldCap) := by
    simp [hc0]
  rw [hite_ne]
  refine Reaches.mono_pre (P' :=
      ⌜rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = BitVec.ofNat 64 oldCap ∧
        rb.x2 = oldPtr ∧ rb.x3 = BitVec.ofNat 64 newCap ∧ rb.x4 = 1#64 ∧ rb.x5 = 1#64 ∧
        1 ≤ newCap ∧ newCap ≤ 4194304 ∧ oldCap ≤ newCap ∧ (oldCap = 0 ∨ oldPtr ≠ 0#64)⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (48 + 4960) ∗ ptsToUninit outPtr 24 ∗
        ptsTo oldPtr .full [] ∗ ptsToUninit oldPtr oldCap ∗
        MallocngBlock γ oldPtr oldCap ∗
        DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
          remW remCnt remSlack liveMp remMp liveMc remMc 0 0))
    (by rw [ptsTo_nil oldPtr .full, Carbon.emp_sepConj]; sep_perm)
    (Reaches.pure_left fun ⟨hx0, hout24, hx1, hx2, hx3, hx4, hx5, h1, h4m, hle, hor⟩ => ?_)
  have hold_ne : oldPtr ≠ 0#64 := hor.resolve_left hc0
  subst hx0 hx2
  have hoc_toNat : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnc_toNat : rb.x3.toNat = newCap := by
    rw [hx3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hx1_ne : rb.x1 ≠ 0#64 := by
    intro heq; rw [hx1] at heq
    have ht := congrArg BitVec.toNat heq; rw [hoc_toNat] at ht; change oldCap = 0 at ht; omega
  have hmax : rb.x5.toNat * rb.x3.toNat ≤ MAX_MALLOC_REQ := by
    rw [hx5, hnc_toNat]; dsimp [MAX_MALLOC_REQ]; omega
  have humulh := umulh_zero hmax
  have hmul_toNat : (rb.x5 * rb.x3).toNat = newCap := by
    rw [mul_toNat_eq hmax, hx5]; simp [hnc_toNat]
  have hmul_eq : rb.x5 * rb.x3 = BitVec.ofNat 64 newCap := by
    rw [hx5, hx3, BitVec.one_mul]
  sym_stack_alloc 48
  sym_steps; sym_branch hbr_umulh
  · exfalso; rw [humulh] at hbr_umulh; simp at hbr_umulh
  · sym_steps; sym_branch hbr_isize
    · exfalso; simp at hbr_isize
      exact not_isize_lt (by rw [hmul_toNat]; dsimp [MAX_MALLOC_REQ]; omega)
        (by rw [hx4]; decide) hbr_isize
    · sym_branch hbr_old0
      · exfalso; simp at hbr_old0; exact hx1_ne hbr_old0
      · sym_steps
        have hpure_r : rb.x2 ≠ 0#64 ∧ rb.x4.toNat ≤ 16 ∧ rb.x4.toNat ≤ newCap ∧
            (rb.x5 * rb.x3).toNat = newCap ∧ ([] : List (BitVec 8)).length ≤ oldCap ∧
            DeserReallocBudgetOk oldCap newCap paFloor saFloor
              remW remCnt remSlack liveMp remMp liveMc remMc := by
          rw [hmul_toNat, hx4]
          exact ⟨hold_ne, by decide, by change 1 ≤ newCap; omega, rfl, Nat.zero_le _, hb⟩
        sym_call hrealloc
        sym_branch hbr_nn
        · simp only [ptsTo_nil, Carbon.emp_sepConj, Nat.sub_zero]
          sym_steps; sym_stack_free; rw [hmul_eq]; sym_ret
        · simp only [bne_eq_false_iff_eq] at hbr_nn
          simp only [hbr_nn, ne_eq, not_true_eq_false, false_and]
          exact reaches_false (by sep_cancel)

@[expose] def doReserveU8DeserSpec (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64) (oldCap reqCap : Nat)
    (gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc : Nat) : AbiSpec where
  stackNeed := 112 + (if oldCap = 0 then 4880 else 4960)
  pre := fun rb =>
    let newCap := rawVecGrowCapGen 1 oldCap reqCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x1.toNat + rb.x2.toNat = reqCap ∧ rb.x3 = 1#64 ∧ rb.x4 = 1#64 ∧
      oldCap < reqCap ∧ reqCap ≤ 2097152 ∧ (oldCap ≠ 0 → oldPtr ≠ 0#64) ∧
      (oldCap = 0 → DeserAllocBudgetOk newCap paFloor saFloor remW remCnt remMp remMc) ∧
      (oldCap ≠ 0 → DeserReallocBudgetOk oldCap newCap paFloor saFloor
        remW remCnt remSlack liveMp remMp liveMc remMc)⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
    ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    (if oldCap = 0 then emp else ptsToUninit oldPtr oldCap ∗ MallocngBlock γ oldPtr oldCap) ∗
    DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc 0 0
  post := fun _ _ =>
    let newCap := rawVecGrowCapGen 1 oldCap reqCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newCap ∗ MallocngBlock γ newPtr newCap ∗
      DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
        (allocRemW remW newCap) (allocRemCnt remCnt newCap)
        (vecStepRemSlack remSlack oldCap newCap)
        (vecStepLiveMp liveMp oldCap newCap) (vecStepRemMp remMp oldCap newCap)
        (vecStepLiveMc liveMc oldCap newCap) (vecStepRemMc remMc oldCap newCap) 0 0

@[simp] theorem doReserveU8DeserSpec_frameX16 (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64) (oldCap reqCap : Nat)
    (gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc : Nat) :
    (doReserveU8DeserSpec γ pl selfPtr oldPtr oldCap reqCap gid0 uCap wCap maxExtra
      paFloor saFloor remW remCnt remSlack liveMp remMp liveMc remMc).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem doReserveU8DeserSpec_frameX30 (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64) (oldCap reqCap : Nat)
    (gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc : Nat) :
    (doReserveU8DeserSpec γ pl selfPtr oldPtr oldCap reqCap gid0 uCap wCap maxExtra
      paFloor saFloor remW remCnt remSlack liveMp remMp liveMc remMc).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem proto_do_reserve_u8_deser_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (selfPtr oldPtr : BitVec 64) (oldCap reqCap : Nat)
    (gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc : Nat) :
    AbiCallOk onExit (pl.atomAddr protoDoReserveAtom.id) ctx
      (doReserveU8DeserSpec γ pl selfPtr oldPtr oldCap reqCap gid0 uCap wCap maxExtra
        paFloor saFloor remW remCnt remSlack liveMp remMp liveMc remMc) := by
  have hcode : ctx ⊢ CodeAtomLoaded protoDoReserveAtom pl :=
    Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  have hv54 := hpl.no_veneers protoDoReserveAtom.id 0x54
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  let newCap := rawVecGrowCapGen 1 oldCap reqCap
  dsimp only [doReserveU8DeserSpec]
  refine Reaches.mono_pre (P' :=
      ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
        rb.x1.toNat + rb.x2.toNat = reqCap ∧ rb.x3 = 1#64 ∧ rb.x4 = 1#64 ∧
        oldCap < reqCap ∧ reqCap ≤ 2097152 ∧ (oldCap ≠ 0 → oldPtr ≠ 0#64) ∧
        (oldCap = 0 → DeserAllocBudgetOk newCap paFloor saFloor remW remCnt remMp remMc) ∧
        (oldCap ≠ 0 → DeserReallocBudgetOk oldCap newCap paFloor saFloor
          remW remCnt remSlack liveMp remMp liveMc remMc)⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (112 + (if oldCap = 0 then 4880 else 4960)) ∗
        ptsTo selfPtr .full (leBytes64 (BitVec.ofNat 64 oldCap) ++ leBytes64 oldPtr) ∗
        (if oldCap = 0 then emp else ptsToUninit oldPtr oldCap ∗ MallocngBlock γ oldPtr oldCap) ∗
        DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
          remW remCnt remSlack liveMp remMp liveMc remMc 0 0))
    (by rw [← ptsToU64_pair_eq]; sep_perm)
    (Reaches.pure_left fun ⟨hx0, hself16, hsum_eq, hx3, hx4, hlt, hrc_cap, hold_ne, hb0, hbnz⟩ => ?_)
  subst hx0
  have hnc_pos : 1 ≤ newCap := rawVecGrowCapGen_pos 1 oldCap reqCap
  have hnc_4m : newCap ≤ 4194304 := by
    dsimp only [newCap]
    exact rawVecGrowCapGen_le_of_bounds (by omega) (by omega)
      (by dsimp [rawVecMinNonZeroCap]; omega)
  have hold_le_nc : oldCap ≤ newCap := by
    have := rawVecGrowCapGen_ge_double 1 oldCap reqCap
    dsimp only [newCap] at *; omega
  sym_stack_alloc 64
  sym_steps; sym_branch hbr_ovf
  · exfalso; simp at hbr_ovf; omega
  · sym_steps
    rw [hx3, hx4, grow_cap_reg_u8_grow (by rw [hsum_eq]; exact hnc_4m), hsum_eq]
    have hout_bound : ((rb.sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := sp_out_no_wrap hsp_bound
    by_cases hc0 : oldCap = 0
    · subst hc0
      have hfg := proto_finish_grow_fresh_deser_ok hplM muslDeps auxvPtr pairs randPtr rand16
        secureByte γ hpl hctx hrt hm ((rb.sp - 64#64) + 8#64) oldPtr newCap
        gid0 uCap wCap maxExtra paFloor saFloor remW remCnt remSlack liveMp remMp liveMc remMc
        (hb0 rfl)
      have hpure_o0 : 0 = 0 ∨ oldPtr ≠ 0#64 := .inl rfl
      sym_call hfg
      sym_open_inv as ⟨hnewNe, hnew16, hnewVa, hnewBd⟩
      rw [out_pair_eq]
      sym_steps; sym_stack_free
      rw [← ptsToU64_pair_eq]
      simp only [vecStepRemSlack, vecStepLiveMp, vecStepRemMp, vecStepLiveMc, vecStepRemMc, ↓reduceIte]
      sym_ret
      refine bupd_post_ptr ?_
      sep_frame
    · have hstk : (112 + if oldCap = 0 then 4880 else 4960) - 64 = 48 + 4960 := by simp [hc0]
      rw [hstk]
      have hfg := proto_finish_grow_realloc_deser_ok hplM muslDeps auxvPtr pairs randPtr rand16
        secureByte γ hpl hctx hrt hm ((rb.sp - 64#64) + 8#64) oldPtr oldCap newCap hc0
        gid0 uCap wCap maxExtra paFloor saFloor remW remCnt remSlack liveMp remMp liveMc remMc
        (hbnz hc0)
      have hpure_onz : oldCap = 0 ∨ oldPtr ≠ 0#64 := .inr (hold_ne hc0)
      sym_call hfg
      sym_open_inv as ⟨hnewNe, hnew16, hnewVa, hnewBd⟩
      rw [out_pair_eq]
      sym_steps; sym_stack_free
      rw [← ptsToU64_pair_eq]
      simp only [vecStepRemSlack, vecStepLiveMp, vecStepRemMp, vecStepLiveMc, vecStepRemMc, hc0, ↓reduceIte]
      sym_ret
      refine bupd_post_ptr ?_
      sep_frame

end LibsignalBinary.Proofs.Protocol.PoolAlloc4d3
