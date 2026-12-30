/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.ReallocBase
public import VerifiedLibraries.Mallocng.Proofs.ReallocFallback
public import VerifiedLibraries.Mallocng.Proofs.Realloc
public import VerifiedLibraries.Mallocng.Proofs.V4.UnitOomIface
import VerifiedLibraries.Mallocng.Proofs.ReallocEntry
import VerifiedLibraries.Mallocng.Proofs.ReallocInPlaceA
import VerifiedLibraries.Mallocng.Proofs.ReallocInPlace
import VerifiedLibraries.Mallocng.Proofs.ReallocMremapA
import VerifiedLibraries.Mallocng.Proofs.ReallocMremap
import VerifiedLibraries.Mallocng.Proofs.V5Helpers
import ProofLib.Arm64.V5

/-!
# Shrinking & General-Size (`1 ≤ newReq ≤ 2 ^ 62`) `__libc_realloc` / `realloc` Verification (`ReallocShrink`)

- **Layer / Role**: Additive `VerifiedLibraries/Mallocng` proof module (`Role::Proof`, `0 TCB`).
- **Purpose**: Closes the shrinking & general-size `realloc(ptr, newReq)` gap (`1 ≤ newReq ≤ maxReq`,
  including `newReq < oldReq`) across all three execution paths of `__libc_realloc`:
  1. **In-place slack resize** (`sc < 48`, `newReq ≤ maxReq`, `sc ≤ new_sc + 1`): truncates `bs`
     to `bs.take newReq`, demotes `bs.drop newReq` into uninitialized slack, updates IB slack
     header/footer in place via `Pure.inPlaceResize_inv`, and returns `ptr`.
  2. **`MMAP_SC` (`sc = 63`, `MMAP_THRESHOLD ≤ newReq`)**: handles same-page resize AND both
     growing and shrinking `__mremap(MREMAP_MAYMOVE)` (`oldLen ≠ newLen`) via
     `mremapMaymoveAnyVmaOomSpec`, preserving `bs.take newReq` across relocation and falling back
     to Path 3 on `MAP_FAILED (-1#64)` with the full original `bs` intact.
  3. **Out-of-place fallback** (`__libc_malloc_impl(newReq)` + `memcpy(newPtr, ptr, min oldReq newReq)`
     + `__libc_free(ptr)`): handles `newReq < oldReq`, `newReq = oldReq`, and `oldReq < newReq`
     uniformly, including shrinking an `MMAP_SC` allocation below `MMAP_THRESHOLD`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.CcTable
open VerifiedLibraries.Mallocng.V5Helpers

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.Mallocng.ReallocV4

/-! ## 1. V4 Postcondition for General-Size & Shrinking `.oomAllowed` `realloc` -/

public section

/-- Shared V4 return postcondition for general-size (`1 ≤ newReq ≤ maxReq`) `__libc_realloc`. -/
@[expose] def reallocAnyV4Post (heap : Nat → Nat → SepProp) (γ : GName)
    (bs : List (BitVec 8)) (newReq physAvail slotsAvail : Nat) (rets : List Val) : SepProp :=
  let keep := min bs.length newReq
  ∃ₛ retPtr : BitVec 64,
    ⌜rets = [.int .w64 retPtr] ∧
      retPtr ≠ 0#64 ∧ retPtr.toNat % 16 = 0 ∧
      retPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ retPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsTo retPtr .full (bs.take newReq) ∗
    ptsToUninit (retPtr + BitVec.ofNat 64 keep) (newReq - keep) ∗
    MallocngBlock γ retPtr newReq ∗
    heap (physAvail - Pure.reallocPhysCost newReq) (slotsAvail - Pure.reallocSlotsCost newReq)

end

/-! ## 2. Local V4 Tactics & Pure Helpers -/

private theorem select_bool_reduce_sh (c a b : Bool) :
    (if (if (Val.bool c).asBool = true then Val.bool a else Val.bool b).ty = Ty.bool then
      if (Val.bool c).asBool = true then Val.bool a else Val.bool b
    else Val.default Ty.bool) = Val.bool (if c then a else b) := by
  cases c <;> simp [Val.asBool, Val.ty]

private theorem val_asInt_w32_self_sh (v : BitVec 32) : (Val.int .w32 v).asInt .w32 = v := rfl
private theorem val_asInt_w8_self_sh (v : BitVec 8) : (Val.int .w8 v).asInt .w8 = v := rfl

local macro "v4_pure1" : tactic =>
  `(tactic| (
    apply wpOps_pure_eval
    focus (
      simp (config := { failIfUnchanged := false }) only
        [evalCorePureOp, evalBinOp, evalUnOp, evalCmpPred, evalOvfPred,
         envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, envGet_succ_v4,
         val_asInt_self_v4, val_asInt_w32_self_sh, val_asInt_w8_self_sh,
         List.getD_cons_zero, List.getD_cons_succ, List.reverse, List.reverseAux]
      simp (config := { failIfUnchanged := false }) only [select_bool_reduce_sh]
      simp (config := { failIfUnchanged := false }) only [realloc_val_asBool_bool, val_asInt_self_v4]
      rfl)))

local macro "v4_pures" : tactic => `(tactic| repeat v4_pure1)

local macro "v4_args_norm" : tactic =>
  `(tactic| simp (config := { failIfUnchanged := false }) only
      [envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, envGet_succ_v4])

local macro "v4_args" : tactic => `(tactic| (v4_args_norm; rfl))

local macro "v4_cond" : tactic =>
  `(tactic| (simp (config := { failIfUnchanged := false }) only [envGet_zero_v4, envGet_succ_v4]; rw [realloc_val_asBool_bool]))

private theorem add_neg3_64_sh (p : BitVec 64) : p + 0xfffffffffffffffd#64 = p - 3#64 := by bv_omega

private theorem trunc32_ofNat64_sh (n : Nat) :
    BitVec.truncate W.w32.bits (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 64 n).toNat % 2 ^ 32 = (BitVec.ofNat 32 n).toNat
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd n (by decide : 2 ^ 32 ∣ 2 ^ 64)]

private theorem zext32_ofNat64_sh {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.zeroExtend W.w64.bits (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend, BitVec.toNat_setWidth, W.bits,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem lshr64_12_ofNat_sh {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> ((12#64 : BitVec 64).toNat % W.w64.bits) = BitVec.ofNat 64 (n / 4096) := by
  apply BitVec.eq_of_toNat_eq
  have hm : (12#64 : BitVec 64).toNat % W.w64.bits = 12 := by decide
  rw [hm, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n / 4096 < 2 ^ 64),
    Nat.shiftRight_eq_div_pow]

private theorem bv32_add_sub_cancel_l_sh (a b : BitVec 32) : (a + b) - a = b := by bv_omega
private theorem bv32_eq_zero_of_add_eq_sh (a b : BitVec 32) (h : a + b = a) : b = 0#32 := by bv_omega

private theorem ptsTo_split_take_drop (ptr : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (hbs : bs.length ≤ 2 ^ 64) :
    ptsTo ptr .full bs =
      (ptsTo ptr .full (bs.take n) ∗
       ptsTo (ptr + BitVec.ofNat 64 (min bs.length n)) .full (bs.drop n)) := by
  have hlen_take : (bs.take n).length = min bs.length n := by
    rw [List.length_take, Nat.min_comm]
  have hlen_sum : (bs.take n).length + (bs.drop n).length ≤ 2 ^ 64 := by
    rw [← List.length_append, List.take_append_drop]; exact hbs
  conv => lhs; rw [← List.take_append_drop n bs]
  rw [ptsTo_append hlen_sum, hlen_take]

private theorem ptsTo_demote_drop_merge_uninit (ptr : BitVec 64) (bs : List (BitVec 8))
    (oldReq newReq : Nat) (hlen_bs : bs.length ≤ oldReq) (hold_64 : oldReq ≤ 2 ^ 64) :
    let keep := min bs.length newReq
    (ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length)) ⊢
      |==> (ptsTo ptr .full (bs.take newReq) ∗
        ptsToUninit (ptr + BitVec.ofNat 64 keep) (oldReq - keep)) := by
  intro keep
  rw [ptsTo_split_take_drop ptr bs newReq (by omega)]
  have hlen_drop : (bs.drop newReq).length = bs.length - keep := by
    rw [List.length_drop]; dsimp only [keep]; omega
  have hdem : ptsTo (ptr + BitVec.ofNat 64 keep) .full (bs.drop newReq) ⊢
      |==> ptsToUninit (ptr + BitVec.ofNat 64 keep) (bs.length - keep) := by
    simpa only [hlen_drop] using
      ptsTo_uninit_of_full (ptr + BitVec.ofNat 64 keep) (bs.drop newReq)
  refine Entails.trans (show _ ⊢
      ptsTo (ptr + BitVec.ofNat 64 keep) .full (bs.drop newReq) ∗
      (ptsTo ptr .full (bs.take newReq) ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length)) by sep_frame) ?_
  refine Entails.trans (bupd_left_mr hdem) (bupd_mono ?_)
  have ha : (ptr + BitVec.ofNat 64 keep) + BitVec.ofNat 64 (bs.length - keep) =
      ptr + BitVec.ofNat 64 bs.length := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show keep + (bs.length - keep) = bs.length by omega]
  have hmerge :
      (ptsToUninit (ptr + BitVec.ofNat 64 keep) (bs.length - keep) ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length)) =
      ptsToUninit (ptr + BitVec.ofNat 64 keep) (oldReq - keep) := by
    rw [← ha, ← ptsToUninit_add (by omega : (bs.length - keep) + (oldReq - bs.length) ≤ 2 ^ 64),
      show (bs.length - keep) + (oldReq - bs.length) = oldReq - keep by omega]
  rw [← hmerge]; sep_frame

private theorem mmap_any_cost_bounds {newReq off : Nat}
    (hnew_thr : Pure.MMAP_THRESHOLD ≤ newReq) (hoff : off ≤ 255) :
    Pure.mmapAllocPageBytes newReq (16 * off) + 12288 ≤ Pure.reallocPhysCost newReq ∧
    2 ≤ Pure.reallocSlotsCost newReq := by
  have hcost_ge : Pure.mmapAllocPageBytes newReq (16 * off) + 12288 ≤ Pure.reallocPhysCost newReq := by
    unfold Pure.reallocPhysCost Pure.mallocPhysCost
    have hnot : ¬ newReq < Pure.MMAP_THRESHOLD := by omega
    simp only [hnot, ↓reduceIte]
    unfold Pure.mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize
    omega
  have hslots_ge : 2 ≤ Pure.reallocSlotsCost newReq := by
    unfold Pure.reallocSlotsCost Pure.mallocSlotsCost
    by_cases hc : newReq < Pure.MMAP_THRESHOLD <;> simp [hc]
  exact ⟨hcost_ge, hslots_ge⟩

private theorem wp_realloc_any_epilogue_36 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {tailPost : List Val → SepProp}
    {heap : Nat → Nat → SepProp} {γ : GName}
    {bs : List (BitVec 8)} {newReq physAvail slotsAvail : Nat} {retPtr : BitVec 64}
    (hnz : retPtr ≠ 0#64) (hal : retPtr.toNat % 16 = 0)
    (hva : retPtr.toNat + newReq ≤ USER_VA_LIMIT) (h64 : retPtr.toNat + newReq ≤ 2 ^ 64) :
    let keep := min bs.length newReq
    (ptsTo retPtr .full (bs.take newReq) ∗
      ptsToUninit (retPtr + BitVec.ofNat 64 keep) (newReq - keep) ∗
      MallocngBlock γ retPtr newReq ∗
      heap (physAvail - Pure.reallocPhysCost newReq) (slotsAvail - Pure.reallocSlotsCost newReq)) ⊢
    wpBlockTerm (libcReallocArch envCtx cfg onExit) .erased envCtx cfg libc_realloc_l2 ab
      (fun rets => |==> (allocaRes libc_realloc_l2.allocas ab ∗
        reallocAnyV4Post heap γ bs newReq physAvail slotsAvail rets))
      tailPost onExit 36 [.int .w64 retPtr] := by
  intro keep
  refine wp_realloc_epilogue_36_gen ?_
  refine Entails.trans ?_ (bupd_intro _)
  have halloc : allocaRes libc_realloc_l2.allocas ab = emp := rfl
  rw [halloc, emp_sepConj]
  unfold reallocAnyV4Post
  refine Entails.trans ?_ (sepExists_intro _ retPtr)
  exact pure_sepConj_intro_left ⟨rfl, hnz, hal, hva, h64⟩ Entails.rfl

private theorem abiCallOk_with_pers_pre_sh {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx P : SepProp} [SepPersistent ctx]
    {spec : AbiSpec} (hP : ctx ⊢ P)
    (hok : AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed, pre := fun rb => P ∗ spec.pre rb, post := spec.post }) :
    AbiCallOk onExit entry ctx spec := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.mono_pre ?_ (hok rb spec.stackNeed hsp (Nat.le_refl _))
  dsimp only
  refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ hP)) (by sep_frame)

private theorem mallocngHeap_dup_tpidr_sh (γ : GName) (pl : LinkPlacement) (pa sa : Nat) :
    MallocngHeap γ pl pa sa ⊢
      ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ MallocngHeap γ pl pa sa := by
  rw [MallocngHeap_eq_errno_sep]
  refine Entails.trans (sepConj_mono_left _ errnoOwn_dup_tpidr) ?_
  rw [sepExists_sepConj_left]
  exact sepExists_mono fun _ => by sep_frame

private theorem sep_dup_tpidr_of_right_sh {A B : SepProp}
    (hB : B ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ B) :
    (A ∗ B) ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ (A ∗ B) := by
  refine Entails.trans (sepConj_mono_right A hB) ?_
  rw [sepExists_sepConj_right]
  exact sepExists_mono fun _ => by sep_frame

/-! ## 3. General-Size Out-of-Place Fallback (`blk 34 -> blk 35 -> blk 36`) -/

private theorem wp_realloc_fallback_any_34_core {maxReq : Nat}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {tailPost : List Val → SepProp}
    {γ : GName} {pl : LinkPlacement}
    {physAvail slotsAvail oldReq newReq : Nat}
    {ptr : BitVec 64} {bs : List (BitVec 8)}
    (hCallMalloc : envCtx.calls symMallocImpl ccMallocImpl
      (v4SpecOfAbiSpec1 ccMallocImpl cc1_1
        (mallocReqStepSpec (MallocngHeapPAt .gib64 (fun _ _ _ _ _ => True) γ pl)
          (MallocngHeapPAt .gib64 (fun _ _ _ _ _ => True) γ pl)
          (MallocngBlock γ) newReq physAvail slotsAvail 4880 maxReq)))
    (hCallMemcpy : envCtx.calls symMemcpy ccMemcpy
      (v4SpecOfAbiSpec1 ccMemcpy cc3_1 (memcpyVecPrefixSpec (bs.take newReq) (min oldReq newReq))))
    (hCallFree : envCtx.calls symLibcFree ccLibcFree
      (v4SpecOfAbiSpec0 ccLibcFree cc1_0
        (freeBlockVecPrefixSpec (MallocngHeapPAt .gib64 (fun _ _ _ _ _ => True) γ pl)
          (MallocngHeapPAt .gib64 (fun _ _ _ _ _ => True) γ pl)
          (MallocngBlock γ) ptr bs oldReq
          (physAvail - Pure.mallocPhysCost newReq) (slotsAvail - Pure.mallocSlotsCost newReq) 1680)))
    (hptr_nz : ptr ≠ 0#64) (hptr_64 : ptr.toNat + oldReq ≤ 2 ^ 64)
    (hnew_pos : 1 ≤ newReq) (hnew_max : newReq ≤ maxReq) (hmax_lt64 : maxReq < 2 ^ 64)
    (hlen_bs : bs.length ≤ oldReq)
    (hphys_avail : Pure.reallocPhysCost newReq ≤ physAvail)
    (hslots_avail : Pure.reallocSlotsCost newReq ≤ slotsAvail) :
    let P : HeapStatePred := fun _ _ _ _ _ => True
    (ptsTo ptr .full bs ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
      MallocngBlock γ ptr oldReq ∗
      MallocngHeapPAt .gib64 P γ pl physAvail slotsAvail) ⊢
    wpBlockTerm (libcReallocArch envCtx cfg onExit) .erased envCtx cfg libc_realloc_l2 ab
      (fun rets => |==> (allocaRes libc_realloc_l2.allocas ab ∗
        reallocAnyV4Post (MallocngHeapPAt .gib64 P γ pl) γ bs newReq physAvail slotsAvail rets))
      tailPost onExit 34
      [.int .w64 (BitVec.ofNat 64 newReq), .int .w64 ptr, .int .w64 (ptr + BitVec.ofNat 64 oldReq)] := by
  intro P
  have ⟨hm_phys, hm_slots, _, _⟩ :=
    Pure.realloc_fallback_budget_bounds (oldReq := oldReq) hphys_avail hslots_avail
  have hptr_pos : 0 < ptr.toNat :=
    Nat.pos_of_ne_zero (fun h => hptr_nz (BitVec.eq_of_toNat_eq h))
  have hnew_toNat : (BitVec.ofNat 64 newReq).toNat = newReq := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hold_toNat : (BitVec.ofNat 64 oldReq).toNat = oldReq := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let copyLen := min oldReq newReq
  let keep := min bs.length newReq
  let bsKeep := bs.take newReq
  have hbsKeep_len : bsKeep.length = keep := by
    dsimp only [bsKeep, keep]; rw [List.length_take, Nat.min_comm]
  have hcopy_toNat : (BitVec.ofNat 64 copyLen).toNat = copyLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- Step `blk 34`: `__libc_malloc_impl(newReq)`
  prog_enter
  prog_steps
  let malSpec := v4SpecOfAbiSpec1 ccMallocImpl cc1_1
    (mallocReqStepSpec (MallocngHeapPAt .gib64 P γ pl) (MallocngHeapPAt .gib64 P γ pl)
      (MallocngBlock γ) newReq physAvail slotsAvail 4880 maxReq)
  refine Entails.trans (Q := malSpec.pre _ ∗
      (ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        MallocngBlock γ ptr oldReq)) ?_
    (wpOps_cons_call_1_frame_v5 (spec := malSpec)
      (QPost := fun newPtr =>
        ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
        ptsToUninit newPtr newReq ∗ MallocngBlock γ newPtr newReq ∗
        MallocngHeapPAt .gib64 P γ pl (physAvail - Pure.mallocPhysCost newReq)
          (slotsAvail - Pure.mallocSlotsCost newReq))
      rfl hCallMalloc ?_ ?_)
  · simp only [envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4]
    have hPreEq : malSpec.pre [.int .w64 (BitVec.ofNat 64 newReq)] =
        (⌜(BitVec.ofNat 64 newReq).toNat = newReq ∧ 1 ≤ newReq ∧ newReq ≤ maxReq ∧
          Pure.mallocPhysCost newReq ≤ physAvail ∧ Pure.mallocSlotsCost newReq ≤ slotsAvail⌝ ∗
          MallocngHeapPAt .gib64 P γ pl physAvail slotsAvail) := rfl
    rw [hPreEq, hnew_toNat]
    have hp : newReq = newReq ∧ 1 ≤ newReq ∧ newReq ≤ maxReq ∧
        Pure.mallocPhysCost newReq ≤ physAvail ∧ Pure.mallocSlotsCost newReq ≤ slotsAvail :=
      ⟨rfl, hnew_pos, hnew_max, hm_phys, hm_slots⟩
    sep_frame
  · intro rets
    simp only [envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4]
    dsimp only [malSpec, v4SpecOfAbiSpec1]
    refine sepExists_mono fun newPtr => sepConj_mono_right _ ?_
    have hPostEq :
        (mallocReqStepSpec (MallocngHeapPAt .gib64 P γ pl) (MallocngHeapPAt .gib64 P γ pl)
          (MallocngBlock γ) newReq physAvail slotsAvail 4880 maxReq).post
          (writeCallConvLocs {} cc1_1.argLocs [.int .w64 (BitVec.ofNat 64 newReq)])
          (writeCallConvLocs {} [.x 0] [.int .w64 newPtr]) =
        (⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + (BitVec.ofNat 64 newReq).toNat ≤ USER_VA_LIMIT ∧
          newPtr.toNat + (BitVec.ofNat 64 newReq).toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit newPtr (BitVec.ofNat 64 newReq).toNat ∗
          MallocngBlock γ newPtr (BitVec.ofNat 64 newReq).toNat ∗
          MallocngHeapPAt .gib64 P γ pl (physAvail - Pure.mallocPhysCost (BitVec.ofNat 64 newReq).toNat)
            (slotsAvail - Pure.mallocSlotsCost (BitVec.ofNat 64 newReq).toNat)) := rfl
    rw [hPostEq, hnew_toNat]; exact Entails.rfl
  intro newPtr
  refine Entails.trans (show _ ⊢
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      (ptsToUninit newPtr newReq ∗ MallocngBlock γ newPtr newReq ∗
        MallocngHeapPAt .gib64 P γ pl (physAvail - Pure.mallocPhysCost newReq)
          (slotsAvail - Pure.mallocSlotsCost newReq) ∗
        ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        MallocngBlock γ ptr oldReq) by sep_frame) ?_
  refine pure_sepConj_elim_left fun ⟨hnp_nz, hnp_al, hnp_va, hnp_64⟩ => ?_
  prog_steps
  simp only [beq_iff_eq, hnp_nz, ↓reduceIte]
  -- Step `blk 35`: `memcpy(newPtr, ptr, min oldReq newReq)` then `__libc_free(ptr)`
  prog_enter
  prog_steps
  have hsub_old : (ptr + BitVec.ofNat 64 oldReq) - ptr = BitVec.ofNat 64 oldReq := by bv_omega
  have hsel_min :
      (if (BitVec.ofNat 64 oldReq).ule (BitVec.ofNat 64 newReq) = true then
        BitVec.ofNat 64 oldReq
      else BitVec.ofNat 64 newReq) =
      BitVec.ofNat 64 copyLen := by
    simp only [BitVec.ule, hold_toNat, hnew_toNat, decide_eq_true_eq]
    by_cases hle : oldReq ≤ newReq
    · simp only [hle, ↓reduceIte]; congr 1; dsimp only [copyLen]; omega
    · simp only [hle, ↓reduceIte]; congr 1; dsimp only [copyLen]; omega
  -- Split destination `[newPtr, newPtr + newReq)` at `copyLen`
  have hsplit_np : ptsToUninit newPtr newReq =
      (ptsToUninit newPtr copyLen ∗ ptsToUninit (newPtr + BitVec.ofNat 64 copyLen) (newReq - copyLen)) := by
    conv => lhs; rw [show newReq = copyLen + (newReq - copyLen) by dsimp only [copyLen]; omega]
    exact ptsToUninit_add (by omega)
  -- Split source `[ptr, ptr + oldReq)` into `copyLen`-prefix (for `memcpy`) + framed tail `SrcTail`
  let SrcTail : SepProp :=
    if newReq ≤ bs.length then
      ptsTo (ptr + BitVec.ofNat 64 newReq) .full (bs.drop newReq) ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length)
    else
      ptsToUninit (ptr + BitVec.ofNat 64 copyLen) (oldReq - copyLen)
  have hsrc_split :
      (ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length)) =
      (ptsTo ptr .full bsKeep ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bsKeep.length) (copyLen - bsKeep.length) ∗
        SrcTail) := by
    dsimp only [SrcTail]
    by_cases hle : newReq ≤ bs.length
    · simp only [hle, ↓reduceIte]
      have hcopy_eq : copyLen = newReq := by dsimp only [copyLen]; omega
      have hkeep_eq : keep = newReq := by dsimp only [keep]; omega
      rw [hbsKeep_len, hcopy_eq, hkeep_eq, Nat.sub_self, ptsToUninit_zero, emp_sepConj]
      have hs := ptsTo_split_take_drop ptr bs newReq (by omega)
      rw [show min bs.length newReq = newReq by omega] at hs
      conv => lhs; rw [hs]
      dsimp only [bsKeep]
      exact Entails.antisymm (by sep_frame) (by sep_frame)
    · simp only [hle, ↓reduceIte]
      have htake_eq : bsKeep = bs := List.take_of_length_le (by omega)
      have hkeep_eq : keep = bs.length := by dsimp only [keep]; omega
      rw [htake_eq]
      have hu : ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) =
          (ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (copyLen - bs.length) ∗
            ptsToUninit (ptr + BitVec.ofNat 64 copyLen) (oldReq - copyLen)) := by
        have h1 : oldReq - bs.length = (copyLen - bs.length) + (oldReq - copyLen) := by
          dsimp only [copyLen]; omega
        have h2 : (ptr + BitVec.ofNat 64 bs.length) + BitVec.ofNat 64 (copyLen - bs.length) =
            ptr + BitVec.ofNat 64 copyLen := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add,
            show bs.length + (copyLen - bs.length) = copyLen by dsimp only [copyLen]; omega]
        conv => lhs; rw [h1]
        rw [ptsToUninit_add (by omega), h2]
      rw [hu]
  let cpSpec := v4SpecOfAbiSpec1 ccMemcpy cc3_1 (memcpyVecPrefixSpec bsKeep copyLen)
  refine Entails.trans (Q := cpSpec.pre _ ∗
      (SrcTail ∗ ptsToUninit (newPtr + BitVec.ofNat 64 copyLen) (newReq - copyLen) ∗
        MallocngBlock γ newPtr newReq ∗ MallocngBlock γ ptr oldReq ∗
        MallocngHeapPAt .gib64 P γ pl (physAvail - Pure.mallocPhysCost newReq)
          (slotsAvail - Pure.mallocSlotsCost newReq))) ?_
    (wpOps_cons_call_1_frame_v5 (spec := cpSpec)
      (QPost := fun _ =>
        ptsTo newPtr .full bsKeep ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 bsKeep.length) (copyLen - bsKeep.length) ∗
        ptsTo ptr .full bsKeep ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bsKeep.length) (copyLen - bsKeep.length))
      rfl hCallMemcpy ?_ ?_)
  · simp only [envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, envGet_succ_v4,
      hsub_old, hsel_min]
    have hPreEq : cpSpec.pre [.int .w64 newPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 copyLen)] =
        (⌜bsKeep.length ≤ copyLen ∧ (BitVec.ofNat 64 copyLen).toNat = copyLen ∧
          newPtr.toNat + copyLen ≤ 2 ^ 64 ∧ ptr.toNat + copyLen ≤ 2 ^ 64⌝ ∗
          ptsToUninit newPtr copyLen ∗ ptsTo ptr .full bsKeep ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bsKeep.length) (copyLen - bsKeep.length)) := rfl
    rw [hPreEq, hcopy_toNat, hsplit_np]
    have hp : bsKeep.length ≤ copyLen ∧ copyLen = copyLen ∧
        newPtr.toNat + copyLen ≤ 2 ^ 64 ∧ ptr.toNat + copyLen ≤ 2 ^ 64 :=
      ⟨by rw [hbsKeep_len]; dsimp only [keep, copyLen]; omega, rfl,
       by dsimp only [copyLen]; omega, by dsimp only [copyLen]; omega⟩
    refine Entails.trans (show _ ⊢
        (ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length)) ∗
        (ptsToUninit newPtr copyLen ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 copyLen) (newReq - copyLen) ∗
          MallocngBlock γ newPtr newReq ∗ MallocngBlock γ ptr oldReq ∗
          MallocngHeapPAt .gib64 P γ pl (physAvail - Pure.mallocPhysCost newReq)
            (slotsAvail - Pure.mallocSlotsCost newReq)) by sep_frame) ?_
    rw [hsrc_split]; sep_frame
  · intro rets
    simp only [envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, envGet_succ_v4,
      hsub_old, hsel_min]
    dsimp only [cpSpec, v4SpecOfAbiSpec1]
    refine sepExists_mono fun rv' => sepConj_mono_right _ ?_
    have hPostEq :
        (memcpyVecPrefixSpec bsKeep copyLen).post
          (writeCallConvLocs {} cc3_1.argLocs
            [.int .w64 newPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 copyLen)])
          (writeCallConvLocs {} [.x 0] [.int .w64 rv']) =
        (⌜rv' = newPtr⌝ ∗ ptsTo newPtr .full bsKeep ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 bsKeep.length) (copyLen - bsKeep.length) ∗
          ptsTo ptr .full bsKeep ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bsKeep.length) (copyLen - bsKeep.length)) := rfl
    rw [hPostEq]; sep_frame
  intro _
  prog_steps
  let frSpec := v4SpecOfAbiSpec0 ccLibcFree cc1_0
    (freeBlockVecPrefixSpec (MallocngHeapPAt .gib64 P γ pl) (MallocngHeapPAt .gib64 P γ pl)
      (MallocngBlock γ) ptr bs oldReq
      (physAvail - Pure.mallocPhysCost newReq) (slotsAvail - Pure.mallocSlotsCost newReq) 1680)
  have hmerge_np :
      (ptsToUninit (newPtr + BitVec.ofNat 64 bsKeep.length) (copyLen - bsKeep.length) ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 copyLen) (newReq - copyLen)) =
      ptsToUninit (newPtr + BitVec.ofNat 64 keep) (newReq - keep) := by
    rw [hbsKeep_len]
    have ha : (newPtr + BitVec.ofNat 64 keep) + BitVec.ofNat 64 (copyLen - keep) =
        newPtr + BitVec.ofNat 64 copyLen := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        show keep + (copyLen - keep) = copyLen by dsimp only [keep, copyLen]; omega]
    rw [← ha,
      ← ptsToUninit_add (by dsimp only [keep, copyLen]; omega : (copyLen - keep) + (newReq - copyLen) ≤ 2 ^ 64),
      show (copyLen - keep) + (newReq - copyLen) = newReq - keep by dsimp only [keep, copyLen]; omega]
  refine Entails.trans (Q := frSpec.pre _ ∗
      (ptsTo newPtr .full bsKeep ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 keep) (newReq - keep) ∗
        MallocngBlock γ newPtr newReq)) ?_
    (wpOps_cons_call_0_frame_v5 (spec := frSpec)
      (QPost := MallocngHeapPAt .gib64 P γ pl
        (physAvail - Pure.mallocPhysCost newReq + Pure.freePhysRefund oldReq)
        (slotsAvail - Pure.mallocSlotsCost newReq))
      rfl hCallFree ?_ ?_)
  · simp only [envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4]
    have hPreEq : frSpec.pre [.int .w64 ptr] =
        (⌜ptr = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ 2 ^ 64⌝ ∗
          ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          MallocngBlock γ ptr oldReq ∗
          MallocngHeapPAt .gib64 P γ pl (physAvail - Pure.mallocPhysCost newReq)
            (slotsAvail - Pure.mallocSlotsCost newReq)) := rfl
    rw [hPreEq, ← hmerge_np]
    have hp : ptr = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ 2 ^ 64 :=
      ⟨rfl, hptr_nz, hlen_bs, by omega⟩
    refine Entails.trans (show _ ⊢
        (ptsTo ptr .full bsKeep ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bsKeep.length) (copyLen - bsKeep.length) ∗
          SrcTail) ∗
        (ptsTo newPtr .full bsKeep ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 bsKeep.length) (copyLen - bsKeep.length) ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 copyLen) (newReq - copyLen) ∗
          MallocngBlock γ newPtr newReq ∗ MallocngBlock γ ptr oldReq ∗
          MallocngHeapPAt .gib64 P γ pl (physAvail - Pure.mallocPhysCost newReq)
            (slotsAvail - Pure.mallocSlotsCost newReq)) by sep_frame) ?_
    rw [← hsrc_split]; sep_frame
  · intro rets
    simp only [envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4]
    dsimp only [frSpec, v4SpecOfAbiSpec0]
    exact Entails.rfl
  prog_steps_block
  have hheap_mono :
      MallocngHeapPAt .gib64 P γ pl
        (physAvail - Pure.mallocPhysCost newReq + Pure.freePhysRefund oldReq)
        (slotsAvail - Pure.mallocSlotsCost newReq) ⊢
      MallocngHeapPAt .gib64 P γ pl
        (physAvail - Pure.reallocPhysCost newReq)
        (slotsAvail - Pure.reallocSlotsCost newReq) :=
    MallocngHeapPAt_mono HeapStatePred.shiftMono_true
      (by unfold Pure.reallocPhysCost; omega) (by unfold Pure.reallocSlotsCost; omega)
  have halloc : allocaRes libc_realloc_l2.allocas ab = emp := rfl
  rw [halloc]
  refine Entails.trans (sepConj_mono_left _ hheap_mono) ?_
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans ?_ (sepConj_mono_right emp (sepExists_intro _ newPtr))
  have hp : ([Val.int .w64 newPtr] = [.int .w64 newPtr] ∧
      newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64) :=
    ⟨rfl, hnp_nz, hnp_al, hnp_va, hnp_64⟩
  sep_frame

private theorem wp_realloc_fallback_any_34 {maxReq : Nat}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {tailPost : List Val → SepProp}
    {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos idx allocId oldReq newReq off : Nat}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {info : Pure.BlockInfo}
    (hCallMalloc : envCtx.calls symMallocImpl ccMallocImpl
      (v4SpecOfAbiSpec1 ccMallocImpl cc1_1
        (mallocReqStepSpec (MallocngHeapPAt .gib64 (fun _ _ _ _ _ => True) γ pl)
          (MallocngHeapPAt .gib64 (fun _ _ _ _ _ => True) γ pl)
          (MallocngBlock γ) newReq physAvail slotsAvail 4880 maxReq)))
    (hCallMemcpy : envCtx.calls symMemcpy ccMemcpy
      (v4SpecOfAbiSpec1 ccMemcpy cc3_1 (memcpyVecPrefixSpec (bs.take newReq) (min oldReq newReq))))
    (hCallFree : envCtx.calls symLibcFree ccLibcFree
      (v4SpecOfAbiSpec0 ccLibcFree cc1_0
        (freeBlockVecPrefixSpec (MallocngHeapPAt .gib64 (fun _ _ _ _ _ => True) γ pl)
          (MallocngHeapPAt .gib64 (fun _ _ _ _ _ => True) γ pl)
          (MallocngBlock γ) ptr bs oldReq
          (physAvail - Pure.mallocPhysCost newReq) (slotsAvail - Pure.mallocSlotsCost newReq) 1680)))
    (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit .gib64)
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0) (hptr_64 : ptr.toNat + oldReq ≤ 2 ^ 64)
    (hinfo_ptr : info.ptr = ptr) (hinfo_req : info.reqSize = oldReq)
    (hnew_pos : 1 ≤ newReq) (hnew_max : newReq ≤ maxReq) (hmax_lt64 : maxReq < 2 ^ 64)
    (hlen_bs : bs.length ≤ oldReq)
    (hphys_avail : Pure.reallocPhysCost newReq ≤ physAvail)
    (hslots_avail : Pure.reallocSlotsCost newReq ≤ slotsAvail) :
    let P : HeapStatePred := fun _ _ _ _ _ => True
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let offset16 := idx * (g.stride / 16) + off
    (ptsTo ptr .full bs ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
      ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
      ghostNatMapAuth γ st.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
      ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
      activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
      activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
      groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
      sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt .gib64 g ∗
      sepList (groupSepAt .gib64) (Pure.eraseAt st.groups gPos) ∗
      physMem (physAvail + physExtra) ∗ vaSlotsAt .gib64 (slotsAvail + slotsExtra)) ⊢
    wpBlockTerm (libcReallocArch envCtx cfg onExit) .erased envCtx cfg libc_realloc_l2 ab
      (fun rets => |==> (allocaRes libc_realloc_l2.allocas ab ∗
        reallocAnyV4Post (MallocngHeapPAt .gib64 P γ pl) γ bs newReq physAvail slotsAvail rets))
      tailPost onExit 34
      [.int .w64 (BitVec.ofNat 64 newReq), .int .w64 ptr, .int .w64 (ptr + BitVec.ofNat 64 oldReq)] := by
  intro P g remSlack offset16
  have hreas := reassemble_heap_and_block_p_at (vg := .gib64) (P := P) (γ := γ) (pl := pl)
    (slotsAvail := slotsAvail) (slotsExtra := slotsExtra)
    (retiredIds := retiredIds) hinv hcap trivial hgPos hidx hsl hptr hptr_nz hptr_al hptr_64
    hinfo_ptr hinfo_req
  refine Entails.trans ?_
    (wp_realloc_fallback_any_34_core (maxReq := maxReq) hCallMalloc hCallMemcpy hCallFree
      hptr_nz hptr_64 hnew_pos hnew_max hmax_lt64 hlen_bs hphys_avail hslots_avail)
  exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hreas)) (by sep_frame)

/-! ## 4. General-Size In-Place Resize (`blk 40 .. blk 44 -> blk 36`) -/

private theorem wp_realloc_inplace_any_40
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {tailPost : List Val → SepProp}
    {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos idx allocId oldReq newReq off : Nat}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {info : Pure.BlockInfo}
    (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit .gib64)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0)
    (hlen_bs : bs.length ≤ oldReq)
    (hfit_max : newReq ≤ ((st.groups[gPos]'hgPos).stride - 4) - 16 * off)
    (hnew_thr : newReq ≤ 131051) :
    let P : HeapStatePred := fun _ _ _ _ _ => True
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let maxReq := (g.stride - 4) - 16 * off
    let offset16 := idx * (g.stride / 16) + off
    (ptsTo ptr .full bs ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
      ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
      ghostNatMapAuth γ st.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
      ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
      activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
      activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
      groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
      sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt .gib64 g ∗
      sepList (groupSepAt .gib64) (Pure.eraseAt st.groups gPos) ∗
      physMem (physAvail + physExtra) ∗ vaSlotsAt .gib64 (slotsAvail + slotsExtra)) ⊢
    wpBlockTerm (libcReallocArch envCtx cfg onExit) .erased envCtx cfg libc_realloc_l2 ab
      (fun rets => |==> (allocaRes libc_realloc_l2.allocas ab ∗
        reallocAnyV4Post (MallocngHeapPAt .gib64 P γ pl) γ bs newReq physAvail slotsAvail rets))
      tailPost onExit 40
      [.int .w64 (BitVec.ofNat 64 newReq),
       .int .w64 ptr,
       .int .w64 (BitVec.ofNat 64 maxReq),
       .int .w64 (BitVec.ofNat 64 idx),
       .int .w64 (g.slotEndAddr idx)] := by
  intro P g remSlack maxReq offset16
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hidx_lt32 : idx < 32 := Nat.lt_of_le_of_lt (Nat.le_trans hsf.idx_le_act hsf.act_le_last) hsf.last_lt32
  have hstr_lt : g.stride < 2 ^ 31 := hinv.stride_lt_2pow31 g hg_mem hsc48
  let keep := min bs.length newReq
  let newRemSlack := maxReq - newReq
  have hfit_old : 16 * off + oldReq + 4 ≤ g.stride := hsf.fit_stride
  have hfit_max_g : newReq ≤ (g.stride - 4) - 16 * off := hfit_max
  have hnewRem_eq : newRemSlack = (g.stride - 4) - (16 * off + newReq) := by
    dsimp only [newRemSlack, maxReq]; omega
  have hmax_lt : maxReq < 2 ^ 31 := by dsimp only [maxReq]; omega
  have hnewRem_lt : newRemSlack < 2 ^ 31 := by dsimp only [newRemSlack]; omega
  let slotEnd := g.slotEndAddr idx
  let pEndOld := ptr + BitVec.ofNat 64 oldReq
  let pEndNew := ptr + BitVec.ofNat 64 newReq
  have hva_lim_eq : Pure.PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl
  have hva_end : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride + 1 ≤ USER_VA_LIMIT := by
    rw [← hva_lim_eq]; exact hsf.va_end_le
  have hcnt_pos : idx + 1 ≤ g.lastIdx + 1 := by
    have := hsf.idx_le_act; have := hsf.act_le_last; omega
  have hmul_le : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride := Nat.mul_le_mul_right _ hcnt_pos
  have hidx_mul_le : idx * g.stride + g.stride ≤ (g.lastIdx + 1) * g.stride := by
    rw [← Nat.succ_mul idx g.stride]; exact hmul_le
  have hva_lim : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hptr_g : ptr = g.groupAddr + BitVec.ofNat 64 (16 + idx * g.stride + 16 * off) := by
    change ptr = st.groups[gPos].groupAddr + BitVec.ofNat 64 (16 + idx * st.groups[gPos].stride + 16 * off)
    rw [hptr]; dsimp only [Pure.GroupDesc.slotAddr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hptr_tn : ptr.toNat = g.groupAddr.toNat + 16 + idx * g.stride + 16 * off := by
    rw [hptr_g, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride + 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + idx * g.stride + 16 * off) < 2 ^ 64)]; omega
  have hptr_va : ptr.toNat + newReq ≤ USER_VA_LIMIT := by omega
  have hptr_64 : ptr.toNat + newReq ≤ 2 ^ 64 := by omega
  have hpEndOld_add : pEndOld + BitVec.ofNat 64 remSlack = slotEnd := by
    dsimp only [pEndOld, slotEnd]
    rw [hptr_g]; unfold Pure.GroupDesc.slotEndAddr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; dsimp only [remSlack]; rw [Nat.succ_mul idx g.stride]
    have : 16 * off + oldReq + 4 ≤ g.stride := hfit_old
    omega
  have hpEndNew_eq_sub : slotEnd - BitVec.ofNat 64 newRemSlack = pEndNew := by
    have hadd : pEndNew + BitVec.ofNat 64 newRemSlack = slotEnd := by
      dsimp only [pEndNew, slotEnd]
      rw [hptr_g]; unfold Pure.GroupDesc.slotEndAddr
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; rw [hnewRem_eq, Nat.succ_mul idx g.stride]
      have : newReq ≤ (g.stride - 4) - 16 * off := hfit_max_g
      have : 16 * off + oldReq + 4 ≤ g.stride := hfit_old
      omega
    rw [← hadd, BitVec.add_sub_cancel]
  -- Collapse old suffix, demote `bs.drop newReq`, and advance ghost map
  let st' := Pure.inPlaceResizeState st gPos idx allocId newReq off
  let newInfo : Pure.BlockInfo := {
    ptr := g.slotAddr idx + BitVec.ofNat 64 (16 * off)
    reqSize := newReq
    groupId := g.groupId
    slotIdx := idx
    offUnits := off
    sc := g.sc
    mapPages := g.mapPages
  }
  have ⟨hinv', htbl', hma_len', hphys_sum'⟩ :=
    Pure.inPlaceResize_inv (newReq := newReq) hinv hgPos hidx hsl hsc48
      (by change newReq < 131052; omega) (by dsimp only [g] at *; omega)
  have hrem_collapse := activeSlotSuffixSep_to_uninit pEndOld slotEnd
    (by dsimp only [remSlack]; omega) hpEndOld_add
  have hdem_payload := ptsTo_demote_drop_merge_uninit ptr bs oldReq newReq hlen_bs (by omega)
  have huninit_resplit :
      (ptsToUninit (ptr + BitVec.ofNat 64 keep) (oldReq - keep) ∗
        ptsToUninit pEndOld remSlack) =
      (ptsToUninit (ptr + BitVec.ofNat 64 keep) (newReq - keep) ∗
        ptsToUninit pEndNew newRemSlack) := by
    have ha1 : (ptr + BitVec.ofNat 64 keep) + BitVec.ofNat 64 (oldReq - keep) = pEndOld := by
      dsimp only [pEndOld]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        show keep + (oldReq - keep) = oldReq by dsimp only [keep]; omega]
    have ha2 : (ptr + BitVec.ofNat 64 keep) + BitVec.ofNat 64 (newReq - keep) = pEndNew := by
      dsimp only [pEndNew]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        show keep + (newReq - keep) = newReq by dsimp only [keep]; omega]
    have hlen_eq : (oldReq - keep) + remSlack = (newReq - keep) + newRemSlack := by
      dsimp only [remSlack, newRemSlack, maxReq, keep]; omega
    rw [← ha1, ← ptsToUninit_add (by dsimp only [remSlack, keep]; omega),
      hlen_eq, ptsToUninit_add (by dsimp only [keep]; omega), ha2]
  have hghost_upd :
      (ghostNatMapAuth γ st.allocTable ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info)) ⊢
        |==> (ghostNatMapAuth γ st'.allocTable ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo)) := by
    rw [htbl']; exact ghostNatMap_update (γ := γ) (Pure.encodeBlockInfo info) (Pure.encodeBlockInfo newInfo)
  let RestInv : SepProp :=
    ptsTo ptr .full (bs.take newReq) ∗
    ptsToUninit (ptr + BitVec.ofNat 64 keep) (newReq - keep) ∗
    ghostNatMapAuth γ st'.allocTable ∗
    ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
    protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
    sepList (metaAreaSep st.secret) st.metaAreas ∗
    sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
    ptsToU8 (ptr - 4#64) .full 0#8 ∗
    ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
    activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
    groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
    sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt .gib64 g ∗
    sepList (groupSepAt .gib64) (Pure.eraseAt st.groups gPos) ∗
    physMem (physAvail + physExtra) ∗ vaSlotsAt .gib64 (slotsAvail + slotsExtra)
  have hBupd_prep :
      (ptsTo ptr .full bs ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
        protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
        ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
        activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
        activeSlotSuffixSep pEndOld slotEnd remSlack ∗
        groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
        sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt .gib64 g ∗
        sepList (groupSepAt .gib64) (Pure.eraseAt st.groups gPos) ∗
        physMem (physAvail + physExtra) ∗ vaSlotsAt .gib64 (slotsAvail + slotsExtra)) ⊢
      |==> (ptsToUninit pEndNew newRemSlack ∗
        ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗ RestInv) := by
    rw [ibHeaderBytes_split_b3]
    have hall_upd := bupd_both_mr (bupd_both_mr hghost_upd hrem_collapse) hdem_payload
    let Frame : SepProp :=
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
      ptsToU8 (ptr - 4#64) .full 0#8 ∗
      ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
      ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
      activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
      groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
      sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt .gib64 g ∗
      sepList (groupSepAt .gib64) (Pure.eraseAt st.groups gPos) ∗
      physMem (physAvail + physExtra) ∗ vaSlotsAt .gib64 (slotsAvail + slotsExtra)
    refine Entails.trans (show _ ⊢
        (((ghostNatMapAuth γ st.allocTable ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info)) ∗
          activeSlotSuffixSep pEndOld slotEnd remSlack) ∗
          (ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length))) ∗
        Frame by dsimp only [Frame]; sep_frame) ?_
    refine Entails.trans (bupd_left_mr hall_upd) (bupd_mono ?_)
    refine Entails.trans (show _ ⊢
        (ptsToUninit (ptr + BitVec.ofNat 64 keep) (oldReq - keep) ∗ ptsToUninit pEndOld remSlack) ∗
        (ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
          ptsTo ptr .full (bs.take newReq) ∗
          ghostNatMapAuth γ st'.allocTable ∗
          ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
          protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
          sepList (metaAreaSep st.secret) st.metaAreas ∗
          sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
          ptsToU8 (ptr - 4#64) .full 0#8 ∗
          ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
          activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
          groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt .gib64 g ∗
          sepList (groupSepAt .gib64) (Pure.eraseAt st.groups gPos) ∗
          physMem (physAvail + physExtra) ∗ vaSlotsAt .gib64 (slotsAvail + slotsExtra)) by
      dsimp only [Frame]; sep_frame) ?_
    rw [huninit_resplit]; dsimp only [RestInv]; sep_frame
  -- Reassemble postcondition
  have hpost_reasm :
      (ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx newRemSlack) ∗
        activeSlotSuffixSep pEndNew slotEnd newRemSlack ∗ RestInv) ⊢
      |==> (allocaRes libc_realloc_l2.allocas ab ∗
        reallocAnyV4Post (MallocngHeapPAt .gib64 P γ pl) γ bs newReq physAvail slotsAvail [.int .w64 ptr]) := by
    let g' : Pure.GroupDesc := { g with slots := g.slots.set idx (.userAlloc allocId newReq off) }
    have hst'_eq : st' = { st with groups := st.groups.set gPos g' } := by
      simp [st', Pure.inPlaceResizeState, hgPos, g, g']
    have hpEnd_eq : g.slotAddr idx + BitVec.ofNat 64 (16 * off + newReq) = pEndNew := by
      dsimp only [pEndNew]; rw [hptr, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hslot'_eq :
        (ptsToU8 (ptr - 4#64) .full 0#8 ∗
          ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx newRemSlack) ∗
          ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
          activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
          activeSlotSuffixSep pEndNew slotEnd newRemSlack) =
        slotSep g (.userAlloc allocId newReq off, idx) := by
      have hib := ibHeaderBytes_split_b3 ptr idx newRemSlack offset16
      have hexp := activeSlotPrefixSep_expose_ibHdr (g.slotAddr idx) idx newRemSlack (idx * (g.stride / 16)) off
      dsimp only at hexp; rw [← hptr] at hexp
      unfold slotSep; dsimp only [offset16, slotEnd] at hib ⊢
      rw [hpEnd_eq, ← hnewRem_eq, hexp, hib]; exact Entails.antisymm (by sep_frame) (by sep_frame)
    have hgroups_eq :
        (slotSep g (.userAlloc allocId newReq off, idx) ∗ groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt .gib64 g ∗
          sepList (groupSepAt .gib64) (Pure.eraseAt st.groups gPos)) =
        sepList (groupSepAt .gib64) st'.groups := by
      rw [hst'_eq]; dsimp only
      have hrep := groupSepAt_replace_slot (vg := .gib64) g idx hidx (.userAlloc allocId newReq off)
      change _ = sepList (groupSepAt .gib64) (st.groups.set gPos g')
      rw [← sepList_set (groupSepAt .gib64) st.groups gPos hgPos g']; unfold Pure.eraseAt at hrep ⊢
      rw [← hrep]; exact Entails.antisymm (by sep_frame) (by sep_frame)
    have hctx_eq : mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st =
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' := by
      rw [hst'_eq]; exact (mallocCtxSep_set_group _ st gPos hgPos g' rfl rfl).symm
    have hblk_intro : ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ⊢
        MallocngBlock γ ptr newReq := by
      unfold MallocngBlock
      refine Entails.trans ?_ (sepExists_intro _ allocId)
      refine Entails.trans ?_ (sepExists_intro _ newInfo)
      exact pure_sepConj_intro_left ⟨hptr_nz, hptr_al, hptr_64, hptr.symm, rfl⟩ Entails.rfl
    have hcap' : 4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + physExtra ≤ maxHeapPhysInit .gib64 := by
      dsimp only [st']; rw [hma_len', hphys_sum']; exact hcap
    have hheap_intro :
        (ghostNatMapAuth γ st'.allocTable ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
          protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
          sepList (metaAreaSep st.secret) st.metaAreas ∗
          sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
          sepList (groupSepAt .gib64) st'.groups ∗
          physMem (physAvail + physExtra) ∗ vaSlotsAt .gib64 (slotsAvail + slotsExtra)) ⊢
        MallocngHeapPAt .gib64 P γ pl
          (physAvail - Pure.reallocPhysCost newReq) (slotsAvail - Pure.reallocSlotsCost newReq) := by
      refine Entails.trans ?_ (MallocngHeapPAt_mono HeapStatePred.shiftMono_true
        (Nat.sub_le _ _) (Nat.sub_le _ _))
      unfold MallocngHeapPAt
      refine Entails.trans ?_ (sepExists_intro _ st')
      refine Entails.trans ?_ (sepExists_intro _ physExtra)
      refine Entails.trans ?_ (sepExists_intro _ slotsExtra)
      refine Entails.trans ?_ (sepExists_intro _ retiredIds)
      refine pure_sepConj_intro_left ⟨hinv', hcap', trivial⟩ ?_
      rw [hst'_eq]; sep_frame
    dsimp only [RestInv]
    refine Entails.trans (show _ ⊢
        (ptsToU8 (ptr - 4#64) .full 0#8 ∗
          ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx newRemSlack) ∗
          ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
          activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
          activeSlotSuffixSep pEndNew slotEnd newRemSlack) ∗
        (ptsTo ptr .full (bs.take newReq) ∗
          ptsToUninit (ptr + BitVec.ofNat 64 keep) (newReq - keep) ∗
          ghostNatMapAuth γ st'.allocTable ∗
          ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
          protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
          sepList (metaAreaSep st.secret) st.metaAreas ∗
          sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
          groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt .gib64 g ∗
          sepList (groupSepAt .gib64) (Pure.eraseAt st.groups gPos) ∗
          physMem (physAvail + physExtra) ∗ vaSlotsAt .gib64 (slotsAvail + slotsExtra)) by sep_frame) ?_
    rw [hslot'_eq, hctx_eq]
    refine Entails.trans (show _ ⊢
        (slotSep g (.userAlloc allocId newReq off, idx) ∗ groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt .gib64 g ∗
          sepList (groupSepAt .gib64) (Pure.eraseAt st.groups gPos)) ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ∗
        (ptsTo ptr .full (bs.take newReq) ∗
          ptsToUninit (ptr + BitVec.ofNat 64 keep) (newReq - keep) ∗
          ghostNatMapAuth γ st'.allocTable ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
          protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
          sepList (metaAreaSep st.secret) st.metaAreas ∗
          sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
          physMem (physAvail + physExtra) ∗ vaSlotsAt .gib64 (slotsAvail + slotsExtra)) by sep_frame) ?_
    rw [hgroups_eq]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hblk_intro)) ?_
    refine Entails.trans (show _ ⊢
        (ghostNatMapAuth γ st'.allocTable ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
          protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
          sepList (metaAreaSep st.secret) st.metaAreas ∗
          sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
          sepList (groupSepAt .gib64) st'.groups ∗
          physMem (physAvail + physExtra) ∗ vaSlotsAt .gib64 (slotsAvail + slotsExtra)) ∗
        (ptsTo ptr .full (bs.take newReq) ∗
          ptsToUninit (ptr + BitVec.ofNat 64 keep) (newReq - keep) ∗
          MallocngBlock γ ptr newReq) by sep_frame) ?_
    refine Entails.trans (sepConj_mono_left _ hheap_intro) ?_
    refine Entails.trans ?_ (bupd_intro _)
    have halloc : allocaRes libc_realloc_l2.allocas ab = emp := rfl
    rw [halloc, emp_sepConj]
    unfold reallocAnyV4Post
    refine Entails.trans ?_ (sepExists_intro _ ptr)
    exact pure_sepConj_intro_left ⟨rfl, hptr_nz, hptr_al, hptr_va, hptr_64⟩ (by sep_frame)
  -- Step `blk 40`
  have hsub_nr : BitVec.zeroExtend W.w64.bits
      (BitVec.truncate W.w32.bits (BitVec.ofNat 64 maxReq) -
       BitVec.truncate W.w32.bits (BitVec.ofNat 64 newReq)) =
      BitVec.ofNat 64 newRemSlack := by
    rw [trunc32_ofNat64_sh maxReq, trunc32_ofNat64_sh newReq]
    have hsub32 : BitVec.ofNat 32 maxReq - BitVec.ofNat 32 newReq = BitVec.ofNat 32 newRemSlack := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        simp [Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : maxReq < 2 ^ 32)]; omega))]
      simp [newRemSlack, Nat.mod_eq_of_lt (by omega : maxReq < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : maxReq - newReq < 2 ^ 32)]
    rw [hsub32]; exact zext32_ofNat64_sh (by omega)
  prog_enter
  v4_pures; apply wpOps_nil_v5
  by_cases hnr0 : newRemSlack = 0
  · have hmax_eq_new : maxReq = newReq := by dsimp only [newRemSlack] at hnr0; omega
    refine realloc_wpTerm_condBr_true
      (by v4_cond; rw [hmax_eq_new, beq_self_eq_true])
      (by v4_args) ?_
    prog_enter
    v4_pures
    have hBupd0 :
        (ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
          ghostNatMapAuth γ st.allocTable ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
          protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
          sepList (metaAreaSep st.secret) st.metaAreas ∗
          sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
          ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
          activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
          activeSlotSuffixSep pEndOld slotEnd remSlack ∗
          groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt .gib64 g ∗
          sepList (groupSepAt .gib64) (Pure.eraseAt st.groups gPos) ∗
          physMem (physAvail + physExtra) ∗ vaSlotsAt .gib64 (slotsAvail + slotsExtra)) ⊢
        |==> (ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
          (activeSlotSuffixSep pEndNew slotEnd newRemSlack ∗ RestInv)) := by
      refine Entails.trans hBupd_prep (bupd_mono ?_)
      have hsuf0 : ptsToUninit pEndNew newRemSlack = activeSlotSuffixSep pEndNew slotEnd newRemSlack := by
        rw [hnr0]; unfold activeSlotSuffixSep; simp
      rw [hsuf0]; sep_frame
    refine wpOps_store_w8_bupd (addr := ptr - 3#64)
      (oldV := Pure.ibHdrByte idx remSlack) (newV := Pure.ibHdrByte idx newRemSlack)
      (by rw [envGet_succ_v4, envGet_zero_v4, val_as64_int64]; exact add_neg3_64_sh ptr)
      (by rw [envGet_zero_v4, hnr0]; exact congrArg (Val.int .w8) (ibHdrByte_zero_tr8 hidx_lt32))
      hBupd0 ?_
    v4_pures; apply wpOps_nil_v5
    refine realloc_wpTerm_br_eq (by v4_args_norm; rw [BitVec.zero_or]) ?_
    exact wp_realloc_epilogue_36_gen hpost_reasm
  · have hnr_pos : 1 ≤ newRemSlack := by omega
    have hneq_f : (BitVec.truncate W.w32.bits (BitVec.ofNat 64 maxReq) ==
        BitVec.truncate W.w32.bits (BitVec.ofNat 64 newReq)) = false := by
      rw [trunc32_ofNat64_sh maxReq, trunc32_ofNat64_sh newReq, beq_eq_false_iff_ne]
      intro h; have htn := congrArg BitVec.toNat h
      simp [Nat.mod_eq_of_lt (by omega : maxReq < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 32)] at htn; omega
    refine realloc_wpTerm_condBr_false (by v4_cond; exact hneq_f)
      (by v4_args_norm; rw [hsub_nr]) ?_
    exact step_blk41_slack hidx_lt32 hnr_pos hnewRem_lt hpEndNew_eq_sub hBupd_prep hpost_reasm

/-! ## 5. General-Size `MMAP_SC` `mremap` Wrapper & `blk 45 .. blk 53` -/

/-- Suffix of an `MMAP_SC` mapping starting right after the kept prefix `bsKeep := bs.take newReq`:
    bundles any truncated user bytes `bsDrop := bs.drop newReq` together with `mmapOldSuffixAt`. -/
private def mmapOldSuffixWithDropAt (bsDrop : List (BitVec 8)) (uninitReq remSlack : Nat)
    (bSuf : BitVec 64) : SepProp :=
  ptsTo bSuf .full bsDrop ∗
  mmapOldSuffixAt uninitReq remSlack (bSuf + BitVec.ofNat 64 bsDrop.length)

private theorem relocatable_mmapOldSuffixWithDropAt {onExit : ProcessOutcome → Prop}
    (bsDrop : List (BitVec 8)) (uninitReq remSlack : Nat) :
    RelocatableSlice onExit (mmapOldSuffixWithDropAt bsDrop uninitReq remSlack)
      (bsDrop.length + (uninitReq + remSlack + 4)) :=
  relocatable_append (relocatable_ptsTo bsDrop) (relocatable_mmapOldSuffixAt uninitReq remSlack)

/-- General-size (growing or shrinking) `.oomAllowed` prefix-preserving `AbiSpec` for `__mremap`
    over `mmapPrefixAt ... bsKeep` + `mmapOldSuffixWithDropAt bsDrop ...`.
    Requires `prefLen ≤ newPg` (always true since `bsKeep.length ≤ newReq < newPg`) and works
    uniformly whether `oldPg < newPg` or `newPg < oldPg`. -/
private def mremapMmapPrefixAnyOomSpec (metaAddr : BitVec 64)
    (activeByte : BitVec 8) (remSlack off uninitReq kRem : Nat)
    (bsKeep bsDrop : List (BitVec 8)) : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    let oldPg := Arm64.pageAlignUp rb.x1.toNat
    let newPg := Arm64.pageAlignUp rb.x2.toNat
    let prefLen := 16 + 16 * off + bsKeep.length
    ⌜rb.x0.toNat % PAGE_SIZE = 0 ∧
      0 < rb.x1.toNat ∧ 0 < rb.x2.toNat ∧
      rb.x2.toNat ≤ 0x7ffffffffffffffe ∧
      prefLen ≤ newPg ∧
      2 ≤ kRem ∧
      rb.x0.toNat + oldPg ≤ USER_VA_LIMIT ∧
      prefLen + (bsDrop.length + (uninitReq + remSlack + 4)) = oldPg ∧
      rb.x3.truncate 32 = 1#32⌝ ∗
    mmapPrefixAt metaAddr activeByte remSlack off bsKeep rb.x0 ∗
    mmapOldSuffixWithDropAt bsDrop uninitReq remSlack (rb.x0 + BitVec.ofNat 64 prefLen) ∗
    anonRange rb.x0 oldPg ∗
    mappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldPg / PAGE_SIZE) ∗
    vmaToken rb.x0 oldPg ∗
    physMem (newPg - oldPg) ∗
    vaSlots kRem ∗
    ErrnoOwn
  post := fun rb rb' =>
    let oldPg := Arm64.pageAlignUp rb.x1.toNat
    let newPg := Arm64.pageAlignUp rb.x2.toNat
    let prefLen := 16 + 16 * off + bsKeep.length
    ErrnoOwn ∗
    ((⌜rb'.x0 ≠ -1#64 ∧ MMAP_MIN_ADDR ≤ rb'.x0.toNat ∧
        rb'.x0.toNat % PAGE_SIZE = 0 ∧ rb'.x0.toNat + newPg ≤ USER_VA_LIMIT⌝ ∗
      mmapPrefixAt metaAddr activeByte remSlack off bsKeep rb'.x0 ∗
      ptsToUninit (rb'.x0 + BitVec.ofNat 64 prefLen) (newPg - prefLen) ∗
      anonRange rb'.x0 newPg ∗
      mappedPageRange (rb'.x0.toNat / PAGE_SIZE) (newPg / PAGE_SIZE) ∗
      vmaToken rb'.x0 newPg ∗
      vaSlots kRem) ∨ₛ
     (⌜rb'.x0 = -1#64⌝ ∗
      mmapPrefixAt metaAddr activeByte remSlack off bsKeep rb.x0 ∗
      mmapOldSuffixWithDropAt bsDrop uninitReq remSlack (rb.x0 + BitVec.ofNat 64 prefLen) ∗
      anonRange rb.x0 oldPg ∗
      mappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldPg / PAGE_SIZE) ∗
      vmaToken rb.x0 oldPg ∗
      physMem (newPg - oldPg) ∗
      vaSlots kRem))

private theorem mremapMmapPrefixAny_oom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    (h_mremap_any : ∀ bs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "mremap") deps.Ctx (mremapMaymoveAnyVmaOomSpec bs))
    (hdeps : ctx ⊢ deps.Ctx) (hoom : ctx ⊢ oomAllowed)
    (metaAddr : BitVec 64) (activeByte : BitVec 8) (remSlack off uninitReq kRem : Nat)
    (bsKeep bsDrop : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "__mremap") ctx
      (mremapMmapPrefixAnyOomSpec metaAddr activeByte remSlack off uninitReq kRem bsKeep bsDrop) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [mremapMmapPrefixAnyOomSpec]
  let oldPg := Arm64.pageAlignUp rb.x1.toNat
  let newPg := Arm64.pageAlignUp rb.x2.toNat
  let prefLen := 16 + 16 * off + bsKeep.length
  let sufLen := bsDrop.length + (uninitReq + remSlack + 4)
  refine Reaches.assert_pure
    (φ := rb.x0.toNat % PAGE_SIZE = 0 ∧ 0 < rb.x1.toNat ∧ 0 < rb.x2.toNat ∧
      rb.x2.toNat ≤ 0x7ffffffffffffffe ∧ prefLen ≤ newPg ∧ 2 ≤ kRem ∧
      rb.x0.toNat + oldPg ≤ USER_VA_LIMIT ∧ prefLen + sufLen = oldPg ∧ rb.x3.truncate 32 = 1#32)
    (by sep_frame) ?_
  rintro ⟨hbase_pg, hx1_pos, hx2_pos, hx2_off, hpref_le_new, hk2, hbase_va, hlen_tot, hx3_1⟩
  have hva_lt64 : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hbase_pref : rb.x0.toNat + prefLen ≤ 2 ^ 64 := by omega
  have hbSuf_bnd : (rb.x0 + BitVec.ofNat 64 prefLen).toNat + sufLen ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : prefLen < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : rb.x0.toNat + prefLen < 2 ^ 64)]; omega
  refine Reaches.mono_pre (show _ ⊢ mmapPrefixAt metaAddr activeByte remSlack off bsKeep rb.x0 ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 144 ∗
        mmapOldSuffixWithDropAt bsDrop uninitReq remSlack (rb.x0 + BitVec.ofNat 64 prefLen) ∗
        anonRange rb.x0 oldPg ∗ mappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldPg / PAGE_SIZE) ∗ vmaToken rb.x0 oldPg ∗
        physMem (newPg - oldPg) ∗ vaSlots kRem ∗ ErrnoOwn) by sep_frame) ?_
  refine (relocatable_mmapPrefixAt metaAddr activeByte remSlack off bsKeep).run rb.x0 hbase_pref
    fun bsPref hbsPref hrecPref => ?_
  refine Reaches.mono_pre (show _ ⊢
      mmapOldSuffixWithDropAt bsDrop uninitReq remSlack (rb.x0 + BitVec.ofNat 64 prefLen) ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 144 ∗ ptsTo rb.x0 .full bsPref ∗
        anonRange rb.x0 oldPg ∗ mappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldPg / PAGE_SIZE) ∗ vmaToken rb.x0 oldPg ∗
        physMem (newPg - oldPg) ∗ vaSlots kRem ∗ ErrnoOwn) by sep_frame) ?_
  refine (relocatable_mmapOldSuffixWithDropAt bsDrop uninitReq remSlack).run
    (rb.x0 + BitVec.ofNat 64 prefLen) hbSuf_bnd fun bsSuf hbsSuf hrecSuf => ?_
  let fullBs := bsPref ++ bsSuf
  have hfull_len : fullBs.length = oldPg := by simp [fullBs, hbsPref, hbsSuf]; exact hlen_tot
  have hap_full : bsPref.length + bsSuf.length ≤ 2 ^ 64 := by omega
  have hjoin_full : (ptsTo rb.x0 .full bsPref ∗ ptsTo (rb.x0 + BitVec.ofNat 64 prefLen) .full bsSuf) =
      ptsTo rb.x0 .full fullBs := by
    dsimp only [fullBs]; rw [ptsTo_append hap_full, hbsPref]
  have hk_split : vaSlots kRem = (vaSlots 1 ∗ vaSlots (kRem - 1)) := by
    rw [← vaSlots_add, show 1 + (kRem - 1) = kRem by omega]
  have hok_mr := AbiCallOk.mono_ctx hdeps (h_mremap_any fullBs)
  have hok_fr := AbiCallOk.frame (physMem (newPg - oldPg) ∗ vaSlots (kRem - 1)) hok_mr
  rw [hpl.sym_mremap_alias]
  have hcall := hok_fr rb 144 hsp (Nat.le_refl _)
  refine Reaches.bupd_post (Reaches.conseq ?_ (fun pc' => ?_) hcall)
  · dsimp only [AbiSpec.frame, mremapMaymoveAnyVmaOomSpec]
    have hp' : rb.x0.toNat % PAGE_SIZE = 0 ∧ 0 < rb.x1.toNat ∧ 0 < rb.x2.toNat ∧
        rb.x2.toNat ≤ 0x7ffffffffffffffe ∧
        rb.x0.toNat + oldPg ≤ USER_VA_LIMIT ∧ oldPg ≤ oldPg ∧ rb.x3.truncate 32 = 1#32 :=
      ⟨hbase_pg, hx1_pos, hx2_pos, hx2_off, hbase_va, Nat.le_refl _, hx3_1⟩
    rw [hfull_len, Nat.sub_self, ptsToUninit_zero, ← hjoin_full, hk_split]
    refine Entails.trans (by sep_perm :
        ptsTo (rb.x0 + BitVec.ofNat 64 prefLen) .full bsSuf ∗ ctx ∗ regsOwn rb ∗
          StackBelow rb.sp 144 ∗ ptsTo rb.x0 .full bsPref ∗ anonRange rb.x0 oldPg ∗
          mappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldPg / PAGE_SIZE) ∗
          vmaToken rb.x0 oldPg ∗ physMem (newPg - oldPg) ∗ (vaSlots 1 ∗ vaSlots (kRem - 1)) ∗ ErrnoOwn ⊢
        ctx ∗ (ptsTo (rb.x0 + BitVec.ofNat 64 prefLen) .full bsSuf ∗ regsOwn rb ∗
          StackBelow rb.sp 144 ∗ ptsTo rb.x0 .full bsPref ∗ anonRange rb.x0 oldPg ∗
          mappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldPg / PAGE_SIZE) ∗
          vmaToken rb.x0 oldPg ∗ physMem (newPg - oldPg) ∗ vaSlots 1 ∗ vaSlots (kRem - 1) ∗ ErrnoOwn)) ?_
    refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ hoom)) ?_
    sep_frame
  · dsimp only [AbiSpec.frame, mremapMaymoveAnyVmaOomSpec]
    rw [hfull_len]
    refine pure_sepConj_elim_left fun hpc' => ?_
    refine sepExists_elim fun rb'_reg => ?_
    refine pure_sepConj_elim_left fun hcs => ?_
    refine Entails.trans (show _ ⊢ (regsOwn rb'_reg ∗ StackBelow rb.sp 144 ∗ ErrnoOwn ∗
        physMem (newPg - oldPg) ∗ vaSlots (kRem - 1)) ∗
      ((⌜rb'_reg.x0 ≠ -1#64 ∧ MMAP_MIN_ADDR ≤ rb'_reg.x0.toNat ∧
          rb'_reg.x0.toNat % PAGE_SIZE = 0 ∧ rb'_reg.x0.toNat + newPg ≤ USER_VA_LIMIT⌝ ∗
        oomAllowed ∗ vaSlots 1 ∗ ptsTo rb'_reg.x0 .full (fullBs.take newPg) ∗
        ptsToUninit (rb'_reg.x0 + BitVec.ofNat 64 (min oldPg newPg)) (newPg - min oldPg newPg) ∗
        anonRange rb'_reg.x0 newPg ∗ mappedPageRange (rb'_reg.x0.toNat / PAGE_SIZE) (newPg / PAGE_SIZE) ∗ vmaToken rb'_reg.x0 newPg) ∨ₛ
       (⌜rb'_reg.x0 = -1#64⌝ ∗
        oomAllowed ∗ vaSlots 1 ∗ ptsTo rb.x0 .full fullBs ∗
        ptsToUninit (rb.x0 + BitVec.ofNat 64 oldPg) (oldPg - oldPg) ∗
        anonRange rb.x0 oldPg ∗ mappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldPg / PAGE_SIZE) ∗ vmaToken rb.x0 oldPg)) by sep_frame) ?_
    rw [sepOr_sepConj_right]
    refine sepOr_elim ?_ ?_
    · -- Success branch (`newBase ≠ -1#64`), uniform for BOTH growing and shrinking!
      refine Entails.trans (show _ ⊢ ⌜rb'_reg.x0 ≠ -1#64 ∧ MMAP_MIN_ADDR ≤ rb'_reg.x0.toNat ∧
          rb'_reg.x0.toNat % PAGE_SIZE = 0 ∧ rb'_reg.x0.toNat + newPg ≤ USER_VA_LIMIT⌝ ∗
        (ptsTo rb'_reg.x0 .full (fullBs.take newPg) ∗
         ptsToUninit (rb'_reg.x0 + BitVec.ofNat 64 (min oldPg newPg)) (newPg - min oldPg newPg) ∗
         (regsOwn rb'_reg ∗ StackBelow rb.sp 144 ∗ ErrnoOwn ∗
          anonRange rb'_reg.x0 newPg ∗ mappedPageRange (rb'_reg.x0.toNat / PAGE_SIZE) (newPg / PAGE_SIZE) ∗ vmaToken rb'_reg.x0 newPg ∗
          (vaSlots 1 ∗ vaSlots (kRem - 1)) ∗ oomAllowed ∗ physMem (newPg - oldPg))) by sep_frame) ?_
      refine pure_sepConj_elim_left fun ⟨hne1, hmin, hpg, hva⟩ => ?_
      have hnb_pref : rb'_reg.x0.toNat + prefLen ≤ 2 ^ 64 := by omega
      let bsSufKeep := bsSuf.take (newPg - prefLen)
      have htake_eq : fullBs.take newPg = bsPref ++ bsSufKeep := by
        dsimp only [fullBs, bsSufKeep]
        rw [List.take_append, List.take_of_length_le (by omega), hbsPref]
      have hsufKeep_len : bsSufKeep.length = min oldPg newPg - prefLen := by
        dsimp only [bsSufKeep]; rw [List.length_take, hbsSuf]; omega
      have hsplit_nb : ptsTo rb'_reg.x0 .full (fullBs.take newPg) =
          (ptsTo rb'_reg.x0 .full bsPref ∗
            ptsTo (rb'_reg.x0 + BitVec.ofNat 64 prefLen) .full bsSufKeep) := by
        rw [htake_eq, ptsTo_append (by rw [hbsPref, hsufKeep_len]; omega), hbsPref]
      have hdem_suf : ptsTo (rb'_reg.x0 + BitVec.ofNat 64 prefLen) .full bsSufKeep ⊢
          |==> ptsToUninit (rb'_reg.x0 + BitVec.ofNat 64 prefLen) (min oldPg newPg - prefLen) := by
        simpa only [hsufKeep_len] using
          ptsTo_uninit_of_full (rb'_reg.x0 + BitVec.ofNat 64 prefLen) bsSufKeep
      have hboth := bupd_both_mr (hrecPref rb'_reg.x0 hnb_pref) hdem_suf
      rw [hsplit_nb, ← hk_split]
      refine Entails.trans (show _ ⊢ (ptsTo rb'_reg.x0 .full bsPref ∗
          ptsTo (rb'_reg.x0 + BitVec.ofNat 64 prefLen) .full bsSufKeep) ∗
          (ptsToUninit (rb'_reg.x0 + BitVec.ofNat 64 (min oldPg newPg)) (newPg - min oldPg newPg) ∗
           regsOwn rb'_reg ∗ StackBelow rb.sp 144 ∗ ErrnoOwn ∗
           anonRange rb'_reg.x0 newPg ∗ mappedPageRange (rb'_reg.x0.toNat / PAGE_SIZE) (newPg / PAGE_SIZE) ∗ vmaToken rb'_reg.x0 newPg ∗ vaSlots kRem) by sep_cancel) ?_
      refine Entails.trans (bupd_left_mr hboth) (bupd_mono ?_)
      have hmerge_u :
          (ptsToUninit (rb'_reg.x0 + BitVec.ofNat 64 prefLen) (min oldPg newPg - prefLen) ∗
           ptsToUninit (rb'_reg.x0 + BitVec.ofNat 64 (min oldPg newPg)) (newPg - min oldPg newPg)) =
          ptsToUninit (rb'_reg.x0 + BitVec.ofNat 64 prefLen) (newPg - prefLen) := by
        have h1 : (rb'_reg.x0 + BitVec.ofNat 64 prefLen) + BitVec.ofNat 64 (min oldPg newPg - prefLen) =
            rb'_reg.x0 + BitVec.ofNat 64 (min oldPg newPg) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add,
            show prefLen + (min oldPg newPg - prefLen) = min oldPg newPg by omega]
        rw [← h1, ← ptsToUninit_add (by omega : (min oldPg newPg - prefLen) + (newPg - min oldPg newPg) ≤ 2 ^ 64),
          show (min oldPg newPg - prefLen) + (newPg - min oldPg newPg) = newPg - prefLen by omega]
      refine pure_sepConj_intro_left hpc' ?_
      refine Entails.trans ?_ (sepExists_intro _ rb'_reg)
      refine pure_sepConj_intro_left hcs ?_
      refine Entails.trans (show _ ⊢ (regsOwn rb'_reg ∗ StackBelow rb.sp 144 ∗ ErrnoOwn) ∗
        (⌜rb'_reg.x0 ≠ -1#64 ∧ MMAP_MIN_ADDR ≤ rb'_reg.x0.toNat ∧
          rb'_reg.x0.toNat % PAGE_SIZE = 0 ∧ rb'_reg.x0.toNat + newPg ≤ USER_VA_LIMIT⌝ ∗
          mmapPrefixAt metaAddr activeByte remSlack off bsKeep rb'_reg.x0 ∗
          (ptsToUninit (rb'_reg.x0 + BitVec.ofNat 64 prefLen) (min oldPg newPg - prefLen) ∗
            ptsToUninit (rb'_reg.x0 + BitVec.ofNat 64 (min oldPg newPg)) (newPg - min oldPg newPg)) ∗
          anonRange rb'_reg.x0 newPg ∗ mappedPageRange (rb'_reg.x0.toNat / PAGE_SIZE) (newPg / PAGE_SIZE) ∗ vmaToken rb'_reg.x0 newPg ∗ vaSlots kRem) by
        have hp_ok : rb'_reg.x0 ≠ -1#64 ∧ MMAP_MIN_ADDR ≤ rb'_reg.x0.toNat ∧
            rb'_reg.x0.toNat % PAGE_SIZE = 0 ∧ rb'_reg.x0.toNat + newPg ≤ USER_VA_LIMIT :=
          ⟨hne1, hmin, hpg, hva⟩
        sep_frame) ?_
      rw [hmerge_u]
      dsimp only [oldPg, newPg, prefLen]
      simp only [sepConj_assoc]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepOr_intro_left _ _)))
    · -- `MAP_FAILED` branch: restores full `mmapPrefixAt ... bsKeep` + `mmapOldSuffixWithDropAt bsDrop`
      refine Entails.trans (show _ ⊢ ⌜rb'_reg.x0 = -1#64⌝ ∗
        (ptsTo rb.x0 .full fullBs ∗
         (regsOwn rb'_reg ∗ StackBelow rb.sp 144 ∗ ErrnoOwn ∗
          ptsToUninit (rb.x0 + BitVec.ofNat 64 oldPg) (oldPg - oldPg) ∗
          anonRange rb.x0 oldPg ∗ mappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldPg / PAGE_SIZE) ∗ vmaToken rb.x0 oldPg ∗
          physMem (newPg - oldPg) ∗ (vaSlots 1 ∗ vaSlots (kRem - 1)) ∗ oomAllowed)) by sep_frame) ?_
      refine pure_sepConj_elim_left fun hneg1 => ?_
      rw [Nat.sub_self, ptsToUninit_zero, ← hjoin_full, ← hk_split]
      have hboth := bupd_both_mr (hrecPref rb.x0 hbase_pref) (hrecSuf (rb.x0 + BitVec.ofNat 64 prefLen) hbSuf_bnd)
      refine Entails.trans (show _ ⊢ (ptsTo rb.x0 .full bsPref ∗
          ptsTo (rb.x0 + BitVec.ofNat 64 prefLen) .full bsSuf) ∗
          (regsOwn rb'_reg ∗ StackBelow rb.sp 144 ∗ ErrnoOwn ∗
           anonRange rb.x0 oldPg ∗ mappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldPg / PAGE_SIZE) ∗ vmaToken rb.x0 oldPg ∗
           physMem (newPg - oldPg) ∗ vaSlots kRem) by sep_cancel) ?_
      refine Entails.trans (bupd_left_mr hboth) (bupd_mono ?_)
      refine pure_sepConj_intro_left hpc' ?_
      refine Entails.trans ?_ (sepExists_intro _ rb'_reg)
      refine pure_sepConj_intro_left hcs ?_
      refine Entails.trans (show _ ⊢ (regsOwn rb'_reg ∗ StackBelow rb.sp 144 ∗ ErrnoOwn) ∗
        (⌜rb'_reg.x0 = -1#64⌝ ∗
          mmapPrefixAt metaAddr activeByte remSlack off bsKeep rb.x0 ∗
          mmapOldSuffixWithDropAt bsDrop uninitReq remSlack (rb.x0 + BitVec.ofNat 64 prefLen) ∗
          anonRange rb.x0 oldPg ∗ mappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldPg / PAGE_SIZE) ∗ vmaToken rb.x0 oldPg ∗
          physMem (newPg - oldPg) ∗ vaSlots kRem) by sep_frame) ?_
      dsimp only [oldPg, newPg, prefLen]
      simp only [sepConj_assoc]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepOr_intro_right _ _)))

private def mremapAnyHeapTail (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physRem physExtra slotsRem slotsExtra : Nat) : SepProp :=
  sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
  mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
  ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
  ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
  brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
  protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
  sepList (metaAreaSep st.secret) st.metaAreas ∗
  sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
  physMem (physRem + physExtra) ∗ vaSlotsAt .gib64 (slotsRem + slotsExtra)

private theorem step_mremap_commit_any_49
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {tailPost : List Val → SepProp}
    {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {physRem slotsRem physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat}
    {gPos allocId oldReq newReq off newPages : Nat}
    {newBase : BitVec 64} {activeByte : BitVec 8}
    {bs : List (BitVec 8)} {info : Pure.BlockInfo} {P_suf : SepProp}
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off)
    (hsc63 : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC)
    (hact_byte : activeByte &&& 0x1f#8 = BitVec.ofNat 8 ((st.groups[gPos]'hgPos).activeIdx % 32))
    (hnew_pg : newPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * off))
    (haddr_min : Pure.PURE_MMAP_MIN_ADDR ≤ newBase.toNat)
    (haddr_pg : newBase.toNat % 4096 = 0)
    (haddr_va : newBase.toNat + newPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT)
    (hcap_new : 4096 * st.metaAreas.length +
      ((st.groups.map Pure.GroupDesc.physBytes).sum + newPages * 4096 -
        (st.groups[gPos]'hgPos).mapPages * 4096) + physRem + physExtra ≤ maxHeapPhysInit .gib64)
    (hb_phys : physAvail - Pure.reallocPhysCost newReq ≤ physRem)
    (hb_slots : slotsAvail - Pure.reallocSlotsCost newReq ≤ slotsRem)
    (hnew_max : newReq ≤ 2 ^ 62)
    (hSufBupd : P_suf ⊢ |==> ptsToUninit
      ((newBase + 16#64 + BitVec.ofNat 64 (16 * off)) + BitVec.ofNat 64 (min bs.length newReq))
      (newPages * 4096 - (16 + 16 * off + min bs.length newReq))) :
    let P : HeapStatePred := fun _ _ _ _ _ => True
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let newLen := newPages * 4096
    (mmapPrefixAt g.metaAddr activeByte remSlack off (bs.take newReq) newBase ∗
      P_suf ∗
      anonRange newBase newLen ∗
      mappedPageRange (newBase.toNat / PAGE_SIZE) (newLen / PAGE_SIZE) ∗
      vmaTokenAt .gib64 newBase newLen ∗
      groupMetaOnlySep g ∗
      sepList (groupSepAt .gib64) (Pure.eraseAt st.groups gPos) ∗
      ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
      ghostNatMapAuth γ st.allocTable ∗
      mremapAnyHeapTail γ pl st retiredIds physRem physExtra slotsRem slotsExtra) ⊢
    wpBlockTerm (libcReallocArch envCtx cfg onExit) .erased envCtx cfg libc_realloc_l2 ab
      (fun rets => |==> (allocaRes libc_realloc_l2.allocas ab ∗
        reallocAnyV4Post (MallocngHeapPAt .gib64 P γ pl) γ bs newReq physAvail slotsAvail rets))
      tailPost onExit 49
      [.int .w64 newBase,
       .int .w64 (BitVec.ofNat 64 newReq),
       .int .w64 (BitVec.ofNat 64 (16 * off)),
       .int .w64 g.metaAddr,
       .int .w64 0#64,
       .int .w64 (BitVec.ofNat 64 (newReq + 4115 + 16 * off)),
       .int .w64 (BitVec.ofNat 64 newLen)] := by
  intro P g remSlack newLen
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx0 hsl
  obtain ⟨hlast0, _, _⟩ := hgw.2.2.2.2.2.2.2.2.2.1 hsc63
  have hva_val : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have hmax_req_val : (2 ^ 62 : Nat) < 2 ^ 63 := by decide
  have hnewLen_ge := Pure.mmapAllocPageBytes_ge newReq (16 * off)
  have hnewLen_sl := Pure.mmapAllocPageBytes_slack_lt_page newReq (16 * off)
  rw [← hnew_pg] at hnewLen_ge hnewLen_sl
  have hnp_pos : 0 < newPages := by omega
  have hnp_lt52 : newPages < 2 ^ 52 := by omega
  have hcap0 : 4096 * st.metaAreas.length +
      ((st.groups.map Pure.GroupDesc.physBytes).sum + newPages * 4096 - g.mapPages * 4096) ≤
        Pure.MAX_HEAP_PHYS_INIT := by
    have hvg_le : maxHeapPhysInit .gib64 ≤ Pure.MAX_HEAP_PHYS_INIT := by decide
    dsimp only [g]; omega
  have ⟨hinv', htbl', hma_len', hphys_sum'⟩ :=
    Pure.mremapResize_inv hinv hgPos hidx0 hsl hsc63 hnew_pg haddr_min haddr_pg haddr_va hcap0
  let keep := min bs.length newReq
  let g' := Pure.mremapResizeGroup g newBase newPages allocId newReq off
  let st' := Pure.mremapResizeState st gPos newBase newPages allocId newReq off
  let newPtr := newBase + 16#64 + BitVec.ofNat 64 (16 * off)
  let newInfo : Pure.BlockInfo := {
    ptr := g'.slotAddr 0 + BitVec.ofNat 64 (16 * off)
    reqSize := newReq
    groupId := g.groupId
    slotIdx := 0
    offUnits := off
    sc := Pure.MMAP_SC
    mapPages := newPages
  }
  have hnewPtr_eq : g'.slotAddr 0 + BitVec.ofNat 64 (16 * off) = newPtr := by
    unfold Pure.GroupDesc.slotAddr; dsimp only [g', Pure.mremapResizeGroup, newPtr]; simp
  have hstr_new : g'.stride = newLen - 16 := by
    unfold Pure.GroupDesc.stride; dsimp only [g', Pure.mremapResizeGroup, newLen]
    rw [hsc63]; exact Pure.groupStride_mmap
  let newMaxReq := (newLen - 20) - 16 * off
  let newRemSlack := newMaxReq - newReq
  have hnr_eq : newRemSlack = (g'.stride - 4) - (16 * off + newReq) := by omega
  have hnr_lt : newRemSlack < 4096 := by omega
  let newEndAll := newBase + BitVec.ofNat 64 (newLen - 4)
  let pEndNew := newPtr + BitVec.ofNat 64 newReq
  have hslotEnd_eq : g'.slotEndAddr 0 = newEndAll := by
    unfold Pure.GroupDesc.slotEndAddr
    rw [hstr_new]; dsimp only [g', Pure.mremapResizeGroup, newEndAll]; congr 2; omega
  have hpEndNew_add : pEndNew + BitVec.ofNat 64 newRemSlack = newEndAll := by
    dsimp only [pEndNew, newPtr, newEndAll]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hpEndNew_sub : newEndAll - BitVec.ofNat 64 newRemSlack = pEndNew := by
    rw [← hpEndNew_add, BitVec.add_sub_cancel]
  have hnewPtr_tn : newPtr.toNat = newBase.toNat + 16 + 16 * off := by
    dsimp only [newPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : newBase.toNat + (16 + 16 * off) < 2 ^ 64)]; omega
  have hnewPtr_nz : newPtr ≠ 0#64 := by
    intro h0; have := congrArg BitVec.toNat h0
    have hmin_v : Pure.PURE_MMAP_MIN_ADDR = 65536 := rfl
    rw [hnewPtr_tn] at this
    change newBase.toNat + 16 + 16 * off = 0 at this; omega
  have hnewPtr_al : newPtr.toNat % 16 = 0 := by rw [hnewPtr_tn]; omega
  have hnewPtr_va : newPtr.toNat + newReq ≤ USER_VA_LIMIT := by
    have : Pure.PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl; rw [hnewPtr_tn]; omega
  have hnewPtr_64 : newPtr.toNat + newReq ≤ 2 ^ 64 := by
    have : USER_VA_LIMIT < 2 ^ 64 := by decide
    omega
  have huninit_split :
      ptsToUninit (newPtr + BitVec.ofNat 64 keep) (newLen - (16 + 16 * off + keep)) =
      (ptsToUninit (newPtr + BitVec.ofNat 64 keep) (newReq - keep) ∗
        ptsToUninit pEndNew newRemSlack ∗
        ptsToUninit newEndAll 1 ∗
        ptsToUninit (newEndAll + 1#64) 3) := by
    have hlen_sum : newLen - (16 + 16 * off + keep) =
        (newReq - keep) + (newRemSlack + (1 + 3)) := by dsimp only [keep]; omega
    have ha1 : (newPtr + BitVec.ofNat 64 keep) + BitVec.ofNat 64 (newReq - keep) = pEndNew := by
      dsimp only [pEndNew]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        show keep + (newReq - keep) = newReq by dsimp only [keep]; omega]
    conv => lhs; rw [hlen_sum]
    rw [ptsToUninit_add (by dsimp only [keep]; omega), ha1,
      ptsToUninit_add (by omega), hpEndNew_add, ptsToUninit_add (by decide)]
  let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
  let newFlags := Pure.packMetaFlags g.lastIdx g.freeable g.sc newPages
  let MetaOther : SepProp :=
    ptsToU64 g.metaAddr .full g.prevMeta ∗
    ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
    ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
    ptsToU32 (g.metaAddr + 28#64) .full g.freedMask
  let HdrNew : SepProp :=
    ptsToU64 newBase .full g.metaAddr ∗
    ptsTo (newBase + 8#64) .full [activeByte] ∗
    ptsToUninit (newBase + 9#64) 3
  let SlotStatic : SepProp :=
    activeSlotOuterPrefixSep (newBase + 16#64) off ∗
    ptsToU8 (newPtr - 4#64) .full 0#8 ∗
    ptsTo (newPtr - 2#64) .full (leBytes16 (BitVec.ofNat 16 off))
  let TailRest : SepProp :=
    ptsToUninit (newEndAll + 1#64) 3 ∗ anonRange newBase newLen ∗
    mappedPageRange (newBase.toNat / PAGE_SIZE) (newLen / PAGE_SIZE) ∗
    vmaTokenAt .gib64 newBase newLen
  let UserNew : SepProp :=
    ptsTo newPtr .full (bs.take newReq) ∗ ptsToUninit (newPtr + BitVec.ofNat 64 keep) (newReq - keep)
  let RestM : SepProp :=
    MetaOther ∗ HdrNew ∗ SlotStatic ∗ TailRest ∗ UserNew ∗
    sepList (groupSepAt .gib64) (Pure.eraseAt st.groups gPos) ∗
    ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ∗
    ghostNatMapAuth γ st'.allocTable ∗
    mremapAnyHeapTail γ pl st retiredIds physRem physExtra slotsRem slotsExtra
  -- Reassembly postcondition
  have hpost_reasm :
      (ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 newRemSlack) ∗
        activeSlotSuffixSep pEndNew newEndAll newRemSlack ∗
        ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
        ptsToU64 (g.metaAddr + 32#64) .full newFlags ∗
        ptsToU8 newEndAll .full 0#8 ∗ RestM) ⊢
      |==> (allocaRes libc_realloc_l2.allocas ab ∗
        reallocAnyV4Post (MallocngHeapPAt .gib64 P γ pl) γ bs newReq physAvail slotsAvail [.int .w64 newPtr]) := by
    have hmeta'_in :
        (MetaOther ∗ ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
          ptsToU64 (g.metaAddr + 32#64) .full newFlags) ⊢ groupMetaOnlySep g' := by
      dsimp only [MetaOther]; unfold groupMetaOnlySep
      dsimp only [g', Pure.mremapResizeGroup, newFlags]; sep_frame
    have hhdr'_in : HdrNew ⊢ groupHdrOnlySep g' := by
      dsimp only [HdrNew]; unfold groupHdrOnlySep; dsimp only [g', Pure.mremapResizeGroup]
      refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
      exact Entails.trans (pure_sepConj_intro_left hact_byte Entails.rfl)
        (sepExists_intro (fun ab => ⌜ab &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
          ptsTo (newBase + 8#64) .full [ab]) activeByte)
    have htail'_eq : (ptsToU8 newEndAll .full 0#8 ∗ TailRest) = groupTailSepAt .gib64 g' := by
      dsimp only [TailRest]; unfold groupTailSepAt ptsToU8
      have hmp' : 0 < g'.mapPages := hnp_pos
      have hgl' : g'.lastIdx = 0 := hlast0
      have hend' : g'.groupAddr + BitVec.ofNat 64 (12 + (g'.lastIdx + 1) * g'.stride) = newEndAll := by
        rw [← hslotEnd_eq]; unfold Pure.GroupDesc.slotEndAddr; rw [hgl']
      have hrem3 : g'.mapPages * 4096 - (13 + (g'.lastIdx + 1) * g'.stride) = 3 := by
        have hmp_val : g'.mapPages = newPages := rfl
        rw [hgl', Nat.zero_add, Nat.one_mul, hstr_new, hmp_val]; omega
      simp only [hmp', ↓reduceIte, hend', hrem3]
      dsimp only [g', Pure.mremapResizeGroup, newLen]
    have hslots'_in :
        (SlotStatic ∗ ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 newRemSlack) ∗
          activeSlotSuffixSep pEndNew newEndAll newRemSlack) ⊢
        sepList (slotSep g') g'.slots.zipIdx := by
      have hg's : g'.slots = [.userAlloc allocId newReq off] := rfl
      rw [hg's]; simp only [List.zipIdx, sepList, slotSep, Nat.zero_mul, sepConj_emp]
      dsimp only [SlotStatic]
      have hsa0 : g'.slotAddr 0 = newBase + 16#64 := by
        unfold Pure.GroupDesc.slotAddr; dsimp only [g', Pure.mremapResizeGroup]; simp
      rw [hsa0, hslotEnd_eq, ← hnr_eq]
      unfold activeSlotPrefixSep; dsimp only [pEndNew, newPtr]
      rw [Nat.zero_add, BitVec.add_assoc (newBase + 16#64), ← BitVec.ofNat_add]
      by_cases hoff0 : off = 0
      · subst hoff0; unfold activeSlotOuterPrefixSep
        simp only [Nat.mul_zero, BitVec.add_zero, beq_self_eq_true, ↓reduceIte]
        rw [ibHeaderBytes0_split (newBase + 16#64) newRemSlack 0]; sep_frame
      · unfold activeSlotOuterPrefixSep
        simp only [beq_false_of_ne hoff0, Bool.false_eq_true, ↓reduceIte]
        rw [ibHeaderBytes0_split (newBase + 16#64 + BitVec.ofNat 64 (16 * off)) newRemSlack off]; sep_frame
    have hst'_eq : st' = { st with groups := st.groups.set gPos g' } := by
      dsimp only [st', Pure.mremapResizeState, g, g']; rw [List.getElem?_eq_getElem hgPos]
    have hgroups_eq : (groupSepAt .gib64 g' ∗ sepList (groupSepAt .gib64) (Pure.eraseAt st.groups gPos)) =
        sepList (groupSepAt .gib64) st'.groups := by
      rw [hst'_eq, ← sepList_set (groupSepAt .gib64) st.groups gPos hgPos g']
      exact Entails.antisymm (by sep_frame) (by sep_frame)
    have hblk_in : ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ⊢
        MallocngBlock γ newPtr newReq := by
      unfold MallocngBlock
      refine Entails.trans ?_ (sepExists_intro _ allocId)
      refine Entails.trans ?_ (sepExists_intro _ newInfo)
      exact pure_sepConj_intro_left ⟨hnewPtr_nz, hnewPtr_al, hnewPtr_64, hnewPtr_eq, rfl⟩ Entails.rfl
    have hcap' : 4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
        physRem + physExtra ≤ maxHeapPhysInit .gib64 := by
      have hg_phys : g.physBytes = g.mapPages * 4096 := rfl
      have hg_le_sum : g.mapPages * 4096 ≤ (st.groups.map Pure.GroupDesc.physBytes).sum := by
        rw [← hg_phys]; exact nat_le_sum_of_mem (List.mem_map_of_mem hg_mem)
      dsimp only [st']; rw [hma_len']; omega
    have hctx_eq : mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st =
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' := by
      rw [hst'_eq]
      exact (mallocCtxSep_set_group (pl.atomAddr malloc_contextAtom.id) st gPos hgPos g' rfl rfl).symm
    have hheap_in :
        (ghostNatMapAuth γ st'.allocTable ∗
          sepList (groupSepAt .gib64) st'.groups ∗
          mremapAnyHeapTail γ pl st retiredIds physRem physExtra slotsRem slotsExtra) ⊢
        MallocngHeapPAt .gib64 P γ pl
          (physAvail - Pure.reallocPhysCost newReq) (slotsAvail - Pure.reallocSlotsCost newReq) := by
      refine Entails.trans ?_ (MallocngHeapPAt_mono HeapStatePred.shiftMono_true hb_phys hb_slots)
      unfold MallocngHeapPAt mremapAnyHeapTail
      refine Entails.trans ?_ (sepExists_intro _ st')
      refine Entails.trans ?_ (sepExists_intro _ physExtra)
      refine Entails.trans ?_ (sepExists_intro _ slotsExtra)
      refine Entails.trans ?_ (sepExists_intro _ retiredIds)
      refine pure_sepConj_intro_left ⟨hinv', hcap', trivial⟩ ?_
      rw [hctx_eq, hst'_eq]; sep_frame
    dsimp only [RestM]
    refine Entails.trans (show _ ⊢
        (MetaOther ∗ ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
          ptsToU64 (g.metaAddr + 32#64) .full newFlags) ∗
        HdrNew ∗
        (SlotStatic ∗ ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 newRemSlack) ∗
          activeSlotSuffixSep pEndNew newEndAll newRemSlack) ∗
        (ptsToU8 newEndAll .full 0#8 ∗ TailRest) ∗
        sepList (groupSepAt .gib64) (Pure.eraseAt st.groups gPos) ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ∗
        ghostNatMapAuth γ st'.allocTable ∗
        mremapAnyHeapTail γ pl st retiredIds physRem physExtra slotsRem slotsExtra ∗
        UserNew by sep_frame) ?_
    rw [htail'_eq]
    refine Entails.trans (sepConj_mono hmeta'_in (sepConj_mono hhdr'_in (sepConj_mono hslots'_in Entails.rfl))) ?_
    have hgrp_in :
        (groupMetaOnlySep g' ∗ groupHdrOnlySep g' ∗ sepList (slotSep g') g'.slots.zipIdx ∗
          groupTailSepAt .gib64 g') = groupSepAt .gib64 g' := by
      unfold groupSepAt groupMetaOnlySep groupHdrOnlySep groupTailSepAt
      simp only [sepConj_assoc]
    refine Entails.trans (show _ ⊢
        ((groupMetaOnlySep g' ∗ groupHdrOnlySep g' ∗ sepList (slotSep g') g'.slots.zipIdx ∗
          groupTailSepAt .gib64 g') ∗ sepList (groupSepAt .gib64) (Pure.eraseAt st.groups gPos)) ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ∗
        ghostNatMapAuth γ st'.allocTable ∗
        mremapAnyHeapTail γ pl st retiredIds physRem physExtra slotsRem slotsExtra ∗
        UserNew by sep_frame) ?_
    rw [hgrp_in, hgroups_eq]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hblk_in)) ?_
    refine Entails.trans (show _ ⊢
        (ghostNatMapAuth γ st'.allocTable ∗ sepList (groupSepAt .gib64) st'.groups ∗
          mremapAnyHeapTail γ pl st retiredIds physRem physExtra slotsRem slotsExtra) ∗
        (UserNew ∗ MallocngBlock γ newPtr newReq) by sep_frame) ?_
    refine Entails.trans (sepConj_mono_left _ hheap_in) ?_
    refine Entails.trans ?_ (bupd_intro _)
    have halloc : allocaRes libc_realloc_l2.allocas ab = emp := rfl
    rw [halloc, emp_sepConj]; unfold reallocAnyV4Post; dsimp only [UserNew]
    refine Entails.trans ?_ (sepExists_intro _ newPtr)
    exact pure_sepConj_intro_left ⟨rfl, hnewPtr_nz, hnewPtr_al, hnewPtr_va, hnewPtr_64⟩ (by sep_frame)
  -- Pure arithmetic for `blk 49`
  have hlen_sub20 : BitVec.ofNat 64 newLen - 0x14#64 = BitVec.ofNat 64 (newLen - 20) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newLen < 2 ^ 64)]; omega)),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : newLen < 2 ^ 64), Nat.mod_eq_of_lt (by omega : newLen - 20 < 2 ^ 64)]
  have hmaxReq_sub : BitVec.ofNat 64 newLen - 0x14#64 - BitVec.ofNat 64 (16 * off) =
      BitVec.ofNat 64 newMaxReq := by
    rw [hlen_sub20]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 16 * off < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : newLen - 20 < 2 ^ 64)]; omega)),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : newLen - 20 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : newMaxReq < 2 ^ 64)]
  have hnewEnd_eq : (newBase + 0x10#64) + (BitVec.ofNat 64 newLen - 0x14#64) = newEndAll := by
    rw [hlen_sub20]; dsimp only [newEndAll]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 + (newLen - 20) = newLen - 4 by omega]
  have hlshr_np : BitVec.ofNat 64 (newReq + 4115 + 16 * off) >>> ((0xc#64 : BitVec 64).toNat % W.w64.bits) =
      BitVec.ofNat 64 newPages := by
    rw [lshr64_12_ofNat_sh (by omega)]
    congr 1; have hp := page_align_4115 newReq off; rw [← hnew_pg] at hp; omega
  have hsub_nr : BitVec.zeroExtend W.w64.bits
      (BitVec.truncate W.w32.bits (BitVec.ofNat 64 newMaxReq) -
       BitVec.truncate W.w32.bits (BitVec.ofNat 64 newReq)) =
      BitVec.ofNat 64 newRemSlack := by
    rw [trunc32_ofNat64_sh newMaxReq, trunc32_ofNat64_sh newReq]
    have hsub32 : BitVec.ofNat 32 newMaxReq - BitVec.ofNat 32 newReq = BitVec.ofNat 32 newRemSlack := by
      have h1 : BitVec.ofNat 32 newMaxReq = BitVec.ofNat 32 newReq + BitVec.ofNat 32 newRemSlack := by
        rw [← BitVec.ofNat_add, show newReq + newRemSlack = newMaxReq by omega]
      rw [h1]; exact bv32_add_sub_cancel_l_sh _ _
    rw [hsub32]; exact zext32_ofNat64_sh (by omega)
  have hBupd49 :
      (mmapPrefixAt g.metaAddr activeByte remSlack off (bs.take newReq) newBase ∗
        P_suf ∗ anonRange newBase newLen ∗ mappedPageRange (newBase.toNat / PAGE_SIZE) (newLen / PAGE_SIZE) ∗ vmaTokenAt .gib64 newBase newLen ∗
        groupMetaOnlySep g ∗ sepList (groupSepAt .gib64) (Pure.eraseAt st.groups gPos) ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
        ghostNatMapAuth γ st.allocTable ∗
        mremapAnyHeapTail γ pl st retiredIds physRem physExtra slotsRem slotsExtra) ⊢
      |==> (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        (ptsToU64 (g.metaAddr + 32#64) .full flags ∗
          ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 remSlack) ∗
          ptsToUninit newEndAll 1 ∗ ptsToUninit pEndNew newRemSlack ∗ RestM)) := by
    have hghost_upd :
        (ghostNatMapAuth γ st.allocTable ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info)) ⊢
        |==> (ghostNatMapAuth γ st'.allocTable ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo)) := by
      rw [htbl']; exact ghostNatMap_update (γ := γ) (Pure.encodeBlockInfo info) (Pure.encodeBlockInfo newInfo)
    have hboth := bupd_both_mr hSufBupd hghost_upd
    have hmeta_un : groupMetaOnlySep g ⊢
        (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ ptsToU64 (g.metaAddr + 32#64) .full flags ∗ MetaOther) := by
      unfold groupMetaOnlySep; dsimp only [MetaOther, flags]; sep_frame
    have hpref_un : mmapPrefixAt g.metaAddr activeByte remSlack off (bs.take newReq) newBase ⊢
        (HdrNew ∗ SlotStatic ∗ ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 remSlack) ∗
          ptsTo newPtr .full (bs.take newReq)) := by
      unfold mmapPrefixAt; dsimp only [HdrNew, SlotStatic, newPtr]
      rw [ibHeaderBytes0_split newPtr remSlack off]; sep_frame
    refine Entails.trans (show _ ⊢
        (P_suf ∗ (ghostNatMapAuth γ st.allocTable ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info))) ∗
        mmapPrefixAt g.metaAddr activeByte remSlack off (bs.take newReq) newBase ∗
        groupMetaOnlySep g ∗
        anonRange newBase newLen ∗ mappedPageRange (newBase.toNat / PAGE_SIZE) (newLen / PAGE_SIZE) ∗ vmaTokenAt .gib64 newBase newLen ∗
        sepList (groupSepAt .gib64) (Pure.eraseAt st.groups gPos) ∗
        mremapAnyHeapTail γ pl st retiredIds physRem physExtra slotsRem slotsExtra by sep_frame) ?_
    refine Entails.trans (bupd_left_mr hboth) (bupd_mono ?_)
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono hpref_un (sepConj_mono_left _ hmeta_un))) ?_
    dsimp only [RestM, TailRest, UserNew, newPtr, newLen, keep]
    rw [huninit_split]; sep_frame
  -- Step `blk 49`
  prog_enter
  v4_pures
  refine wpOps_load_w64_keep (addr := g.metaAddr + 32#64) (dq := .full) (v := flags)
    (by rw [envGet_zero_v4, val_as64_int64])
    (by unfold groupMetaOnlySep; sep_frame; exact sepImp_intro (by sep_frame)) ?_
  v4_pures
  refine wpOps_store_w64_bupd (addr := g.metaAddr + 16#64) (oldV := g.groupAddr) (newV := newBase)
    (by rw [envGet_zero_v4, val_as64_int64])
    (by rw [envGet_succ_v4, envGet_succ_v4, envGet_succ_v4, envGet_succ_v4, envGet_succ_v4,
            envGet_succ_v4, envGet_succ_v4, envGet_succ_v4, envGet_succ_v4, envGet_succ_v4,
            envGet_succ_v4, envGet_succ_v4, envGet_succ_v4, envGet_succ_v4, envGet_succ_v4,
            envGet_succ_v4, envGet_succ_v4, envGet_zero_v4])
    hBupd49 ?_
  v4_pures
  refine Entails.trans (by sep_frame)
    (wpOps_store_u64_int_v5 (addr := g.metaAddr + 32#64) (oldV := flags) (newV := newFlags)
      (P := ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
        ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 remSlack) ∗
        ptsToUninit newEndAll 1 ∗ ptsToUninit pEndNew newRemSlack ∗ RestM)
      (by rw [envGet_zero_v4, val_as64_int64])
      (by rw [envGet_succ_v4, envGet_succ_v4, envGet_zero_v4, hlshr_np]
          exact congrArg (Val.int .w64) (bvInsertBits_packMetaFlags_pages hnp_lt52)) ?_)
  v4_pures
  refine Entails.trans (by sep_frame)
    (wpOps_store_uninit_u8_int_v5 (addr := newEndAll) (newV := 0#8)
      (P := ptsToU64 (g.metaAddr + 32#64) .full newFlags ∗
        ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
        ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 remSlack) ∗
        ptsToUninit pEndNew newRemSlack ∗ RestM)
      (by rw [envGet_succ_v4, envGet_zero_v4, val_as64_int64]; exact hnewEnd_eq)
      (by rw [envGet_zero_v4]) ?_)
  v4_pures; apply wpOps_nil_v5
  by_cases hnr0 : newRemSlack = 0
  · have hmax_eq_new : newMaxReq = newReq := by dsimp only [newRemSlack] at hnr0; omega
    refine realloc_wpTerm_condBr_true
      (by v4_cond; rw [hmaxReq_sub, hmax_eq_new, beq_self_eq_true])
      (by v4_args) ?_
    have hsuf0 : ptsToUninit pEndNew newRemSlack = activeSlotSuffixSep pEndNew newEndAll newRemSlack := by
      rw [hnr0]; unfold activeSlotSuffixSep; simp
    refine Entails.trans (by rw [hsuf0]; dsimp only [newPtr]; sep_frame)
      (step_mremap_blk52_to_36 (remSlack := remSlack)
        (F := activeSlotSuffixSep pEndNew newEndAll newRemSlack ∗
          ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
          ptsToU64 (g.metaAddr + 32#64) .full newFlags ∗
          ptsToU8 newEndAll .full 0#8 ∗ RestM)
        (by rw [hnr0]; exact mremap_tag0_tr8) hpost_reasm)
  · have hnr_pos : 1 ≤ newRemSlack := by omega
    have hneq_f : (BitVec.truncate W.w32.bits (BitVec.ofNat 64 newMaxReq) ==
        BitVec.truncate W.w32.bits (BitVec.ofNat 64 newReq)) = false := by
      rw [trunc32_ofNat64_sh newMaxReq, trunc32_ofNat64_sh newReq, beq_eq_false_iff_ne]
      intro h
      have h2 : BitVec.ofNat 32 newMaxReq = BitVec.ofNat 32 newReq + BitVec.ofNat 32 newRemSlack := by
        rw [← BitVec.ofNat_add, show newReq + newRemSlack = newMaxReq by omega]
      have h3 : BitVec.ofNat 32 newRemSlack = 0#32 :=
        bv32_eq_zero_of_add_eq_sh (BitVec.ofNat 32 newReq) (BitVec.ofNat 32 newRemSlack) (h2.symm.trans h)
      have htn := congrArg BitVec.toNat h3
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newRemSlack < 2 ^ 32)] at htn
      change newRemSlack = 0 at htn; omega
    refine realloc_wpTerm_condBr_false
      (by v4_cond; rw [hmaxReq_sub]; exact hneq_f)
      (by v4_args_norm; rw [hmaxReq_sub, hsub_nr, hnewEnd_eq]) ?_
    refine Entails.trans (by dsimp only [newPtr]; sep_frame)
      (step_mremap_slack_50_to_36 (remSlack := remSlack) hnr_pos hnr_lt hpEndNew_sub
        (F := ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
          ptsToU64 (g.metaAddr + 32#64) .full newFlags ∗
          ptsToU8 newEndAll .full 0#8 ∗ RestM) hpost_reasm)

private theorem wp_realloc_mremap_any_45_oom {maxReq : Nat}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {tailPost : List Val → SepProp}
    {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat}
    {gPos idx allocId oldReq newReq off : Nat}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {info : Pure.BlockInfo}
    (hmax_le : maxReq ≤ 2 ^ 62)
    (hCallMalloc : envCtx.calls symMallocImpl ccMallocImpl
      (v4SpecOfAbiSpec1 ccMallocImpl cc1_1
        (mallocReqStepSpec (MallocngHeapPAt .gib64 (fun _ _ _ _ _ => True) γ pl)
          (MallocngHeapPAt .gib64 (fun _ _ _ _ _ => True) γ pl)
          (MallocngBlock γ) newReq physAvail slotsAvail 4880 maxReq)))
    (hCallMemcpy : envCtx.calls symMemcpy ccMemcpy
      (v4SpecOfAbiSpec1 ccMemcpy cc3_1 (memcpyVecPrefixSpec (bs.take newReq) (min oldReq newReq))))
    (hCallFree : envCtx.calls symLibcFree ccLibcFree
      (v4SpecOfAbiSpec0 ccLibcFree cc1_0
        (freeBlockVecPrefixSpec (MallocngHeapPAt .gib64 (fun _ _ _ _ _ => True) γ pl)
          (MallocngHeapPAt .gib64 (fun _ _ _ _ _ => True) γ pl)
          (MallocngBlock γ) ptr bs oldReq
          (physAvail - Pure.mallocPhysCost newReq) (slotsAvail - Pure.mallocSlotsCost newReq) 1680)))
    (hCallMremap : ∀ (metaAddr : BitVec 64) (activeByte : BitVec 8) (remSlack off' uninitReq kRem : Nat),
      envCtx.calls symMremap ccMremap
        (v4SpecOfAbiSpec1 ccMremap cc4_1
          (mremapMmapPrefixAnyOomSpec metaAddr activeByte remSlack off' uninitReq kRem
            (bs.take newReq) (bs.drop newReq))))
    (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit .gib64)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0) (hptr_64 : ptr.toNat + oldReq ≤ 2 ^ 64)
    (hinfo_ptr : info.ptr = ptr) (hinfo_req : info.reqSize = oldReq)
    (hlen_bs : bs.length ≤ oldReq)
    (hnew_pos : 1 ≤ newReq) (hnew_max : newReq ≤ maxReq)
    (hphys_avail : Pure.reallocPhysCost newReq ≤ physAvail)
    (hslots_avail : Pure.reallocSlotsCost newReq ≤ slotsAvail) :
    let P : HeapStatePred := fun _ _ _ _ _ => True
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let offset16 := idx * (g.stride / 16) + off
    let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
    (ptsTo ptr .full bs ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
      ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
      ghostNatMapAuth γ st.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
      ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
      activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
      activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
      groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
      sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt .gib64 g ∗
      sepList (groupSepAt .gib64) (Pure.eraseAt st.groups gPos) ∗
      physMem (physAvail + physExtra) ∗ vaSlotsAt .gib64 (slotsAvail + slotsExtra)) ⊢
    wpBlockTerm (libcReallocArch envCtx cfg onExit) .erased envCtx cfg libc_realloc_l2 ab
      (fun rets => |==> (allocaRes libc_realloc_l2.allocas ab ∗
        reallocAnyV4Post (MallocngHeapPAt .gib64 P γ pl) γ bs newReq physAvail slotsAvail rets))
      tailPost onExit 45
      [.int .w64 g.groupAddr,
       .int .w64 flags,
       .int .w64 (BitVec.ofNat 64 newReq),
       .int .w64 ptr,
       .int .w64 (g.slotAddr idx),
       .int .w64 131051#64,
       .int .w64 g.metaAddr,
       .int .w64 (BitVec.ofNat 64 g.sc),
       .int .w64 ((flags.extractLsb' 0 16).zeroExtend 64),
       .int .w64 (ptr + BitVec.ofNat 64 oldReq),
       .int .w64 0#64] := by
  intro P g remSlack offset16 flags
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hnew_le2p62 : newReq ≤ 2 ^ 62 := Nat.le_trans hnew_max hmax_le
  have hnew_lt64 : newReq < 2 ^ 64 := by omega
  have hfb34 := wp_realloc_fallback_any_34 (maxReq := maxReq) (envCtx := envCtx) (cfg := cfg) (ab := ab)
    (onExit := onExit) (tailPost := tailPost) (γ := γ) (pl := pl)
    (slotsExtra := slotsExtra) (retiredIds := retiredIds) (info := info)
    hCallMalloc hCallMemcpy hCallFree hinv hcap hgPos hidx hsl
    hptr hptr_nz hptr_al hptr_64 hinfo_ptr hinfo_req hnew_pos hnew_max (by omega) hlen_bs
    hphys_avail hslots_avail
  -- Step `blk 45`
  prog_enter
  v4_pures; apply wpOps_nil_v5
  by_cases hmmap : g.sc = Pure.MMAP_SC ∧ Pure.MMAP_THRESHOLD ≤ newReq
  · rcases hmmap with ⟨hsc63, hnew_thr⟩
    refine realloc_wpTerm_condBr_true
      (by v4_cond; rw [select_bool_reduce_sh, select_bool_reduce_sh, realloc_val_asBool_bool,
            realloc_val_asBool_bool, realloc_val_asBool_bool,
            eval_mremap_blk45_cond hnew_lt64 hsf.sc_cases, decide_eq_true ⟨hsc63, hnew_thr⟩])
      (by v4_args) ?_
    -- Step `blk 46`
    prog_enter
    v4_pures; apply wpOps_nil_v5
    refine realloc_wpTerm_condBr_false
      (by v4_cond; dsimp only [flags]; rw [hsc63]; exact packMetaFlags_lo16_and_fc0_ne_false)
      (by v4_args) ?_
    obtain ⟨hlast0, hmp_pos, _⟩ := hgw.2.2.2.2.2.2.2.2.2.1 hsc63
    have hidx_eq0 : idx = 0 := by have := hsf.slots_len; dsimp only [g] at *; omega
    subst hidx_eq0
    obtain ⟨_, hbase_min, hbase_pg, _, hbase_va⟩ := hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp_pos
    have hva_val : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
    have hstr_old : g.stride = g.mapPages * 4096 - 16 := by
      unfold Pure.GroupDesc.stride; rw [hsc63]; exact Pure.groupStride_mmap
    let oldLen := g.mapPages * 4096
    let newLen := Pure.mmapAllocPageBytes newReq (16 * off)
    let newPages := newLen / 4096
    have hnew_pg : newPages * 4096 = newLen :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (Pure.mmapAllocPageBytes_mod_page newReq (16 * off)))
    have hmp_lt52 : g.mapPages < 2 ^ 52 := by omega
    have hoff255 : off ≤ 255 := hsf.off_ok.1 hsc63
    have ⟨hcost_new, hslots_ge2⟩ := mmap_any_cost_bounds hnew_thr hoff255
    have hnewLen_ge := Pure.mmapAllocPageBytes_ge newReq (16 * off)
    have hnewLen_sl := Pure.mmapAllocPageBytes_slack_lt_page newReq (16 * off)
    have hnewLen_le_offMax : newLen ≤ 0x7ffffffffffffffe := by dsimp only [newLen]; omega
    have hsub_off : ptr - g.slotAddr 0 = BitVec.ofNat 64 (16 * off) := by
      rw [hptr, add_sub_cancel_left64]
    have hadd_4115 : BitVec.ofNat 64 newReq + 0x1013#64 + BitVec.ofNat 64 (16 * off) =
        BitVec.ofNat 64 (newReq + 4115 + 16 * off) := by simp only [← BitVec.ofNat_add]
    have hnewLen_bv : BitVec.ofNat 64 (newReq + 4115 + 16 * off) &&& 0xfffffffffffff000#64 =
        BitVec.ofNat 64 newLen := by
      rw [realloc_and_page_mask, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : newReq + 4115 + 16 * off < 2 ^ 64), page_align_4115]
    have holdLen_bv : flags &&& 0xfffffffffffff000#64 = BitVec.ofNat 64 oldLen :=
      realloc_packMetaFlags_and_hi52 hmp_lt52
    have hslot0_eq : g.slotAddr 0 = g.groupAddr + 16#64 := by unfold Pure.GroupDesc.slotAddr; simp
    have hoff16_eq : offset16 = off := by dsimp only [offset16]; simp
    have herase_slots : sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx 0) = emp := by
      have hlen1 : g.slots.length = 1 := by rw [hsf.slots_len, hlast0]
      cases hs : g.slots with
      | nil => simp [hs] at hlen1
      | cons x xs =>
        cases xs with
        | nil => simp [Pure.eraseAt]
        | cons y ys => simp [hs] at hlen1
    have hendAll_eq : g.groupAddr + BitVec.ofNat 64 (12 + (g.lastIdx + 1) * g.stride) =
        g.slotEndAddr 0 := by unfold Pure.GroupDesc.slotEndAddr; rw [hlast0]
    have htail_eq : groupTailSepAt .gib64 g =
        (ptsTo (g.slotEndAddr 0) .full [0#8] ∗
          ptsToUninit (g.slotEndAddr 0 + 1#64) 3 ∗
          anonRange g.groupAddr oldLen ∗
          mappedPageRange (g.groupAddr.toNat / PAGE_SIZE) (oldLen / PAGE_SIZE) ∗
          vmaTokenAt .gib64 g.groupAddr oldLen) := by
      unfold groupTailSepAt
      simp only [hmp_pos, ↓reduceIte, hendAll_eq]
      have : oldLen - (13 + (g.lastIdx + 1) * g.stride) = 3 := by
        rw [hlast0, Nat.zero_add, Nat.one_mul, hstr_old]; omega
      rw [this]
    have hpEnd_add : (ptr + BitVec.ofNat 64 oldReq) + BitVec.ofNat 64 remSlack = g.slotEndAddr 0 := by
      have hfit0 := hsf.fit_stride
      unfold Pure.GroupDesc.slotEndAddr; rw [hptr, hslot0_eq]
      dsimp only [remSlack, g] at *
      simp only [Nat.zero_add, Nat.one_mul, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; omega
    let keep := min bs.length newReq
    let bsKeep := bs.take newReq
    let bsDrop := bs.drop newReq
    have hbsKeep_len : bsKeep.length = keep := by
      dsimp only [bsKeep, keep]; rw [List.length_take, Nat.min_comm]
    have hbsDrop_len : bsDrop.length = bs.length - keep := by
      dsimp only [bsDrop, keep]; rw [List.length_drop]; omega
    let keepPrefLen := 16 + 16 * off + bsKeep.length
    let prefLen := 16 + 16 * off + bs.length
    have hkeepPref_le_new : keepPrefLen ≤ newLen := by
      dsimp only [keepPrefLen]; rw [hbsKeep_len]; dsimp only [keep, newLen]; omega
    have hlen_tot : keepPrefLen + (bsDrop.length + ((oldReq - bs.length) + remSlack + 4)) = oldLen := by
      have := hsf.fit_stride
      dsimp only [keepPrefLen, remSlack]; rw [hbsKeep_len, hbsDrop_len, hstr_old]; dsimp only [keep]; omega
    have hbKeep_eq : g.groupAddr + BitVec.ofNat 64 keepPrefLen = ptr + BitVec.ofNat 64 keep := by
      dsimp only [keepPrefLen]; rw [hbsKeep_len, hptr, hslot0_eq]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hbSuf_eq : g.groupAddr + BitVec.ofNat 64 prefLen = ptr + BitVec.ofNat 64 bs.length := by
      dsimp only [prefLen]; rw [hptr, hslot0_eq]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hbKeep_add_drop : (g.groupAddr + BitVec.ofNat 64 keepPrefLen) + BitVec.ofNat 64 bsDrop.length =
        g.groupAddr + BitVec.ofNat 64 prefLen := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; dsimp only [keepPrefLen, prefLen]; rw [hbsKeep_len, hbsDrop_len]; dsimp only [keep]; omega
    have hsuf_assemble :
        (ptsTo (ptr + BitVec.ofNat 64 keep) .full bsDrop ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr 0) remSlack ∗
          ptsTo (g.slotEndAddr 0) .full [0#8] ∗
          ptsToUninit (g.slotEndAddr 0 + 1#64) 3) =
        mmapOldSuffixWithDropAt bsDrop (oldReq - bs.length) remSlack
          (g.groupAddr + BitVec.ofNat 64 keepPrefLen) := by
      unfold mmapOldSuffixWithDropAt mmapOldSuffixAt
      rw [hbKeep_add_drop, ← hbKeep_eq]
      have ha1 : (g.groupAddr + BitVec.ofNat 64 prefLen) + BitVec.ofNat 64 (oldReq - bs.length) =
          ptr + BitVec.ofNat 64 oldReq := by
        rw [hbSuf_eq, BitVec.add_assoc, ← BitVec.ofNat_add,
          show bs.length + (oldReq - bs.length) = oldReq by omega]
      have ha2 : (g.groupAddr + BitVec.ofNat 64 prefLen) + BitVec.ofNat 64 ((oldReq - bs.length) + remSlack) =
          g.slotEndAddr 0 := by
        rw [show BitVec.ofNat 64 ((oldReq - bs.length) + remSlack) =
            BitVec.ofNat 64 (oldReq - bs.length) + BitVec.ofNat 64 remSlack from BitVec.ofNat_add _ _,
          ← BitVec.add_assoc, ha1, hpEnd_add]
      rw [ha1, ha2, hbSuf_eq]
    let HeapCoreNoBudget : SepProp :=
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn st.brkStart st.brkCur ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx
    let StaticGrp : SepProp :=
      ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
      ghostNatMapAuth γ st.allocTable ∗
      groupMetaOnlySep g ∗
      sepList (groupSepAt .gib64) (Pure.eraseAt st.groups gPos) ∗
      HeapCoreNoBudget
    -- Pull `activeByte` out of `groupHdrOnlySep g`
    refine Entails.trans (show _ ⊢ groupHdrOnlySep g ∗
        (ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes 0 remSlack offset16) ∗
          activeSlotOuterPrefixSep (g.slotAddr 0) off ∗
          activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr 0) remSlack ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx 0) ∗ groupTailSepAt .gib64 g ∗
          ErrnoOwn ∗ physMem (physAvail + physExtra) ∗ vaSlotsAt .gib64 (slotsAvail + slotsExtra) ∗
          StaticGrp) by dsimp only [StaticGrp, HeapCoreNoBudget]; sep_frame) ?_
    refine Entails.trans (by unfold groupHdrOnlySep; exact groupHdr_pull_activeByte g.groupAddr g.metaAddr g.activeIdx _) ?_
    refine sepExists_elim fun activeByte => pure_sepConj_elim_left fun hact_byte => ?_
    -- Pack `mmapPrefixAt ... bsKeep` + `mmapOldSuffixWithDropAt bsDrop`
    have hpack_io :
        (ptsToU64 g.groupAddr .full g.metaAddr ∗ ptsTo (g.groupAddr + 8#64) .full [activeByte] ∗
          ptsToUninit (g.groupAddr + 9#64) 3 ∗
          ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes 0 remSlack offset16) ∗
          activeSlotOuterPrefixSep (g.slotAddr 0) off ∗
          activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr 0) remSlack ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx 0) ∗ groupTailSepAt .gib64 g ∗
          ErrnoOwn ∗ physMem (physAvail + physExtra) ∗ vaSlotsAt .gib64 (slotsAvail + slotsExtra) ∗
          StaticGrp) =
        (mmapPrefixAt g.metaAddr activeByte remSlack off bsKeep g.groupAddr ∗
          mmapOldSuffixWithDropAt bsDrop (oldReq - bs.length) remSlack
            (g.groupAddr + BitVec.ofNat 64 keepPrefLen) ∗
          anonRange g.groupAddr oldLen ∗ mappedPageRange (g.groupAddr.toNat / PAGE_SIZE) (oldLen / PAGE_SIZE) ∗ vmaTokenAt .gib64 g.groupAddr oldLen ∗
          ErrnoOwn ∗ physMem (physAvail + physExtra) ∗ vaSlotsAt .gib64 (slotsAvail + slotsExtra) ∗
          StaticGrp) := by
      rw [ptsTo_split_take_drop ptr bs newReq (by omega), herase_slots, htail_eq, ← hsuf_assemble]
      unfold mmapPrefixAt
      rw [← hslot0_eq, ← hptr, hoff16_eq]
      dsimp only [bsKeep, bsDrop, keep]
      exact Entails.antisymm (by sep_frame) (by sep_frame)
    rw [hpack_io]
    -- Step `blk 47`
    prog_enter
    v4_pures; apply wpOps_nil_v5
    by_cases heq_len : oldLen = newLen
    · -- Same-page branch (`oldLen = newLen`): `blk 47 -> blk 48 -> blk 49`
      refine realloc_wpTerm_condBr_false
        (by v4_cond; rw [holdLen_bv, hsub_off, hadd_4115, hnewLen_bv, heq_len]; exact bne_self_eq_false _)
        (by v4_args_norm; rw [hsub_off, hadd_4115, hnewLen_bv]) ?_
      have hnp_eq_mp : newPages = g.mapPages := by dsimp only [oldLen] at heq_len; omega
      have hgrp_ne_neg1 : g.groupAddr ≠ -1#64 := by
        intro hneg
        have htn := congrArg BitVec.toNat hneg
        have : (-1#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
        rw [this] at htn; omega
      prog_enter
      v4_pures; apply wpOps_nil_v5
      refine realloc_wpTerm_condBr_false
        (by v4_cond; rw [add1_eq_zero_iff_neg1, beq_false_of_ne hgrp_ne_neg1])
        (by v4_args_norm; rw [← hnew_pg]) ?_
      have hcap_same : 4096 * st.metaAreas.length +
          ((st.groups.map Pure.GroupDesc.physBytes).sum + newPages * 4096 - g.mapPages * 4096) +
          physAvail + physExtra ≤ maxHeapPhysInit .gib64 := by
        rw [hnp_eq_mp, Nat.add_sub_cancel]; exact hcap
      have hSufSame :
          mmapOldSuffixWithDropAt bsDrop (oldReq - bs.length) remSlack
            (g.groupAddr + BitVec.ofNat 64 keepPrefLen) ⊢
          |==> ptsToUninit ((g.groupAddr + 16#64 + BitVec.ofNat 64 (16 * off)) + BitVec.ofNat 64 keep)
            (newPages * 4096 - (16 + 16 * off + keep)) := by
        rw [← hsuf_assemble, hnp_eq_mp, show g.groupAddr + 16#64 + BitVec.ofNat 64 (16 * off) = ptr by
          rw [hptr, hslot0_eq]]
        have hlen_eq : (oldReq - bs.length) + (remSlack + (1 + 3)) =
            g.mapPages * 4096 - (16 + 16 * off + bs.length) := by
          have := hsf.fit_stride; dsimp only [remSlack]; rw [hstr_old]; omega
        have hcol := mmapSame_collapse_uninit hlen_bs (by omega) (by omega) hlen_eq hpEnd_add
        have hdem : ptsTo (ptr + BitVec.ofNat 64 keep) .full bsDrop ⊢
            |==> ptsToUninit (ptr + BitVec.ofNat 64 keep) (bs.length - keep) := by
          simpa only [hbsDrop_len] using ptsTo_uninit_of_full (ptr + BitVec.ofNat 64 keep) bsDrop
        refine Entails.trans (bupd_both_mr hdem hcol) (bupd_mono ?_)
        have ha : (ptr + BitVec.ofNat 64 keep) + BitVec.ofNat 64 (bs.length - keep) =
            ptr + BitVec.ofNat 64 bs.length := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add,
            show keep + (bs.length - keep) = bs.length by dsimp only [keep]; omega]
        rw [← ha, ← ptsToUninit_add (by omega),
          show (bs.length - keep) + (g.mapPages * 4096 - (16 + 16 * off + bs.length)) =
            g.mapPages * 4096 - (16 + 16 * off + keep) by
              have := hsf.fit_stride; dsimp only [keep]; rw [hstr_old] at this; omega]
        exact Entails.rfl
      refine Entails.trans ?_
        (step_mremap_commit_any_49 (newBase := g.groupAddr) (newPages := newPages)
          (physRem := physAvail) (slotsRem := slotsAvail) (slotsExtra := slotsExtra)
          (retiredIds := retiredIds) (info := info)
          hinv hgPos hidx hsl hsc63 hact_byte hnew_pg hbase_min hbase_pg
          (by rw [hnp_eq_mp]; exact hbase_va) hcap_same
          (Nat.sub_le _ _) (Nat.sub_le _ _) hnew_le2p62 hSufSame)
      rw [hnp_eq_mp]
      dsimp only [StaticGrp, HeapCoreNoBudget, oldLen, bsKeep]; unfold mremapAnyHeapTail; sep_frame
    · -- Different-page `mremap` branch (`oldLen ≠ newLen`, BOTH growing AND shrinking!):
      have hne_bv : (BitVec.ofNat 64 oldLen != BitVec.ofNat 64 newLen) = true := by
        rw [bne_iff_ne]; intro hb
        have htn := congrArg BitVec.toNat hb
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : oldLen < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : newLen < 2 ^ 64)] at htn
        exact heq_len htn
      refine realloc_wpTerm_condBr_true
        (by v4_cond; rw [holdLen_bv, hsub_off, hadd_4115, hnewLen_bv]; exact hne_bv)
        (by v4_args_norm; rw [holdLen_bv, hsub_off, hadd_4115, hnewLen_bv]) ?_
      let dPhys := newLen - oldLen
      have hdPhys_le_cost : dPhys ≤ Pure.reallocPhysCost newReq := by dsimp only [dPhys, newLen]; omega
      have hdPhys_le : dPhys ≤ physAvail := Nat.le_trans hdPhys_le_cost hphys_avail
      let kRem := slotsAvail + slotsExtra
      have hphys_split : physMem (physAvail + physExtra) =
          (physMem dPhys ∗ physMem ((physAvail - dPhys) + physExtra)) := by
        rw [← physMem_add, show dPhys + ((physAvail - dPhys) + physExtra) = physAvail + physExtra by omega]
      have hold_tn : (BitVec.ofNat 64 oldLen).toNat = oldLen := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hnew_tn : (BitVec.ofNat 64 newLen).toNat = newLen := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hold_pg_eq : Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat = oldLen := by
        rw [hold_tn]; exact pageAlignUp_mul_4096 g.mapPages
      have hnew_pg_eq : Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat = newLen := by
        rw [hnew_tn, ← hnew_pg]; exact pageAlignUp_mul_4096 newPages
      -- Step `blk 53`: call `__mremap(g.groupAddr, oldLen, newLen, 1)`
      prog_enter
      v4_pures
      let mrSpec := v4SpecOfAbiSpec1 ccMremap cc4_1
        (mremapMmapPrefixAnyOomSpec g.metaAddr activeByte remSlack off (oldReq - bs.length) kRem bsKeep bsDrop)
      let QPostMr : BitVec 64 → SepProp := fun newBase =>
        ErrnoOwn ∗
        ((⌜newBase ≠ -1#64 ∧ MMAP_MIN_ADDR ≤ newBase.toNat ∧
            newBase.toNat % PAGE_SIZE = 0 ∧ newBase.toNat + newLen ≤ USER_VA_LIMIT⌝ ∗
          mmapPrefixAt g.metaAddr activeByte remSlack off bsKeep newBase ∗
          ptsToUninit (newBase + BitVec.ofNat 64 keepPrefLen) (newLen - keepPrefLen) ∗
          anonRange newBase newLen ∗ mappedPageRange (newBase.toNat / PAGE_SIZE) (newLen / PAGE_SIZE) ∗ vmaTokenAt .gib64 newBase newLen ∗ vaSlotsAt .gib64 kRem) ∨ₛ
         (⌜newBase = -1#64⌝ ∗
          mmapPrefixAt g.metaAddr activeByte remSlack off bsKeep g.groupAddr ∗
          mmapOldSuffixWithDropAt bsDrop (oldReq - bs.length) remSlack
            (g.groupAddr + BitVec.ofNat 64 keepPrefLen) ∗
          anonRange g.groupAddr oldLen ∗ mappedPageRange (g.groupAddr.toNat / PAGE_SIZE) (oldLen / PAGE_SIZE) ∗ vmaTokenAt .gib64 g.groupAddr oldLen ∗
          physMem dPhys ∗ vaSlotsAt .gib64 kRem))
      refine Entails.trans (Q := mrSpec.pre _ ∗ (StaticGrp ∗ physMem ((physAvail - dPhys) + physExtra))) ?_
        (wpOps_cons_call_1_frame_v5 (spec := mrSpec) (QPost := QPostMr)
          rfl (hCallMremap g.metaAddr activeByte remSlack off (oldReq - bs.length) kRem) ?_ ?_)
      · simp only [envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, envGet_succ_v4, BitVec.zero_or]
        have hPreEq : mrSpec.pre
            [.int .w64 g.groupAddr, .int .w64 (BitVec.ofNat 64 oldLen),
             .int .w64 (BitVec.ofNat 64 newLen), .int .w64 1#64] =
            (⌜g.groupAddr.toNat % PAGE_SIZE = 0 ∧
              0 < (BitVec.ofNat 64 oldLen).toNat ∧ 0 < (BitVec.ofNat 64 newLen).toNat ∧
              (BitVec.ofNat 64 newLen).toNat ≤ 0x7ffffffffffffffe ∧
              keepPrefLen ≤ Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat ∧
              2 ≤ kRem ∧
              g.groupAddr.toNat + Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat ≤ USER_VA_LIMIT ∧
              keepPrefLen + (bsDrop.length + ((oldReq - bs.length) + remSlack + 4)) =
                Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat ∧
              (1#64 : BitVec 64).truncate 32 = 1#32⌝ ∗
            mmapPrefixAt g.metaAddr activeByte remSlack off bsKeep g.groupAddr ∗
            mmapOldSuffixWithDropAt bsDrop (oldReq - bs.length) remSlack
              (g.groupAddr + BitVec.ofNat 64 keepPrefLen) ∗
            anonRange g.groupAddr (Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat) ∗
            mappedPageRange (g.groupAddr.toNat / PAGE_SIZE) (Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat / PAGE_SIZE) ∗
            vmaToken g.groupAddr (Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat) ∗
            physMem (Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat -
              Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat) ∗
            vaSlots kRem ∗
            ErrnoOwn) := rfl
        rw [hPreEq, hold_pg_eq, hnew_pg_eq, hold_tn, hnew_tn, hphys_split]
        simp only [vmaTokenAt_gib64, vaSlotsAt_gib64]
        have hp_mr : g.groupAddr.toNat % PAGE_SIZE = 0 ∧ 0 < oldLen ∧ 0 < newLen ∧
            newLen ≤ 0x7ffffffffffffffe ∧ keepPrefLen ≤ newLen ∧ 2 ≤ kRem ∧
            g.groupAddr.toNat + oldLen ≤ USER_VA_LIMIT ∧
            keepPrefLen + (bsDrop.length + ((oldReq - bs.length) + remSlack + 4)) = oldLen ∧
            (1#64 : BitVec 64).truncate 32 = 1#32 :=
          ⟨hbase_pg, by omega, by omega, hnewLen_le_offMax, hkeepPref_le_new,
           by dsimp only [kRem]; omega, hbase_va, hlen_tot, rfl⟩
        dsimp only [dPhys, kRem]; sep_frame
      · intro rets
        simp only [envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, envGet_succ_v4, BitVec.zero_or]
        dsimp only [mrSpec, v4SpecOfAbiSpec1, QPostMr]
        refine sepExists_mono fun newBase => sepConj_mono_right _ ?_
        have hPostEq :
            (mremapMmapPrefixAnyOomSpec g.metaAddr activeByte remSlack off (oldReq - bs.length) kRem
              bsKeep bsDrop).post
              (writeCallConvLocs {} cc4_1.argLocs
                [.int .w64 g.groupAddr, .int .w64 (BitVec.ofNat 64 oldLen),
                 .int .w64 (BitVec.ofNat 64 newLen), .int .w64 1#64])
              (writeCallConvLocs {} [.x 0] [.int .w64 newBase]) =
            (ErrnoOwn ∗
              ((⌜newBase ≠ -1#64 ∧ MMAP_MIN_ADDR ≤ newBase.toNat ∧
                  newBase.toNat % PAGE_SIZE = 0 ∧
                  newBase.toNat + Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat ≤ USER_VA_LIMIT⌝ ∗
                mmapPrefixAt g.metaAddr activeByte remSlack off bsKeep newBase ∗
                ptsToUninit (newBase + BitVec.ofNat 64 keepPrefLen)
                  (Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat - keepPrefLen) ∗
                anonRange newBase (Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat) ∗
                mappedPageRange (newBase.toNat / PAGE_SIZE) (Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat / PAGE_SIZE) ∗
                vmaToken newBase (Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat) ∗
                vaSlots kRem) ∨ₛ
               (⌜newBase = -1#64⌝ ∗
                mmapPrefixAt g.metaAddr activeByte remSlack off bsKeep g.groupAddr ∗
                mmapOldSuffixWithDropAt bsDrop (oldReq - bs.length) remSlack
                  (g.groupAddr + BitVec.ofNat 64 keepPrefLen) ∗
                anonRange g.groupAddr (Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat) ∗
                mappedPageRange (g.groupAddr.toNat / PAGE_SIZE) (Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat / PAGE_SIZE) ∗
                vmaToken g.groupAddr (Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat) ∗
                physMem (Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat -
                  Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat) ∗
                vaSlots kRem))) := rfl
        rw [hPostEq, hold_pg_eq, hnew_pg_eq]
        simp only [vmaTokenAt_gib64, vaSlotsAt_gib64]
        exact Entails.rfl
      intro newBase
      apply wpOps_nil_v5
      refine realloc_wpTerm_br_eq (by v4_args) ?_
      dsimp only [QPostMr]
      refine Entails.trans (show _ ⊢
          ((⌜newBase ≠ -1#64 ∧ MMAP_MIN_ADDR ≤ newBase.toNat ∧
              newBase.toNat % PAGE_SIZE = 0 ∧ newBase.toNat + newLen ≤ USER_VA_LIMIT⌝ ∗
            mmapPrefixAt g.metaAddr activeByte remSlack off bsKeep newBase ∗
            ptsToUninit (newBase + BitVec.ofNat 64 keepPrefLen) (newLen - keepPrefLen) ∗
            anonRange newBase newLen ∗ mappedPageRange (newBase.toNat / PAGE_SIZE) (newLen / PAGE_SIZE) ∗ vmaTokenAt .gib64 newBase newLen ∗ vaSlotsAt .gib64 kRem) ∨ₛ
           (⌜newBase = -1#64⌝ ∗
            mmapPrefixAt g.metaAddr activeByte remSlack off bsKeep g.groupAddr ∗
            mmapOldSuffixWithDropAt bsDrop (oldReq - bs.length) remSlack
              (g.groupAddr + BitVec.ofNat 64 keepPrefLen) ∗
            anonRange g.groupAddr oldLen ∗ mappedPageRange (g.groupAddr.toNat / PAGE_SIZE) (oldLen / PAGE_SIZE) ∗ vmaTokenAt .gib64 g.groupAddr oldLen ∗
            physMem dPhys ∗ vaSlotsAt .gib64 kRem)) ∗
          (ErrnoOwn ∗ StaticGrp ∗ physMem ((physAvail - dPhys) + physExtra)) by sep_frame) ?_
      rw [sepOr_sepConj_left]
      refine sepOr_elim ?_ ?_
      · -- `mremap` SUCCESS (`newBase ≠ -1#64`): `blk 48 -> blk 49`
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hne1, hnb_min, hnb_pg, hnb_va⟩ => ?_
        prog_enter
        v4_pures; apply wpOps_nil_v5
        refine realloc_wpTerm_condBr_false
          (by v4_cond; rw [add1_eq_zero_iff_neg1, beq_false_of_ne hne1])
          (by v4_args_norm; rw [← hnew_pg]) ?_
        have hcap_mr : 4096 * st.metaAreas.length +
            ((st.groups.map Pure.GroupDesc.physBytes).sum + newPages * 4096 - g.mapPages * 4096) +
            (physAvail - dPhys) + physExtra ≤ maxHeapPhysInit .gib64 := by
          have hg_phys : g.physBytes = oldLen := rfl
          have hg_le_sum : oldLen ≤ (st.groups.map Pure.GroupDesc.physBytes).sum := by
            rw [← hg_phys]; exact nat_le_sum_of_mem (List.mem_map_of_mem hg_mem)
          rw [hnew_pg]; dsimp only [dPhys, oldLen] at *; omega
        have hnewPtr_keep : newBase + BitVec.ofNat 64 keepPrefLen =
            (newBase + 16#64 + BitVec.ofNat 64 (16 * off)) + BitVec.ofNat 64 keep := by
          dsimp only [keepPrefLen]; rw [hbsKeep_len]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hSufMr :
            ptsToUninit (newBase + BitVec.ofNat 64 keepPrefLen) (newLen - keepPrefLen) ⊢
            |==> ptsToUninit ((newBase + 16#64 + BitVec.ofNat 64 (16 * off)) + BitVec.ofNat 64 keep)
              (newPages * 4096 - (16 + 16 * off + keep)) := by
          rw [hnewPtr_keep, hnew_pg]; dsimp only [keepPrefLen]; rw [hbsKeep_len]; exact bupd_intro _
        refine Entails.trans ?_
          (step_mremap_commit_any_49 (newBase := newBase) (newPages := newPages)
            (physRem := physAvail - dPhys) (slotsRem := slotsAvail)
            (slotsExtra := slotsExtra) (retiredIds := retiredIds) (info := info)
            hinv hgPos hidx hsl hsc63 hact_byte hnew_pg hnb_min hnb_pg
            (by rw [hnew_pg]; exact hnb_va) hcap_mr
            (by omega) (Nat.sub_le _ _) hnew_le2p62 hSufMr)
        rw [hnew_pg]
        dsimp only [StaticGrp, HeapCoreNoBudget, kRem, bsKeep]; unfold mremapAnyHeapTail; sep_frame
      · -- `mremap` `MAP_FAILED` (`newBase = -1#64`): `blk 48 -> blk 34` fallback with full `bs` restored
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun hneg1 => ?_
        prog_enter
        v4_pures; apply wpOps_nil_v5
        refine realloc_wpTerm_condBr_true
          (by v4_cond; rw [hneg1, neg1_add1_eq_zero]; rfl)
          (by v4_args) ?_
        refine Entails.trans ?_ hfb34
        have hhdr_in :
            (ptsToU64 g.groupAddr .full g.metaAddr ∗ ptsTo (g.groupAddr + 8#64) .full [activeByte] ∗
              ptsToUninit (g.groupAddr + 9#64) 3) ⊢ groupHdrOnlySep g := by
          unfold groupHdrOnlySep
          refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
          exact Entails.trans (pure_sepConj_intro_left hact_byte Entails.rfl)
            (sepExists_intro (fun ab => ⌜ab &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
              ptsTo (g.groupAddr + 8#64) .full [ab]) activeByte)
        refine Entails.trans (show _ ⊢
            (mmapPrefixAt g.metaAddr activeByte remSlack off bsKeep g.groupAddr ∗
              mmapOldSuffixWithDropAt bsDrop (oldReq - bs.length) remSlack
                (g.groupAddr + BitVec.ofNat 64 keepPrefLen) ∗
              anonRange g.groupAddr oldLen ∗ mappedPageRange (g.groupAddr.toNat / PAGE_SIZE) (oldLen / PAGE_SIZE) ∗ vmaTokenAt .gib64 g.groupAddr oldLen ∗
              ErrnoOwn ∗ physMem (physAvail + physExtra) ∗ vaSlotsAt .gib64 (slotsAvail + slotsExtra) ∗
              StaticGrp) by rw [hphys_split]; dsimp only [kRem]; sep_frame) ?_
        rw [← hpack_io]
        refine Entails.trans (show _ ⊢
            (ptsToU64 g.groupAddr .full g.metaAddr ∗ ptsTo (g.groupAddr + 8#64) .full [activeByte] ∗
              ptsToUninit (g.groupAddr + 9#64) 3) ∗
            (ptsTo ptr .full bs ∗
              ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
              ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes 0 remSlack offset16) ∗
              activeSlotOuterPrefixSep (g.slotAddr 0) off ∗
              activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr 0) remSlack ∗
              sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx 0) ∗ groupTailSepAt .gib64 g ∗
              ErrnoOwn ∗ physMem (physAvail + physExtra) ∗ vaSlotsAt .gib64 (slotsAvail + slotsExtra) ∗
              StaticGrp) by sep_frame) ?_
        refine Entails.trans (sepConj_mono_left _ hhdr_in) ?_
        dsimp only [StaticGrp, HeapCoreNoBudget]; sep_frame
  · -- Not `MMAP_SC` or `newReq ≤ 131051`: `blk 45 -> blk 34` fallback
    refine realloc_wpTerm_condBr_false
      (by v4_cond; rw [select_bool_reduce_sh, select_bool_reduce_sh, realloc_val_asBool_bool,
            realloc_val_asBool_bool, realloc_val_asBool_bool,
            eval_mremap_blk45_cond hnew_lt64 hsf.sc_cases, decide_eq_false hmmap])
      (by v4_args) ?_
    exact hfb34

/-! ## 6. Composed `blk 21` Dispatcher & Top-Level General-Size / Shrinking Contracts -/

private theorem wp_realloc_any_21_oom {maxReq : Nat}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {tailPost : List Val → SepProp}
    {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos idx allocId oldReq newReq off : Nat}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {info : Pure.BlockInfo}
    (hmax_le : maxReq ≤ 2 ^ 62)
    (hSymSc : envCtx.symAddr symSizeClasses = pl.atomAddr malloc_size_classesAtom.id)
    (hSymDeb : envCtx.symAddr symDebruijn5048 = pl.atomAddr debruijn32_5048Atom.id)
    (hCallMalloc : envCtx.calls symMallocImpl ccMallocImpl
      (v4SpecOfAbiSpec1 ccMallocImpl cc1_1
        (mallocReqStepSpec (MallocngHeapPAt .gib64 (fun _ _ _ _ _ => True) γ pl)
          (MallocngHeapPAt .gib64 (fun _ _ _ _ _ => True) γ pl)
          (MallocngBlock γ) newReq physAvail slotsAvail 4880 maxReq)))
    (hCallMemcpy : envCtx.calls symMemcpy ccMemcpy
      (v4SpecOfAbiSpec1 ccMemcpy cc3_1 (memcpyVecPrefixSpec (bs.take newReq) (min oldReq newReq))))
    (hCallFree : envCtx.calls symLibcFree ccLibcFree
      (v4SpecOfAbiSpec0 ccLibcFree cc1_0
        (freeBlockVecPrefixSpec (MallocngHeapPAt .gib64 (fun _ _ _ _ _ => True) γ pl)
          (MallocngHeapPAt .gib64 (fun _ _ _ _ _ => True) γ pl)
          (MallocngBlock γ) ptr bs oldReq
          (physAvail - Pure.mallocPhysCost newReq) (slotsAvail - Pure.mallocSlotsCost newReq) 1680)))
    (hCallMremap : ∀ (metaAddr : BitVec 64) (activeByte : BitVec 8) (remSlack off' uninitReq kRem : Nat),
      envCtx.calls symMremap ccMremap
        (v4SpecOfAbiSpec1 ccMremap cc4_1
          (mremapMmapPrefixAnyOomSpec metaAddr activeByte remSlack off' uninitReq kRem
            (bs.take newReq) (bs.drop newReq))))
    (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit .gib64)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0) (hptr_64 : ptr.toNat + oldReq ≤ 2 ^ 64)
    (hinfo_ptr : info.ptr = ptr) (hinfo_req : info.reqSize = oldReq)
    (hnew_lo : 1 ≤ newReq) (hnew_hi : newReq ≤ maxReq)
    (hlen_bs : bs.length ≤ oldReq)
    (hphys_avail : Pure.reallocPhysCost newReq ≤ physAvail)
    (hslots_avail : Pure.reallocSlotsCost newReq ≤ slotsAvail) :
    let P : HeapStatePred := fun _ _ _ _ _ => True
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let offset16 := idx * (g.stride / 16) + off
    let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
      RODataAtomLoaded debruijn32_5048Atom pl ∗
      ptsTo ptr .full bs ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
      ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
      ghostNatMapAuth γ st.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
      ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
      activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
      activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
      groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
      sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt .gib64 g ∗
      sepList (groupSepAt .gib64) (Pure.eraseAt st.groups gPos) ∗
      physMem (physAvail + physExtra) ∗ vaSlotsAt .gib64 (slotsAvail + slotsExtra)) ⊢
    wpBlockTerm (libcReallocArch envCtx cfg onExit) .erased envCtx cfg libc_realloc_l2 ab
      (fun rets => |==> (allocaRes libc_realloc_l2.allocas ab ∗
        reallocAnyV4Post (MallocngHeapPAt .gib64 P γ pl) γ bs newReq physAvail slotsAvail rets))
      tailPost onExit 21
      [.int .w64 g.groupAddr,
       .int .w64 flags,
       .int .w64 (BitVec.ofNat 64 newReq),
       .int .w64 ptr,
       .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
       .int .w64 (BitVec.ofNat 64 g.stride),
       .int .w64 (BitVec.ofNat 64 idx),
       .int .w64 g.metaAddr,
       .int .w64 (BitVec.ofNat 64 g.sc),
       .int .w64 ((flags.extractLsb' 0 16).zeroExtend 64)] := by
  intro P g remSlack offset16 flags
  have hgw := inv_groups_wf hinv g (List.getElem_mem hgPos)
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  let Rest21 : SepProp :=
    RODataAtomLoaded malloc_size_classesAtom pl ∗
    RODataAtomLoaded debruijn32_5048Atom pl ∗
    ptsTo ptr .full bs ∗
    ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
    ghostNatMapAuth γ st.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
    protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
    sepList (metaAreaSep st.secret) st.metaAreas ∗
    sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
    ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
    activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
    groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
    physMem (physAvail + physExtra) ∗ vaSlotsAt .gib64 (slotsAvail + slotsExtra)
  refine Entails.trans (by dsimp only [Rest21]; sep_frame)
    (wp_realloc_slack_21_to_28_at_of_lt (vg := .gib64) (F := Rest21) hinv hgPos hidx hsl hptr
      (by omega : newReq < 2 ^ 63)
      (fun hfit_max hnew_thr => ?_)
      (fun _hor =>
        Entails.trans (by dsimp only [Rest21]; sep_frame)
          (wp_realloc_mremap_any_45_oom hmax_le hCallMalloc hCallMemcpy hCallFree hCallMremap
            hinv hcap hgPos hidx hsl hptr hptr_nz hptr_al hptr_64 hinfo_ptr hinfo_req
            hlen_bs hnew_lo hnew_hi hphys_avail hslots_avail)))
  let Rest29 : SepProp :=
    ptsTo ptr .full bs ∗
    ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
    ghostNatMapAuth γ st.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
    protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
    sepList (metaAreaSep st.secret) st.metaAreas ∗
    sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
    ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
    activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
    activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
    groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
    sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt .gib64 g ∗
    sepList (groupSepAt .gib64) (Pure.eraseAt st.groups gPos) ∗
    physMem (physAvail + physExtra) ∗ vaSlotsAt .gib64 (slotsAvail + slotsExtra)
  refine Entails.trans (by dsimp only [Rest21, Rest29]; sep_frame)
    (wp_realloc_sizeToClass_29_to_33 (F := Rest29) hSymSc hSymDeb hnew_thr hsf.sc_cases
      (fun hsc48 => ?_) ?_)
  · exact Entails.trans (by dsimp only [Rest29]; sep_frame)
      (wp_realloc_inplace_any_40 (retiredIds := retiredIds) (info := info)
        hinv hcap hgPos hidx hsl hsc48 hptr hptr_nz hptr_al hlen_bs hfit_max hnew_thr)
  · exact Entails.trans (by dsimp only [Rest29]; sep_frame)
      (wp_realloc_fallback_any_34 (maxReq := maxReq)
        (retiredIds := retiredIds) (info := info)
        hCallMalloc hCallMemcpy hCallFree hinv hcap hgPos hidx hsl
        hptr hptr_nz hptr_al hptr_64 hinfo_ptr hinfo_req hnew_lo hnew_hi (by omega) hlen_bs
        hphys_avail hslots_avail)

private theorem libc_realloc_any_req_oom_2p62_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    (h_mremap_any : ∀ bs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "mremap") deps.Ctx (mremapMaymoveAnyVmaOomSpec bs))
    (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl)
    (hdeps_ctx : ctx ⊢ deps.Ctx) (hoom : ctx ⊢ oomAllowed)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq newReq physAvail slotsAvail : Nat)
    (h_malloc : AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocReqStepSpec (MallocngHeapPAt .gib64 (fun _ _ _ _ _ => True) γ pl)
        (MallocngHeapPAt .gib64 (fun _ _ _ _ _ => True) γ pl)
        (MallocngBlock γ) newReq physAvail slotsAvail 4880 (2 ^ 62)))
    (h_free : AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockStepSpec (MallocngHeapPAt .gib64 (fun _ _ _ _ _ => True) γ pl)
        (MallocngHeapPAt .gib64 (fun _ _ _ _ _ => True) γ pl) (MallocngBlock γ)
        ptr oldReq (physAvail - Pure.mallocPhysCost newReq) (slotsAvail - Pure.mallocSlotsCost newReq) 1680)) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      { stackNeed := 4960
        pre := fun rb =>
          ⌜rb.x0 = ptr ∧ rb.x1.toNat = newReq ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧
            1 ≤ newReq ∧ newReq ≤ 2 ^ 62 ∧
            Pure.reallocPhysCost newReq ≤ physAvail ∧ Pure.reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
          ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          MallocngBlock γ ptr oldReq ∗
          MallocngHeapPAt .gib64 (fun _ _ _ _ _ => True) γ pl physAvail slotsAvail
        post := (reallocAnyOomSpec (MallocngHeapPAt .gib64 (fun _ _ _ _ _ => True) γ pl)
          (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960 (2 ^ 62)).post } := by
  rw [hpl.sym_libc_realloc]
  let P : HeapStatePred := fun _ _ _ _ _ => True
  let roPair : SepProp := RODataAtomLoaded malloc_size_classesAtom pl ∗ RODataAtomLoaded debruijn32_5048Atom pl
  have hro_pair : ctx ⊢ roPair := Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hsc_ro hdeb_ro)
  refine abiCallOk_with_pers_pre_sh hro_pair ?_
  let malV4 := v4SpecOfAbiSpec1 ccMallocImpl cc1_1
    (mallocReqStepSpec (MallocngHeapPAt .gib64 P γ pl) (MallocngHeapPAt .gib64 P γ pl)
      (MallocngBlock γ) newReq physAvail slotsAvail 4880 (2 ^ 62))
  let mcpV4 := v4SpecOfAbiSpec1 ccMemcpy cc3_1 (memcpyVecPrefixSpec (bs.take newReq) (min oldReq newReq))
  let freV4 := v4SpecOfAbiSpec0 ccLibcFree cc1_0
    (freeBlockVecPrefixSpec (MallocngHeapPAt .gib64 P γ pl) (MallocngHeapPAt .gib64 P γ pl)
      (MallocngBlock γ) ptr bs oldReq
      (physAvail - Pure.mallocPhysCost newReq) (slotsAvail - Pure.mallocSlotsCost newReq) 1680)
  let extCalls : SymId → CallConvId → V4CallSpec SepProp → Prop := fun sym cc s =>
    (sym = symMallocImpl ∧ cc = ccMallocImpl ∧ s = malV4) ∨
    (sym = symMemcpy ∧ cc = ccMemcpy ∧ s = mcpV4) ∨
    (sym = symLibcFree ∧ cc = ccLibcFree ∧ s = freV4) ∨
    (sym = symMremap ∧ cc = ccMremap ∧
      ∃ metaAddr activeByte remSlack off' uninitReq kRem,
        s = v4SpecOfAbiSpec1 ccMremap cc4_1
          (mremapMmapPrefixAnyOomSpec metaAddr activeByte remSlack off' uninitReq kRem
            (bs.take newReq) (bs.drop newReq)))
  let envCtx := libcReallocExt pl extCalls
  have hSymCtx : envCtx.symAddr symMallocContext = pl.atomAddr malloc_contextAtom.id := hpl.sym_malloc_context
  have hSymSc : envCtx.symAddr symSizeClasses = pl.atomAddr malloc_size_classesAtom.id := hpl.sym_size_classes
  have hSymDeb : envCtx.symAddr symDebruijn5048 = pl.atomAddr debruijn32_5048Atom.id := rfl
  let targetSpec : AbiSpec :=
    { stackNeed := 4960
      pre := fun rb => roPair ∗
        (⌜rb.x0 = ptr ∧ rb.x1.toNat = newReq ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧
            1 ≤ newReq ∧ newReq ≤ 2 ^ 62 ∧
            Pure.reallocPhysCost newReq ≤ physAvail ∧ Pure.reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
          ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          MallocngBlock γ ptr oldReq ∗ MallocngHeapPAt .gib64 P γ pl physAvail slotsAvail)
      post := (reallocAnyOomSpec (MallocngHeapPAt .gib64 P γ pl) (MallocngBlock γ) ptr bs oldReq
          physAvail slotsAvail 4960 (2 ^ 62)).post }
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccLibcReallocEntry
      pre := fun args => targetSpec.pre (writeCallConvLocs {} cc2_1.argLocs args)
      post := fun args rets =>
        ⌜(writeCallConvLocs {} cc2_1.argLocs args).x1.toNat = newReq⌝ ∗
          reallocAnyV4Post (MallocngHeapPAt .gib64 P γ pl) γ bs newReq physAvail slotsAvail rets }
  refine libc_realloc_abiCallOk_v5 extCalls v4Spec hpl hcode_lr (Nat.le_refl _)
    (fun s h => by
      rcases h with ⟨_, _, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
      · exact fnSpecAt_v4SpecOfAbiSpec1 ccMallocImpl (callConvToCallSig?_cc1_1 4880) rfl (Nat.le_refl _) rfl
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) h_malloc
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide))
    (fun s h => by
      rcases h with ⟨h0, _⟩ | ⟨_, _, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
      · exact absurd h0 (by decide)
      · exact fnSpecAt_v4SpecOfAbiSpec1 ccMemcpy (callConvToCallSig?_cc3_1 0) rfl (Nat.le_refl _) rfl
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (AbiCallOk.mono_ctx hdeps_ctx
            (memcpyVecPrefix_ok_at deps.toAtGib64 (bs.take newReq) (min oldReq newReq)))
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide))
    (fun s h => by
      rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, rfl⟩ | ⟨h0, _⟩
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
      · exact fnSpecAt_v4SpecOfAbiSpec0 ccLibcFree (callConvToCallSig?_cc1_0 1680) rfl (Nat.le_refl _) rfl
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (freeBlockVecPrefix_ok h_free)
      · exact absurd h0 (by decide))
    (fun s h => by
      rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, metaAddr, activeByte, remSlack, off', uninitReq, kRem, rfl⟩
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
      · exact fnSpecAt_v4SpecOfAbiSpec1 ccMremap (callConvToCallSig?_cc4_1 144) rfl (Nat.le_refl _) rfl
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (mremapMmapPrefixAny_oom_ok hpl deps h_mremap_any hdeps_ctx hoom
            metaAddr activeByte remSlack off' uninitReq kRem (bs.take newReq) (bs.drop newReq)))
    (fun s h => by
      rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> exact absurd h0 (by decide))
    (fun _ _ _ h => by
      rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))
    (fun _ => Entails.rfl)
    (fun rb rb' => by
      dsimp only [v4Spec, cc2_1, readCallConvArgs, readCallConvRets, writeCallConvLocs]
      refine pure_sepConj_elim_left fun hx1 => ?_
      unfold reallocAnyV4Post
      refine sepExists_elim fun retPtr => pure_sepConj_elim_left fun ⟨hEq, hnz, hal, hva, h64⟩ => ?_
      have hret : rb'.x0 = retPtr := by injection hEq with h1; injection h1
      subst hret
      dsimp only [targetSpec, reallocAnyOomSpec]
      change rb.x1.toNat = newReq at hx1
      rw [hx1]
      exact pure_sepConj_intro_left ⟨hnz, hal, hva, h64⟩ (by sep_frame))
    (fun x0 x1 ab _hab => ?_)
  have halloc : allocaRes libc_realloc_l2.allocas ab = emp := rfl
  rw [halloc, sepConj_emp]
  change (roPair ∗
      (⌜x0 = ptr ∧ x1.toNat = newReq ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧
          1 ≤ newReq ∧ newReq ≤ 2 ^ 62 ∧
          Pure.reallocPhysCost newReq ≤ physAvail ∧ Pure.reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
        ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        MallocngBlock γ ptr oldReq ∗ MallocngHeapPAt .gib64 P γ pl physAvail slotsAvail)) ⊢ _
  dsimp only [roPair]
  refine Entails.trans (show _ ⊢
      ⌜x0 = ptr ∧ x1.toNat = newReq ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧
        1 ≤ newReq ∧ newReq ≤ 2 ^ 62 ∧
        Pure.reallocPhysCost newReq ≤ physAvail ∧ Pure.reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
      (RODataAtomLoaded malloc_size_classesAtom pl ∗ RODataAtomLoaded debruijn32_5048Atom pl ∗
        ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        MallocngBlock γ ptr oldReq ∗ MallocngHeapPAt .gib64 P γ pl physAvail slotsAvail) by sep_frame) ?_
  refine pure_sepConj_elim_left fun
    ⟨hx0, hx1, hptr_nz, hlen_bs, hnew_lo, hnew_hi, hphys_avail, hslots_avail⟩ => ?_
  have hx1_eq : x1 = BitVec.ofNat 64 newReq := by
    rw [← hx1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hx0, hx1_eq]
  have hPostWrap :
      ∀ rets,
        |==> (allocaRes libc_realloc_l2.allocas ab ∗
          reallocAnyV4Post (MallocngHeapPAt .gib64 P γ pl) γ bs newReq physAvail slotsAvail rets) ⊢
        |==> (allocaRes libc_realloc_l2.allocas ab ∗
          v4Spec.post [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 newReq)] rets) :=
    fun _ => bupd_mono (sepConj_mono_right _ (pure_sepConj_intro_left (by
      change (BitVec.ofNat 64 newReq).toNat = newReq
      rw [← hx1_eq]; exact hx1) Entails.rfl))
  have hCallMalloc : envCtx.calls symMallocImpl ccMallocImpl malV4 := Or.inl ⟨rfl, rfl, rfl⟩
  have hCallMemcpy : envCtx.calls symMemcpy ccMemcpy mcpV4 := Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  have hCallFree : envCtx.calls symLibcFree ccLibcFree freV4 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  have hCallMremap : ∀ (metaAddr : BitVec 64) (activeByte : BitVec 8) (remSlack off' uninitReq kRem : Nat),
      envCtx.calls symMremap ccMremap
        (v4SpecOfAbiSpec1 ccMremap cc4_1
          (mremapMmapPrefixAnyOomSpec metaAddr activeByte remSlack off' uninitReq kRem
            (bs.take newReq) (bs.drop newReq))) :=
    fun metaAddr activeByte remSlack off' uninitReq kRem =>
      Or.inr (Or.inr (Or.inr ⟨rfl, rfl, metaAddr, activeByte, remSlack, off', uninitReq, kRem, rfl⟩))
  have hnew_le_max : newReq ≤ Pure.mallocMaxReq.toNat :=
    Nat.le_trans hnew_hi (by decide)
  refine Entails.trans ?_
    (wpBlockTerm_mono (libcReallocArch envCtx { tlsBase := 0#64 } (fun o _ => onExit o)) .erased
      envCtx { tlsBase := 0#64 } libc_realloc_l2 ab
      hPostWrap (fun _ => Entails.rfl) (fun _ _ h => h) 0 _)
  refine Entails.trans (by sep_frame)
    (wp_realloc_entry_to_21_p_at_of_le (vg := .gib64) (F := RODataAtomLoaded debruijn32_5048Atom pl)
      hSymCtx hSymSc hptr_nz hnew_le_max ?_)
  intro st physExtra slotsExtra retiredIds allocId info gPos idx hgPos hidx off
    g remSlack offset16 flags hinv hcap _hP _htbl hsl hptr hptr_al hptr_64 hinfo_ptr hinfo_req
  refine Entails.trans (by sep_frame)
    (wp_realloc_any_21_oom (maxReq := 2 ^ 62) (Nat.le_refl _)
      hSymSc hSymDeb hCallMalloc hCallMemcpy hCallFree hCallMremap
      hinv hcap hgPos hidx hsl hptr hptr_nz hptr_al hptr_64 hinfo_ptr hinfo_req
      hnew_lo hnew_hi hlen_bs hphys_avail hslots_avail)

public section

/-- Pure VA-limit bound for any live `MallocngBlock` paired with `MallocngHeap`:
    `ptr.toNat + oldReq ≤ USER_VA_LIMIT` (hence `oldReq ≤ USER_VA_LIMIT ≤ 2 ^ 62`). -/
theorem mallocngBlock_req_le_vaLimit {γ : GName} {pl : LinkPlacement}
    (ptr : BitVec 64) (oldReq physAvail slotsAvail : Nat) :
    (MallocngBlock γ ptr oldReq ∗ MallocngHeap γ pl physAvail slotsAvail) ⊢
      ⌜ptr.toNat + oldReq ≤ USER_VA_LIMIT⌝ := by
  unfold MallocngBlock MallocngHeap
  rw [sepExists_sepConj_left]; refine sepExists_elim fun allocId => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun info => ?_
  rw [sepExists_sepConj_right]; refine sepExists_elim fun st => ?_
  rw [sepExists_sepConj_right]; refine sepExists_elim fun physExtra => ?_
  rw [sepExists_sepConj_right]; refine sepExists_elim fun slotsExtra => ?_
  rw [sepExists_sepConj_right]; refine sepExists_elim fun retiredIds => ?_
  have hpure_pull :
      ((⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + oldReq ≤ 2 ^ 64 ∧
          info.ptr = ptr ∧ info.reqSize = oldReq⌝ ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info)) ∗
      (⌜Pure.MallocngStateInv st ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
            physAvail + physExtra ≤ Pure.MAX_HEAP_PHYS_INIT⌝ ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        brkOwn st.brkStart st.brkCur ∗
        ErrnoOwn ∗
        protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
        sepList groupSep st.groups ∗
        physMem (physAvail + physExtra) ∗
        vaSlots (slotsAvail + slotsExtra))) ⊢
      (⌜ptr ≠ 0#64 ∧ ptr.toNat + oldReq ≤ 2 ^ 64 ∧ info.ptr = ptr ∧ info.reqSize = oldReq ∧
          Pure.MallocngStateInv st⌝ ∗
        (ghostNatMapAuth γ st.allocTable ∗
          ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info))) := by
    sep_cancel
    exact ⟨‹_ ∧ _ ∧ _ ∧ _ ∧ _›.1, ‹_ ∧ _ ∧ _ ∧ _ ∧ _›.2.2.1, ‹_ ∧ _ ∧ _ ∧ _ ∧ _›.2.2.2.1,
      ‹_ ∧ _ ∧ _ ∧ _ ∧ _›.2.2.2.2, ‹Pure.MallocngStateInv st ∧ _›.1⟩
  refine Entails.trans hpure_pull (pure_sepConj_elim_left ?_)
  rintro ⟨hptr_nz, hptr_64, hinfo_ptr, hinfo_req, hinv⟩
  refine Entails.trans ghostNatMap_lookup
    (Entails.trans (Entails.of_eq (sepConj_emp _).symm) (pure_sepConj_elim_left fun htbl => ?_))
  have hptr_pos : 0 < ptr.toNat :=
    Nat.pos_of_ne_zero (fun h => hptr_nz (BitVec.eq_of_toNat_eq h))
  have hreq_lt : info.reqSize < 2 ^ 64 := by rw [hinfo_req]; omega
  obtain ⟨gPos, idx, hgPos, hidx, off, _, hsl, hptr_eq, hgw⟩ :=
    Pure.lookupUserAlloc hinv hreq_lt htbl
  rw [hinfo_req] at hsl
  rw [hinfo_ptr] at hptr_eq
  let g := st.groups[gPos]'hgPos
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hva_lim_eq : Pure.PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl
  have hva_end : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride + 1 ≤ USER_VA_LIMIT := by
    rw [← hva_lim_eq]; exact hsf.va_end_le
  have hcnt_pos : idx + 1 ≤ g.lastIdx + 1 := by
    have h1 : idx ≤ g.activeIdx := hsf.idx_le_act
    have h2 : g.activeIdx ≤ g.lastIdx := hsf.act_le_last
    omega
  have hmul_le : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride := Nat.mul_le_mul_right _ hcnt_pos
  have hidx_mul_le : idx * g.stride + g.stride ≤ (g.lastIdx + 1) * g.stride := by
    rw [← Nat.succ_mul idx g.stride]; exact hmul_le
  have hfit : 16 * off + oldReq + 4 ≤ g.stride := hsf.fit_stride
  have hva_lt64 : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hptr_g : ptr = g.groupAddr + BitVec.ofNat 64 (16 + idx * g.stride + 16 * off) := by
    rw [hptr_eq]; unfold Pure.GroupDesc.slotAddr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hptr_tn : ptr.toNat = g.groupAddr.toNat + 16 + idx * g.stride + 16 * off := by
    rw [hptr_g, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride + 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + idx * g.stride + 16 * off) < 2 ^ 64)]
    omega
  have hle_va : ptr.toNat + oldReq ≤ USER_VA_LIMIT := by omega
  exact Entails.trans (affine_elim _) (pure_intro hle_va)

/-- `.oomAllowed` general-size (`1 ≤ newReq ≤ 2 ^ 62`, growing or shrinking) symbol-level
    `AbiCallOk` for `__libc_realloc(ptr, newReq)`. -/
@[fn_spec "__libc_realloc"]
theorem libc_realloc_any_oom_2p62_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    (h_mremap_any : ∀ bs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "mremap") deps.Ctx (mremapMaymoveAnyVmaOomSpec bs))
    (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl)
    (hdeps_ctx : ctx ⊢ deps.Ctx) (hoom : ctx ⊢ oomAllowed)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (MallocngHeap γ pl) (MallocngBlock γ) pa sa 4880 (2 ^ 62)))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeap γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocAnyOomSpec (MallocngHeap γ pl) (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960 (2 ^ 62)) := by
  have hHeapEq : MallocngHeap γ pl = MallocngHeapPAt .gib64 (fun _ _ _ _ _ => True) γ pl := by
    rw [← MallocngHeapAt_gib64, ← MallocngHeapPAt_true_fn_eq]
  rw [hHeapEq]
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [reallocAnyOomSpec]
  apply Reaches.assert_pure
    (φ := 1 ≤ rb0.x1.toNat ∧ rb0.x1.toNat ≤ 2 ^ 62 ∧
      Pure.reallocPhysCost rb0.x1.toNat ≤ physAvail ∧ Pure.reallocSlotsCost rb0.x1.toNat ≤ slotsAvail)
    (by sep_frame)
  rintro ⟨h1, hhi, hp, hs⟩
  have hm_req : AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocReqStepSpec (MallocngHeapPAt .gib64 (fun _ _ _ _ _ => True) γ pl)
        (MallocngHeapPAt .gib64 (fun _ _ _ _ _ => True) γ pl)
        (MallocngBlock γ) rb0.x1.toNat physAvail slotsAvail 4880 (2 ^ 62)) :=
    AbiCallOk.conseq
      (spec := mallocNonOomSpec (MallocngHeapPAt .gib64 (fun _ _ _ _ _ => True) γ pl)
        (MallocngBlock γ) physAvail slotsAvail 4880 (2 ^ 62))
      (Nat.le_refl _)
      (fun rb => by
        dsimp only [mallocReqStepSpec, mallocNonOomSpec]
        exact pure_sepConj_elim_left fun ⟨hx0_eq, h1', hhi', hp', hs'⟩ => by
          rw [hx0_eq]; exact pure_sepConj_intro_left ⟨h1', hhi', hp', hs'⟩ Entails.rfl)
      (fun _ _ => Entails.rfl)
      (by simpa only [hHeapEq] using h_malloc physAvail slotsAvail)
  have hf_req : AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockStepSpec (MallocngHeapPAt .gib64 (fun _ _ _ _ _ => True) γ pl)
        (MallocngHeapPAt .gib64 (fun _ _ _ _ _ => True) γ pl) (MallocngBlock γ)
        ptr oldReq (physAvail - Pure.mallocPhysCost rb0.x1.toNat)
        (slotsAvail - Pure.mallocSlotsCost rb0.x1.toNat) 1680) :=
    AbiCallOk.conseq
      (spec := freeBlockBudgetSpec (MallocngHeapPAt .gib64 (fun _ _ _ _ _ => True) γ pl)
        (MallocngBlock γ) ptr oldReq (physAvail - Pure.mallocPhysCost rb0.x1.toNat)
        (slotsAvail - Pure.mallocSlotsCost rb0.x1.toNat) 1680)
      (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (by
        simpa only [hHeapEq] using
          h_free ptr oldReq (physAvail - Pure.mallocPhysCost rb0.x1.toNat)
            (slotsAvail - Pure.mallocSlotsCost rb0.x1.toNat))
  have hok := libc_realloc_any_req_oom_2p62_sym_ok hpl deps h_mremap_any hcode_lr hsc_ro hdeb_ro
    hdeps_ctx hoom ptr bs oldReq rb0.x1.toNat physAvail slotsAvail hm_req hf_req
    rb0 4960 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ hok
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_elim_left fun ⟨h0, hne, hl, h1', hhi', hp', hs'⟩ =>
      pure_sepConj_intro_left ⟨h0, rfl, hne, hl, h1', hhi', hp', hs'⟩ Entails.rfl)))

/-- `.oomAllowed` general-size (`1 ≤ newReq ≤ 2 ^ 62`, growing or shrinking) symbol-level
    `AbiCallOk` for `realloc(ptr, newReq)`. -/
@[fn_spec "realloc"]
theorem realloc_any_oom_2p62_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    (h_mremap_any : ∀ bs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "mremap") deps.Ctx (mremapMaymoveAnyVmaOomSpec bs))
    (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl)
    (hdeps_ctx : ctx ⊢ deps.Ctx) (hoom : ctx ⊢ oomAllowed)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (MallocngHeap γ pl) (MallocngBlock γ) pa sa 4880 (2 ^ 62)))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeap γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocAnyOomSpec (MallocngHeap γ pl) (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960 (2 ^ 62)) :=
  realloc_wrap_v4_ok hpl hcode_wrap
    (fun _ => sep_dup_tpidr_of_right_sh (sep_dup_tpidr_of_right_sh (sep_dup_tpidr_of_right_sh
      (sep_dup_tpidr_of_right_sh (mallocngHeap_dup_tpidr_sh γ pl physAvail slotsAvail)))))
    (fun _ _ h0 h1 => by dsimp only [reallocAnyOomSpec]; rw [h0, h1]; exact Entails.rfl)
    (fun _ _ _ _ _ h1 h0' => by dsimp only [reallocAnyOomSpec]; rw [h1, h0']; exact Entails.rfl)
    (libc_realloc_any_oom_2p62_sym_ok hpl deps h_mremap_any hcode_lr hsc_ro hdeb_ro hdeps_ctx hoom
      h_malloc h_free ptr bs oldReq physAvail slotsAvail)

/-- `.oomAllowed` shrinking (`1 ≤ newReq ≤ oldReq`) symbol-level `AbiCallOk` for
    `__libc_realloc(ptr, newReq)` (no explicit `newReq ≤ 2 ^ 62` precondition needed because
    `MallocngBlock ∗ MallocngHeap` implies `oldReq ≤ USER_VA_LIMIT ≤ 2 ^ 62`). -/
@[fn_spec "__libc_realloc"]
theorem libc_realloc_shrink_oom_2p62_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    (h_mremap_any : ∀ bs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "mremap") deps.Ctx (mremapMaymoveAnyVmaOomSpec bs))
    (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl)
    (hdeps_ctx : ctx ⊢ deps.Ctx) (hoom : ctx ⊢ oomAllowed)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (MallocngHeap γ pl) (MallocngBlock γ) pa sa 4880 (2 ^ 62)))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeap γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocShrinkOomSpec (MallocngHeap γ pl) (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [reallocShrinkOomSpec]
  refine Reaches.assert_pure (φ := ptr.toNat + oldReq ≤ USER_VA_LIMIT)
    (Entails.trans (show _ ⊢ MallocngBlock γ ptr oldReq ∗ MallocngHeap γ pl physAvail slotsAvail by sep_cancel)
      (mallocngBlock_req_le_vaLimit ptr oldReq physAvail slotsAvail)) fun hva => ?_
  have hok := libc_realloc_any_oom_2p62_sym_ok hpl deps h_mremap_any hcode_lr hsc_ro hdeb_ro
    hdeps_ctx hoom h_malloc h_free ptr bs oldReq physAvail slotsAvail rb0 4960 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ hok
  dsimp only [reallocAnyOomSpec]
  have hva_le : USER_VA_LIMIT ≤ 2 ^ 62 := by decide
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_elim_left fun ⟨h0, hne, hbs, h1, hle, hp, hs⟩ =>
      pure_sepConj_intro_left ⟨h0, hne, hbs, h1, by omega, hp, hs⟩ Entails.rfl)))

/-- `.oomAllowed` shrinking (`1 ≤ newReq ≤ oldReq`) symbol-level `AbiCallOk` for
    `realloc(ptr, newReq)`. -/
@[fn_spec "realloc"]
theorem realloc_shrink_oom_2p62_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    (h_mremap_any : ∀ bs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "mremap") deps.Ctx (mremapMaymoveAnyVmaOomSpec bs))
    (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl)
    (hdeps_ctx : ctx ⊢ deps.Ctx) (hoom : ctx ⊢ oomAllowed)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (MallocngHeap γ pl) (MallocngBlock γ) pa sa 4880 (2 ^ 62)))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeap γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocShrinkOomSpec (MallocngHeap γ pl) (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960) :=
  realloc_wrap_v4_ok hpl hcode_wrap
    (fun _ => sep_dup_tpidr_of_right_sh (sep_dup_tpidr_of_right_sh (sep_dup_tpidr_of_right_sh
      (sep_dup_tpidr_of_right_sh (mallocngHeap_dup_tpidr_sh γ pl physAvail slotsAvail)))))
    (fun _ _ h0 h1 => by dsimp only [reallocShrinkOomSpec]; rw [h0, h1]; exact Entails.rfl)
    (fun _ _ _ _ _ h1 h0' => by dsimp only [reallocShrinkOomSpec]; rw [h1, h0']; exact Entails.rfl)
    (libc_realloc_shrink_oom_2p62_sym_ok hpl deps h_mremap_any hcode_lr hsc_ro hdeb_ro hdeps_ctx hoom
      h_malloc h_free ptr bs oldReq physAvail slotsAvail)

end

end VerifiedLibraries.Mallocng
