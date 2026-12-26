/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.AlignedAllocBase
import VerifiedLibraries.Mallocng.Proofs.CcTable
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Mallocng.Generated.AlignedAllocDecomp
import ProofLib.Core.V4.L2.Raise

/-!
# Top-Level Verification of `aligned_alloc` & `posix_memalign` (`VerifiedLibraries.Mallocng.Proofs.AlignedAlloc`)

Proves ProofLib V4 `wpFnTerm` verification of `alignedAlloc_l2` (entry validation,
`__libc_malloc_impl` call, `get_meta` / `get_stride`, and idempotent tail-slack / IB-header
rewrite), and closed open-state, `MallocngHeapPAt vg` (`P → Q`), `MallocngHeapAt vg`, and
`.gib64` `@[fn_spec]` contracts for `aligned_alloc` and `posix_memalign`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.CcTable VerifiedLibraries.Mallocng.ShallowHelpers

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.Arm64.V4
open VerifiedLibraries.Mallocng.Generated.AlignedAllocDecomp

/-! ## 1. Pure BitVec & Heap Helpers -/

private theorem assertPureEnt {P Q : SepProp} {φ : Prop}
    (h : P ⊢ ⌜φ⌝) (k : φ → P ⊢ Q) : P ⊢ Q :=
  Entails.trans (assert_pure_left h) (pure_sepConj_elim_left k)

private abbrev aaMetaRestSep (pl : LinkPlacement) (st : Pure.MallocngState)
    (ma : Pure.MetaAreaDesc) (g : Pure.GroupDesc) (F : SepProp) : SepProp :=
  ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
  ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
  ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
  ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
  ptsToU64 ma.base .full st.secret ∗ F

private theorem page_hi_add_lo (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0x0000000000000fff#64) = a := by
  have hdisj : (a &&& 0xfffffffffffff000#64) ||| (a &&& 0x0000000000000fff#64) = a := by
    rw [← BitVec.and_or_distrib_left]
    rw [show (0xfffffffffffff000#64 ||| 0x0000000000000fff#64) = BitVec.allOnes 64 by decide,
      BitVec.and_allOnes]
  have hzero : (a &&& 0xfffffffffffff000#64) &&& (a &&& 0x0000000000000fff#64) = 0#64 := by
    rw [BitVec.and_assoc, ← BitVec.and_assoc 0xfffffffffffff000#64, BitVec.and_comm 0xfffffffffffff000#64 a,
      BitVec.and_assoc a 0xfffffffffffff000#64,
      show (0xfffffffffffff000#64 &&& 0x0000000000000fff#64) = 0#64 by decide,
      BitVec.and_zero, BitVec.and_zero]
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hzero, hdisj]

private theorem add_neg4_eq_sub4 (p : BitVec 64) : p + 0xfffffffffffffffc#64 = p - 4#64 := by bv_omega
private theorem add_neg3_eq_sub3 (p : BitVec 64) : p + 0xfffffffffffffffd#64 = p - 3#64 := by bv_omega
private theorem add_neg2_eq_sub2 (p : BitVec 64) : p + 0xfffffffffffffffe#64 = p - 2#64 := by bv_omega
private theorem add_neg5_eq_sub5 (p : BitVec 64) : p + 0xfffffffffffffffb#64 = p - 5#64 := by bv_omega

private theorem aa_align_pow2 {a : BitVec 64} (ha : IsPow2Align a.toNat) :
    (a &&& ~~~(0#64 - a)) = 0#64 ∧ ((0#64 - a) &&& a) = a := by
  obtain ⟨k, hk, hka⟩ := ha.exists_exp_le16
  have ha_eq : a = BitVec.ofNat 64 (2 ^ k) := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
      (Nat.pow_le_pow_right (by decide : 0 < 2) hk) (by decide))]
    exact hka)
  rw [ha_eq]
  have hfin : ∀ j : Fin 17,
      (BitVec.ofNat 64 (2 ^ j.val) &&& ~~~(0#64 - BitVec.ofNat 64 (2 ^ j.val))) = 0#64 ∧
      ((0#64 - BitVec.ofNat 64 (2 ^ j.val)) &&& BitVec.ofNat 64 (2 ^ j.val)) = BitVec.ofNat 64 (2 ^ j.val) := by
    decide
  exact hfin ⟨k, by omega⟩

private theorem aa_blk1_bounds_of_le {a req : BitVec 64} (ha : IsPow2Align a.toNat)
    (hreq_le : req.toNat ≤ 2 ^ 64 - 1 - a.toNat) :
    req.ule (~~~a) = true ∧ (0x7ffffffff#64).ule a = false := by
  obtain ⟨_, hale, _⟩ := ha
  have hnot : (~~~a).toNat = 2 ^ 64 - 1 - a.toNat := by
    rw [BitVec.toNat_not]
  refine ⟨?_, ?_⟩
  · rw [BitVec.ule_eq_decide, decide_eq_true_iff]
    change req.toNat ≤ (~~~a).toNat; omega
  · rw [BitVec.ule_eq_decide, decide_eq_false_iff_not]
    change ¬((0x7ffffffff#64).toNat ≤ a.toNat); simp; omega

private theorem aa_blk1_bounds {a req : BitVec 64} (ha : IsPow2Align a.toNat)
    (hreq_lt : req.toNat < Pure.MMAP_THRESHOLD) :
    req.ule (~~~a) = true ∧ (0x7ffffffff#64).ule a = false :=
  aa_blk1_bounds_of_le ha (by
    have := ha.2.1; have : Pure.MMAP_THRESHOLD = 131052 := rfl; omega)

private theorem aa_blk4_align_eff {a : BitVec 64} (ha : IsPow2Align a.toNat) :
    (if (16#64).ule a then a else 16#64) = BitVec.ofNat 64 (Nat.max a.toNat 16) := by
  obtain ⟨_, hale, _⟩ := ha
  apply BitVec.eq_of_toNat_eq
  by_cases h16 : 16 ≤ a.toNat
  · have hule : (16#64).ule a = true := by
      rw [BitVec.ule_eq_decide, decide_eq_true_iff]; change 16 ≤ a.toNat; exact h16
    have hmax : Nat.max a.toNat 16 = a.toNat := by unfold Nat.max; omega
    rw [hule, hmax]; simp
  · have hule : (16#64).ule a = false := by
      rw [BitVec.ule_eq_decide, decide_eq_false_iff_not]; change ¬(16 ≤ a.toNat); exact h16
    have hmax : Nat.max a.toNat 16 = 16 := by unfold Nat.max; omega
    rw [hule, hmax]; rfl

private theorem aa_blk4_eff_req_of_lt {a req : BitVec 64} (ha : IsPow2Align a.toNat)
    (heff_lt : alignedAllocEffReq a.toNat req.toNat < 2 ^ 64) :
    req - 16#64 + BitVec.ofNat 64 (Nat.max a.toNat 16) =
      BitVec.ofNat 64 (alignedAllocEffReq a.toNat req.toNat) := by
  obtain ⟨_, hale, _⟩ := ha
  unfold alignedAllocEffReq at heff_lt
  have hmax_ge : 16 ≤ Nat.max a.toNat 16 := by unfold Nat.max; omega
  have hmax_le : Nat.max a.toNat 16 ≤ 65536 := by unfold Nat.max; omega
  have hreq_le : req.toNat ≤ alignedAllocEffReq a.toNat req.toNat := alignedAllocEffReq_ge
  have hrew : req - 16#64 + BitVec.ofNat 64 (Nat.max a.toNat 16) =
      req + (BitVec.ofNat 64 (Nat.max a.toNat 16) - 16#64) := by bv_omega
  rw [hrew]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : Nat.max a.toNat 16 < 2 ^ 64)]; omega))]
  simp [BitVec.toNat_ofNat, alignedAllocEffReq,
    Nat.mod_eq_of_lt (by omega : Nat.max a.toNat 16 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : req.toNat + (Nat.max a.toNat 16 - 16) < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : req.toNat + Nat.max a.toNat 16 - 16 < 2 ^ 64)]
  omega

private theorem aa_blk4_eff_req {a req : BitVec 64} (ha : IsPow2Align a.toNat)
    (heff_lt : alignedAllocEffReq a.toNat req.toNat < Pure.MMAP_THRESHOLD) :
    req - 16#64 + BitVec.ofNat 64 (Nat.max a.toNat 16) =
      BitVec.ofNat 64 (alignedAllocEffReq a.toNat req.toNat) :=
  aa_blk4_eff_req_of_lt ha (Nat.lt_trans heff_lt (by decide : Pure.MMAP_THRESHOLD < 2 ^ 64))

private theorem aa_max_align_pow2 {a : Nat} (ha : IsPow2Align a) :
    ∃ m : Nat, 4 ≤ m ∧ m ≤ 16 ∧ Nat.max a 16 = 2 ^ m ∧ a ∣ 2 ^ m := by
  obtain ⟨k, hk, rfl⟩ := ha.exists_exp_le16
  by_cases h4 : k ≤ 4
  · have hle : 2 ^ k ≤ 16 := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) h4) (by decide)
    exact ⟨4, Nat.le_refl _, by decide, by unfold Nat.max; omega,
      Nat.pow_dvd_pow 2 h4⟩
  · have hge : 16 ≤ 2 ^ k := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ k))
    exact ⟨k, by omega, hk, by unfold Nat.max; omega, Nat.dvd_refl _⟩

private theorem aa_adj_facts {align req : Nat} {ptr0 : BitVec 64}
    (ha : IsPow2Align align) (hreq1 : 1 ≤ req)
    (hptr_nz : ptr0 ≠ 0#64) (hptr_al : ptr0.toNat % 16 = 0)
    (hptr_va : ptr0.toNat + alignedAllocEffReq align req ≤ USER_VA_LIMIT) :
    let alignEff := Nat.max align 16
    let adj := (0#64 - ptr0) &&& (BitVec.ofNat 64 alignEff - 1#64)
    let d := adj.toNat / 16
    let pNew := ptr0 + adj
    16 * d = adj.toNat ∧
    adj.toNat ≤ alignEff - 16 ∧
    adj.toNat = (alignEff - ptr0.toNat % alignEff) % alignEff ∧
    pNew.toNat = ptr0.toNat + adj.toNat ∧
    pNew ≠ 0#64 ∧
    pNew.toNat % 16 = 0 ∧
    pNew.toNat % alignEff = 0 ∧
    pNew.toNat % align = 0 ∧
    pNew.toNat + req ≤ USER_VA_LIMIT ∧
    pNew.toNat + req ≤ 2 ^ 64 ∧
    (align ≤ 16 → adj = 0#64) := by
  intro alignEff adj d pNew
  obtain ⟨m, hm4, hm16, hmax_pow, hdvd_a⟩ := aa_max_align_pow2 ha
  change alignEff = 2 ^ m at hmax_pow
  have hmax_ge16 : 16 ≤ alignEff := by dsimp only [alignEff]; unfold Nat.max; omega
  have hmax_le : alignEff ≤ 65536 := by
    have := ha.2.1; dsimp only [alignEff]; unfold Nat.max; omega
  have h16_dvd : 16 ∣ alignEff := by
    rw [hmax_pow]; exact Nat.pow_dvd_pow 2 hm4
  have h2m_dvd_64 : alignEff ∣ 2 ^ 64 := by
    rw [hmax_pow]; exact Nat.pow_dvd_pow 2 (by omega : m ≤ 64)
  have hsub1 : (BitVec.ofNat 64 alignEff - 1#64).toNat = 2 ^ m - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : alignEff < 2 ^ 64)]; omega))]
    simp [BitVec.toNat_ofNat, hmax_pow, Nat.mod_eq_of_lt (by omega : 2 ^ m < 2 ^ 64)]
  have hadj_mod : adj.toNat = (0#64 - ptr0).toNat % alignEff := by
    dsimp only [adj]
    rw [BitVec.toNat_and, hsub1, Nat.and_two_pow_sub_one_eq_mod, ← hmax_pow]
  have hptr_pos : 0 < ptr0.toNat := by
    have : ptr0.toNat ≠ 0 := fun h => hptr_nz (BitVec.eq_of_toNat_eq h); omega
  have hneg_toNat : (0#64 - ptr0).toNat = 2 ^ 64 - ptr0.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have hlt := ptr0.isLt
    simp [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - ptr0.toNat < 2 ^ 64)]
  have hadj_eq : adj.toNat = (alignEff - ptr0.toNat % alignEff) % alignEff := by
    rw [hadj_mod, hneg_toNat]
    obtain ⟨q64, hq64⟩ := h2m_dvd_64
    have hmod_lt : ptr0.toNat % alignEff < alignEff := Nat.mod_lt _ (by omega)
    have hdiv_eq : ptr0.toNat = alignEff * (ptr0.toNat / alignEff) + ptr0.toNat % alignEff :=
      (Nat.div_add_mod _ _).symm
    have hq_ge : ptr0.toNat / alignEff + 1 ≤ q64 := by
      have hlt := ptr0.isLt; rw [hq64] at hlt
      have : alignEff * (ptr0.toNat / alignEff) < alignEff * q64 := by omega
      have : ptr0.toNat / alignEff < q64 := Nat.lt_of_mul_lt_mul_left this
      omega
    have hsub_eq : 2 ^ 64 - ptr0.toNat =
        (q64 - (ptr0.toNat / alignEff + 1)) * alignEff + (alignEff - ptr0.toNat % alignEff) := by
      rw [hq64]; have h1 : (q64 - (ptr0.toNat / alignEff + 1)) * alignEff +
          (ptr0.toNat / alignEff + 1) * alignEff = q64 * alignEff := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hq_ge]
      rw [Nat.mul_comm alignEff q64]
      have h2 : (ptr0.toNat / alignEff + 1) * alignEff =
          alignEff * (ptr0.toNat / alignEff) + alignEff := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    rw [hsub_eq, Nat.mul_add_mod_self_right]
  have hadj_lt : adj.toNat < alignEff := by
    rw [hadj_eq]; exact Nat.mod_lt _ (by omega)
  have hadj_mod16 : adj.toNat % 16 = 0 := by
    obtain ⟨t, ht⟩ := h16_dvd
    have hpm16 : (ptr0.toNat % alignEff) % 16 = 0 := by
      rw [ht, Nat.mod_mul_right_mod]; exact hptr_al
    rw [hadj_eq]
    by_cases hz : ptr0.toNat % alignEff = 0
    · rw [hz, Nat.sub_zero, Nat.mod_self]
    · have hlt : alignEff - ptr0.toNat % alignEff < alignEff := by omega
      rw [Nat.mod_eq_of_lt hlt]; omega
  have h16d : 16 * d = adj.toNat := by dsimp only [d]; omega
  have hadj_le : adj.toNat ≤ alignEff - 16 := by omega
  have hva_val : USER_VA_LIMIT = 2 ^ 48 := rfl
  have heff_def : alignedAllocEffReq align req = req + alignEff - 16 := rfl
  have hpNew_toNat : pNew.toNat = ptr0.toNat + adj.toNat := by
    dsimp only [pNew]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hpNew_nz : pNew ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h; rw [hpNew_toNat] at this; simp at this; omega
  have hpNew_al16 : pNew.toNat % 16 = 0 := by rw [hpNew_toNat]; omega
  have hpNew_alEff : pNew.toNat % alignEff = 0 := by
    rw [hpNew_toNat, hadj_eq]
    by_cases hz : ptr0.toNat % alignEff = 0
    · rw [hz, Nat.sub_zero, Nat.mod_self, Nat.add_zero]; exact hz
    · have hlt : alignEff - ptr0.toNat % alignEff < alignEff := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hdiv : ptr0.toNat = alignEff * (ptr0.toNat / alignEff) + ptr0.toNat % alignEff :=
        (Nat.div_add_mod _ _).symm
      have hmod_le : ptr0.toNat % alignEff ≤ alignEff := Nat.le_of_lt (Nat.mod_lt _ (by omega))
      have hsum : ptr0.toNat + (alignEff - ptr0.toNat % alignEff) =
          alignEff * (ptr0.toNat / alignEff + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hsum, Nat.mul_mod_right]
  have hpNew_al : pNew.toNat % align = 0 := by
    rw [← hmax_pow] at hdvd_a
    obtain ⟨c, hc⟩ := hdvd_a
    rw [hc] at hpNew_alEff
    exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans ⟨c, rfl⟩ (Nat.dvd_iff_mod_eq_zero.mpr hpNew_alEff))
  have hle16_adj : align ≤ 16 → adj = 0#64 := by
    intro hale
    have heff16 : alignEff = 16 := by dsimp only [alignEff]; unfold Nat.max; omega
    apply BitVec.eq_of_toNat_eq
    rw [hadj_eq, heff16, hptr_al]; rfl
  exact ⟨h16d, hadj_le, hadj_eq, hpNew_toNat, hpNew_nz, hpNew_al16, hpNew_alEff, hpNew_al,
    by omega, by omega, hle16_adj⟩

private theorem aa_offNew_bounds {st : Pure.MallocngState}
    {gPos idx allocId align req req' off0 : Nat} {ptr0 : BitVec 64}
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req' off0)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hch : SlottedSizeClassChoice req' (st.groups[gPos]'hgPos).sc)
    (hoff0 : off0 < 256)
    (hptr0 : ptr0 = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off0))
    (ha : IsPow2Align align) (hreq1 : 1 ≤ req)
    (hreq'_eq : req' = alignedAllocEffReq align req) :
    let g := st.groups[gPos]'hgPos
    let alignEff := Nat.max align 16
    let adj := (0#64 - ptr0) &&& (BitVec.ofNat 64 alignEff - 1#64)
    let d := adj.toNat / 16
    let offNew := off0 + d
    16 * offNew + req + 4 ≤ g.stride ∧
    offNew < Pure.sizeClassUnits g.sc ∧
    idx * (g.stride / 16) + offNew ≤ 65535 ∧
    offNew ≤ 65535 ∧
    (align ≤ 16 → offNew < 256) := by
  intro g alignEff adj d offNew
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hfit0 := hsf.fit_stride
  have hstr_mod16 := hsf.stride_mod16
  have hva_val : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have hcnt : idx + 1 ≤ g.lastIdx + 1 := by have := hsf.idx_le_act; have := hsf.act_le_last; omega
  have hmul_le : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride := Nat.mul_le_mul_right _ hcnt
  have hidx_mul : idx * g.stride + g.stride = (idx + 1) * g.stride := (Nat.succ_mul idx g.stride).symm
  have hva_end := hsf.va_end_le
  have hg_al16 : g.groupAddr.toNat % 16 = 0 := hgw.2.2.2.2.1
  have hg_ge16 : 16 ≤ g.groupAddr.toNat := by
    have : g.groupAddr.toNat ≠ 0 := fun h => hgw.2.2.2.1 (BitVec.eq_of_toNat_eq h); omega
  have hptr0_toNat : ptr0.toNat = g.groupAddr.toNat + 16 + idx * g.stride + 16 * off0 := by
    rw [hptr0]; unfold Pure.GroupDesc.slotAddr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride + 16 * off0 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + idx * g.stride + 16 * off0) < 2 ^ 64)]
    omega
  have hptr0_nz : ptr0 ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h; rw [hptr0_toNat] at this; simp at this
  have hptr0_al16 : ptr0.toNat % 16 = 0 := by
    rw [hptr0_toNat]
    have : (idx * g.stride) % 16 = 0 := by rw [Nat.mul_mod, hstr_mod16]; simp
    omega
  have hptr0_va : ptr0.toNat + alignedAllocEffReq align req ≤ USER_VA_LIMIT := by
    have : USER_VA_LIMIT = 2 ^ 48 := rfl; omega
  have ⟨h16d, hadj_le, hadj_eq, _, _, _, _, _, _, _, hle16_adj⟩ :=
    aa_adj_facts ha hreq1 hptr0_nz hptr0_al16 hptr0_va
  change adj.toNat ≤ alignEff - 16 at hadj_le
  change adj.toNat = (alignEff - ptr0.toNat % alignEff) % alignEff at hadj_eq
  have hmax_ge16 : 16 ≤ alignEff := by dsimp only [alignEff]; unfold Nat.max; omega
  have hfit_new : 16 * offNew + req + 4 ≤ g.stride := by
    have : req' = req + alignEff - 16 := hreq'_eq
    dsimp only [offNew]; omega
  have hoff_lt_u : offNew < Pure.sizeClassUnits g.sc := by
    by_cases hc : g.lastIdx = 0 ∧ 0 < g.mapPages
    · obtain ⟨hlast0, hmp_pos⟩ := hc
      have hidx0 : idx = 0 := by have := hsf.idx_le_act; have := hsf.act_le_last; omega
      have hgrp_al4096 : g.groupAddr.toNat % 4096 = 0 := (hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp_pos).2.2.1
      obtain ⟨m, hm4, hm16, hmax_pow, _⟩ := aa_max_align_pow2 ha
      change alignEff = 2 ^ m at hmax_pow
      let A := 2 ^ (m - 4)
      have h16A : alignEff = 16 * A := by
        rw [hmax_pow]; dsimp only [A]
        have : m = 4 + (m - 4) := by omega
        conv => lhs; rw [this, Nat.pow_add]
      have hA_pos : 1 ≤ A := Nat.one_le_two_pow
      have hd_eq : d = (A - (g.groupAddr.toNat / 16 + 1 + off0) % A) % A := by
        have hptr_div : ptr0.toNat = 16 * (g.groupAddr.toNat / 16 + 1 + off0) := by
          rw [hptr0_toNat, hidx0]; omega
        have hrem : ptr0.toNat % alignEff = 16 * ((g.groupAddr.toNat / 16 + 1 + off0) % A) := by
          rw [hptr_div, h16A, Nat.mul_mod_mul_left]
        have hadj16 : adj.toNat = 16 * ((A - (g.groupAddr.toNat / 16 + 1 + off0) % A) % A) := by
          rw [hadj_eq, hrem, h16A, ← Nat.mul_sub_left_distrib, Nat.mul_mod_mul_left]
        omega
      by_cases hA256 : A ≤ 256
      · have hA_dvd_256 : A ∣ 256 := by
          have : m - 4 ≤ 8 := Classical.byContradiction fun hgt => by
            have : 2 ^ 9 ≤ 2 ^ (m - 4) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            dsimp only [A] at hA256; omega
          exact Nat.pow_dvd_pow 2 this
        have hgrp_modA : (g.groupAddr.toNat / 16) % A = 0 := by
          have h256_dvd : 256 ∣ g.groupAddr.toNat / 16 := by omega
          exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans hA_dvd_256 h256_dvd)
        have hmod_simp : (g.groupAddr.toNat / 16 + 1 + off0) % A = (1 + off0 % A) % A := by
          rw [Nat.add_assoc, Nat.add_mod, hgrp_modA, Nat.zero_add, Nat.mod_mod, Nat.add_mod 1 off0,
            Nat.add_mod 1 (off0 % A), Nat.mod_mod]
        have hoff_le255 : offNew ≤ 255 := by
          obtain ⟨k256, hk256⟩ := hA_dvd_256
          have hq_lt : off0 / A < k256 := by
            have : A * (off0 / A) < A * k256 := by
              have := Nat.div_add_mod off0 A; omega
            exact Nat.lt_of_mul_lt_mul_left this
          have hdiv := Nat.div_add_mod off0 A
          have hr_lt : off0 % A < A := Nat.mod_lt _ hA_pos
          dsimp only [offNew]; rw [hd_eq, hmod_simp]
          by_cases hr1 : off0 % A + 1 < A
          · have h1 : (1 + off0 % A) % A = 1 + off0 % A := Nat.mod_eq_of_lt (by omega)
            have h2 : (A - (1 + off0 % A)) % A = A - (1 + off0 % A) := Nat.mod_eq_of_lt (by omega)
            rw [h1, h2]
            have : A * (off0 / A + 1) ≤ A * k256 := Nat.mul_le_mul_left A (by omega)
            rw [Nat.mul_add, Nat.mul_one] at this; omega
          · have h1 : (1 + off0 % A) % A = 0 := by
              rw [show 1 + off0 % A = A by omega, Nat.mod_self]
            rw [h1, Nat.sub_zero, Nat.mod_self]; omega
        exact Pure.userAlloc_off_lt_units_of_le258 hsc48
          (hinv.single_mmap_sc_ge28 g hg_mem hsc48) (by omega) hfit_new
      · have h256_dvd_A : 256 ∣ A := by
          have : 8 ≤ m - 4 := Classical.byContradiction fun hlt => by
            have : 2 ^ (m - 4) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            dsimp only [A] at hA256; omega
          exact Nat.pow_dvd_pow 2 this
        obtain ⟨t, ht⟩ := h256_dvd_A
        have ht_pos : 1 ≤ t := by omega
        let M := g.groupAddr.toNat / 4096
        have hgrp_div16 : g.groupAddr.toNat / 16 = 256 * M := by dsimp only [M]; omega
        have hM_mod : (256 * M) % A = 256 * (M % t) := by rw [ht, Nat.mul_mod_mul_left]
        have hc_lt : M % t < t := Nat.mod_lt _ ht_pos
        have hsum_le : 256 * (M % t) + 1 + off0 ≤ A := by
          have : 256 * (M % t + 1) ≤ 256 * t := Nat.mul_le_mul_left 256 (by omega)
          omega
        have hsum_mod : (g.groupAddr.toNat / 16 + 1 + off0) % A = (256 * (M % t) + 1 + off0) % A := by
          rw [hgrp_div16, Nat.add_assoc, Nat.add_mod, hM_mod, Nat.add_assoc (256 * (M % t)),
            Nat.add_mod (256 * (M % t)) (1 + off0), Nat.mod_eq_of_lt (by omega : 256 * (M % t) < A)]
        have hoff_lt_A : offNew < A := by
          dsimp only [offNew]; rw [hd_eq, hsum_mod]
          by_cases hlt : 256 * (M % t) + 1 + off0 < A
          · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : A - (256 * (M % t) + 1 + off0) < A)]
            omega
          · have heq : 256 * (M % t) + 1 + off0 = A := by omega
            rw [heq, Nat.mod_self, Nat.sub_zero, Nat.mod_self]; omega
        have hreq'_lt : req' < Pure.MMAP_THRESHOLD := Classical.byContradiction fun hge => by
          have hw := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
          change g.slots[idx]'hidx = _ at hsl; rw [hsl] at hw
          have h63 : g.sc = Pure.MMAP_SC := hw.2.2.2.2.1 (by omega)
          have : Pure.MMAP_SC = 63 := rfl
          have : g.sc < 48 := hsc48; omega
        have hmono : ∀ a b : Fin 48, a.val ≤ b.val → Pure.sizeClassStride a.val ≤ Pure.sizeClassStride b.val := by
          decide
        change SlottedSizeClassChoice req' g.sc at hch
        have hsc0_le : Pure.sizeToClass req' ≤ g.sc := by
          rcases hch.to_or with h | h <;> omega
        have hstr_ge : req' + 4 ≤ Pure.sizeClassStride g.sc :=
          Nat.le_trans (Pure.sizeToClass_stride_ge hreq'_lt)
            (hmono ⟨Pure.sizeToClass req', Pure.sizeToClass_lt_48 hreq'_lt⟩ ⟨g.sc, hsc48⟩ hsc0_le)
        unfold Pure.sizeClassStride Pure.UNIT at hstr_ge
        have : req' = req + alignEff - 16 := hreq'_eq
        omega
    · have hor : g.lastIdx ≠ 0 ∨ g.mapPages = 0 := by omega
      have hstr_eq : g.stride = Pure.sizeClassStride g.sc := by
        unfold Pure.GroupDesc.stride; exact Pure.groupStride_multi_slot hsc48 hor
      have hfit' : 16 * offNew + req + 4 ≤ Pure.sizeClassUnits g.sc * 16 := by
        simpa [hstr_eq, Pure.sizeClassStride, Pure.UNIT] using hfit_new
      omega
  have hu_le : Pure.sizeClassUnits g.sc ≤ 8191 := Pure.sizeClassUnits_le hsc48
  have hoffNew_le65535 : offNew ≤ 65535 := by omega
  have hoff16_le65535 : idx * (g.stride / 16) + offNew ≤ 65535 := by
    rcases hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with hmul_ff | hlast0
    · have h16 : 16 * (idx * (g.stride / 16) + offNew) = idx * g.stride + 16 * offNew := by
        have hdiv : 16 * (g.stride / 16) = g.stride := by omega
        calc 16 * (idx * (g.stride / 16) + offNew)
            = 16 * (idx * (g.stride / 16)) + 16 * offNew := Nat.mul_add _ _ _
          _ = idx * (16 * (g.stride / 16)) + 16 * offNew := by
              rw [← Nat.mul_assoc, Nat.mul_comm 16 idx, Nat.mul_assoc]
          _ = idx * g.stride + 16 * offNew := by rw [hdiv]
      omega
    · have hidx0 : idx = 0 := by have := hsf.idx_le_act; have := hsf.act_le_last; omega
      rw [hidx0, Nat.zero_mul, Nat.zero_add]; omega
  have hle16_256 : align ≤ 16 → offNew < 256 := by
    intro hale
    have h0 : adj = 0#64 := hle16_adj hale
    dsimp only [offNew, d]; rw [h0]; simp; exact hoff0
  exact ⟨hfit_new, hoff_lt_u, hoff16_le65535, hoffNew_le65535, hle16_256⟩

private theorem findSome_set_groupAllocHit {gs : List Pure.GroupDesc} {gPos : Nat} {g' : Pure.GroupDesc}
    {allocId : Nat} {newBs : List (BitVec 8)}
    (hgPos : gPos < gs.length)
    (hnd : (gs.flatMap Pure.userAllocIds).Nodup)
    (hmem_old : allocId ∈ Pure.userAllocIds (gs[gPos]'hgPos))
    (hhit_self : Pure.groupAllocHit g' allocId = some newBs)
    (hhit_ne : ∀ k, k ≠ allocId → Pure.groupAllocHit g' k = Pure.groupAllocHit (gs[gPos]'hgPos) k) :
    ∀ k, (gs.set gPos g').findSome? (fun gx => Pure.groupAllocHit gx k) =
      if k = allocId then some newBs else gs.findSome? (fun gx => Pure.groupAllocHit gx k) := by
  intro k
  induction gs generalizing gPos with
  | nil => nomatch hgPos
  | cons hd tl ih =>
    cases gPos with
    | zero =>
      simp only [List.set_cons_zero, List.findSome?_cons]
      by_cases hk : k = allocId
      · subst k; simp [hhit_self]
      · simp only [hk, ↓reduceIte, hhit_ne k hk, List.getElem_cons_zero]
    | succ p =>
      have hp : p < tl.length := Nat.lt_of_succ_lt_succ hgPos
      simp only [List.flatMap_cons, List.nodup_append] at hnd
      obtain ⟨_, hnd_tl, hdisj⟩ := hnd
      have hmem_tl : allocId ∈ tl.flatMap Pure.userAllocIds :=
        List.mem_flatMap.mpr ⟨tl[p]'hp, List.getElem_mem hp, hmem_old⟩
      have hnot_hd : allocId ∉ Pure.userAllocIds hd := fun h => hdisj allocId h allocId hmem_tl rfl
      have hih := ih hp hnd_tl hmem_old hhit_ne
      simp only [List.set_cons_succ, List.findSome?_cons]
      by_cases hk : k = allocId
      · subst k
        have hnone : Pure.groupAllocHit hd allocId = none := by
          cases hh : Pure.groupAllocHit hd allocId with
          | none => rfl
          | some bs => exact absurd (Pure.groupAllocHit_mem_userAllocIds hh) hnot_hd
        rw [hnone, hih]
      · simp only [hk, ↓reduceIte] at hih ⊢
        cases Pure.groupAllocHit hd k with
        | none => exact hih
        | some bs => rfl

private theorem groupAllocHit_set_userAlloc {g : Pure.GroupDesc} {idx allocId oldReq newReq off0 newOff : Nat}
    (hidx : idx < g.slots.length)
    (hsl : g.slots[idx]'hidx = .userAlloc allocId oldReq off0)
    (hnd : (Pure.userAllocIds g).Nodup) :
    let g' : Pure.GroupDesc := { g with slots := g.slots.set idx (.userAlloc allocId newReq newOff) }
    let newInfo : Pure.BlockInfo := {
      ptr := g.slotAddr idx + BitVec.ofNat 64 (16 * newOff)
      reqSize := newReq
      groupId := g.groupId
      slotIdx := idx
      offUnits := newOff
      sc := g.sc
      mapPages := g.mapPages
    }
    Pure.groupAllocHit g' allocId = some (Pure.encodeBlockInfo newInfo) ∧
    ∀ k, k ≠ allocId → Pure.groupAllocHit g' k = Pure.groupAllocHit g k := by
  intro g' newInfo
  let hitFn (k : Nat) (p : Pure.SlotStatus × Nat) : Option (List (BitVec 8)) :=
    match p.1 with
    | .userAlloc aid req off =>
        if aid == k then
          let ptr := g.slotAddr p.2 + BitVec.ofNat 64 (16 * off)
          some (Pure.encodeBlockInfo
            { ptr := ptr, reqSize := req, groupId := g.groupId, slotIdx := p.2,
              offUnits := off, sc := g.sc, mapPages := g.mapPages })
        else none
    | _ => none
  have haux : ∀ (xs : List Pure.SlotStatus) (base i : Nat) (hi : i < xs.length),
      xs[i]'hi = .userAlloc allocId oldReq off0 →
      (xs.filterMap fun sl => match sl with | .userAlloc aid _ _ => some aid | _ => none).Nodup →
      ((xs.set i (.userAlloc allocId newReq newOff)).zipIdx base).findSome? (hitFn allocId) =
        some (Pure.encodeBlockInfo
          { ptr := g.slotAddr (base + i) + BitVec.ofNat 64 (16 * newOff), reqSize := newReq,
            groupId := g.groupId, slotIdx := base + i, offUnits := newOff, sc := g.sc, mapPages := g.mapPages }) := by
    intro xs
    induction xs with
    | nil => intro _ _ hi; nomatch hi
    | cons sl tl ih =>
      intro base i hi hsl_i hnd_xs
      cases i with
      | zero =>
        simp only [List.set_cons_zero, List.zipIdx_cons, List.findSome?_cons, hitFn,
          beq_self_eq_true, ↓reduceIte, Nat.add_zero]
      | succ j =>
        have hj : j < tl.length := Nat.lt_of_succ_lt_succ hi
        simp only [List.getElem_cons_succ] at hsl_i
        simp only [List.set_cons_succ, List.zipIdx_cons, List.findSome?_cons]
        have hmem_tl : allocId ∈ tl.filterMap fun s => match s with | .userAlloc aid _ _ => some aid | _ => none :=
          List.mem_filterMap.mpr ⟨.userAlloc allocId oldReq off0, hsl_i ▸ List.getElem_mem hj, rfl⟩
        have hnd_tl : (tl.filterMap fun s => match s with | .userAlloc aid _ _ => some aid | _ => none).Nodup := by
          cases sl <;> simp only [List.filterMap_cons] at hnd_xs
          · exact hnd_xs
          · exact (List.nodup_cons.mp hnd_xs).2
          · exact hnd_xs
        have hhead_none : hitFn allocId (sl, base) = none := by
          cases sl with
          | free _ => rfl
          | nestedGroup _ _ _ => rfl
          | userAlloc aid r o =>
            have hcons : aid ∉ tl.filterMap (fun s => match s with | .userAlloc aid _ _ => some aid | _ => none) :=
              (List.nodup_cons.mp (by simpa [List.filterMap_cons] using hnd_xs)).1
            have hne : aid ≠ allocId := fun heq => hcons (heq ▸ hmem_tl)
            simp only [hitFn, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        rw [hhead_none]
        have hadd : base + 1 + j = base + (j + 1) := by omega
        rw [← hadd]
        exact ih (base + 1) j hj hsl_i hnd_tl
  have haux_ne : ∀ (k : Nat) (_hk : k ≠ allocId) (xs : List Pure.SlotStatus) (base i : Nat) (hi : i < xs.length),
      xs[i]'hi = .userAlloc allocId oldReq off0 →
      ((xs.set i (.userAlloc allocId newReq newOff)).zipIdx base).findSome? (hitFn k) =
        (xs.zipIdx base).findSome? (hitFn k) := by
    intro k hk xs
    induction xs with
    | nil => intro _ _ hi; nomatch hi
    | cons sl tl ih =>
      intro base i hi hsl_i
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hsl_i; subst hsl_i
        simp only [List.set_cons_zero, List.zipIdx_cons, List.findSome?_cons, hitFn,
          beq_false_of_ne (Ne.symm hk), Bool.false_eq_true, ↓reduceIte]
      | succ j =>
        have hj : j < tl.length := Nat.lt_of_succ_lt_succ hi
        simp only [List.getElem_cons_succ] at hsl_i
        simp only [List.set_cons_succ, List.zipIdx_cons, List.findSome?_cons]
        cases hitFn k (sl, base) with
        | none => exact ih (base + 1) j hj hsl_i
        | some bs => rfl
  refine ⟨?_, ?_⟩
  · have h := haux g.slots 0 idx hidx hsl hnd
    have heq : Pure.groupAllocHit g' allocId = ((g.slots.set idx (.userAlloc allocId newReq newOff)).zipIdx 0).findSome? (hitFn allocId) := rfl
    rw [heq, h]; simp [newInfo]
  · intro k hk
    have h := haux_ne k hk g.slots 0 idx hidx hsl
    exact h

private theorem alignedAdjust_inv_gen {st : Pure.MallocngState}
    {gPos idx allocId oldReq newReq off0 newOff : Nat}
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off0)
    (hoff_ok : ((st.groups[gPos]'hgPos).sc = Pure.MMAP_SC → newOff ≤ 255) ∧
      ((st.groups[gPos]'hgPos).sc < 48 → newOff < Pure.sizeClassUnits (st.groups[gPos]'hgPos).sc))
    (hfit_new : 16 * newOff + newReq + 4 ≤ (st.groups[gPos]'hgPos).stride)
    (hthr_ok : Pure.MMAP_THRESHOLD ≤ newReq → (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC)
    (hslack_ok : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC →
      ((st.groups[gPos]'hgPos).mapPages * 4096) - (16 + 16 * newOff + newReq + 4) < 4096) :
    let g := st.groups[gPos]'hgPos
    let st' := Pure.inPlaceResizeState st gPos idx allocId newReq newOff
    let newInfo : Pure.BlockInfo := {
      ptr := g.slotAddr idx + BitVec.ofNat 64 (16 * newOff)
      reqSize := newReq
      groupId := g.groupId
      slotIdx := idx
      offUnits := newOff
      sc := g.sc
      mapPages := g.mapPages
    }
    Pure.MallocngStateInv st' ∧
    st'.allocTable = (fun k' => if k' = allocId then some (Pure.encodeBlockInfo newInfo) else st.allocTable k') ∧
    st'.metaAreas.length = st.metaAreas.length ∧
    (st'.groups.map Pure.GroupDesc.physBytes).sum = (st.groups.map Pure.GroupDesc.physBytes).sum := by
  intro g st' newInfo
  let g' : Pure.GroupDesc := { g with slots := g.slots.set idx (.userAlloc allocId newReq newOff) }
  have hst' : st' = { st with groups := st.groups.set gPos g' } := by
    simp [st', Pure.inPlaceResizeState, hgPos, g, g']
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29,
    ⟨h30a, h30b⟩, h31, h32⟩ := hinv
  have hgw : Pure.GroupWf st g := h27 g (List.getElem_mem hgPos)
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hgid_map : (st'.groups.map Pure.GroupDesc.groupId) = (st.groups.map Pure.GroupDesc.groupId) := by
    rw [hst']; exact Pure.map_set_eq_of_eq Pure.GroupDesc.groupId st.groups gPos hgPos g' rfl
  have hmeta_map : (st'.groups.map Pure.GroupDesc.metaAddr) = (st.groups.map Pure.GroupDesc.metaAddr) := by
    rw [hst']; exact Pure.map_set_eq_of_eq Pure.GroupDesc.metaAddr st.groups gPos hgPos g' rfl
  have hphys_map : (st'.groups.map Pure.GroupDesc.physBytes) = (st.groups.map Pure.GroupDesc.physBytes) := by
    rw [hst']; exact Pure.map_set_eq_of_eq Pure.GroupDesc.physBytes st.groups gPos hgPos g' rfl
  have hua_eq : Pure.userAllocIds g' = Pure.userAllocIds g := by
    unfold Pure.userAllocIds
    exact Pure.filterMap_set_eq_of_eq _ g.slots idx hidx (.userAlloc allocId newReq newOff) (by simp [g, hsl])
  have hflat_eq : (st'.groups.flatMap Pure.userAllocIds) = (st.groups.flatMap Pure.userAllocIds) := by
    rw [hst']; exact Pure.flatMap_set_eq_of_eq Pure.userAllocIds st.groups gPos hgPos g' hua_eq
  have hmem_other : ∀ gx ∈ st'.groups, gx = g' ∨ gx ∈ st.groups := by
    rw [hst']; intro gx hgx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hgx
    have hk_old : k < st.groups.length := by simpa using hk
    by_cases hkg : k = gPos
    · subst k; simp
    · simp only [List.getElem_set_ne (Ne.symm hkg)]; exact Or.inr (List.getElem_mem hk_old)
  have hfind_meta : ∀ gid,
      (match st'.groups.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) =
      (match st.groups.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) := by
    intro gid
    have haux : ∀ (xs : List Pure.GroupDesc) (i : Nat) (hi : i < xs.length) (x' : Pure.GroupDesc),
        x'.groupId = (xs[i]'hi).groupId → x'.metaAddr = (xs[i]'hi).metaAddr →
        (match (xs.set i x').find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) =
        (match xs.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) := by
      intro xs
      induction xs with
      | nil => intro _ hi; nomatch hi
      | cons hd tl ih =>
        intro i hi x' hgid hma
        cases i with
        | zero =>
          simp only [List.set_cons_zero, List.find?_cons]
          simp only [List.getElem_cons_zero] at hgid hma
          rw [hgid]; cases (hd.groupId == gid) <;> simp [hma]
        | succ j =>
          simp only [List.set_cons_succ, List.find?_cons]
          cases (hd.groupId == gid) with
          | true => rfl
          | false => exact ih j (Nat.lt_of_succ_lt_succ hi) x' hgid hma
    rw [hst']; exact haux st.groups gPos hgPos g' rfl rfl
  have hgw_all : ∀ gx ∈ st'.groups, Pure.GroupWf st' gx := by
    rw [hst']
    intro gx hgx_mem
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hgx_mem
    have hk_old : k < st.groups.length := by simpa using hk
    by_cases hkg : k = gPos
    · subst k
      simp only [List.getElem_set_self]
      obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
        w16, w17, w18, w19, w20, w21, w22, w23, w24⟩ := hgw
      unfold Pure.GroupWf
      dsimp only [g']
      refine ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
        w16, by simpa using w17, w18, w19, w20, w21, w22, ?_, ?_⟩
      · intro hsc_g' hact_lt g2 hg2_mem hsc2 hact2
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg2_mem
        have hj_old : j < st.groups.length := by simpa using hj
        by_cases hjg : j = gPos
        · subst j; simp
        · simp only [List.getElem_set_ne (Ne.symm hjg)] at hsc2 hact2 ⊢
          exact w23 hsc_g' hact_lt _ (List.getElem_mem hj_old) hsc2 hact2
      · intro j hj
        have hj_old : j < g.slots.length := by simpa using hj
        by_cases hj_idx : j = idx
        · subst j
          have hw_idx := w24 idx hidx
          change g.slots[idx]'hidx = _ at hsl
          rw [hsl] at hw_idx
          simp only [List.getElem_set_self]
          exact ⟨hw_idx.1, hsf.aid_lt, hoff_ok, hfit_new, hthr_ok, hslack_ok⟩
        · simp only [List.getElem_set_ne (Ne.symm hj_idx)]
          have hw_j := w24 j hj_old
          cases hsl_j : g.slots[j]'hj_old with
          | free _ => simpa [hsl_j] using hw_j
          | userAlloc _ _ _ => rw [hsl_j] at hw_j; exact hw_j
          | nestedGroup cgid preq off =>
            rw [hsl_j] at hw_j
            obtain ⟨hb, hsc_n, hoff_n, hfit_n, cg, hcg_mem, hcg_rest⟩ := hw_j
            refine ⟨hb, hsc_n, hoff_n, hfit_n, ?_⟩
            obtain ⟨cIdx, hcIdx, rfl⟩ := List.mem_iff_getElem.mp hcg_mem
            by_cases hcg_eq : cIdx = gPos
            · subst cIdx
              have hmem_g' : g' ∈ st.groups.set gPos g' := by
                have hm := List.getElem_mem (l := st.groups.set gPos g') (n := gPos) (by simpa using hgPos)
                simpa [List.getElem_set_self] using hm
              exact ⟨g', hmem_g', hcg_rest⟩
            · refine ⟨st.groups[cIdx]'hcIdx, ?_, hcg_rest⟩
              have hm := List.getElem_mem (l := st.groups.set gPos g') (n := cIdx) (by simpa using hcIdx)
              simpa [List.getElem_set_ne (Ne.symm hcg_eq)] using hm
    · simp only [List.getElem_set_ne (Ne.symm hkg)]
      have hgw_k := h27 (st.groups[k]'hk_old) (List.getElem_mem hk_old)
      obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
        w16, w17, w18, w19, w20, w21, w22, w23, w24⟩ := hgw_k
      unfold Pure.GroupWf
      refine ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
        w16, w17, w18, w19, w20, w21, w22, ?_, ?_⟩
      · intro hsc_k hact_lt g2 hg2_mem hsc2 hact2
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg2_mem
        have hj_old : j < st.groups.length := by simpa using hj
        by_cases hjg : j = gPos
        · subst j
          simp only [List.getElem_set_self] at hsc2 hact2 ⊢
          exact w23 hsc_k hact_lt g (List.getElem_mem hgPos) hsc2 hact2
        · simp only [List.getElem_set_ne (Ne.symm hjg)] at hsc2 hact2 ⊢
          exact w23 hsc_k hact_lt _ (List.getElem_mem hj_old) hsc2 hact2
      · intro j hj
        have hw_j := w24 j hj
        cases hsl_j : (st.groups[k]'hk_old).slots[j]'hj with
        | free _ => simpa [hsl_j] using hw_j
        | userAlloc _ _ _ => simpa [hsl_j] using hw_j
        | nestedGroup cgid preq off =>
          rw [hsl_j] at hw_j
          obtain ⟨hb, hsc_n, hoff_n, hfit_n, cg, hcg_mem, hcg_rest⟩ := hw_j
          refine ⟨hb, hsc_n, hoff_n, hfit_n, ?_⟩
          obtain ⟨cIdx, hcIdx, rfl⟩ := List.mem_iff_getElem.mp hcg_mem
          by_cases hcg_eq : cIdx = gPos
          · subst cIdx
            have hmem_g' : g' ∈ st.groups.set gPos g' := by
              have hm := List.getElem_mem (l := st.groups.set gPos g') (n := gPos) (by simpa using hgPos)
              simpa [List.getElem_set_self] using hm
            exact ⟨g', hmem_g', hcg_rest⟩
          · refine ⟨st.groups[cIdx]'hcIdx, ?_, hcg_rest⟩
            have hm := List.getElem_mem (l := st.groups.set gPos g') (n := cIdx) (by simpa using hcIdx)
            simpa [List.getElem_set_ne (Ne.symm hcg_eq)] using hm
  have hinv' : Pure.MallocngStateInv st' := by
    refine ⟨by rw [hst']; exact h1, by rw [hst']; exact h2, by rw [hst']; exact h3, by rw [hst']; exact h4,
      by rw [hst']; exact h5, by rw [hst']; exact h6, by rw [hst']; exact h7, by rw [hst']; exact h8,
      by intro h0; rw [hst'] at h0 ⊢; obtain ⟨a, b, c, d, e, f, r⟩ := h9 h0; simp [f] at hgPos,
      by rw [hst']; exact h10, by rw [hst']; exact h11, by rw [hst']; exact h12, by rw [hst']; exact h13,
      by rw [hst']; exact h14, by rw [hst']; exact h15,
      by intro h0; rw [hst'] at h0 ⊢; exact h16 h0,
      by rw [hst']; exact h17, by rw [hst']; exact h18, by rw [hst']; exact h19,
      by rw [hst']; exact h20, by rw [hst']; exact h21, by rw [hst']; exact h22, by rw [hst']; exact h23,
      by rw [hgid_map]; exact h24, by rw [hmeta_map]; exact h25,
      by intro m hm; rw [hmeta_map]; exact h26 m (by simpa [hst'] using hm), hgw_all, ?_, ?_, ⟨by rw [hflat_eq]; exact h30a, ?_⟩,
      by rw [show st'.metaAreas = st.metaAreas by rw [hst'], hphys_map]; exact h31,
      ⟨by rw [hst']; exact h32.1,
       Pure.inPlaceResizeState_sc0_act h32.2.1,
       Pure.inPlaceResizeState_last0_sc h32.2.2.1,
       Pure.inPlaceResizeState_sc48_stride h32.2.2.2⟩⟩
    · -- parentSlot invariant
      intro gx hgx pid pidx hpar
      have hgx_old : ∃ gx0 ∈ st.groups, gx0.groupId = gx.groupId ∧ gx0.parentSlot = gx.parentSlot := by
        rcases hmem_other gx hgx with rfl | hmem
        · exact ⟨g, List.getElem_mem hgPos, rfl, rfl⟩
        · exact ⟨gx, hmem, rfl, rfl⟩
      obtain ⟨gx0, hgx0_mem, hgid0, hpar0⟩ := hgx_old
      obtain ⟨pg, hpg_mem, hpg_gid, hpidx, preq, poff, hpg_sl⟩ := h28 gx0 hgx0_mem pid pidx (hpar0.symm ▸ hpar)
      obtain ⟨pPos, hpPos, rfl⟩ := List.mem_iff_getElem.mp hpg_mem
      by_cases hp_eq : pPos = gPos
      · subst pPos
        have hne_idx : pidx ≠ idx := by
          intro heq; subst heq; rw [hpg_sl] at hsl; cases hsl
        have hmem_g' : g' ∈ st'.groups := by
          rw [hst']
          have hm := List.getElem_mem (l := st.groups.set gPos g') (n := gPos) (by simpa using hgPos)
          simpa [List.getElem_set_self] using hm
        refine ⟨g', hmem_g', hpg_gid,
          by simpa [g'] using hpidx, preq, poff, ?_⟩
        simp only [g', List.getElem_set_ne (Ne.symm hne_idx)]
        rw [hgid0] at hpg_sl; exact hpg_sl
      · refine ⟨st.groups[pPos]'hpPos, ?_, hpg_gid, hpidx, preq, poff, by rw [hgid0] at hpg_sl; exact hpg_sl⟩
        rw [hst']
        have hm := List.getElem_mem (l := st.groups.set gPos g') (n := pPos) (by simpa using hpPos)
        simpa [List.getElem_set_ne (Ne.symm hp_eq)] using hm
    · -- activeRings invariant
      intro sc hsc
      have hsc_old : sc < st.activeRings.length := by rw [hst'] at hsc; exact hsc
      obtain ⟨hnd_r, hmem_r, hdrop_r, hlinks_r⟩ := h29 sc hsc_old
      have hring_eq : st'.activeRings[sc]'hsc = st.activeRings[sc]'hsc_old := by simp [hst']
      rw [hring_eq]
      refine ⟨hnd_r, ?_, ?_, ?_⟩
      · intro gid hgid
        obtain ⟨gx, hgx_mem, hgx_gid, hgx_sc⟩ := hmem_r gid hgid
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hgx_mem
        by_cases hjg : j = gPos
        · subst j
          have hmem_g' : g' ∈ st'.groups := by
            rw [hst']
            have hm := List.getElem_mem (l := st.groups.set gPos g') (n := gPos) (by simpa using hgPos)
            simpa [List.getElem_set_self] using hm
          exact ⟨g', hmem_g', hgx_gid, hgx_sc⟩
        · refine ⟨st.groups[j]'hj, ?_, hgx_gid, hgx_sc⟩
          rw [hst']
          have hm := List.getElem_mem (l := st.groups.set gPos g') (n := j) (by simpa using hj)
          simpa [List.getElem_set_ne (Ne.symm hjg)] using hm
      · intro gid hgid gx hgx hgx_gid
        rcases hmem_other gx hgx with rfl | hmem
        · exact hdrop_r gid hgid g (List.getElem_mem hgPos) hgx_gid
        · exact hdrop_r gid hgid gx hmem hgx_gid
      · intro i hi gx hgx hgx_gid
        have hmap_eq :
            List.map (fun gid =>
              match List.find? (fun x => x.groupId == gid) st'.groups with | some x => x.metaAddr | none => 0#64)
              (st.activeRings[sc]'hsc_old) =
            List.map (fun gid =>
              match List.find? (fun x => x.groupId == gid) st.groups with | some x => x.metaAddr | none => 0#64)
              (st.activeRings[sc]'hsc_old) :=
          List.map_congr_left fun gid _ => hfind_meta gid
        have h12 : gx.prevMeta = Pure.ringPrev
              (List.map (fun gid =>
                match List.find? (fun x => x.groupId == gid) st.groups with | some x => x.metaAddr | none => 0#64)
                (st.activeRings[sc]'hsc_old)) i ∧
            gx.nextMeta = Pure.ringNext
              (List.map (fun gid =>
                match List.find? (fun x => x.groupId == gid) st.groups with | some x => x.metaAddr | none => 0#64)
                (st.activeRings[sc]'hsc_old)) i := by
          rcases hmem_other gx hgx with rfl | hmem
          · exact hlinks_r i hi g (List.getElem_mem hgPos) hgx_gid
          · exact hlinks_r i hi gx hmem hgx_gid
        exact ⟨h12.1.trans (congrArg (fun xs => Pure.ringPrev xs i) hmap_eq).symm,
               h12.2.trans (congrArg (fun xs => Pure.ringNext xs i) hmap_eq).symm⟩
    · -- inactive groups prevMeta/nextMeta/masks
      intro gx hgx hcond
      have hcond' : gx.sc ≥ 48 ∨ ∀ (hsc : gx.sc < st.activeRings.length), gx.groupId ∉ st.activeRings[gx.sc]'hsc := by
        simpa [hst'] using hcond
      rcases hmem_other gx hgx with rfl | hmem
      · exact h30b g (List.getElem_mem hgPos) hcond'
      · exact h30b gx hmem hcond'
  have hnd_g : (Pure.userAllocIds g).Nodup := by
    have hsplit : st.groups = st.groups.take gPos ++ g :: st.groups.drop (gPos + 1) := by
      have := List.take_append_drop gPos st.groups
      rw [List.drop_eq_getElem_cons hgPos] at this; exact this.symm
    rw [hsplit, List.flatMap_append, List.flatMap_cons, List.nodup_append, List.nodup_append] at h30a
    exact h30a.2.1.1
  have ⟨hhit_self, hhit_ne⟩ := groupAllocHit_set_userAlloc (newReq := newReq) (newOff := newOff) hidx hsl hnd_g
  have hmem_aid : allocId ∈ Pure.userAllocIds g :=
    List.mem_filterMap.mpr ⟨.userAlloc allocId oldReq off0, hsl ▸ List.getElem_mem hidx, rfl⟩
  have htbl : st'.allocTable = (fun k' => if k' = allocId then some (Pure.encodeBlockInfo newInfo) else st.allocTable k') := by
    funext k'
    unfold Pure.MallocngState.allocTable
    rw [hst']
    dsimp only
    rw [findSome_set_groupAllocHit hgPos h30a hmem_aid hhit_self hhit_ne k']
    by_cases hk : k' = allocId <;> simp [hk, newInfo, g]
  exact ⟨hinv', htbl, by rw [hst'], by rw [hphys_map]⟩

private theorem alignedAdjust_inv {st : Pure.MallocngState}
    {gPos idx allocId oldReq newReq off0 newOff : Nat}
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off0)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hnew_lt_thr : newReq < Pure.MMAP_THRESHOLD)
    (hoff_lt_u : newOff < Pure.sizeClassUnits (st.groups[gPos]'hgPos).sc)
    (hfit_new : 16 * newOff + newReq + 4 ≤ (st.groups[gPos]'hgPos).stride) :
    let g := st.groups[gPos]'hgPos
    let st' := Pure.inPlaceResizeState st gPos idx allocId newReq newOff
    let newInfo : Pure.BlockInfo := {
      ptr := g.slotAddr idx + BitVec.ofNat 64 (16 * newOff)
      reqSize := newReq
      groupId := g.groupId
      slotIdx := idx
      offUnits := newOff
      sc := g.sc
      mapPages := g.mapPages
    }
    Pure.MallocngStateInv st' ∧
    st'.allocTable = (fun k' => if k' = allocId then some (Pure.encodeBlockInfo newInfo) else st.allocTable k') ∧
    st'.metaAreas.length = st.metaAreas.length ∧
    (st'.groups.map Pure.GroupDesc.physBytes).sum = (st.groups.map Pure.GroupDesc.physBytes).sum :=
  alignedAdjust_inv_gen hinv hgPos hidx hsl
    ⟨fun h63 => by have : Pure.MMAP_SC = 63 := rfl; omega, fun _ => hoff_lt_u⟩
    hfit_new
    (fun hge => absurd hnew_lt_thr (by omega))
    (fun h63 => by have : Pure.MMAP_SC = 63 := rfl; omega)

private theorem alignedAdjust_mmap_inv {st : Pure.MallocngState}
    {gPos allocId oldReq newReq off0 newOff : Nat}
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[0]'hidx = .userAlloc allocId oldReq off0)
    (hsc63 : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC)
    (hoff_le255 : newOff ≤ 255)
    (hfit_new : 16 * newOff + newReq + 4 ≤ (st.groups[gPos]'hgPos).stride)
    (hslack_lt : ((st.groups[gPos]'hgPos).mapPages * 4096) - (16 + 16 * newOff + newReq + 4) < 4096) :
    let g := st.groups[gPos]'hgPos
    let st' := Pure.inPlaceResizeState st gPos 0 allocId newReq newOff
    let newInfo : Pure.BlockInfo := {
      ptr := g.slotAddr 0 + BitVec.ofNat 64 (16 * newOff)
      reqSize := newReq
      groupId := g.groupId
      slotIdx := 0
      offUnits := newOff
      sc := g.sc
      mapPages := g.mapPages
    }
    Pure.MallocngStateInv st' ∧
    st'.allocTable = (fun k' => if k' = allocId then some (Pure.encodeBlockInfo newInfo) else st.allocTable k') ∧
    st'.metaAreas.length = st.metaAreas.length ∧
    (st'.groups.map Pure.GroupDesc.physBytes).sum = (st.groups.map Pure.GroupDesc.physBytes).sum :=
  alignedAdjust_inv_gen hinv hgPos hidx hsl
    ⟨fun _ => hoff_le255, fun h48 => by have : Pure.MMAP_SC = 63 := rfl; omega⟩
    hfit_new
    (fun _ => hsc63)
    (fun _ => hslack_lt)

/-- On an individual-`mmap` (`sc = MMAP_SC`) group with `mapPages * 4096 = pageAlignUp (req' + 20)`,
    any power-of-two `align ≤ 4096` preserves BOTH `offNew ≤ 255` AND `remSlackNew < 4096`
    (because `groupAddr % 4096 = 0` and `max align 16 ∣ 4096`, forcing `alignEff ≤ 16 * (offNew + 1) ≤ 4096`). -/
private theorem aa_mmap_offNew_bounds {st : Pure.MallocngState}
    {gPos allocId align req req' off0 : Nat} {ptr0 : BitVec 64}
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[0]'hidx = .userAlloc allocId req' off0)
    (hsc63 : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC)
    (hmp_eq : (st.groups[gPos]'hgPos).mapPages * 4096 = Arm64.pageAlignUp (req' + 20))
    (hptr0 : ptr0 = (st.groups[gPos]'hgPos).slotAddr 0 + BitVec.ofNat 64 (16 * off0))
    (ha : IsPow2Align align) (ha4096 : align ≤ 4096) (hreq1 : 1 ≤ req)
    (hreq'_eq : req' = alignedAllocEffReq align req) :
    let g := st.groups[gPos]'hgPos
    let alignEff := Nat.max align 16
    let adj := (0#64 - ptr0) &&& (BitVec.ofNat 64 alignEff - 1#64)
    let offNew := off0 + adj.toNat / 16
    16 * offNew + req + 4 ≤ g.stride ∧
    offNew ≤ 255 ∧
    (g.mapPages * 4096) - (16 + 16 * offNew + req + 4) < 4096 ∧
    (g.stride - 4) - (16 * offNew + req) < 2 ^ 31 := by
  intro g alignEff adj offNew
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hfit0 := hsf.fit_stride
  have hoff0_le255 : off0 ≤ 255 := hsf.off_ok.1 hsc63
  obtain ⟨hlast0, hmp_pos, _⟩ := hgw.2.2.2.2.2.2.2.2.2.1 hsc63
  obtain ⟨_, _, hgrp_al4096, _, hgrp_va⟩ := hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp_pos
  have hstr_eq : g.stride = g.mapPages * 4096 - 16 := by
    unfold Pure.GroupDesc.stride; rw [hsc63]; exact Pure.groupStride_mmap
  have hva_val : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have hptr0_toNat : ptr0.toNat = g.groupAddr.toNat + 16 + 16 * off0 := by
    rw [hptr0]; unfold Pure.GroupDesc.slotAddr
    simp only [Nat.zero_mul, Nat.add_zero]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + 16 * off0 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + 16 * off0) < 2 ^ 64)]
    omega
  have hptr0_nz : ptr0 ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h; rw [hptr0_toNat] at this; simp at this
  have hptr0_al16 : ptr0.toNat % 16 = 0 := by rw [hptr0_toNat]; omega
  have hptr0_va : ptr0.toNat + alignedAllocEffReq align req ≤ USER_VA_LIMIT := by
    have : USER_VA_LIMIT = 2 ^ 48 := rfl; omega
  have ⟨h16d, hadj_le, hadj_eq, hpNew_toNat, _, _, hpNew_alEff, _, _, _, _⟩ :=
    aa_adj_facts ha hreq1 hptr0_nz hptr0_al16 hptr0_va
  change 16 * (adj.toNat / 16) = adj.toNat at h16d
  change adj.toNat ≤ alignEff - 16 at hadj_le
  change adj.toNat = (alignEff - ptr0.toNat % alignEff) % alignEff at hadj_eq
  change (ptr0 + adj).toNat = ptr0.toNat + adj.toNat at hpNew_toNat
  change (ptr0 + adj).toNat % alignEff = 0 at hpNew_alEff
  have hmax_ge16 : 16 ≤ alignEff := by dsimp only [alignEff]; unfold Nat.max; omega
  have hmax_le4096 : alignEff ≤ 4096 := by dsimp only [alignEff]; unfold Nat.max; omega
  have hfit_new : 16 * offNew + req + 4 ≤ g.stride := by
    have : req' = req + alignEff - 16 := hreq'_eq
    dsimp only [offNew]; omega
  obtain ⟨m, hm4, _, hmax_pow, _⟩ := aa_max_align_pow2 ha
  change alignEff = 2 ^ m at hmax_pow
  have hm12 : m ≤ 12 := Classical.byContradiction fun hgt => by
    have : 2 ^ 13 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  let A := 2 ^ (m - 4)
  have h16A : alignEff = 16 * A := by
    rw [hmax_pow]; dsimp only [A]
    have : m = 4 + (m - 4) := by omega
    conv => lhs; rw [this, Nat.pow_add]
  have hA_pos : 1 ≤ A := Nat.one_le_two_pow
  have hA_dvd_256 : A ∣ 256 := Nat.pow_dvd_pow 2 (by omega : m - 4 ≤ 8)
  have hgrp_modA : (g.groupAddr.toNat / 16) % A = 0 := by
    have h256_dvd : 256 ∣ g.groupAddr.toNat / 16 := by omega
    exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans hA_dvd_256 h256_dvd)
  have hd_eq : adj.toNat / 16 = (A - (g.groupAddr.toNat / 16 + 1 + off0) % A) % A := by
    have hptr_div : ptr0.toNat = 16 * (g.groupAddr.toNat / 16 + 1 + off0) := by
      rw [hptr0_toNat]; omega
    have hrem : ptr0.toNat % alignEff = 16 * ((g.groupAddr.toNat / 16 + 1 + off0) % A) := by
      rw [hptr_div, h16A, Nat.mul_mod_mul_left]
    have hadj16 : adj.toNat = 16 * ((A - (g.groupAddr.toNat / 16 + 1 + off0) % A) % A) := by
      rw [hadj_eq, hrem, h16A, ← Nat.mul_sub_left_distrib, Nat.mul_mod_mul_left]
    omega
  have hmod_simp : (g.groupAddr.toNat / 16 + 1 + off0) % A = (1 + off0 % A) % A := by
    rw [Nat.add_assoc, Nat.add_mod, hgrp_modA, Nat.zero_add, Nat.mod_mod, Nat.add_mod 1 off0,
      Nat.add_mod 1 (off0 % A), Nat.mod_mod]
  have hoff_le255 : offNew ≤ 255 := by
    obtain ⟨k256, hk256⟩ := hA_dvd_256
    have hq_lt : off0 / A < k256 := by
      have : A * (off0 / A) < A * k256 := by
        have := Nat.div_add_mod off0 A; omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hdiv := Nat.div_add_mod off0 A
    have hr_lt : off0 % A < A := Nat.mod_lt _ hA_pos
    dsimp only [offNew]; rw [hd_eq, hmod_simp]
    by_cases hr1 : off0 % A + 1 < A
    · have h1 : (1 + off0 % A) % A = 1 + off0 % A := Nat.mod_eq_of_lt (by omega)
      have h2 : (A - (1 + off0 % A)) % A = A - (1 + off0 % A) := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]
      have : A * (off0 / A + 1) ≤ A * k256 := Nat.mul_le_mul_left A (by omega)
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    · have h1 : (1 + off0 % A) % A = 0 := by rw [show 1 + off0 % A = A by omega, Nat.mod_self]
      rw [h1, Nat.sub_zero, Nat.mod_self]; omega
  have h16off_ge : alignEff - 16 ≤ 16 * offNew := by
    have hgrp_modEff : g.groupAddr.toNat % alignEff = 0 := by
      have : alignEff ∣ 4096 := by rw [h16A]; exact Nat.mul_dvd_mul_left 16 hA_dvd_256
      exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans this (Nat.dvd_iff_mod_eq_zero.mpr hgrp_al4096))
    have hpNew_eq_nat : (ptr0 + adj).toNat = g.groupAddr.toNat + 16 * (offNew + 1) := by
      rw [hpNew_toNat, hptr0_toNat]; dsimp only [offNew]; omega
    have hdiff_mod : (16 * (offNew + 1)) % alignEff = 0 := by
      rw [hpNew_eq_nat, Nat.add_mod, hgrp_modEff, Nat.zero_add, Nat.mod_mod] at hpNew_alEff
      exact hpNew_alEff
    have hdiff_dvd : alignEff ∣ 16 * (offNew + 1) := Nat.dvd_iff_mod_eq_zero.mpr hdiff_mod
    have hdiff_ge : alignEff ≤ 16 * (offNew + 1) := Nat.le_of_dvd (by omega) hdiff_dvd
    omega
  have hpg_lt : g.mapPages * 4096 < req' + 20 + 4096 := by
    rw [hmp_eq]; unfold Arm64.pageAlignUp PAGE_SIZE; omega
  have hslack_lt : g.mapPages * 4096 - (16 + 16 * offNew + req + 4) < 4096 := by
    have : req' = req + alignEff - 16 := hreq'_eq
    omega
  exact ⟨hfit_new, hoff_le255, hslack_lt, by omega⟩

private theorem aa_commitUserAlloc_resize {st' : Pure.MallocngState}
    {gPos idx allocId req' req off0 offNew : Nat}
    (hgPos : gPos < st'.groups.length) :
    let g := st'.groups[gPos]'hgPos
    let g1 : Pure.GroupDesc := { g with availMask := Pure.popLowestBit32 g.availMask
                                        slots := g.slots.set idx (.userAlloc allocId req' off0) }
    let g2 : Pure.GroupDesc := { g with availMask := Pure.popLowestBit32 g.availMask
                                        slots := g.slots.set idx (.userAlloc allocId req offNew) }
    Pure.inPlaceResizeState (Pure.commitUserAllocState st' gPos g1) gPos idx allocId req offNew =
      Pure.commitUserAllocState st' gPos g2 := by
  intro g g1 g2
  unfold Pure.inPlaceResizeState Pure.commitUserAllocState
  have hget : (st'.groups.set gPos g1)[gPos]? = some g1 := by
    rw [List.getElem?_eq_getElem (by simpa using hgPos), List.getElem_set_self]
  rw [hget]
  simp only [List.set_set, g1, g2]

private theorem aa_ptsToUninit_split4 {ptr0 : BitVec 64} {adj req req' : Nat}
    (hadj16 : 16 ≤ adj) (hfit : adj + req ≤ req') (h64 : req' ≤ 2 ^ 64) :
    ptsToUninit ptr0 req' =
      (ptsToUninit ptr0 (adj - 4) ∗
       ptsToUninit (ptr0 + BitVec.ofNat 64 adj - 4#64) 4 ∗
       ptsToUninit (ptr0 + BitVec.ofNat 64 adj) req ∗
       ptsToUninit (ptr0 + BitVec.ofNat 64 adj + BitVec.ofNat 64 req) (req' - adj - req)) := by
  have h1 : ptsToUninit ptr0 req' =
      (ptsToUninit ptr0 (adj - 4) ∗ ptsToUninit (ptr0 + BitVec.ofNat 64 (adj - 4)) (req' - (adj - 4))) := by
    have := ptsToUninit_add (addr := ptr0) (m := adj - 4) (n := req' - (adj - 4)) (by omega)
    rw [show (adj - 4) + (req' - (adj - 4)) = req' by omega] at this; exact this
  have h2 : ptsToUninit (ptr0 + BitVec.ofNat 64 (adj - 4)) (req' - (adj - 4)) =
      (ptsToUninit (ptr0 + BitVec.ofNat 64 (adj - 4)) 4 ∗
       ptsToUninit (ptr0 + BitVec.ofNat 64 (adj - 4) + 4#64) (req' - adj)) := by
    have := ptsToUninit_add (addr := ptr0 + BitVec.ofNat 64 (adj - 4)) (m := 4) (n := req' - adj) (by omega)
    rw [show 4 + (req' - adj) = req' - (adj - 4) by omega] at this; exact this
  have h3 : ptsToUninit (ptr0 + BitVec.ofNat 64 adj) (req' - adj) =
      (ptsToUninit (ptr0 + BitVec.ofNat 64 adj) req ∗
       ptsToUninit (ptr0 + BitVec.ofNat 64 adj + BitVec.ofNat 64 req) (req' - adj - req)) := by
    have := ptsToUninit_add (addr := ptr0 + BitVec.ofNat 64 adj) (m := req) (n := req' - adj - req) (by omega)
    rw [show req + (req' - adj - req) = req' - adj by omega] at this; exact this
  have hadj_sub : ptr0 + BitVec.ofNat 64 (adj - 4) = ptr0 + BitVec.ofNat 64 adj - 4#64 := by
    have h4 : BitVec.ofNat 64 (adj - 4) + 4#64 = BitVec.ofNat 64 adj := by
      rw [← BitVec.ofNat_add]; congr 1; omega
    rw [← h4, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  have hadj_add : ptr0 + BitVec.ofNat 64 adj - 4#64 + 4#64 = ptr0 + BitVec.ofNat 64 adj :=
    BitVec.sub_add_cancel _ _
  rw [h1, h2, hadj_sub, hadj_add, h3]

private theorem aa_ptsToUninit_split2 {ptr0 : BitVec 64} {req req' : Nat}
    (hle : req ≤ req') (h64 : req' ≤ 2 ^ 64) :
    ptsToUninit ptr0 req' =
      (ptsToUninit ptr0 req ∗ ptsToUninit (ptr0 + BitVec.ofNat 64 req) (req' - req)) := by
  have := ptsToUninit_add (addr := ptr0) (m := req) (n := req' - req) (by omega)
  rw [show req + (req' - req) = req' by omega] at this; exact this

private theorem aa_suffix_bupd_uninit {pEndNew pEndOld slotEnd : BitVec 64}
    {extra remSlack0 remSlackNew : Nat}
    (hpEnd_old : pEndNew + BitVec.ofNat 64 extra = pEndOld)
    (hslot_old : pEndOld + BitVec.ofNat 64 remSlack0 = slotEnd)
    (hrem_eq : remSlackNew = extra + remSlack0)
    (h64 : remSlackNew ≤ 2 ^ 64) :
    (ptsToUninit pEndNew extra ∗ activeSlotSuffixSep pEndOld slotEnd remSlack0) ⊢
      |==> ptsToUninit pEndNew remSlackNew := by
  refine Entails.trans (sepConj_mono_right _ (activeSlotSuffixSep_to_uninit pEndOld slotEnd (by omega) hslot_old)) ?_
  refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
  rw [← hpEnd_old, ← ptsToUninit_add (by omega : extra + remSlack0 ≤ 2 ^ 64), ← hrem_eq]
  exact Entails.rfl

private theorem aa_prefix_advance_bupd {slot ptr0 pNew : BitVec 64}
    {idx remSlack0 remSlackNew baseOff off0 d : Nat}
    (hd_pos : 1 ≤ d)
    (hptr0 : ptr0 = slot + BitVec.ofNat 64 (16 * off0))
    (hpNew : pNew = ptr0 + BitVec.ofNat 64 (16 * d))
    (h64 : 16 * (off0 + d) ≤ 2 ^ 64) :
    (ptsToU8 (slot - 4#64) .full 0#8 ∗
     ptsToU8 (slot - 3#64) .full 0xe0#8 ∗
     ptsToU16 (slot - 2#64) .full (BitVec.ofNat 16 (off0 + d)) ∗
     (if off0 == 0 then emp
      else ptsToUninit slot (16 * off0 - 4) ∗
           ptsTo (ptr0 - 4#64) .full (Pure.ibHeaderBytes idx remSlack0 (baseOff + off0))) ∗
     ptsToUninit ptr0 (16 * d - 4) ∗
     ptsTo (pNew - 4#64) .full (Pure.ibHeaderBytes idx remSlackNew (baseOff + (off0 + d)))) ⊢
    |==> activeSlotPrefixSep slot idx remSlackNew baseOff (off0 + d) := by
  have hne0 : (off0 + d == 0) = false := beq_false_of_ne (by omega)
  have hhdr_slot :
      (ptsToU8 (slot - 4#64) .full 0#8 ∗ ptsToU8 (slot - 3#64) .full 0xe0#8 ∗
       ptsToU16 (slot - 2#64) .full (BitVec.ofNat 16 (off0 + d))) =
      ptsTo (slot - 4#64) .full ([0#8, 0xe0#8] ++ leBytes16 (BitVec.ofNat 16 (off0 + d))) := by
    have h1 := ptsTo_append (addr := slot - 4#64) (dq := .full) (bs1 := [0#8]) (bs2 := [0xe0#8] ++ leBytes16 (BitVec.ofNat 16 (off0 + d))) (by simp)
    have h2 := ptsTo_append (addr := slot - 3#64) (dq := .full) (bs1 := [0xe0#8]) (bs2 := leBytes16 (BitVec.ofNat 16 (off0 + d))) (by simp)
    have ha1 : (slot - 4#64) + 1#64 = slot - 3#64 := by bv_omega
    have ha2 : (slot - 3#64) + 1#64 = slot - 2#64 := by bv_omega
    dsimp only [ptsToU8, ptsToU16]
    rw [show [0#8, 0xe0#8] ++ leBytes16 (BitVec.ofNat 16 (off0 + d)) =
        [0#8] ++ ([0xe0#8] ++ leBytes16 (BitVec.ofNat 16 (off0 + d))) from rfl]
    rw [h1]; simp only [List.length_singleton, ha1, h2, ha2]
  have hpNew_eq : pNew = slot + BitVec.ofNat 64 (16 * (off0 + d)) := by
    rw [hpNew, hptr0, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  unfold activeSlotPrefixSep
  simp only [hne0, Bool.false_eq_true, ↓reduceIte, ← hpNew_eq, ← hhdr_slot]
  by_cases ho0 : off0 = 0
  · subst ho0
    simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_add, Nat.mul_zero, BitVec.add_zero] at hptr0 ⊢
    rw [hptr0]
    refine Entails.trans ?_ (bupd_intro _)
    sep_frame
  · have ho0_pos : 1 ≤ off0 := by omega
    simp only [beq_false_of_ne ho0, Bool.false_eq_true, ↓reduceIte]
    have hdeg : ptsTo (ptr0 - 4#64) .full (Pure.ibHeaderBytes idx remSlack0 (baseOff + off0)) ⊢
        |==> ptsToUninit (ptr0 - 4#64) 4 := by
      have hlen : (Pure.ibHeaderBytes idx remSlack0 (baseOff + off0)).length = 4 :=
        Pure.ibHeaderBytes_length _ _ _
      simpa [hlen] using ptsTo_uninit_of_full (ptr0 - 4#64) (Pure.ibHeaderBytes idx remSlack0 (baseOff + off0))
    have hmerge : (ptsToUninit slot (16 * off0 - 4) ∗ ptsToUninit (ptr0 - 4#64) 4 ∗
        ptsToUninit ptr0 (16 * d - 4)) = ptsToUninit slot (16 * (off0 + d) - 4) := by
      have hptr_sub : slot + BitVec.ofNat 64 (16 * off0 - 4) = ptr0 - 4#64 := by
        rw [hptr0]
        have h4 : BitVec.ofNat 64 (16 * off0 - 4) + 4#64 = BitVec.ofNat 64 (16 * off0) := by
          rw [← BitVec.ofNat_add]; congr 1; omega
        rw [← h4, ← BitVec.add_assoc, BitVec.add_sub_cancel]
      have hm1 : (ptsToUninit slot (16 * off0 - 4) ∗ ptsToUninit (ptr0 - 4#64) 4) =
          ptsToUninit slot (16 * off0) := by
        rw [← hptr_sub, ← ptsToUninit_add (by omega : (16 * off0 - 4) + 4 ≤ 2 ^ 64)]
        congr 1; omega
      rw [← sepConj_assoc, hm1, hptr0, ← ptsToUninit_add (by omega : 16 * off0 + (16 * d - 4) ≤ 2 ^ 64)]
      congr 1; omega
    refine Entails.trans (show _ ⊢
        ptsTo (ptr0 - 4#64) .full (Pure.ibHeaderBytes idx remSlack0 (baseOff + off0)) ∗
        (ptsToU8 (slot - 4#64) .full 0#8 ∗ ptsToU8 (slot - 3#64) .full 0xe0#8 ∗
         ptsToU16 (slot - 2#64) .full (BitVec.ofNat 16 (off0 + d)) ∗
         ptsToUninit slot (16 * off0 - 4) ∗ ptsToUninit ptr0 (16 * d - 4) ∗
         ptsTo (pNew - 4#64) .full (Pure.ibHeaderBytes idx remSlackNew (baseOff + (off0 + d)))) by sep_frame) ?_
    refine Entails.trans (sepConj_mono_left _ hdeg) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    rw [← hmerge]; sep_frame

private theorem aa_ptsToUninit4_split (p : BitVec 64) :
    ptsToUninit (p - 4#64) 4 =
      (ptsToUninit (p - 4#64) 1 ∗ ptsToUninit (p - 3#64) 1 ∗ ptsToUninit (p - 2#64) 2) := by
  have h1 := ptsToUninit_add (addr := p - 4#64) (m := 1) (n := 3) (by decide)
  have h2 := ptsToUninit_add (addr := p - 3#64) (m := 1) (n := 2) (by decide)
  have ha1 : (p - 4#64) + 1#64 = p - 3#64 := by bv_omega
  have ha2 : (p - 3#64) + 1#64 = p - 2#64 := by bv_omega
  rw [h1, ha1, h2, ha2]

private theorem aa_uninit_split_pos {pEnd : BitVec 64} {n : Nat}
    (h1 : 1 ≤ n) (h64 : n ≤ 2 ^ 64) :
    ptsToUninit pEnd n = (ptsToUninit pEnd 1 ∗ ptsToUninit (pEnd + 1#64) (n - 1)) := by
  have := ptsToUninit_add (addr := pEnd) (m := 1) (n := n - 1) (by omega)
  rw [show 1 + (n - 1) = n by omega] at this; exact this

private theorem aa_uninit_split_ge5 {pEnd slotEnd : BitVec 64} {n : Nat}
    (h5 : 5 ≤ n) (h64 : n ≤ 2 ^ 64) (hend : pEnd + BitVec.ofNat 64 n = slotEnd) :
    ptsToUninit (pEnd + 1#64) (n - 1) =
      (ptsToUninit (pEnd + 1#64) (n - 6) ∗ ptsToUninit (slotEnd - 5#64) 1 ∗ ptsToUninit (slotEnd - 4#64) 4) ∨
      (n = 5 ∧ pEnd = slotEnd - 5#64 ∧ ptsToUninit (pEnd + 1#64) 4 = ptsToUninit (slotEnd - 4#64) 4) := by
  by_cases hn5 : n = 5
  · subst hn5
    have hp5 : pEnd = slotEnd - 5#64 := by rw [← hend, BitVec.add_sub_cancel]
    have ha4 : pEnd + 1#64 = slotEnd - 4#64 := by rw [hp5]; bv_omega
    exact Or.inr ⟨rfl, hp5, by rw [ha4]⟩
  · left
    have h6 : 6 ≤ n := by omega
    have h1 := ptsToUninit_add (addr := pEnd + 1#64) (m := n - 6) (n := 5) (by omega)
    rw [show (n - 6) + 5 = n - 1 by omega] at h1
    have h2 := ptsToUninit_add (addr := slotEnd - 5#64) (m := 1) (n := 4) (by decide)
    have ha5 : (pEnd + 1#64) + BitVec.ofNat 64 (n - 6) = slotEnd - 5#64 := by
      rw [← hend, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hsum : 1 + (n - 6) + 5 = n := by omega
      have hbv : BitVec.ofNat 64 (1 + (n - 6)) + 5#64 = BitVec.ofNat 64 n := by
        rw [← BitVec.ofNat_add, hsum]
      rw [← hbv, ← BitVec.add_assoc, BitVec.add_sub_cancel]
    have ha4 : (slotEnd - 5#64) + 1#64 = slotEnd - 4#64 := by bv_omega
    rw [h1, ha5, h2, ha4]

private theorem aa_activeSlotPrefixSep_split_base (slot : BitVec 64)
    (idx remSlack baseOff off0 : Nat) :
    let ptr0 := slot + BitVec.ofNat 64 (16 * off0)
    ∃ (oldB3 : BitVec 8) (oldOff16 : BitVec 16),
      activeSlotPrefixSep slot idx remSlack baseOff off0 =
        (ptsToU8 (slot - 4#64) .full 0#8 ∗
         ptsToU8 (slot - 3#64) .full oldB3 ∗
         ptsToU16 (slot - 2#64) .full oldOff16 ∗
         (if off0 == 0 then emp
          else ptsToUninit slot (16 * off0 - 4) ∗
               ptsTo (ptr0 - 4#64) .full (Pure.ibHeaderBytes idx remSlack (baseOff + off0)))) := by
  intro ptr0
  unfold activeSlotPrefixSep
  by_cases ho0 : off0 = 0
  · subst ho0
    simp only [beq_self_eq_true, ↓reduceIte, sepConj_emp]
    refine ⟨Pure.ibHdrByte idx remSlack, BitVec.ofNat 16 (baseOff + 0), ?_⟩
    simpa [ptsToU16] using ibHeaderBytes_split_b3 slot idx remSlack (baseOff + 0)
  · simp only [beq_false_of_ne ho0, Bool.false_eq_true, ↓reduceIte]
    refine ⟨0xe0#8, BitVec.ofNat 16 off0, ?_⟩
    have h1 := ptsTo_append (addr := slot - 4#64) (dq := .full) (bs1 := [0#8]) (bs2 := [0xe0#8] ++ leBytes16 (BitVec.ofNat 16 off0)) (by simp)
    have h2 := ptsTo_append (addr := slot - 3#64) (dq := .full) (bs1 := [0xe0#8]) (bs2 := leBytes16 (BitVec.ofNat 16 off0)) (by simp)
    have ha1 : (slot - 4#64) + 1#64 = slot - 3#64 := by bv_omega
    have ha2 : (slot - 3#64) + 1#64 = slot - 2#64 := by bv_omega
    dsimp only [ptsToU8, ptsToU16, ptr0]
    rw [show [0#8, 0xe0#8] ++ leBytes16 (BitVec.ofNat 16 off0) =
        [0#8] ++ ([0xe0#8] ++ leBytes16 (BitVec.ofNat 16 off0)) from rfl]
    rw [h1]; simp only [List.length_singleton, ha1, h2, ha2, sepConj_assoc]

private theorem aa_ofNat8_eq_ibHdrByte0 {idx : Nat} (hidx : idx < 32) :
    BitVec.ofNat 8 idx = Pure.ibHdrByte idx 0 := by
  have hfin : ∀ a : Fin 32, BitVec.ofNat 8 a.val = Pure.ibHdrByte a.val 0 := by decide
  exact hfin ⟨idx, hidx⟩

private theorem aa_idx1_sxtw {idx : Nat} (hidx : idx < 32) :
    BitVec.sshiftRight
      ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx) + 1#32)) <<< 32) 32 =
    BitVec.ofNat 64 (idx + 1) := by
  have hfin : ∀ a : Fin 32,
      BitVec.sshiftRight
        ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 a.val) + 1#32)) <<< 32) 32 =
      BitVec.ofNat 64 (a.val + 1) := by decide
  exact hfin ⟨idx, hidx⟩

private theorem aa_ibHdrByte_and31_w32 {idx remSlack : Nat} (hidx : idx < 32) :
    BitVec.zeroExtend 32 (Pure.ibHdrByte idx remSlack) &&& 31#32 = BitVec.ofNat 32 idx := by
  have h := Pure.ibHdrByte_idx (remSlack := remSlack) hidx
  apply BitVec.eq_of_toNat_eq
  change ((Pure.ibHdrByte idx remSlack).toNat &&& 31) = idx % 2 ^ 32
  have h8 : ((Pure.ibHdrByte idx remSlack).toNat &&& 31) = idx := h
  rw [h8, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32)]

private theorem aa_ibHdrByte_and31_zext {idx remSlack : Nat} (hidx : idx < 32) :
    BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (Pure.ibHdrByte idx remSlack) &&& 31#32) =
    BitVec.ofNat 64 idx := by
  rw [aa_ibHdrByte_and31_w32 hidx]; apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]

private theorem aa_ibHdrByte_sub60_tr8 {idx remSlack : Nat} (hidx : idx < 32) (h5 : 5 ≤ remSlack) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (((BitVec.zeroExtend 32 (Pure.ibHdrByte idx remSlack) &&& 31#32) - 0x60#32) &&& 0xff#32)) =
    Pure.ibHdrByte idx remSlack := by
  rw [aa_ibHdrByte_and31_w32 hidx, ← ibHdrByte_ge5_tr8 hidx h5]
  have hfin : ∀ a : Fin 32,
      BitVec.truncate 8 (BitVec.zeroExtend 64 (((BitVec.ofNat 32 a.val) - 0x60#32) &&& 0xff#32)) =
      BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 a.val) - BitVec.truncate 32 96#64) &&&
          1095216660735#64))) := by
    decide
  exact hfin ⟨idx, hidx⟩

private theorem aa_ibHdrByte_addShl5_tr8 {idx remSlack : Nat}
    (hidx : idx < 32) (hpos : 1 ≤ remSlack) (hle4 : remSlack ≤ 4) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (((BitVec.zeroExtend 32 (Pure.ibHdrByte idx remSlack) &&& 31#32) +
          (BitVec.truncate 32 (BitVec.ofNat 64 remSlack) <<< 5)) &&& 0xff#32)) =
    Pure.ibHdrByte idx remSlack := by
  rw [aa_ibHdrByte_and31_w32 hidx, ← ibHdrByte_le4_tr8 hidx hpos hle4]
  have hfin : ∀ (a : Fin 32) (r : Fin 5),
      BitVec.truncate 8
        (BitVec.zeroExtend 64
          (((BitVec.ofNat 32 a.val) + (BitVec.truncate 32 (BitVec.ofNat 64 r.val) <<< 5)) &&& 0xff#32)) =
      BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 a.val) +
          (BitVec.truncate 32 (BitVec.ofNat 64 r.val) <<< 5)) &&& 1095216660735#64))) := by
    decide
  exact hfin ⟨idx, hidx⟩ ⟨remSlack, by omega⟩

private theorem aa_ibHdrByte_sub60_tr8_any {idx remSlack0 remSlackNew : Nat}
    (hidx : idx < 32) (h5 : 5 ≤ remSlackNew) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (((BitVec.zeroExtend 32 (Pure.ibHdrByte idx remSlack0) &&& 31#32) - 0x60#32) &&& 0xff#32)) =
    Pure.ibHdrByte idx remSlackNew := by
  rw [aa_ibHdrByte_and31_w32 hidx, ← aa_ibHdrByte_and31_w32 (remSlack := remSlackNew) hidx]
  exact aa_ibHdrByte_sub60_tr8 hidx h5

private theorem aa_ibHdrByte_addShl5_tr8_any {idx remSlack0 remSlackNew : Nat}
    (hidx : idx < 32) (hpos : 1 ≤ remSlackNew) (hle4 : remSlackNew ≤ 4) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (((BitVec.zeroExtend 32 (Pure.ibHdrByte idx remSlack0) &&& 31#32) +
          (BitVec.truncate 32 (BitVec.ofNat 64 remSlackNew) <<< 5)) &&& 0xff#32)) =
    Pure.ibHdrByte idx remSlackNew := by
  rw [aa_ibHdrByte_and31_w32 hidx, ← aa_ibHdrByte_and31_w32 (remSlack := remSlackNew) hidx]
  exact aa_ibHdrByte_addShl5_tr8 hidx hpos hle4

private theorem aa_groupAddr_of_offset16 {g : Pure.GroupDesc} {idx off : Nat} {ptr : BitVec 64}
    (hptr : ptr = g.slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hoff_lt : idx * (g.stride / 16) + off < 2 ^ 16)
    (hstr_mod16 : g.stride % 16 = 0) :
    let offset16 := idx * (g.stride / 16) + off
    ptr + (0xfffffffffffffff0#64 -
      BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 offset16) <<< 4)) = g.groupAddr := by
  intro offset16
  have hsext : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 offset16) <<< 4) =
      BitVec.ofNat 64 (16 * offset16) := by
    have htr : BitVec.truncate 32 (BitVec.ofNat 64 offset16) <<< 4 =
        BitVec.ofNat 32 (16 * offset16) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, BitVec.truncate,
        Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 32), Nat.shiftLeft_eq]
      omega
    rw [htr]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
    have hmsb : (BitVec.ofNat 32 (16 * offset16)).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 32)]; omega
    simp [hmsb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 64)]
  rw [hsext, hptr]; unfold Pure.GroupDesc.slotAddr
  have h16 : 16 * offset16 = idx * g.stride + 16 * off := by
    dsimp only [offset16]; rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 16 idx, Nat.mul_assoc,
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hstr_mod16)]
  rw [h16]
  have hsum : BitVec.ofNat 64 (16 + idx * g.stride) + BitVec.ofNat 64 (16 * off) =
      16#64 + BitVec.ofNat 64 (idx * g.stride + 16 * off) := by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega
  rw [BitVec.add_assoc g.groupAddr, hsum, BitVec.add_assoc g.groupAddr]
  have hcancel : (16#64 + BitVec.ofNat 64 (idx * g.stride + 16 * off)) +
      (0xfffffffffffffff0#64 - BitVec.ofNat 64 (idx * g.stride + 16 * off)) = 0#64 := by bv_omega
  rw [hcancel, BitVec.add_zero]

private theorem aa_split5_join (slotEnd : BitVec 64) (v : BitVec 32) :
    (ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU32 (slotEnd - 4#64) .full v) =
    ptsTo (slotEnd - 5#64) .full ([0#8] ++ leBytes32 v) := by
  dsimp only [ptsToU8, ptsToU32]
  rw [show slotEnd - 4#64 = (slotEnd - 5#64) + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length from
    (sub5_add1_eq_sub4 slotEnd).symm]
  exact (ptsTo_append (by simp)).symm

/-! ## 2. V4 Block-Chain Proofs for `alignedAlloc_l2` -/

/-- Steps blocks `32 -> {35 | 33 -> {36 | 34} -> 35} -> 9` (the `adj == 0` path of `aligned_alloc`). -/
private theorem aligned_alloc_wp_slack_adj0 {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {F : SepProp}
    {slot ptr0 slotEnd : BitVec 64}
    {idx req req' off0 baseOff remSlack0 remSlackNew : Nat}
    (hidx_lt32 : idx < 32) (hreq_le : req ≤ req') (hreq'_64 : req' ≤ 2 ^ 64)
    (hremNew_lt : remSlackNew < 2 ^ 31)
    (hremNew_eq : remSlackNew = (req' - req) + remSlack0)
    (hptr0 : ptr0 = slot + BitVec.ofNat 64 (16 * off0))
    (hpEnd0_add : ptr0 + BitVec.ofNat 64 req' + BitVec.ofNat 64 remSlack0 = slotEnd)
    (hpEndNew_add : ptr0 + BitVec.ofNat 64 req + BitVec.ofNat 64 remSlackNew = slotEnd)
    (hret : (|==> (activeSlotPrefixSep slot idx remSlackNew baseOff off0 ∗
        ptsToUninit ptr0 req ∗
        activeSlotSuffixSep (ptr0 + BitVec.ofNat 64 req) slotEnd remSlackNew ∗ F)) ⊢
      post [.int .w64 ptr0]) :
    (activeSlotPrefixSep slot idx remSlack0 baseOff off0 ∗
      ptsToUninit ptr0 req' ∗
      activeSlotSuffixSep (ptr0 + BitVec.ofNat 64 req') slotEnd remSlack0 ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab post tailPost (fun out _ => onExit out)
      32 [.int .w64 ptr0, .int .w64 (BitVec.ofNat 64 idx), .int .w64 (BitVec.ofNat 64 req),
          .int .w64 slotEnd] := by
  let pEnd0 := ptr0 + BitVec.ofNat 64 req'
  let pEndNew := ptr0 + BitVec.ofNat 64 req
  let offset16 := baseOff + off0
  have hpEndNew_eq_sub : slotEnd - BitVec.ofNat 64 remSlackNew = pEndNew := by
    rw [← hpEndNew_add, BitVec.add_sub_cancel]
  have hse_sub_ptr0 : slotEnd - ptr0 = BitVec.ofNat 64 (req + remSlackNew) := by
    rw [← hpEndNew_add, BitVec.add_assoc, ← BitVec.ofNat_add, add_sub_cancel_left64]
  have hpEndNew_to_pEnd0 : pEndNew + BitVec.ofNat 64 (req' - req) = pEnd0 := by
    dsimp only [pEndNew, pEnd0]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have htr_sum : BitVec.truncate 32 (BitVec.ofNat 64 (req + remSlackNew)) =
      BitVec.truncate 32 (BitVec.ofNat 64 req) + BitVec.ofNat 32 remSlackNew := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.toNat_add, Nat.add_mod]
  have hsub_w20 : BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.ofNat 64 (req + remSlackNew)) - BitVec.truncate 32 (BitVec.ofNat 64 req)) =
      BitVec.ofNat 64 remSlackNew := by
    have hdiff : BitVec.truncate 32 (BitVec.ofNat 64 (req + remSlackNew)) -
        BitVec.truncate 32 (BitVec.ofNat 64 req) = BitVec.ofNat 32 remSlackNew := by
      rw [htr_sum, BitVec.add_comm, BitVec.add_sub_cancel]
    rw [hdiff]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : remSlackNew < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : remSlackNew < 2 ^ 64)]
  have htr_nr : BitVec.truncate 32 (BitVec.ofNat 64 remSlackNew) = BitVec.ofNat 32 remSlackNew := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  have hpref0 : activeSlotPrefixSep slot idx remSlack0 baseOff off0 =
      (ptsToU8 (ptr0 - 4#64) .full 0#8 ∗ ptsToU8 (ptr0 - 3#64) .full (Pure.ibHdrByte idx remSlack0) ∗
       ptsTo (ptr0 - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
       activeSlotOuterPrefixSep slot off0) := by
    have hexp := activeSlotPrefixSep_expose_ibHdr slot idx remSlack0 baseOff off0
    dsimp only at hexp; rw [← hptr0] at hexp
    rw [hexp, ibHeaderBytes_split_b3 ptr0 idx remSlack0 offset16, sepConj_assoc, sepConj_assoc]
  have hprefNew : activeSlotPrefixSep slot idx remSlackNew baseOff off0 =
      (ptsToU8 (ptr0 - 4#64) .full 0#8 ∗ ptsToU8 (ptr0 - 3#64) .full (Pure.ibHdrByte idx remSlackNew) ∗
       ptsTo (ptr0 - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
       activeSlotOuterPrefixSep slot off0) := by
    have hexp := activeSlotPrefixSep_expose_ibHdr slot idx remSlackNew baseOff off0
    dsimp only at hexp; rw [← hptr0] at hexp
    rw [hexp, ibHeaderBytes_split_b3 ptr0 idx remSlackNew offset16, sepConj_assoc, sepConj_assoc]
  let F32 : SepProp :=
    ptsToU8 (ptr0 - 4#64) .full 0#8 ∗
    ptsTo (ptr0 - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
    activeSlotOuterPrefixSep slot off0 ∗ ptsToUninit ptr0 req ∗ F
  have hjoin35 : ∀ b3Val : BitVec 64,
      BitVec.truncate 8 b3Val = Pure.ibHdrByte idx remSlackNew →
      (ptsToU8 (ptr0 - 3#64) .full (Pure.ibHdrByte idx remSlack0) ∗
        activeSlotSuffixSep pEndNew slotEnd remSlackNew ∗ F32) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab post tailPost (fun out _ => onExit out)
        35 [.int .w64 ptr0, .int .w64 b3Val] := by
    intro b3Val hb3
    wp_erased_enter_l2
    wp_erased_pure
    refine wpOps_store_u8_erased (addr := ptr0 - 3#64) (newV := Pure.ibHdrByte idx remSlackNew)
      (by exact add_neg3_eq_sub3 ptr0)
      (by change Val.int .w8 _ = _; rw [hb3]) ?_
    wp_erased_term
    wp_erased_enter_l2
    wp_erased_term
    refine Entails.trans ?_ hret
    refine Entails.trans ?_ (bupd_intro _)
    rw [hprefNew]; dsimp only [pEndNew, F32]; sep_frame
  rw [hpref0, aa_ptsToUninit_split2 hreq_le hreq'_64]
  refine Entails.trans (show _ ⊢ ptsToU8 (ptr0 - 3#64) .full (Pure.ibHdrByte idx remSlack0) ∗
      ptsToUninit pEndNew (req' - req) ∗ activeSlotSuffixSep pEnd0 slotEnd remSlack0 ∗ F32 by
    dsimp only [F32, pEndNew, pEnd0]; sep_frame) ?_
  -- Block 32 (`remSlackNew == 0`)
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  rw [hse_sub_ptr0]
  by_cases hr0 : remSlackNew = 0
  · have hbeq : (BitVec.truncate 32 (BitVec.ofNat 64 (req + remSlackNew)) ==
        BitVec.truncate 32 (BitVec.ofNat 64 req)) = true := by rw [hr0, Nat.add_zero]; exact beq_self_eq_true _
    rw [hbeq]; simp only [↓reduceIte]
    have hrem0_0 : remSlack0 = 0 := by omega
    have hdiff0 : req' - req = 0 := by omega
    have hsuf0 : activeSlotSuffixSep pEnd0 slotEnd remSlack0 = emp := by
      rw [hrem0_0]; unfold activeSlotSuffixSep; simp
    have hsufNew0 : activeSlotSuffixSep pEndNew slotEnd remSlackNew = emp := by
      rw [hr0]; unfold activeSlotSuffixSep; simp
    have hu0 : ptsToUninit pEndNew (req' - req) = emp := by
      rw [hdiff0]; exact ptsToUninit_zero _
    refine Entails.trans (by rw [hsuf0, hsufNew0, hu0]; sep_frame)
      (hjoin35 (BitVec.ofNat 64 idx) (by rw [hr0]; exact ibHdrByte_zero_tr8 hidx_lt32))
  · have hnr_pos : 1 ≤ remSlackNew := by omega
    have hbeq : (BitVec.truncate 32 (BitVec.ofNat 64 (req + remSlackNew)) ==
        BitVec.truncate 32 (BitVec.ofNat 64 req)) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      rw [htr_sum] at heq
      have h0 : BitVec.ofNat 32 remSlackNew = 0#32 := by
        have hs := congrArg (fun v => v - BitVec.truncate 32 (BitVec.ofNat 64 req)) heq
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.sub_self] at hs; exact hs
      have htn := congrArg BitVec.toNat h0
      simp [Nat.mod_eq_of_lt (by omega : remSlackNew < 2 ^ 32)] at htn; omega
    rw [hbeq, hsub_w20]; simp only [Bool.false_eq_true, ↓reduceIte]
    have haddr_strb : slotEnd +
        BitVec.signExtend 64 (0#32 - BitVec.truncate 32 (BitVec.ofNat 64 remSlackNew)) = pEndNew := by
      rw [htr_nr, neg32_sxtw_add hnr_pos hremNew_lt, hpEndNew_eq_sub]
    -- Block 33 (`strb wzr, [slotEnd, -remSlackNew]`)
    wp_erased_enter_l2
    wp_erased_pure
    let R33 : SepProp := ptsToU8 (ptr0 - 3#64) .full (Pure.ibHdrByte idx remSlack0) ∗ F32
    have hbupd33 :
        (ptsToU8 (ptr0 - 3#64) .full (Pure.ibHdrByte idx remSlack0) ∗
         ptsToUninit pEndNew (req' - req) ∗ activeSlotSuffixSep pEnd0 slotEnd remSlack0 ∗ F32) ⊢
        |==> (ptsToUninit pEndNew 1 ∗ (ptsToUninit (pEndNew + 1#64) (remSlackNew - 1) ∗ R33)) := by
      have hdowng := aa_suffix_bupd_uninit (pEndNew := pEndNew) (pEndOld := pEnd0) (slotEnd := slotEnd)
        (extra := req' - req) (remSlack0 := remSlack0) (remSlackNew := remSlackNew)
        hpEndNew_to_pEnd0 hpEnd0_add hremNew_eq (by omega)
      have hsp1 := aa_uninit_split_pos (pEnd := pEndNew) hnr_pos (by omega)
      refine Entails.trans (show _ ⊢
          (ptsToUninit pEndNew (req' - req) ∗ activeSlotSuffixSep pEnd0 slotEnd remSlack0) ∗ R33 by
        dsimp only [R33]; sep_frame) ?_
      refine Entails.trans (sepConj_mono_left _ hdowng) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
      rw [hsp1]; sep_frame
    refine ProofLib.V4.Tactics.wpOps_store_bupd_erased (A := arm64V4Arch) (a := pEndNew) ?_ hbupd33 ?_
    · exact haddr_strb
    change (ptsToU8 pEndNew .full 0#8 ∗ ptsToUninit (pEndNew + 1#64) (remSlackNew - 1) ∗ R33) ⊢ _
    wp_erased_pure; wp_erased_term
    by_cases hnr4 : remSlackNew ≤ 4
    · have hsle : BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 remSlackNew)) 4#32 = true := by
        rw [htr_nr, BitVec.sle_eq_decide, decide_eq_true_iff, BitVec.toInt_eq_toNat_cond]
        simp [Nat.mod_eq_of_lt (by omega : remSlackNew < 2 ^ 32), show 2 * remSlackNew < 2 ^ 32 by omega]; omega
      rw [hsle]; simp only [↓reduceIte]
      have hsuf_eq : activeSlotSuffixSep pEndNew slotEnd remSlackNew =
          (ptsToU8 pEndNew .full 0#8 ∗ ptsToUninit (pEndNew + 1#64) (remSlackNew - 1)) := by
        unfold activeSlotSuffixSep ptsToU8; simp [beq_false_of_ne hr0, hnr4]
      -- Block 36 (`1 ≤ remSlackNew ≤ 4`)
      wp_erased_enter_l2
      wp_erased_pure
      refine Entails.trans (show _ ⊢ ptsToU8 (ptr0 - 3#64) .full (Pure.ibHdrByte idx remSlack0) ∗
          (ptsToU8 pEndNew .full 0#8 ∗ ptsToUninit (pEndNew + 1#64) (remSlackNew - 1) ∗ F32) by
        dsimp only [R33]; sep_frame)
        (wpOps_load_u8_erased (addr := ptr0 - 3#64) (by exact add_neg3_eq_sub3 ptr0) ?_)
      wp_erased_pure; wp_erased_term
      refine Entails.trans (by rw [hsuf_eq]; sep_frame)
        (hjoin35 _ (aa_ibHdrByte_addShl5_tr8_any hidx_lt32 hnr_pos hnr4))
    · have hnr5_ge : 5 ≤ remSlackNew := by omega
      have hnot_sle : BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 remSlackNew)) 4#32 = false := by
        rw [htr_nr, BitVec.sle_eq_decide, decide_eq_false_iff_not, BitVec.toInt_eq_toNat_cond]
        simp [Nat.mod_eq_of_lt (by omega : remSlackNew < 2 ^ 32), show 2 * remSlackNew < 2 ^ 32 by omega]; omega
      rw [hnot_sle]; simp only [Bool.false_eq_true, ↓reduceIte]
      -- Block 34 (`remSlackNew ≥ 5`)
      wp_erased_enter_l2
      wp_erased_pure
      by_cases hnr_eq5 : remSlackNew = 5
      · have hp5 : pEndNew = slotEnd - 5#64 := by rw [← hpEndNew_eq_sub, hnr_eq5]
        have ha4 : pEndNew + 1#64 = slotEnd - 4#64 := by rw [hp5]; exact sub5_add1_eq_sub4 slotEnd
        have hsuf5 : activeSlotSuffixSep pEndNew slotEnd remSlackNew =
            (ptsToU8 (slotEnd - 5#64) .full 0#8 ∗
             ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 remSlackNew)) := by
          rw [aa_split5_join, hnr_eq5]; unfold activeSlotSuffixSep; simp
        rw [show pEndNew + 1#64 = slotEnd - 4#64 from ha4, hp5, show remSlackNew - 1 = 4 by omega]
        refine wpOps_store_u8_erased (addr := slotEnd - 5#64) (newV := 0#8)
          (by exact add_neg5_eq_sub5 slotEnd) rfl ?_
        wp_erased_pure
        refine Entails.trans (show _ ⊢ ptsToUninit (slotEnd - 4#64) 4 ∗
            (ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ R33) by sep_frame)
          (wpOps_store_uninit_u32_erased (addr := slotEnd - 4#64) (newV := BitVec.ofNat 32 remSlackNew)
            (by exact add_neg4_eq_sub4 slotEnd)
            (by change Val.int .w32 _ = _; rw [htr_nr]) ?_)
        wp_erased_pure
        refine Entails.trans (show _ ⊢ ptsToU8 (ptr0 - 3#64) .full (Pure.ibHdrByte idx remSlack0) ∗
            (ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 remSlackNew) ∗
             ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ F32) by dsimp only [R33]; sep_frame)
          (wpOps_load_u8_erased (addr := ptr0 - 3#64) (by exact add_neg3_eq_sub3 ptr0) ?_)
        wp_erased_pure; wp_erased_term
        refine Entails.trans (by rw [hsuf5]; sep_frame)
          (hjoin35 _ (aa_ibHdrByte_sub60_tr8_any hidx_lt32 hnr5_ge))
      · have hsp6 : ptsToUninit (pEndNew + 1#64) (remSlackNew - 1) =
            (ptsToUninit (pEndNew + 1#64) (remSlackNew - 6) ∗
             ptsToUninit (slotEnd - 5#64) 1 ∗ ptsToUninit (slotEnd - 4#64) 4) := by
          rcases aa_uninit_split_ge5 hnr5_ge (by omega) hpEndNew_add with h | ⟨h5, _, _⟩
          · exact h
          · exact False.elim (hnr_eq5 h5)
        have hsuf6 : activeSlotSuffixSep pEndNew slotEnd remSlackNew =
            (ptsToU8 pEndNew .full 0#8 ∗ ptsToUninit (pEndNew + 1#64) (remSlackNew - 6) ∗
             ptsToU8 (slotEnd - 5#64) .full 0#8 ∗
             ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 remSlackNew)) := by
          rw [aa_split5_join]; unfold activeSlotSuffixSep ptsToU8
          simp [beq_false_of_ne hr0, hnr4, beq_false_of_ne hnr_eq5]
        rw [hsp6]
        refine Entails.trans (show _ ⊢ ptsToUninit (slotEnd - 5#64) 1 ∗
            (ptsToU8 pEndNew .full 0#8 ∗ ptsToUninit (pEndNew + 1#64) (remSlackNew - 6) ∗
             ptsToUninit (slotEnd - 4#64) 4 ∗ R33) by sep_frame)
          (wpOps_store_uninit_u8_erased (addr := slotEnd - 5#64) (newV := 0#8)
            (by exact add_neg5_eq_sub5 slotEnd) rfl ?_)
        wp_erased_pure
        refine Entails.trans (show _ ⊢ ptsToUninit (slotEnd - 4#64) 4 ∗
            (ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU8 pEndNew .full 0#8 ∗
             ptsToUninit (pEndNew + 1#64) (remSlackNew - 6) ∗ R33) by sep_frame)
          (wpOps_store_uninit_u32_erased (addr := slotEnd - 4#64) (newV := BitVec.ofNat 32 remSlackNew)
            (by exact add_neg4_eq_sub4 slotEnd)
            (by change Val.int .w32 _ = _; rw [htr_nr]) ?_)
        wp_erased_pure
        refine Entails.trans (show _ ⊢ ptsToU8 (ptr0 - 3#64) .full (Pure.ibHdrByte idx remSlack0) ∗
            (ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 remSlackNew) ∗
             ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU8 pEndNew .full 0#8 ∗
             ptsToUninit (pEndNew + 1#64) (remSlackNew - 6) ∗ F32) by dsimp only [R33]; sep_frame)
          (wpOps_load_u8_erased (addr := ptr0 - 3#64) (by exact add_neg3_eq_sub3 ptr0) ?_)
        wp_erased_pure; wp_erased_term
        refine Entails.trans (by rw [hsuf6]; sep_frame)
          (hjoin35 _ (aa_ibHdrByte_sub60_tr8_any hidx_lt32 hnr5_ge))

/-- Steps Block `29 -> 9` (the `adj != 0` join point: stores `[pNew - 3]`, `[slot - 3] := 0xe0`,
    `[slot - 2] := offNew`, advances `activeSlotPrefixSep`, and returns `pNew`). -/
private theorem aligned_alloc_wp_blk29 {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {F : SepProp}
    {groupAddr slot ptr0 pNew slotEnd b3Val : BitVec 64}
    {oldB3 : BitVec 8} {oldOff16 : BitVec 16}
    {idx stride req baseOff off0 d remSlack0 remSlackNew : Nat}
    (hidx_lt32 : idx < 32) (hd_pos : 1 ≤ d) (hoffNew_64 : 16 * (off0 + d) < 2 ^ 64)
    (hslot_eq : slot = groupAddr + BitVec.ofNat 64 (16 + idx * stride))
    (hptr0 : ptr0 = slot + BitVec.ofNat 64 (16 * off0))
    (hpNew : pNew = ptr0 + BitVec.ofNat 64 (16 * d))
    (hb3 : BitVec.truncate 8 b3Val = Pure.ibHdrByte idx remSlackNew)
    (hret : (|==> (activeSlotPrefixSep slot idx remSlackNew baseOff (off0 + d) ∗
        ptsToUninit pNew req ∗
        activeSlotSuffixSep (pNew + BitVec.ofNat 64 req) slotEnd remSlackNew ∗ F)) ⊢
      post [.int .w64 pNew]) :
    let prefixTail : SepProp :=
      if (off0 == 0) = true then emp
      else ptsToUninit slot (16 * off0 - 4) ∗
           ptsTo (ptr0 - 4#64) .full (Pure.ibHeaderBytes idx remSlack0 (baseOff + off0))
    (ptsToU8 (pNew - 3#64) .full (Pure.ibHdrByte idx 0) ∗
     ptsToU8 (pNew - 4#64) .full 0#8 ∗
     ptsToU16 (pNew - 2#64) .full (BitVec.ofNat 16 (baseOff + (off0 + d))) ∗
     ptsToU8 (slot - 4#64) .full 0#8 ∗
     ptsToU8 (slot - 3#64) .full oldB3 ∗
     ptsToU16 (slot - 2#64) .full oldOff16 ∗
     prefixTail ∗ ptsToUninit ptr0 (16 * d - 4) ∗
     ptsToUninit pNew req ∗
     activeSlotSuffixSep (pNew + BitVec.ofNat 64 req) slotEnd remSlackNew ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab post tailPost (fun out _ => onExit out)
      29 [.int .w64 pNew, .int .w64 (BitVec.ofNat 64 idx), .int .w64 (BitVec.ofNat 64 stride),
          .int .w64 (groupAddr + 16#64), .int .w64 b3Val] := by
  intro prefixTail
  have hslot_madd : (groupAddr + 16#64) +
      (BitVec.ofNat 64 idx &&& 0xff#64) * BitVec.ofNat 64 stride = slot := by
    have hand255 : BitVec.ofNat 64 idx &&& 0xff#64 = BitVec.ofNat 64 idx := by
      apply BitVec.eq_of_toNat_eq
      change (idx % 2 ^ 64 &&& (2 ^ 8 - 1)) = idx % 2 ^ 64
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : idx < 2 ^ 8)]
    rw [hand255, ← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add, hslot_eq]
  have hpNew_slot : pNew = slot + BitVec.ofNat 64 (16 * (off0 + d)) := by
    rw [hpNew, hptr0, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hoffNew_lsr : (pNew - slot) >>> 4 = BitVec.ofNat 64 (off0 + d) := by
    rw [hpNew_slot, add_sub_cancel_left64]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : 16 * (off0 + d) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : off0 + d < 2 ^ 64)]
  let F29a : SepProp :=
    ptsToU8 (pNew - 4#64) .full 0#8 ∗
    ptsToU16 (pNew - 2#64) .full (BitVec.ofNat 16 (baseOff + (off0 + d))) ∗
    ptsToU8 (slot - 4#64) .full 0#8
  let F29b : SepProp :=
    prefixTail ∗ ptsToUninit ptr0 (16 * d - 4) ∗
    ptsToUninit pNew req ∗
    activeSlotSuffixSep (pNew + BitVec.ofNat 64 req) slotEnd remSlackNew ∗ F
  refine Entails.trans (show _ ⊢ ptsToU8 (pNew - 3#64) .full (Pure.ibHdrByte idx 0) ∗
      ptsToU8 (slot - 3#64) .full oldB3 ∗ ptsToU16 (slot - 2#64) .full oldOff16 ∗ F29a ∗ F29b by
    dsimp only [F29a, F29b]; sep_frame) ?_
  wp_erased_enter_l2
  wp_erased_pure
  refine wpOps_store_u8_erased (addr := pNew - 3#64) (newV := Pure.ibHdrByte idx remSlackNew)
    (by exact add_neg3_eq_sub3 pNew)
    (by change Val.int .w8 _ = _; rw [hb3]) ?_
  wp_erased_pure
  refine Entails.trans (show _ ⊢ ptsToU8 (slot - 3#64) .full oldB3 ∗
      (ptsToU8 (pNew - 3#64) .full (Pure.ibHdrByte idx remSlackNew) ∗
       ptsToU16 (slot - 2#64) .full oldOff16 ∗ F29a ∗ F29b) by sep_frame)
    (wpOps_store_u8_erased (addr := slot - 3#64) (newV := 0xe0#8)
      (by change ((groupAddr + 16#64) + _ * _) + _ = _
          rw [hslot_madd, add_neg3_eq_sub3])
      rfl ?_)
  wp_erased_pure
  refine Entails.trans (show _ ⊢ ptsToU16 (slot - 2#64) .full oldOff16 ∗
      (ptsToU8 (slot - 3#64) .full 0xe0#8 ∗
       ptsToU8 (pNew - 3#64) .full (Pure.ibHdrByte idx remSlackNew) ∗ F29a ∗ F29b) by sep_frame)
    (wpOps_store_u16_erased (addr := slot - 2#64) (newV := BitVec.ofNat 16 (off0 + d))
      (by change ((groupAddr + 16#64) + _ * _) + _ = _
          rw [hslot_madd, add_neg2_eq_sub2])
      (by change Val.int .w16 _ = _
          rw [hslot_madd, hoffNew_lsr]
          congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]) ?_)
  wp_erased_term
  wp_erased_enter_l2
  wp_erased_term
  refine Entails.trans ?_ hret
  have hadv := aa_prefix_advance_bupd (slot := slot) (ptr0 := ptr0) (pNew := pNew)
    (idx := idx) (remSlack0 := remSlack0) (remSlackNew := remSlackNew)
    (baseOff := baseOff) (off0 := off0) (d := d)
    hd_pos hptr0 hpNew (by omega)
  have hibNew : ptsTo (pNew - 4#64) .full (Pure.ibHeaderBytes idx remSlackNew (baseOff + (off0 + d))) =
      (ptsToU8 (pNew - 4#64) .full 0#8 ∗ ptsToU8 (pNew - 3#64) .full (Pure.ibHdrByte idx remSlackNew) ∗
       ptsToU16 (pNew - 2#64) .full (BitVec.ofNat 16 (baseOff + (off0 + d)))) := by
    simpa [ptsToU16] using ibHeaderBytes_split_b3 pNew idx remSlackNew (baseOff + (off0 + d))
  have h1 : (ptsToU16 (slot - 2#64) .full (BitVec.ofNat 16 (off0 + d)) ∗
      ptsToU8 (slot - 3#64) .full 0xe0#8 ∗
      ptsToU8 (pNew - 3#64) .full (Pure.ibHdrByte idx remSlackNew) ∗ F29a) =
      (ptsToU8 (slot - 4#64) .full 0#8 ∗ ptsToU8 (slot - 3#64) .full 0xe0#8 ∗
       ptsToU16 (slot - 2#64) .full (BitVec.ofNat 16 (off0 + d)) ∗
       ptsTo (pNew - 4#64) .full (Pure.ibHeaderBytes idx remSlackNew (baseOff + (off0 + d)))) := by
    dsimp only [F29a]; rw [hibNew]; sep_perm
  refine Entails.trans (show _ ⊢
      (ptsToU8 (slot - 4#64) .full 0#8 ∗ ptsToU8 (slot - 3#64) .full 0xe0#8 ∗
       ptsToU16 (slot - 2#64) .full (BitVec.ofNat 16 (off0 + d)) ∗
       prefixTail ∗ ptsToUninit ptr0 (16 * d - 4) ∗
       ptsTo (pNew - 4#64) .full (Pure.ibHeaderBytes idx remSlackNew (baseOff + (off0 + d)))) ∗
      (ptsToUninit pNew req ∗ activeSlotSuffixSep (pNew + BitVec.ofNat 64 req) slotEnd remSlackNew ∗ F) by
    rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc]
    have h1' : ((ptsToU16 (slot - 2#64) .full (BitVec.ofNat 16 (off0 + d)) ∗
        ptsToU8 (slot - 3#64) .full 0xe0#8) ∗
        ptsToU8 (pNew - 3#64) .full (Pure.ibHdrByte idx remSlackNew)) ∗ F29a =
        ptsToU8 (slot - 4#64) .full 0#8 ∗ ptsToU8 (slot - 3#64) .full 0xe0#8 ∗
        ptsToU16 (slot - 2#64) .full (BitVec.ofNat 16 (off0 + d)) ∗
        ptsTo (pNew - 4#64) .full (Pure.ibHeaderBytes idx remSlackNew (baseOff + (off0 + d))) := by
      simpa only [sepConj_assoc] using h1
    rw [h1']; dsimp only [F29b]; sep_frame) ?_
  refine Entails.trans (sepConj_mono_left _ hadv) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  sep_frame

/-- Steps blocks `25 -> 26 -> {29 | 27 -> {38 | 28} -> 29} -> 9` (the `adj != 0` path of `aligned_alloc`). -/
private theorem aligned_alloc_wp_slack_adjPos {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {F : SepProp}
    {groupAddr slot ptr0 adjBv slotEnd : BitVec 64}
    {idx stride req req' off0 baseOff remSlack0 remSlackNew : Nat}
    (hidx_lt32 : idx < 32)
    (hstr_mod16 : stride % 16 = 0)
    (hbaseOff : baseOff = idx * (stride / 16))
    (hadj_m16 : 16 * (adjBv.toNat / 16) = adjBv.toNat)
    (hadj16 : 16 ≤ adjBv.toNat)
    (hfit_req : adjBv.toNat + req ≤ req') (hreq'_64 : req' ≤ 2 ^ 64)
    (hoff16New_le : baseOff + (off0 + adjBv.toNat / 16) ≤ 65535)
    (hoffNew_64 : 16 * (off0 + adjBv.toNat / 16) < 2 ^ 64)
    (hremNew_lt : remSlackNew < 2 ^ 31)
    (hremNew_eq : remSlackNew = (req' - adjBv.toNat - req) + remSlack0)
    (hslot_eq : slot = groupAddr + BitVec.ofNat 64 (16 + idx * stride))
    (hptr0 : ptr0 = slot + BitVec.ofNat 64 (16 * off0))
    (hpEnd0_add : ptr0 + BitVec.ofNat 64 req' + BitVec.ofNat 64 remSlack0 = slotEnd)
    (hpEndNew_add : ptr0 + adjBv + BitVec.ofNat 64 req + BitVec.ofNat 64 remSlackNew = slotEnd)
    (hret : (|==> (activeSlotPrefixSep slot idx remSlackNew baseOff (off0 + adjBv.toNat / 16) ∗
        ptsToUninit (ptr0 + adjBv) req ∗
        activeSlotSuffixSep (ptr0 + adjBv + BitVec.ofNat 64 req) slotEnd remSlackNew ∗ F)) ⊢
      post [.int .w64 (ptr0 + adjBv)]) :
    (activeSlotPrefixSep slot idx remSlack0 baseOff off0 ∗
      ptsToUninit ptr0 req' ∗
      activeSlotSuffixSep (ptr0 + BitVec.ofNat 64 req') slotEnd remSlack0 ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab post tailPost (fun out _ => onExit out)
      25 [.int .w64 ptr0, .int .w64 adjBv, .int .w64 (BitVec.ofNat 64 idx),
          .int .w64 (BitVec.ofNat 64 req), .int .w64 (BitVec.ofNat 64 stride),
          .int .w64 (groupAddr + 16#64), .int .w64 slotEnd] := by
  let adj := adjBv.toNat
  let d := adj / 16
  let pNew := ptr0 + adjBv
  let offNew := off0 + d
  let offset16New := baseOff + offNew
  let pEnd0 := ptr0 + BitVec.ofNat 64 req'
  let pEndNew := pNew + BitVec.ofNat 64 req
  have hadj_bv : adjBv = BitVec.ofNat 64 adj := by apply BitVec.eq_of_toNat_eq; simp [adj]
  have hpNew_d : pNew = ptr0 + BitVec.ofNat 64 (16 * d) := by
    dsimp only [pNew, d]; rw [hadj_m16, ← hadj_bv]
  have hpNew_slot : pNew = slot + BitVec.ofNat 64 (16 * offNew) := by
    rw [hpNew_d, hptr0, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hpEndNew_eq_sub : slotEnd - BitVec.ofNat 64 remSlackNew = pEndNew := by
    rw [← hpEndNew_add, BitVec.add_sub_cancel]
  have hse_sub_pNew : slotEnd - pNew = BitVec.ofNat 64 (req + remSlackNew) := by
    rw [← hpEndNew_add]; dsimp only [pNew]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, add_sub_cancel_left64]
  have hpEndNew_to_pEnd0 : pEndNew + BitVec.ofNat 64 (req' - adj - req) = pEnd0 := by
    dsimp only [pEndNew, pNew, pEnd0]
    rw [hadj_bv, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; omega
  have htr_sum : BitVec.truncate 32 (BitVec.ofNat 64 (req + remSlackNew)) =
      BitVec.truncate 32 (BitVec.ofNat 64 req) + BitVec.ofNat 32 remSlackNew := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.toNat_add, Nat.add_mod]
  have hsub_w20 : BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.ofNat 64 (req + remSlackNew)) - BitVec.truncate 32 (BitVec.ofNat 64 req)) =
      BitVec.ofNat 64 remSlackNew := by
    have hdiff : BitVec.truncate 32 (BitVec.ofNat 64 (req + remSlackNew)) -
        BitVec.truncate 32 (BitVec.ofNat 64 req) = BitVec.ofNat 32 remSlackNew := by
      rw [htr_sum, BitVec.add_comm, BitVec.add_sub_cancel]
    rw [hdiff]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : remSlackNew < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : remSlackNew < 2 ^ 64)]
  have htr_nr : BitVec.truncate 32 (BitVec.ofNat 64 remSlackNew) = BitVec.ofNat 32 remSlackNew := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  obtain ⟨oldB3, oldOff16, hpref_split⟩ :=
    aa_activeSlotPrefixSep_split_base slot idx remSlack0 baseOff off0
  rw [← hptr0] at hpref_split
  let prefixTail : SepProp :=
    if (off0 == 0) = true then emp
    else ptsToUninit slot (16 * off0 - 4) ∗
         ptsTo (ptr0 - 4#64) .full (Pure.ibHeaderBytes idx remSlack0 (baseOff + off0))
  let F26 : SepProp :=
    ptsToU8 (slot - 4#64) .full 0#8 ∗ ptsToU8 (slot - 3#64) .full oldB3 ∗
    ptsToU16 (slot - 2#64) .full oldOff16 ∗
    prefixTail ∗ ptsToUninit ptr0 (16 * d - 4) ∗ ptsToUninit pNew req ∗ F
  have hjoin29 : ∀ b3Val : BitVec 64,
      BitVec.truncate 8 b3Val = Pure.ibHdrByte idx remSlackNew →
      (ptsToU8 (pNew - 3#64) .full (Pure.ibHdrByte idx 0) ∗
       ptsToU8 (pNew - 4#64) .full 0#8 ∗
       ptsToU16 (pNew - 2#64) .full (BitVec.ofNat 16 offset16New) ∗
       activeSlotSuffixSep pEndNew slotEnd remSlackNew ∗ F26) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab post tailPost (fun out _ => onExit out)
        29 [.int .w64 pNew, .int .w64 (BitVec.ofNat 64 idx), .int .w64 (BitVec.ofNat 64 stride),
            .int .w64 (groupAddr + 16#64), .int .w64 b3Val] := by
    intro b3Val hb3
    refine Entails.trans (by dsimp only [F26, prefixTail, pEndNew, offset16New, offNew]; sep_frame)
      (aligned_alloc_wp_blk29 hidx_lt32 (by omega) hoffNew_64 hslot_eq hptr0 hpNew_d hb3 hret)
  rw [hpref_split, aa_ptsToUninit_split4 hadj16 hfit_req hreq'_64,
    show ptr0 + BitVec.ofNat 64 adj = pNew from by dsimp only [pNew]; rw [hadj_bv],
    aa_ptsToUninit4_split pNew, ← hadj_m16]
  have hpNew_sub_grp : (pNew - (groupAddr + 16#64)) >>> 4 = BitVec.ofNat 64 offset16New := by
    have h16 : 16 * offset16New = idx * stride + 16 * offNew := by
      dsimp only [offset16New]; rw [hbaseOff, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 16 idx, Nat.mul_assoc,
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hstr_mod16)]
    have hdiff : pNew - (groupAddr + 16#64) = BitVec.ofNat 64 (16 * offset16New) := by
      rw [hpNew_slot, hslot_eq, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 16 + idx * stride + 16 * offNew = 16 + 16 * offset16New by omega,
        BitVec.ofNat_add, ← BitVec.add_assoc, add_sub_cancel_left64]
    rw [hdiff]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : 16 * offset16New < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : offset16New < 2 ^ 64)]
  -- Block 25
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  rw [show ptr0 + adjBv = pNew from rfl, hpNew_sub_grp]
  have hult_ffff : (0xffff#32).ult (BitVec.truncate 32 (BitVec.ofNat 64 offset16New)) = false := by
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not]
    change ¬((0xffff#32).toNat < (BitVec.truncate 32 (BitVec.ofNat 64 offset16New)).toNat)
    simp [BitVec.truncate, Nat.mod_eq_of_lt (by omega : offset16New < 2 ^ 32)]; omega
  rw [hult_ffff]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- Block 26
  wp_erased_enter_l2
  wp_erased_pure
  refine Entails.trans (show _ ⊢ ptsToUninit (pNew - 4#64) 1 ∗
      (ptsToUninit (pNew - 3#64) 1 ∗ ptsToUninit (pNew - 2#64) 2 ∗
       ptsToUninit pEndNew (req' - adj - req) ∗
       activeSlotSuffixSep pEnd0 slotEnd remSlack0 ∗ F26) by
    dsimp only [F26, prefixTail, pEndNew, pEnd0]; sep_frame)
    (wpOps_store_uninit_u8_erased (addr := pNew - 4#64) (newV := 0#8)
      (by exact add_neg4_eq_sub4 pNew) rfl ?_)
  wp_erased_pure
  refine Entails.trans (show _ ⊢ ptsToUninit (pNew - 2#64) 2 ∗
      (ptsToU8 (pNew - 4#64) .full 0#8 ∗ ptsToUninit (pNew - 3#64) 1 ∗
       ptsToUninit pEndNew (req' - adj - req) ∗
       activeSlotSuffixSep pEnd0 slotEnd remSlack0 ∗ F26) by sep_frame)
    (wpOps_store_uninit_u16_erased (addr := pNew - 2#64) (newV := BitVec.ofNat 16 offset16New)
      (by exact add_neg2_eq_sub2 pNew)
      (by change Val.int .w16 _ = _; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]) ?_)
  wp_erased_pure
  refine Entails.trans (show _ ⊢ ptsToUninit (pNew - 3#64) 1 ∗
      (ptsToU16 (pNew - 2#64) .full (BitVec.ofNat 16 offset16New) ∗
       ptsToU8 (pNew - 4#64) .full 0#8 ∗
       ptsToUninit pEndNew (req' - adj - req) ∗
       activeSlotSuffixSep pEnd0 slotEnd remSlack0 ∗ F26) by sep_frame)
    (wpOps_store_uninit_u8_erased (addr := pNew - 3#64) (newV := Pure.ibHdrByte idx 0)
      (by exact add_neg3_eq_sub3 pNew)
      (by change Val.int .w8 _ = _; congr 1; rw [← aa_ofNat8_eq_ibHdrByte0 hidx_lt32]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]) ?_)
  wp_erased_pure
  wp_erased_term
  rw [hse_sub_pNew]
  by_cases hr0 : remSlackNew = 0
  · have hbeq : (BitVec.truncate 32 (BitVec.ofNat 64 (req + remSlackNew)) ==
        BitVec.truncate 32 (BitVec.ofNat 64 req)) = true := by rw [hr0, Nat.add_zero]; exact beq_self_eq_true _
    rw [hbeq]; simp only [↓reduceIte]
    have hrem0_0 : remSlack0 = 0 := by omega
    have hdiff0 : req' - adj - req = 0 := by omega
    have hsuf0 : activeSlotSuffixSep pEnd0 slotEnd remSlack0 = emp := by
      rw [hrem0_0]; unfold activeSlotSuffixSep; simp
    have hsufNew0 : activeSlotSuffixSep pEndNew slotEnd remSlackNew = emp := by
      rw [hr0]; unfold activeSlotSuffixSep; simp
    have hu0 : ptsToUninit pEndNew (req' - adj - req) = emp := by
      rw [hdiff0]; exact ptsToUninit_zero _
    refine Entails.trans (by rw [hsuf0, hsufNew0, hu0]; sep_frame)
      (hjoin29 _ (by
        rw [hr0, ← aa_ofNat8_eq_ibHdrByte0 hidx_lt32]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate, BitVec.zeroExtend,
          Nat.mod_eq_of_lt (by omega : idx < 2 ^ 8)]))
  · have hnr_pos : 1 ≤ remSlackNew := by omega
    have hbeq : (BitVec.truncate 32 (BitVec.ofNat 64 (req + remSlackNew)) ==
        BitVec.truncate 32 (BitVec.ofNat 64 req)) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      rw [htr_sum] at heq
      have h0 : BitVec.ofNat 32 remSlackNew = 0#32 := by
        have hs := congrArg (fun v => v - BitVec.truncate 32 (BitVec.ofNat 64 req)) heq
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.sub_self] at hs; exact hs
      have htn := congrArg BitVec.toNat h0
      simp [Nat.mod_eq_of_lt (by omega : remSlackNew < 2 ^ 32)] at htn; omega
    rw [hbeq, hsub_w20]; simp only [Bool.false_eq_true, ↓reduceIte]
    have haddr_strb : slotEnd +
        BitVec.signExtend 64 (0#32 - BitVec.truncate 32 (BitVec.ofNat 64 remSlackNew)) = pEndNew := by
      rw [htr_nr, neg32_sxtw_add hnr_pos hremNew_lt, hpEndNew_eq_sub]
    -- Block 27
    wp_erased_enter_l2
    wp_erased_pure
    let R27 : SepProp :=
      ptsToU8 (pNew - 3#64) .full (Pure.ibHdrByte idx 0) ∗
      ptsToU16 (pNew - 2#64) .full (BitVec.ofNat 16 offset16New) ∗
      ptsToU8 (pNew - 4#64) .full 0#8 ∗ F26
    have hbupd27 :
        (ptsToU8 (pNew - 3#64) .full (Pure.ibHdrByte idx 0) ∗
         ptsToU16 (pNew - 2#64) .full (BitVec.ofNat 16 offset16New) ∗
         ptsToU8 (pNew - 4#64) .full 0#8 ∗
         ptsToUninit pEndNew (req' - adj - req) ∗
         activeSlotSuffixSep pEnd0 slotEnd remSlack0 ∗ F26) ⊢
        |==> (ptsToUninit pEndNew 1 ∗ (ptsToUninit (pEndNew + 1#64) (remSlackNew - 1) ∗ R27)) := by
      have hdowng := aa_suffix_bupd_uninit (pEndNew := pEndNew) (pEndOld := pEnd0) (slotEnd := slotEnd)
        (extra := req' - adj - req) (remSlack0 := remSlack0) (remSlackNew := remSlackNew)
        hpEndNew_to_pEnd0 hpEnd0_add hremNew_eq (by omega)
      have hsp1 := aa_uninit_split_pos (pEnd := pEndNew) hnr_pos (by omega)
      refine Entails.trans (show _ ⊢
          (ptsToUninit pEndNew (req' - adj - req) ∗ activeSlotSuffixSep pEnd0 slotEnd remSlack0) ∗ R27 by
        dsimp only [R27]; sep_frame) ?_
      refine Entails.trans (sepConj_mono_left _ hdowng) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
      rw [hsp1]; sep_frame
    refine ProofLib.V4.Tactics.wpOps_store_bupd_erased (A := arm64V4Arch) (a := pEndNew) ?_ hbupd27 ?_
    · exact haddr_strb
    change (ptsToU8 pEndNew .full 0#8 ∗ ptsToUninit (pEndNew + 1#64) (remSlackNew - 1) ∗ R27) ⊢ _
    wp_erased_pure; wp_erased_term
    by_cases hnr4 : remSlackNew ≤ 4
    · have hsle : BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 remSlackNew)) 4#32 = true := by
        rw [htr_nr, BitVec.sle_eq_decide, decide_eq_true_iff, BitVec.toInt_eq_toNat_cond]
        simp [Nat.mod_eq_of_lt (by omega : remSlackNew < 2 ^ 32), show 2 * remSlackNew < 2 ^ 32 by omega]; omega
      rw [hsle]; simp only [↓reduceIte]
      have hsuf_eq : activeSlotSuffixSep pEndNew slotEnd remSlackNew =
          (ptsToU8 pEndNew .full 0#8 ∗ ptsToUninit (pEndNew + 1#64) (remSlackNew - 1)) := by
        unfold activeSlotSuffixSep ptsToU8; simp [beq_false_of_ne hr0, hnr4]
      -- Block 38 (`1 ≤ remSlackNew ≤ 4`)
      wp_erased_enter_l2
      wp_erased_pure
      refine Entails.trans (show _ ⊢ ptsToU8 (pNew - 3#64) .full (Pure.ibHdrByte idx 0) ∗
          (ptsToU8 pEndNew .full 0#8 ∗ ptsToUninit (pEndNew + 1#64) (remSlackNew - 1) ∗
           ptsToU16 (pNew - 2#64) .full (BitVec.ofNat 16 offset16New) ∗
           ptsToU8 (pNew - 4#64) .full 0#8 ∗ F26) by
        dsimp only [R27]; sep_frame)
        (wpOps_load_u8_erased (addr := pNew - 3#64) (by exact add_neg3_eq_sub3 pNew) ?_)
      wp_erased_pure; wp_erased_term
      refine Entails.trans (by rw [hsuf_eq]; sep_frame)
        (hjoin29 _ (aa_ibHdrByte_addShl5_tr8_any hidx_lt32 hnr_pos hnr4))
    · have hnr5_ge : 5 ≤ remSlackNew := by omega
      have hnot_sle : BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 remSlackNew)) 4#32 = false := by
        rw [htr_nr, BitVec.sle_eq_decide, decide_eq_false_iff_not, BitVec.toInt_eq_toNat_cond]
        simp [Nat.mod_eq_of_lt (by omega : remSlackNew < 2 ^ 32), show 2 * remSlackNew < 2 ^ 32 by omega]; omega
      rw [hnot_sle]; simp only [Bool.false_eq_true, ↓reduceIte]
      -- Block 28 (`remSlackNew ≥ 5`)
      wp_erased_enter_l2
      wp_erased_pure
      by_cases hnr_eq5 : remSlackNew = 5
      · have hp5 : pEndNew = slotEnd - 5#64 := by rw [← hpEndNew_eq_sub, hnr_eq5]
        have ha4 : pEndNew + 1#64 = slotEnd - 4#64 := by rw [hp5]; exact sub5_add1_eq_sub4 slotEnd
        have hsuf5 : activeSlotSuffixSep pEndNew slotEnd remSlackNew =
            (ptsToU8 (slotEnd - 5#64) .full 0#8 ∗
             ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 remSlackNew)) := by
          rw [aa_split5_join, hnr_eq5]; unfold activeSlotSuffixSep; simp
        rw [show pEndNew + 1#64 = slotEnd - 4#64 from ha4, hp5, show remSlackNew - 1 = 4 by omega]
        refine wpOps_store_u8_erased (addr := slotEnd - 5#64) (newV := 0#8)
          (by exact add_neg5_eq_sub5 slotEnd) rfl ?_
        wp_erased_pure
        refine Entails.trans (show _ ⊢ ptsToUninit (slotEnd - 4#64) 4 ∗
            (ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ R27) by sep_frame)
          (wpOps_store_uninit_u32_erased (addr := slotEnd - 4#64) (newV := BitVec.ofNat 32 remSlackNew)
            (by exact add_neg4_eq_sub4 slotEnd)
            (by change Val.int .w32 _ = _; rw [htr_nr]) ?_)
        wp_erased_pure
        refine Entails.trans (show _ ⊢ ptsToU8 (pNew - 3#64) .full (Pure.ibHdrByte idx 0) ∗
            (ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 remSlackNew) ∗
             ptsToU8 (slotEnd - 5#64) .full 0#8 ∗
             ptsToU16 (pNew - 2#64) .full (BitVec.ofNat 16 offset16New) ∗
             ptsToU8 (pNew - 4#64) .full 0#8 ∗ F26) by
          dsimp only [R27]; sep_frame)
          (wpOps_load_u8_erased (addr := pNew - 3#64) (by exact add_neg3_eq_sub3 pNew) ?_)
        wp_erased_pure; wp_erased_term
        refine Entails.trans (by rw [hsuf5]; sep_frame)
          (hjoin29 _ (aa_ibHdrByte_sub60_tr8_any hidx_lt32 hnr5_ge))
      · have hsp6 : ptsToUninit (pEndNew + 1#64) (remSlackNew - 1) =
            (ptsToUninit (pEndNew + 1#64) (remSlackNew - 6) ∗
             ptsToUninit (slotEnd - 5#64) 1 ∗ ptsToUninit (slotEnd - 4#64) 4) := by
          rcases aa_uninit_split_ge5 hnr5_ge (by omega) hpEndNew_add with h | ⟨h5, _, _⟩
          · exact h
          · exact False.elim (hnr_eq5 h5)
        have hsuf6 : activeSlotSuffixSep pEndNew slotEnd remSlackNew =
            (ptsToU8 pEndNew .full 0#8 ∗ ptsToUninit (pEndNew + 1#64) (remSlackNew - 6) ∗
             ptsToU8 (slotEnd - 5#64) .full 0#8 ∗
             ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 remSlackNew)) := by
          rw [aa_split5_join]; unfold activeSlotSuffixSep ptsToU8
          simp [beq_false_of_ne hr0, hnr4, beq_false_of_ne hnr_eq5]
        rw [hsp6]
        refine Entails.trans (show _ ⊢ ptsToUninit (slotEnd - 5#64) 1 ∗
            (ptsToU8 pEndNew .full 0#8 ∗ ptsToUninit (pEndNew + 1#64) (remSlackNew - 6) ∗
             ptsToUninit (slotEnd - 4#64) 4 ∗ R27) by sep_frame)
          (wpOps_store_uninit_u8_erased (addr := slotEnd - 5#64) (newV := 0#8)
            (by exact add_neg5_eq_sub5 slotEnd) rfl ?_)
        wp_erased_pure
        refine Entails.trans (show _ ⊢ ptsToUninit (slotEnd - 4#64) 4 ∗
            (ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU8 pEndNew .full 0#8 ∗
             ptsToUninit (pEndNew + 1#64) (remSlackNew - 6) ∗ R27) by sep_frame)
          (wpOps_store_uninit_u32_erased (addr := slotEnd - 4#64) (newV := BitVec.ofNat 32 remSlackNew)
            (by exact add_neg4_eq_sub4 slotEnd)
            (by change Val.int .w32 _ = _; rw [htr_nr]) ?_)
        wp_erased_pure
        refine Entails.trans (show _ ⊢ ptsToU8 (pNew - 3#64) .full (Pure.ibHdrByte idx 0) ∗
            (ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 remSlackNew) ∗
             ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU8 pEndNew .full 0#8 ∗
             ptsToUninit (pEndNew + 1#64) (remSlackNew - 6) ∗
             ptsToU16 (pNew - 2#64) .full (BitVec.ofNat 16 offset16New) ∗
             ptsToU8 (pNew - 4#64) .full 0#8 ∗ F26) by
          dsimp only [R27]; sep_frame)
          (wpOps_load_u8_erased (addr := pNew - 3#64) (by exact add_neg3_eq_sub3 pNew) ?_)
        wp_erased_pure; wp_erased_term
        refine Entails.trans (by rw [hsuf6]; sep_frame)
          (hjoin29 _ (aa_ibHdrByte_sub60_tr8_any hidx_lt32 hnr5_ge))

/-- Generalized blocks `24 -> ... -> 9` stepper supporting both slotted (`sc < 48`) and
    individual-`mmap` (`sc = MMAP_SC`) slots once `offNew` and `remSlackNew` bounds are supplied. -/
private theorem aligned_alloc_wp_slack_24_gen {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {F : SepProp}
    {st : Pure.MallocngState} {gPos idx allocId align req req' off0 : Nat} {ptr0 : BitVec 64}
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req' off0)
    (hptr0 : ptr0 = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off0))
    (hptr0_nz : ptr0 ≠ 0#64) (hptr0_al : ptr0.toNat % 16 = 0)
    (hptr0_va : ptr0.toNat + req' ≤ USER_VA_LIMIT)
    (ha : IsPow2Align align) (hreq1 : 1 ≤ req) (hreq'_eq : req' = alignedAllocEffReq align req)
    (hfitNew : let g := st.groups[gPos]'hgPos
      let adj := ((0#64 - ptr0) &&& (BitVec.ofNat 64 (Nat.max align 16) - 1#64)).toNat
      16 * (off0 + adj / 16) + req + 4 ≤ g.stride)
    (hoff16New_le : let g := st.groups[gPos]'hgPos
      let adj := ((0#64 - ptr0) &&& (BitVec.ofNat 64 (Nat.max align 16) - 1#64)).toNat
      idx * (g.stride / 16) + (off0 + adj / 16) ≤ 65535)
    (hoffNew_le : let adj := ((0#64 - ptr0) &&& (BitVec.ofNat 64 (Nat.max align 16) - 1#64)).toNat
      off0 + adj / 16 ≤ 65535)
    (hremNew_lt : let g := st.groups[gPos]'hgPos
      let adj := ((0#64 - ptr0) &&& (BitVec.ofNat 64 (Nat.max align 16) - 1#64)).toNat
      (g.stride - 4) - (16 * (off0 + adj / 16) + req) < 2 ^ 31)
    (hret :
      let g := st.groups[gPos]'hgPos
      let alignEff := Nat.max align 16
      let adj := ((0#64 - ptr0) &&& (BitVec.ofNat 64 alignEff - 1#64)).toNat
      let pNew := ptr0 + BitVec.ofNat 64 adj
      let offNew := off0 + adj / 16
      let remSlackNew := (g.stride - 4) - (16 * offNew + req)
      (|==> (activeSlotPrefixSep (g.slotAddr idx) idx remSlackNew (idx * (g.stride / 16)) offNew ∗
          ptsToUninit pNew req ∗
          activeSlotSuffixSep (pNew + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlackNew ∗ F)) ⊢
      post [.int .w64 pNew]) :
    let g := st.groups[gPos]'hgPos
    let remSlack0 := (g.stride - 4) - (16 * off0 + req')
    (activeSlotPrefixSep (g.slotAddr idx) idx remSlack0 (idx * (g.stride / 16)) off0 ∗
      ptsToUninit ptr0 req' ∗
      activeSlotSuffixSep (ptr0 + BitVec.ofNat 64 req') (g.slotEndAddr idx) remSlack0 ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab post tailPost (fun out _ => onExit out)
      24 [.int .w64 ptr0, .int .w64 (BitVec.ofNat 64 idx), .int .w64 (BitVec.ofNat 64 req),
          .int .w64 (BitVec.ofNat 64 (Nat.max align 16)), .int .w64 (BitVec.ofNat 64 g.stride),
          .int .w64 g.groupAddr] := by
  intro g remSlack0
  let alignEff := Nat.max align 16
  let adjBv : BitVec 64 := (0#64 - ptr0) &&& (BitVec.ofNat 64 alignEff - 1#64)
  let adj := adjBv.toNat
  let pNew := ptr0 + BitVec.ofNat 64 adj
  let offNew := off0 + adj / 16
  let remSlackNew := (g.stride - 4) - (16 * offNew + req)
  let slotEnd := g.slotEndAddr idx
  change ptr0 = g.slotAddr idx + BitVec.ofNat 64 (16 * off0) at hptr0
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hfit0 := hsf.fit_stride
  have hidx_lt32 : idx < 32 := Nat.lt_of_le_of_lt (Nat.le_trans hsf.idx_le_act hsf.act_le_last) hsf.last_lt32
  have hva_val : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have hva_end := hsf.va_end_le
  have hg_al16 : g.groupAddr.toNat % 16 = 0 := hgw.2.2.2.2.1
  have hg_ge16 : 16 ≤ g.groupAddr.toNat := by
    have : g.groupAddr.toNat ≠ 0 := fun h => hgw.2.2.2.1 (BitVec.eq_of_toNat_eq h); omega
  have hcnt : idx + 1 ≤ g.lastIdx + 1 := by have := hsf.idx_le_act; have := hsf.act_le_last; omega
  have hmul_le : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride := Nat.mul_le_mul_right _ hcnt
  have hidx_mul : idx * g.stride + g.stride = (idx + 1) * g.stride := (Nat.succ_mul idx g.stride).symm
  have hslotEnd_eq : slotEnd = g.slotAddr idx + BitVec.ofNat 64 (g.stride - 4) := by
    dsimp only [slotEnd, Pure.GroupDesc.slotEndAddr, Pure.GroupDesc.slotAddr]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hpEnd0_add : ptr0 + BitVec.ofNat 64 req' + BitVec.ofNat 64 remSlack0 = slotEnd := by
    rw [hptr0, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add, hslotEnd_eq]
    congr 2; dsimp only [remSlack0]; omega
  have hslotEnd_madd :
      (g.groupAddr + 16#64) + BitVec.ofNat 64 (idx + 1) * BitVec.ofNat 64 g.stride - 4#64 = slotEnd := by
    dsimp only [slotEnd, Pure.GroupDesc.slotEndAddr]
    rw [← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          simp [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 16 + (idx + 1) * g.stride < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + (idx + 1) * g.stride) < 2 ^ 64)]
          omega)),
      BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + (idx + 1) * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + (idx + 1) * g.stride) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 12 + (idx + 1) * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (12 + (idx + 1) * g.stride) < 2 ^ 64)]
    omega
  have hptr0_va' : ptr0.toNat + alignedAllocEffReq align req ≤ USER_VA_LIMIT := by rwa [← hreq'_eq]
  have ⟨hadj_m16, hadj_le, _, _, _, _, _, _, _, _, _⟩ :=
    aa_adj_facts ha hreq1 hptr0_nz hptr0_al hptr0_va'
  change 16 * (adj / 16) = adj at hadj_m16
  change adj ≤ alignEff - 16 at hadj_le
  change 16 * offNew + req + 4 ≤ g.stride at hfitNew
  change idx * (g.stride / 16) + offNew ≤ 65535 at hoff16New_le
  change offNew ≤ 65535 at hoffNew_le
  change remSlackNew < 2 ^ 31 at hremNew_lt
  have hadj_bv_eq : adjBv = BitVec.ofNat 64 adj := by apply BitVec.eq_of_toNat_eq; simp [adj]
  have hreq_le_req' : adj + req ≤ req' := by
    rw [hreq'_eq]; unfold alignedAllocEffReq; dsimp only [alignEff] at hadj_le; unfold Nat.max at hadj_le ⊢; omega
  have hremNew_eq : remSlackNew = (req' - adj - req) + remSlack0 := by
    dsimp only [remSlackNew, remSlack0, offNew]; omega
  have hpNew_eq : pNew = g.slotAddr idx + BitVec.ofNat 64 (16 * offNew) := by
    dsimp only [pNew, offNew]; rw [hptr0, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hpEndNew_add : pNew + BitVec.ofNat 64 req + BitVec.ofNat 64 remSlackNew = slotEnd := by
    rw [hpNew_eq, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add, hslotEnd_eq]
    congr 2; dsimp only [remSlackNew]; omega
  -- Block 24
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  rw [aa_idx1_sxtw hidx_lt32, hslotEnd_madd]
  change _ ⊢ if (adjBv == 0#64) = true then _ else _
  by_cases hadj0 : adj = 0
  · have hbeq0 : (adjBv == 0#64) = true := by rw [hadj_bv_eq, hadj0]; rfl
    rw [hbeq0]; simp only [↓reduceIte]
    have hpNew_eq0 : pNew = ptr0 := by dsimp only [pNew]; rw [hadj0]; exact BitVec.add_zero ptr0
    have hoffNew_eq0 : offNew = off0 := by dsimp only [offNew]; omega
    have hret0 : (|==> (activeSlotPrefixSep (g.slotAddr idx) idx remSlackNew (idx * (g.stride / 16)) off0 ∗
        ptsToUninit ptr0 req ∗
        activeSlotSuffixSep (ptr0 + BitVec.ofNat 64 req) slotEnd remSlackNew ∗ F)) ⊢
        post [.int .w64 ptr0] := by
      have hret' : (|==> (activeSlotPrefixSep (g.slotAddr idx) idx remSlackNew (idx * (g.stride / 16)) offNew ∗
          ptsToUninit pNew req ∗
          activeSlotSuffixSep (pNew + BitVec.ofNat 64 req) slotEnd remSlackNew ∗ F)) ⊢
          post [.int .w64 pNew] := hret
      rwa [hpNew_eq0, hoffNew_eq0] at hret'
    exact aligned_alloc_wp_slack_adj0 hidx_lt32 (by omega) (by omega) hremNew_lt (by omega) hptr0
      hpEnd0_add (by rwa [hpNew_eq0] at hpEndNew_add) hret0
  · have hbeq0 : (adjBv == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have := congrArg BitVec.toNat heq; exact hadj0 this
    rw [hbeq0]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hpNew_bv : ptr0 + adjBv = pNew := by dsimp only [pNew]; rw [hadj_bv_eq]
    have hret1 : (|==> (activeSlotPrefixSep (g.slotAddr idx) idx remSlackNew (idx * (g.stride / 16)) (off0 + adjBv.toNat / 16) ∗
        ptsToUninit (ptr0 + adjBv) req ∗
        activeSlotSuffixSep (ptr0 + adjBv + BitVec.ofNat 64 req) slotEnd remSlackNew ∗ F)) ⊢
        post [.int .w64 (ptr0 + adjBv)] := by
      rw [hpNew_bv]; exact hret
    have hadj16 : 16 ≤ adjBv.toNat := by change 16 ≤ adj; omega
    have hoffNew_lt64 : 16 * (off0 + adjBv.toNat / 16) < 2 ^ 64 := by change 16 * offNew < 2 ^ 64; omega
    exact aligned_alloc_wp_slack_adjPos hidx_lt32 hsf.stride_mod16 rfl hadj_m16 hadj16
      hreq_le_req' (by omega) hoff16New_le hoffNew_lt64 hremNew_lt hremNew_eq rfl hptr0
      hpEnd0_add (by rwa [hpNew_bv]) hret1

/-- Steps blocks `24 -> ... -> 9`: handles BOTH `adj == 0` and `adj != 0`, updates the active
    slot's forwarding header (when `adj != 0`), IB header, and tail slack, and returns `pNew`. -/
private theorem aligned_alloc_wp_slack_24 {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {F : SepProp}
    {st : Pure.MallocngState} {gPos idx allocId align req req' off0 : Nat} {ptr0 : BitVec 64}
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req' off0)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hch : SlottedSizeClassChoice req' (st.groups[gPos]'hgPos).sc)
    (hoff0 : off0 < 256)
    (hptr0 : ptr0 = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off0))
    (hptr0_nz : ptr0 ≠ 0#64) (hptr0_al : ptr0.toNat % 16 = 0)
    (hptr0_va : ptr0.toNat + req' ≤ USER_VA_LIMIT)
    (ha : IsPow2Align align) (hreq1 : 1 ≤ req) (hreq'_eq : req' = alignedAllocEffReq align req)
    (hret :
      let g := st.groups[gPos]'hgPos
      let alignEff := Nat.max align 16
      let adj := ((0#64 - ptr0) &&& (BitVec.ofNat 64 alignEff - 1#64)).toNat
      let pNew := ptr0 + BitVec.ofNat 64 adj
      let offNew := off0 + adj / 16
      let remSlackNew := (g.stride - 4) - (16 * offNew + req)
      (|==> (activeSlotPrefixSep (g.slotAddr idx) idx remSlackNew (idx * (g.stride / 16)) offNew ∗
          ptsToUninit pNew req ∗
          activeSlotSuffixSep (pNew + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlackNew ∗ F)) ⊢
      post [.int .w64 pNew]) :
    let g := st.groups[gPos]'hgPos
    let remSlack0 := (g.stride - 4) - (16 * off0 + req')
    (activeSlotPrefixSep (g.slotAddr idx) idx remSlack0 (idx * (g.stride / 16)) off0 ∗
      ptsToUninit ptr0 req' ∗
      activeSlotSuffixSep (ptr0 + BitVec.ofNat 64 req') (g.slotEndAddr idx) remSlack0 ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab post tailPost (fun out _ => onExit out)
      24 [.int .w64 ptr0, .int .w64 (BitVec.ofNat 64 idx), .int .w64 (BitVec.ofNat 64 req),
          .int .w64 (BitVec.ofNat 64 (Nat.max align 16)), .int .w64 (BitVec.ofNat 64 g.stride),
          .int .w64 g.groupAddr] := by
  have hstride_lt : (st.groups[gPos]'hgPos).stride < 2 ^ 31 :=
    hinv.stride_lt_2pow31 _ (List.getElem_mem hgPos) hsc48
  have ⟨hfitNew, _, hoff16New_le, hoffNew_le, _⟩ :=
    aa_offNew_bounds hinv hgPos hidx hsl hsc48 hch hoff0 hptr0 ha hreq1 hreq'_eq
  exact aligned_alloc_wp_slack_24_gen hinv hgPos hidx hsl hptr0 hptr0_nz hptr0_al hptr0_va
    ha hreq1 hreq'_eq hfitNew hoff16New_le hoffNew_le (by omega) hret

/-- Steps blocks `13 -> 14 -> 15 -> 16 -> 17 -> {18 -> 19 | 26 -> 27} -> 20 -> {21 -> 22 -> {24 | 23} | 23} -> 24`:
    validates `idx ≤ lastIdx`, `availMask`, `freedMask`, `secret`, `sc`, and computes `g.stride`. -/
private theorem aligned_alloc_wp_meta_13 {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {F : SepProp}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (hSymCtx : envCtx.symAddr 2 = pl.symAddr "__malloc_context")
    (hSymSc : envCtx.symAddr 3 = pl.symAddr "__malloc_size_classes")
    {st : Pure.MallocngState} {ma : Pure.MetaAreaDesc}
    {gPos idx allocId req req' off k : Nat} {ptr alignEffBv : BitVec 64}
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req' off)
    (hma_mem : ma ∈ st.metaAreas) (hk_lt : k < ma.carvedSlots)
    (hmeta_eq : (st.groups[gPos]'hgPos).metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k))
    (hcont : let g := st.groups[gPos]'hgPos
      (RODataAtomLoaded malloc_size_classesAtom pl ∗ aaMetaRestSep pl st ma g F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab post tailPost (fun out _ => onExit out)
        24 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 idx), .int .w64 (BitVec.ofNat 64 req),
            .int .w64 alignEffBv, .int .w64 (BitVec.ofNat 64 g.stride), .int .w64 g.groupAddr]) :
    let g := st.groups[gPos]'hgPos
    let offset16 := idx * (g.stride / 16) + off
    (RODataAtomLoaded malloc_size_classesAtom pl ∗ aaMetaRestSep pl st ma g F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab post tailPost (fun out _ => onExit out)
      13 [.int .w64 ptr, .int .w64 g.metaAddr, .int .w64 (BitVec.ofNat 64 idx),
          .int .w64 (BitVec.ofNat 64 req), .int .w64 alignEffBv,
          .int .w64 (BitVec.ofNat 64 offset16), .int .w64 g.groupAddr] := by
  intro g offset16
  let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hidx_le_last : idx ≤ g.lastIdx := Nat.le_trans hsf.idx_le_act hsf.act_le_last
  have hlast_lt32 : g.lastIdx < 32 := hsf.last_lt32
  have hidx_lt32 : idx < 32 := Nat.lt_of_le_of_lt hidx_le_last hlast_lt32
  have hva_val : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have ⟨_, hma_al, _, hma_va, hma_cs⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ma hma_mem
  have hk_le100 : k < 101 := Nat.lt_of_lt_of_le hk_lt hma_cs
  -- Helper: Block 23 (`sc < 48`, loads `u := __malloc_size_classes[sc]`, jumps to Block 24 with `g.stride`)
  have hblk23 : g.sc < 48 → g.stride = Pure.sizeClassStride g.sc →
      (RODataAtomLoaded malloc_size_classesAtom pl ∗ aaMetaRestSep pl st ma g F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab post tailPost (fun out _ => onExit out)
        23 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 idx), .int .w64 (BitVec.ofNat 64 req),
            .int .w64 alignEffBv, .int .w64 g.groupAddr, .int .w64 (BitVec.ofNat 64 g.sc)] := by
    intro hsc48 hstr_eq
    let u := Pure.sizeClassUnits g.sc
    have hu_lt16 : u < 65536 := by
      have := (Pure.sizeClassStride_bounds hsc48).2; unfold Pure.sizeClassStride Pure.UNIT at this; omega
    have hro_u : RODataAtomLoaded malloc_size_classesAtom pl ⊢
        ptsToU16 (pl.symAddr "__malloc_size_classes" + BitVec.ofNat 64 (2 * g.sc))
          .discarded (BitVec.ofNat 16 u) := by
      rw [hpl.sym_size_classes]; exact roData_sizeClass_u16 hsc48
    wp_erased_enter_l2
    wp_erased_pure
    refine wpOps_load_u16_ro_erased hro_u
      (by change envCtx.symAddr 3 + _ = _; rw [hSymSc, realloc_sxtw32_lsl1_ofNat hsc48]) ?_
    wp_erased_pure
    wp_erased_term
    have hshl4 : (BitVec.zeroExtend 64 (BitVec.ofNat 16 u) <<< 4) =
        BitVec.ofNat 64 g.stride := by
      have hstr16 : g.stride = 16 * u := by
        rw [hstr_eq]; unfold Pure.sizeClassStride Pure.UNIT; rw [Nat.mul_comm]
      rw [hstr16]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, BitVec.zeroExtend, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt hu_lt16, Nat.mod_eq_of_lt (by omega : u < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 16 * u < 2 ^ 64), Nat.mul_comm]
    rw [hshl4]
    exact hcont
  -- Helper: Block 20 (`get_stride` dispatch on `mapPages` and `lastIdx`)
  have hblk20 :
      (RODataAtomLoaded malloc_size_classesAtom pl ∗ aaMetaRestSep pl st ma g F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab post tailPost (fun out _ => onExit out)
        20 [.int .w64 ptr, .int .w64 g.metaAddr, .int .w64 (BitVec.ofNat 64 idx),
            .int .w64 (BitVec.ofNat 64 req), .int .w64 alignEffBv,
            .int .w64 (BitVec.ofNat 64 offset16), .int .w64 g.groupAddr,
            .int .w64 (BitVec.zeroExtend 64 (flags.extractLsb' 0 8)), .int .w64 (BitVec.ofNat 64 g.sc)] := by
    have hmp_lt52 : g.mapPages < 2 ^ 52 := by
      by_cases hmp : 0 < g.mapPages
      · have := (hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp).2.2.2.2; omega
      · omega
    wp_erased_enter_l2
    wp_erased_pure
    refine Entails.trans (show _ ⊢ ptsToU64 (g.metaAddr + 32#64) .full flags ∗
        (RODataAtomLoaded malloc_size_classesAtom pl ∗ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
         ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
         ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
         ptsToU64 ma.base .full st.secret ∗ F) by dsimp only [aaMetaRestSep, flags]; sep_frame)
      (wpOps_load_u64_erased (addr := g.metaAddr + 32#64) rfl ?_)
    wp_erased_pure
    wp_erased_term
    rw [show flags &&& 0xfffffffffffff000#64 = BitVec.ofNat 64 (g.mapPages * 4096) from
      realloc_packMetaFlags_and_hi52 hmp_lt52]
    by_cases hmp0 : g.mapPages = 0
    · have hbeq : (BitVec.ofNat 64 (g.mapPages * 4096) == 0#64) = true := by rw [hmp0]; rfl
      rw [hbeq]; simp only [↓reduceIte]
      have hsc48 : g.sc < 48 := by
        rcases hsf.sc_cases with h | h
        · exact h
        · have := (hgw.2.2.2.2.2.2.2.2.2.1 h).2.1; omega
      exact Entails.trans (by dsimp only [aaMetaRestSep, flags]; sep_frame)
        (hblk23 hsc48 (Pure.groupStride_multi_slot hsc48 (Or.inr hmp0)))
    · have hmp_pos : 0 < g.mapPages := by omega
      have hmp_va := (hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp_pos).2.2.2.2
      have hbeq : (BitVec.ofNat 64 (g.mapPages * 4096) == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro heq
        have htn := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64)] at htn; omega
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
      -- Block 21 (`(mapPages * 4096 >>> 4) - 1 < offset16` is false)
      wp_erased_enter_l2
      wp_erased_pure
      wp_erased_term
      rw [show flags &&& 0xfffffffffffff000#64 = BitVec.ofNat 64 (g.mapPages * 4096) from
        realloc_packMetaFlags_and_hi52 hmp_lt52]
      have hoff_mp : offset16 ≤ g.mapPages * 256 - 1 := hsf.mp_offset_bound hmp_pos
      have hsxtw_w4 : (BitVec.truncate 32 (BitVec.ofNat 64 offset16)).signExtend 64 = BitVec.ofNat 64 offset16 := by
        have := hsf.offset16_le
        have htr : BitVec.truncate 32 (BitVec.ofNat 64 offset16) = BitVec.ofNat 32 offset16 := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
        have hmsb : (BitVec.ofNat 32 offset16).msb = false := by
          rw [BitVec.msb_eq_false_iff_two_mul_lt]
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 32)]; omega
        rw [htr]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
        simp [hmsb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 64)]
      have hlsr_mp : (BitVec.ofNat 64 (g.mapPages * 4096) >>> 4) - 1#64 =
          BitVec.ofNat 64 (g.mapPages * 256 - 1) := by
        have h1 : (BitVec.ofNat 64 (g.mapPages * 4096) >>> 4) = BitVec.ofNat 64 (g.mapPages * 256) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
            Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64)]; omega
        apply BitVec.eq_of_toNat_eq
        rw [h1, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64)]; omega))]
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g.mapPages * 256 - 1 < 2 ^ 64)]
      rw [hlsr_mp, hsxtw_w4]
      have hult_f : (BitVec.ofNat 64 (g.mapPages * 256 - 1)).ult (BitVec.ofNat 64 offset16) = false := by
        rw [BitVec.ult_eq_decide, decide_eq_false_iff_not]; have := hsf.offset16_le
        change ¬((BitVec.ofNat 64 (g.mapPages * 256 - 1)).toNat < (BitVec.ofNat 64 offset16).toNat)
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 256 - 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 64)]; omega
      rw [hult_f]; simp only [Bool.false_eq_true, ↓reduceIte]
      -- Block 22 (`lastIdx == 0` -> Block 24 with `mapPages * 4096 - 16`, else Block 23)
      wp_erased_enter_l2
      wp_erased_pure
      wp_erased_term
      have hsub16_mp : BitVec.ofNat 64 (g.mapPages * 4096) - 16#64 = BitVec.ofNat 64 (g.mapPages * 4096 - 16) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64)]; omega))]
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 - 16 < 2 ^ 64)]
      rw [hsub16_mp, show BitVec.zeroExtend 64 (flags.extractLsb' 0 8) &&& 0x1f#64 = BitVec.ofNat 64 g.lastIdx from
        realloc_packMetaFlags_lo8_and1f hlast_lt32]
      by_cases hlast0 : g.lastIdx = 0
      · have hbeq0 : (BitVec.ofNat 64 g.lastIdx == 0#64) = true := by rw [hlast0]; rfl
        have hstr_mp : g.stride = g.mapPages * 4096 - 16 := by
          unfold Pure.GroupDesc.stride Pure.groupStride; simp [hlast0, hmp_pos]
        rw [hbeq0, ← hstr_mp]; simp only [↓reduceIte]
        exact Entails.trans (by dsimp only [aaMetaRestSep, flags]; sep_frame) hcont
      · have hbeq0 : (BitVec.ofNat 64 g.lastIdx == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro heq
          have htn := congrArg BitVec.toNat heq
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.lastIdx < 2 ^ 64)] at htn; omega
        have hsc48 : g.sc < 48 := by
          rcases hsf.sc_cases with h | h
          · exact h
          · exfalso; exact hlast0 (hgw.2.2.2.2.2.2.2.2.2.1 h).1
        rw [hbeq0]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact Entails.trans (by dsimp only [aaMetaRestSep, flags]; sep_frame)
          (hblk23 hsc48 (Pure.groupStride_multi_slot hsc48 (Or.inl hlast0)))
  -- Block 13 (`idx > lastIdx` check)
  wp_erased_enter_l2
  wp_erased_pure
  dsimp only [aaMetaRestSep]
  rw [show Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages = flags from rfl,
    realloc_ptsToU64_eq_u8_rest (g.metaAddr + 32#64) .full flags]
  refine Entails.trans (show _ ⊢ ptsToU8 (g.metaAddr + 32#64) .full (flags.extractLsb' 0 8) ∗
      (ptsTo (g.metaAddr + 32#64 + 1#64) .full (leBytes64 flags).tail ∗
       RODataAtomLoaded malloc_size_classesAtom pl ∗ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
       ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
       ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
       ptsToU64 ma.base .full st.secret ∗ F) by sep_frame)
    (wpOps_load_u8_erased (addr := g.metaAddr + 32#64) rfl ?_)
  wp_erased_pure
  wp_erased_term
  have hlast_w32 : BitVec.zeroExtend 32 (flags.extractLsb' 0 8) &&& 31#32 = BitVec.ofNat 32 g.lastIdx := by
    have h1f := realloc_packMetaFlags_lo8_and1f (freeable := g.freeable) (sc := g.sc) (mapPages := g.mapPages) hlast_lt32
    have := congrArg (BitVec.truncate 32) h1f
    rw [truncate32_and] at this
    change BitVec.truncate 32 (BitVec.zeroExtend 64 (flags.extractLsb' 0 8)) &&& 31#32 =
      BitVec.truncate 32 (BitVec.ofNat 64 g.lastIdx) at this
    have hze : BitVec.truncate 32 (BitVec.zeroExtend 64 (flags.extractLsb' 0 8)) =
        BitVec.zeroExtend 32 (flags.extractLsb' 0 8) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]
    rw [hze] at this; rw [this]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  rw [hlast_w32, show BitVec.ofNat 32 g.lastIdx = BitVec.truncate 32 (BitVec.ofNat 64 g.lastIdx) by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]]
  rw [slt32_ofNat_false_of_le (by omega) (by omega) hidx_le_last]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- Rejoin `flags` u64
  refine Entails.trans (show _ ⊢ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
      (ptsToU64 (g.metaAddr + 32#64) .full flags ∗ RODataAtomLoaded malloc_size_classesAtom pl ∗
       ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
       ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
       ptsToU64 ma.base .full st.secret ∗ F) by
    rw [realloc_ptsToU64_eq_u8_rest (g.metaAddr + 32#64) .full flags]; sep_frame) ?_
  -- Block 14 (`availMask` bit `idx` is 0)
  have htr_idx : (BitVec.truncate 32 (BitVec.ofNat 64 idx)).toNat % 32 = idx := by
    simp [BitVec.truncate, Nat.mod_eq_of_lt (show idx < 2 ^ 32 by omega), Nat.mod_eq_of_lt hidx_lt32]
  have hbit_zero : ∀ m : BitVec 32, m.getLsbD idx = false →
      (BitVec.zeroExtend 64 (m >>> idx) &&& 1#64) = 0#64 := by
    intro m hm; apply BitVec.eq_of_toNat_eq
    have hg : (m >>> idx).getLsbD 0 = false := by
      rw [BitVec.getLsbD_ushiftRight, Nat.add_zero]; exact hm
    have h0 : (m >>> idx).toNat % 2 = 0 := by
      rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at hg; omega
    change ((BitVec.zeroExtend 64 (m >>> idx)).toNat &&& (2 ^ 1 - 1)) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod, show (BitVec.zeroExtend 64 (m >>> idx)).toNat = (m >>> idx).toNat by
      rw [BitVec.zeroExtend, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (m >>> idx).isLt (by decide : 2 ^ 32 < 2 ^ 64))]
    exact h0
  wp_erased_enter_l2
  wp_erased_pure
  refine wpOps_load_u32_erased (addr := g.metaAddr + 24#64) rfl ?_
  wp_erased_pure
  wp_erased_term
  rw [htr_idx, hbit_zero g.availMask hsf.avail_false]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- Block 15 (`freedMask` bit `idx` is 0)
  wp_erased_enter_l2
  wp_erased_pure
  refine Entails.trans (show _ ⊢ ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
      (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗ ptsToU64 (g.metaAddr + 32#64) .full flags ∗
       RODataAtomLoaded malloc_size_classesAtom pl ∗
       ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
       ptsToU64 ma.base .full st.secret ∗ F) by sep_frame)
    (wpOps_load_u32_erased (addr := g.metaAddr + 28#64) rfl ?_)
  wp_erased_pure
  wp_erased_term
  rw [htr_idx, hbit_zero g.freedMask hsf.freed_false]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- Block 16 (`ctx.secret == ma.base.secret`)
  have hpage_ma : g.metaAddr &&& 0xfffffffffffff000#64 = ma.base := by
    dsimp only [g]; rw [hmeta_eq]; exact realloc_page_and_of_lt4096 hma_al (by omega) (by omega)
  wp_erased_enter_l2
  wp_erased_pure
  refine Entails.trans (show _ ⊢ ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
      (ptsToU64 ma.base .full st.secret ∗ ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
       ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗ ptsToU64 (g.metaAddr + 32#64) .full flags ∗
       RODataAtomLoaded malloc_size_classesAtom pl ∗ F) by sep_frame)
    (wpOps_load_u64_erased (addr := pl.atomAddr malloc_contextAtom.id)
      (by change (envCtx.symAddr 2 &&& _) + (envCtx.symAddr 2 &&& _) = _
          rw [hSymCtx, page_hi_add_lo, hpl.sym_malloc_context]) ?_)
  refine Entails.trans (show _ ⊢ ptsToU64 ma.base .full st.secret ∗
      (ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
       ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
       ptsToU64 (g.metaAddr + 32#64) .full flags ∗ RODataAtomLoaded malloc_size_classesAtom pl ∗ F) by sep_frame)
    (wpOps_load_u64_erased (addr := ma.base)
      (by exact hpage_ma) ?_)
  wp_erased_pure; wp_erased_term
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- Block 17 (`sc` extraction from `flags` u16)
  have hsc_lt64 : g.sc < 64 := by
    rcases hsf.sc_cases with h | h; · omega
    · change g.sc = 63 at h; omega
  wp_erased_enter_l2
  wp_erased_pure
  refine Entails.trans (show _ ⊢ ptsToU16 (g.metaAddr + 32#64) .full (flags.extractLsb' 0 16) ∗
      (ptsTo (g.metaAddr + 32#64 + 2#64) .full ((leBytes64 flags).drop 2) ∗
       RODataAtomLoaded malloc_size_classesAtom pl ∗ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
       ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
       ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
       ptsToU64 ma.base .full st.secret ∗ F) by
    rw [realloc_ptsToU64_eq_u16_rest (g.metaAddr + 32#64) .full flags]; sep_frame)
    (wpOps_load_u16_erased (addr := g.metaAddr + 32#64) rfl ?_)
  wp_erased_pure
  wp_erased_term
  rw [realloc_packMetaFlags_lo16_ubfx6 hsc_lt64]
  -- Rejoin `flags` u64 into `ROData ∗ aaMetaRestSep`
  refine Entails.trans (show _ ⊢ RODataAtomLoaded malloc_size_classesAtom pl ∗ aaMetaRestSep pl st ma g F by
    dsimp only [aaMetaRestSep]
    rw [show Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages = flags from rfl,
      realloc_ptsToU64_eq_u16_rest (g.metaAddr + 32#64) .full flags]; sep_frame) ?_
  rcases hsf.sc_cases with hsc48 | hsc63
  · have hult : (0x2f#32).ult (BitVec.truncate 32 (BitVec.ofNat 64 g.sc)) = false := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not]
      change ¬((0x2f#32).toNat < (BitVec.truncate 32 (BitVec.ofNat 64 g.sc)).toNat)
      simp [BitVec.truncate, Nat.mod_eq_of_lt (by omega : g.sc < 2 ^ 32)]; omega
    rw [hult]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Block 18 -> Block 19 -> Block 20
    have ⟨hu_lo, hu_hi⟩ := hsf.sc48_offset_bounds (hinv.single_mmap_sc_ge28 g hg_mem) hsc48
    let u := Pure.sizeClassUnits g.sc
    have hu_lt16 : u < 65536 := by
      have := (Pure.sizeClassStride_bounds hsc48).2; unfold Pure.sizeClassStride Pure.UNIT at this; omega
    have hro_u : RODataAtomLoaded malloc_size_classesAtom pl ⊢
        ptsToU16 (pl.symAddr "__malloc_size_classes" + BitVec.ofNat 64 (2 * g.sc))
          .discarded (BitVec.ofNat 16 u) := by
      rw [hpl.sym_size_classes]; exact roData_sizeClass_u16 hsc48
    wp_erased_enter_l2
    wp_erased_pure
    refine wpOps_load_u16_ro_erased hro_u
      (by change envCtx.symAddr 3 + _ = _; rw [hSymSc, realloc_sxtw32_lsl1_ofNat hsc48]) ?_
    wp_erased_pure
    wp_erased_term
    have hiu1_lt : (idx + 1) * u < 2 ^ 21 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega : idx + 1 ≤ 32) (by omega : u ≤ 65535)) (by decide)
    have hiu_le : idx * u ≤ (idx + 1) * u := Nat.mul_le_mul_right u (by omega)
    have hu_ze64 : BitVec.zeroExtend 64 (BitVec.ofNat 16 u) = BitVec.ofNat 64 u := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, Nat.mod_eq_of_lt hu_lt16]
    have hmul32 : BitVec.truncate 32 (BitVec.ofNat 64 idx) * BitVec.zeroExtend 32 (BitVec.ofNat 16 u) =
        BitVec.truncate 32 (BitVec.ofNat 64 (idx * u)) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_mul,
        Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32), Nat.mod_eq_of_lt hu_lt16,
        Nat.mod_eq_of_lt (by omega : idx * u < 2 ^ 32)]
    have hmul64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (idx * u))) =
        BitVec.ofNat 64 (idx * u) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.zeroExtend, BitVec.truncate, Nat.mod_eq_of_lt (by omega : idx * u < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : idx * u < 2 ^ 64)]
    rw [hmul32, hu_ze64, hmul64]
    rw [slt32_ofNat_false_of_le (Nat.lt_of_le_of_lt hiu_le (Nat.lt_trans hiu1_lt (by decide)))
      (by have := hsf.offset16_le; omega) hu_lo]
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- Block 19 -> Block 20
    wp_erased_enter_l2
    wp_erased_pure
    wp_erased_term
    have hadd32 : BitVec.truncate 32 (BitVec.ofNat 64 u) + BitVec.truncate 32 (BitVec.ofNat 64 (idx * u)) =
        BitVec.truncate 32 (BitVec.ofNat 64 ((idx + 1) * u)) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.truncate, BitVec.toNat_add, show u + idx * u = (idx + 1) * u by
          rw [Nat.succ_mul, Nat.add_comm],
        Nat.mod_eq_of_lt (by omega : u < 2 ^ 32), Nat.mod_eq_of_lt (by omega : idx * u < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : (idx + 1) * u < 2 ^ 32)]
    rw [hadd32, sle32_ofNat_false_of_lt (by have := hsf.offset16_le; omega)
      (Nat.lt_trans hiu1_lt (by decide)) hu_hi]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hblk20
  · change g.sc = 63 at hsc63
    have hult : (0x2f#32).ult (BitVec.truncate 32 (BitVec.ofNat 64 g.sc)) = true := by
      rw [hsc63]; decide
    rw [hult]; simp only [↓reduceIte]
    -- Block 26 -> Block 27 -> Block 20
    wp_erased_enter_l2
    wp_erased_pure
    wp_erased_term
    have hfc0 : BitVec.truncate 32 (BitVec.zeroExtend 64 (flags.extractLsb' 0 16)) &&& 0xfc0#32 = 0xfc0#32 := by
      have h1 := realloc_packMetaFlags_lo16_and_fc0 (lastIdx := g.lastIdx) (freeable := g.freeable) (mapPages := g.mapPages)
      have h2 := congrArg (BitVec.truncate 32) h1
      have hze : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 ((Pure.packMetaFlags g.lastIdx g.freeable 63 g.mapPages).extractLsb' 0 16)) &&& 0xfc0#32)) =
          BitVec.truncate 32 (BitVec.zeroExtend 64 ((Pure.packMetaFlags g.lastIdx g.freeable 63 g.mapPages).extractLsb' 0 16)) &&& 0xfc0#32 := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]
      rw [hze] at h2
      dsimp only [flags]; rw [hsc63]; exact h2
    rw [hfc0]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    wp_erased_enter_l2
    wp_erased_term
    exact hblk20

private theorem blk11_term_step {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {P : SepProp} {groupAddr metaAddr ptr alignEffBv : BitVec 64} {idx req offset16 : Nat}
    {v0 : Bool} {v2 v3 v5 v6 v7 v8 v9 : BitVec 64} {v10 v11 v12 : BitVec 32}
    (hv0 : v0 = true)
    (h13 : P ⊢ jump 13
      [.int .w64 ptr, .int .w64 metaAddr, .int .w64 (BitVec.ofNat 64 idx),
       .int .w64 (BitVec.ofNat 64 req), .int .w64 alignEffBv,
       .int .w64 (BitVec.ofNat 64 offset16), .int .w64 groupAddr]) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit []
      [.bool v0, .int .w64 groupAddr, .int .w64 v2, .int .w64 v3, .int .w64 metaAddr,
       .int .w64 v5, .int .w64 v6, .int .w64 v7, .int .w64 v8, .int .w64 v9,
       .int .w32 v10, .int .w32 v11, .int .w32 v12,
       .int .w64 (BitVec.ofNat 64 offset16), .int .w64 alignEffBv,
       .int .w64 (BitVec.ofNat 64 req), .int .w64 (BitVec.ofNat 64 idx), .int .w64 ptr]
      (fun env' => wpTerm arm64V4Arch .erased envCtx 11 jump post tailPost
        (Term.condBr 0 13 [17, 4, 16, 15, 14, 13, 1] 12 []) env') := by
  refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _
    (ErasedSteps.wpTerm_condBr_erased _ _ _ _ _ _ _ _ _ _ _ _ ?_)
  change P ⊢ if v0 = true then jump 13 _ else _
  rw [hv0]; simp only [↓reduceIte]; exact h13

/-- Steps block `11 -> 13`: computes `groupAddr`, verifies `[groupAddr] = metaAddr` and
    `[metaAddr + 16] = groupAddr`. -/
private theorem aligned_alloc_wp_blk11 {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {groupAddr metaAddr ptr alignEffBv : BitVec 64} {idx req remSlack offset16 : Nat} {R6 : SepProp}
    (hgrp_eq : ptr + (0xfffffffffffffff0#64 -
      BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 offset16) <<< 4)) = groupAddr)
    (h13 : (ptsToU64 (metaAddr + 16#64) .full groupAddr ∗
        ptsToU64 groupAddr .full metaAddr ∗
        ptsToU16 (ptr - 2#64) .full (BitVec.ofNat 16 offset16) ∗
        ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
        ptsToU8 (ptr - 4#64) .full 0#8 ∗ R6) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab post tailPost (fun out _ => onExit out)
        13 [.int .w64 ptr, .int .w64 metaAddr, .int .w64 (BitVec.ofNat 64 idx),
            .int .w64 (BitVec.ofNat 64 req), .int .w64 alignEffBv,
            .int .w64 (BitVec.ofNat 64 offset16), .int .w64 groupAddr]) :
    (ptsToU16 (ptr - 2#64) .full (BitVec.ofNat 16 offset16) ∗
     ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
     ptsToU8 (ptr - 4#64) .full 0#8 ∗
     ptsToU64 groupAddr .full metaAddr ∗ ptsToU64 (metaAddr + 16#64) .full groupAddr ∗ R6) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab post tailPost (fun out _ => onExit out)
      11 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 idx), .int .w64 (BitVec.ofNat 64 req),
          .int .w64 alignEffBv, .int .w64 (BitVec.ofNat 64 offset16)] := by
  wp_erased_enter_l2
  wp_erased_pure
  refine Entails.trans (show _ ⊢ ptsToU64 groupAddr .full metaAddr ∗
      (ptsToU16 (ptr - 2#64) .full (BitVec.ofNat 16 offset16) ∗
       ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗ ptsToU8 (ptr - 4#64) .full 0#8 ∗
       ptsToU64 (metaAddr + 16#64) .full groupAddr ∗ R6) by sep_frame)
    (wpOps_load_u64_erased (addr := groupAddr)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64]; exact hgrp_eq) ?_)
  wp_erased_pure
  refine Entails.trans (show _ ⊢ ptsToU64 (metaAddr + 16#64) .full groupAddr ∗
      (ptsToU64 groupAddr .full metaAddr ∗ ptsToU16 (ptr - 2#64) .full (BitVec.ofNat 16 offset16) ∗
       ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗ ptsToU8 (ptr - 4#64) .full 0#8 ∗ R6) by sep_frame)
    (wpOps_load_u64_erased (addr := metaAddr + 16#64)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64]) ?_)
  wp_erased_pure
  exact blk11_term_step (by rw [hgrp_eq]; exact beq_self_eq_true _) h13

/-- Steps blocks `6 -> 11 -> 13`: reads IB header (`[ptr-4]`, `[ptr-3]`, `[ptr-2]`) and chains
    into `aligned_alloc_wp_blk11`. -/
private theorem aligned_alloc_wp_blk6_11 {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {groupAddr metaAddr ptr alignEffBv : BitVec 64} {idx req remSlack offset16 : Nat} {R6 : SepProp}
    (hidx_lt32 : idx < 32) (hoff_lt16 : offset16 < 2 ^ 16)
    (hgrp_eq : ptr + (0xfffffffffffffff0#64 -
      BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 offset16) <<< 4)) = groupAddr)
    (h13 : (ptsToU64 (metaAddr + 16#64) .full groupAddr ∗
        ptsToU64 groupAddr .full metaAddr ∗
        ptsToU16 (ptr - 2#64) .full (BitVec.ofNat 16 offset16) ∗
        ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
        ptsToU8 (ptr - 4#64) .full 0#8 ∗ R6) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab post tailPost (fun out _ => onExit out)
        13 [.int .w64 ptr, .int .w64 metaAddr, .int .w64 (BitVec.ofNat 64 idx),
            .int .w64 (BitVec.ofNat 64 req), .int .w64 alignEffBv,
            .int .w64 (BitVec.ofNat 64 offset16), .int .w64 groupAddr]) :
    (ptsToU8 (ptr - 4#64) .full 0#8 ∗
     ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
     ptsToU16 (ptr - 2#64) .full (BitVec.ofNat 16 offset16) ∗
     ptsToU64 groupAddr .full metaAddr ∗ ptsToU64 (metaAddr + 16#64) .full groupAddr ∗ R6) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab post tailPost (fun out _ => onExit out)
      6 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 req), .int .w64 alignEffBv] := by
  have hoff_ze : BitVec.zeroExtend 64 (BitVec.ofNat 16 offset16) = BitVec.ofNat 64 offset16 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, Nat.mod_eq_of_lt hoff_lt16,
      Nat.mod_eq_of_lt (Nat.lt_trans hoff_lt16 (by decide : 2 ^ 16 < 2 ^ 64))]
  wp_erased_enter_l2
  wp_erased_pure
  refine wpOps_load_u8_erased (addr := ptr - 4#64) (by exact add_neg4_eq_sub4 ptr) ?_
  wp_erased_pure
  refine Entails.trans (show _ ⊢ ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
      (ptsToU8 (ptr - 4#64) .full 0#8 ∗ ptsToU16 (ptr - 2#64) .full (BitVec.ofNat 16 offset16) ∗
       ptsToU64 groupAddr .full metaAddr ∗ ptsToU64 (metaAddr + 16#64) .full groupAddr ∗ R6) by sep_frame)
    (wpOps_load_u8_erased (addr := ptr - 3#64) (by exact add_neg3_eq_sub3 ptr) ?_)
  wp_erased_pure
  refine Entails.trans (show _ ⊢ ptsToU16 (ptr - 2#64) .full (BitVec.ofNat 16 offset16) ∗
      (ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗ ptsToU8 (ptr - 4#64) .full 0#8 ∗
       ptsToU64 groupAddr .full metaAddr ∗ ptsToU64 (metaAddr + 16#64) .full groupAddr ∗ R6) by sep_frame)
    (wpOps_load_u16_erased (addr := ptr - 2#64) (by exact add_neg2_eq_sub2 ptr) ?_)
  wp_erased_pure
  wp_erased_term
  rw [aa_ibHdrByte_and31_zext hidx_lt32, hoff_ze]
  simp only [show BitVec.zeroExtend 32 0#8 = 0#32 from rfl, beq_self_eq_true, ↓reduceIte]
  exact aligned_alloc_wp_blk11 hgrp_eq h13

private theorem aa_mem_userAllocIds {g : Pure.GroupDesc} {idx allocId r o : Nat}
    (hidx : idx < g.slots.length) (hsl : g.slots[idx]'hidx = .userAlloc allocId r o) :
    allocId ∈ Pure.userAllocIds g := by
  unfold Pure.userAllocIds; rw [List.mem_filterMap]
  exact ⟨.userAlloc allocId r o, by rw [← hsl]; exact List.getElem_mem hidx, rfl⟩

private theorem aa_userAlloc_unique {st : Pure.MallocngState}
    {gPos1 idx1 r1 o1 gPos2 idx2 r2 o2 allocId : Nat}
    (hinv : Pure.MallocngStateInv st)
    (hg1 : gPos1 < st.groups.length) (hi1 : idx1 < (st.groups[gPos1]'hg1).slots.length)
    (hs1 : (st.groups[gPos1]'hg1).slots[idx1]'hi1 = .userAlloc allocId r1 o1)
    (hg2 : gPos2 < st.groups.length) (hi2 : idx2 < (st.groups[gPos2]'hg2).slots.length)
    (hs2 : (st.groups[gPos2]'hg2).slots[idx2]'hi2 = .userAlloc allocId r2 o2) :
    gPos1 = gPos2 ∧ idx1 = idx2 ∧ r1 = r2 ∧ o1 = o2 := by
  have hnd_all : (st.groups.flatMap Pure.userAllocIds).Nodup :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hdisj : ∀ {a b : Nat} (ha : a < st.groups.length) (hb : b < st.groups.length),
      a < b → allocId ∈ Pure.userAllocIds (st.groups[a]'ha) →
      allocId ∈ Pure.userAllocIds (st.groups[b]'hb) → False := by
    intro a b ha hb hlt hma hmb
    have hsp : st.groups = st.groups.take a ++ (st.groups[a]'ha) :: st.groups.drop (a + 1) := by
      have := List.take_append_drop a st.groups
      rw [List.drop_eq_getElem_cons ha] at this; exact this.symm
    have hnd' := hnd_all
    rw [hsp, List.flatMap_append, List.flatMap_cons, List.nodup_append, List.nodup_append] at hnd'
    have hmem_drop : st.groups[b]'hb ∈ st.groups.drop (a + 1) := by
      have hbl : b - (a + 1) < (st.groups.drop (a + 1)).length := by simp; omega
      have hget : (st.groups.drop (a + 1))[b - (a + 1)]'hbl = st.groups[b]'hb := by
        simp [List.getElem_drop, show (a + 1) + (b - (a + 1)) = b by omega]
      rw [← hget]; exact List.getElem_mem hbl
    have hmem_fm : allocId ∈ (st.groups.drop (a + 1)).flatMap Pure.userAllocIds :=
      List.mem_flatMap.mpr ⟨st.groups[b]'hb, hmem_drop, hmb⟩
    exact hnd'.2.1.2.2 allocId hma allocId hmem_fm rfl
  have hg_eq : gPos1 = gPos2 := by
    rcases Nat.lt_trichotomy gPos1 gPos2 with hlt | heq | hgt
    · exact False.elim (hdisj hg1 hg2 hlt (aa_mem_userAllocIds hi1 hs1) (aa_mem_userAllocIds hi2 hs2))
    · exact heq
    · exact False.elim (hdisj hg2 hg1 hgt (aa_mem_userAllocIds hi2 hs2) (aa_mem_userAllocIds hi1 hs1))
  subst hg_eq
  let g := st.groups[gPos1]'hg1
  have hnd_g : (Pure.userAllocIds g).Nodup := by
    have hsp : st.groups = st.groups.take gPos1 ++ g :: st.groups.drop (gPos1 + 1) := by
      have := List.take_append_drop gPos1 st.groups
      rw [List.drop_eq_getElem_cons hg1] at this; exact this.symm
    have hnd' := hnd_all
    rw [hsp, List.flatMap_append, List.flatMap_cons, List.nodup_append, List.nodup_append] at hnd'
    exact hnd'.2.1.1
  have hslot_disj : ∀ {a b : Nat} (ha : a < g.slots.length) (hb : b < g.slots.length)
      {ra oa rb ob : Nat}, a < b →
      g.slots[a]'ha = .userAlloc allocId ra oa → g.slots[b]'hb = .userAlloc allocId rb ob → False := by
    intro a b ha hb ra oa rb ob hlt hsa hsb
    have hsp : g.slots = g.slots.take a ++ (g.slots[a]'ha) :: g.slots.drop (a + 1) := by
      have := List.take_append_drop a g.slots
      rw [List.drop_eq_getElem_cons ha] at this; exact this.symm
    have hnd' := hnd_g; unfold Pure.userAllocIds at hnd'
    rw [hsp, List.filterMap_append, List.filterMap_cons, hsa] at hnd'
    dsimp only at hnd'
    rw [List.nodup_append, List.nodup_cons] at hnd'
    have hmem_drop : g.slots[b]'hb ∈ g.slots.drop (a + 1) := by
      have hbl : b - (a + 1) < (g.slots.drop (a + 1)).length := by simp; omega
      have hget : (g.slots.drop (a + 1))[b - (a + 1)]'hbl = g.slots[b]'hb := by
        simp [List.getElem_drop, show (a + 1) + (b - (a + 1)) = b by omega]
      rw [← hget]; exact List.getElem_mem hbl
    have hmem_fm : allocId ∈ (g.slots.drop (a + 1)).filterMap (fun s => match s with | .userAlloc id _ _ => some id | _ => none) := by
      rw [List.mem_filterMap]; exact ⟨g.slots[b]'hb, hmem_drop, by rw [hsb]⟩
    exact hnd'.2.1.1 hmem_fm
  have hi_eq : idx1 = idx2 := by
    rcases Nat.lt_trichotomy idx1 idx2 with hlt | heq | hgt
    · exact False.elim (hslot_disj hi1 hi2 hlt hs1 hs2)
    · exact heq
    · exact False.elim (hslot_disj hi2 hi1 hgt hs2 hs1)
  subst hi_eq
  have hEq : Pure.SlotStatus.userAlloc allocId r1 o1 = .userAlloc allocId r2 o2 := hs1.symm.trans hs2
  cases hEq; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Generalized blocks `5 -> 6 -> 11 -> 13 -> 24 -> 9` stepper over `MallocngBlockWithId` +
    `mmapOpenHeapSepAt vg`, supporting both slotted (`sc < 48`) and individual-`mmap` (`sc = MMAP_SC`). -/
private theorem aligned_alloc_wp_after_malloc_5_gen {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {γ : GName} {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (hSymCtx : envCtx.symAddr 2 = pl.symAddr "__malloc_context")
    (hSymSc : envCtx.symAddr 3 = pl.symAddr "__malloc_size_classes")
    {st : Pure.MallocngState} {retiredIds : List Nat}
    {gPos0 idx0 allocId align req req' off0 physRem slotsRem : Nat} {ptr0 : BitVec 64}
    (hinv : Pure.MallocngStateInv st)
    (hgPos0 : gPos0 < st.groups.length) (hidx0 : idx0 < (st.groups[gPos0]'hgPos0).slots.length)
    (hsl0 : (st.groups[gPos0]'hgPos0).slots[idx0]'hidx0 = .userAlloc allocId req' off0)
    (ha : IsPow2Align align) (hreq1 : 1 ≤ req) (hreq'_eq : req' = alignedAllocEffReq align req)
    (hptr0_nz : ptr0 ≠ 0#64) (hptr0_al : ptr0.toNat % 16 = 0)
    (hptr0_va : ptr0.toNat + req' ≤ USER_VA_LIMIT)
    (hbounds :
      ptr0 = (st.groups[gPos0]'hgPos0).slotAddr idx0 + BitVec.ofNat 64 (16 * off0) →
      let g := st.groups[gPos0]'hgPos0
      let adj := ((0#64 - ptr0) &&& (BitVec.ofNat 64 (Nat.max align 16) - 1#64)).toNat
      let offNew := off0 + adj / 16
      let st'' := Pure.inPlaceResizeState st gPos0 idx0 allocId req offNew
      let newInfo : Pure.BlockInfo :=
        { ptr := g.slotAddr idx0 + BitVec.ofNat 64 (16 * offNew), reqSize := req,
          groupId := g.groupId, slotIdx := idx0, offUnits := offNew, sc := g.sc, mapPages := g.mapPages }
      16 * offNew + req + 4 ≤ g.stride ∧
      idx0 * (g.stride / 16) + offNew ≤ 65535 ∧
      offNew ≤ 65535 ∧
      (g.stride - 4) - (16 * offNew + req) < 2 ^ 31 ∧
      st''.allocTable = (fun k' => if k' = allocId then some (Pure.encodeBlockInfo newInfo) else st.allocTable k'))
    (hret :
      ptr0 = (st.groups[gPos0]'hgPos0).slotAddr idx0 + BitVec.ofNat 64 (16 * off0) →
      let alignEff := Nat.max align 16
      let adj := ((0#64 - ptr0) &&& (BitVec.ofNat 64 alignEff - 1#64)).toNat
      let pNew := ptr0 + BitVec.ofNat 64 adj
      let offNew := off0 + adj / 16
      let st'' := Pure.inPlaceResizeState st gPos0 idx0 allocId req offNew
      (|==> (ptsToUninit pNew req ∗ MallocngBlockWithId γ allocId pNew req ∗
          mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem)) ⊢
      post [.int .w64 pNew]) :
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
      ptsToUninit ptr0 req' ∗ MallocngBlockWithId γ allocId ptr0 req' ∗
      mmapOpenHeapSepAt vg γ pl st retiredIds physRem slotsRem) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab post tailPost (fun out _ => onExit out)
      5 [.int .w64 ptr0, .int .w64 (BitVec.ofNat 64 req),
         .int .w64 (BitVec.ofNat 64 (Nat.max align 16))] := by
  unfold MallocngBlockWithId mmapOpenHeapSepAt allocMetaStateSepAt
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine sepExists_elim fun info => ?_
  refine assertPureEnt
    (φ := ptr0 ≠ 0#64 ∧ ptr0.toNat % 16 = 0 ∧ ptr0.toNat + req' ≤ 2 ^ 64 ∧ info.ptr = ptr0 ∧ info.reqSize = req')
    (by sep_frame) fun ⟨_, _, hptr_64, hinfo_ptr, hinfo_req⟩ => ?_
  refine assertPureEnt (φ := st.allocTable allocId = some (Pure.encodeBlockInfo info))
    (transR_ent (Entails.trans (sepConj_elim_left _ _) ghostNatMap_lookup)
      (pullR_ent (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl))) fun htbl => ?_
  have hreq_lt : info.reqSize < 2 ^ 64 := by
    have : ptr0.toNat ≠ 0 := fun h => hptr0_nz (BitVec.eq_of_toNat_eq h)
    rw [hinfo_req]; omega
  obtain ⟨gPos, idx, hgPos, hidx, off, _, hsl_raw, hptr_raw, hgw⟩ := Pure.lookupUserAlloc hinv hreq_lt htbl
  have hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req' off := by rwa [hinfo_req] at hsl_raw
  have ⟨hg_eq, hi_eq, _, hoff_eq⟩ := aa_userAlloc_unique hinv hgPos hidx hsl hgPos0 hidx0 hsl0
  subst hg_eq; subst hi_eq; subst hoff_eq
  have hptr0 : ptr0 = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) := by
    rwa [hinfo_ptr] at hptr_raw
  have ⟨hfitNew, hoff16New_le, hoffNew_le, hremNew_lt, htbl''⟩ := hbounds hptr0
  let g := st.groups[gPos]'hgPos
  let remSlack0 := (g.stride - 4) - (16 * off + req')
  let offset16 := idx * (g.stride / 16) + off
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hidx_lt32 : idx < 32 := Nat.lt_of_le_of_lt (Nat.le_trans hsf.idx_le_act hsf.act_le_last) hsf.last_lt32
  have hslot_eq : slotSep g (g.slots[idx]'hidx, idx) =
      (ptsTo (ptr0 - 4#64) .full (Pure.ibHeaderBytes idx remSlack0 offset16) ∗
       activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
       activeSlotSuffixSep (ptr0 + BitVec.ofNat 64 req') (g.slotEndAddr idx) remSlack0) := by
    dsimp only [g] at hsl ⊢; rw [hsl]; unfold slotSep; dsimp only [remSlack0, offset16]
    have hexp := activeSlotPrefixSep_expose_ibHdr (g.slotAddr idx) idx
      ((g.stride - 4) - (16 * off + req')) (idx * (g.stride / 16)) off
    dsimp only at hexp; rw [← hptr0] at hexp
    rw [hexp, show g.slotAddr idx + BitVec.ofNat 64 (16 * off + req') = ptr0 + BitVec.ofNat 64 req' by
      rw [hptr0, BitVec.add_assoc, ← BitVec.ofNat_add], sepConj_assoc]
  have hgroups_eq : sepList (groupSepAt vg) st.groups =
      (slotSep g (g.slots[idx]'hidx, idx) ∗ groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
        sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
        sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) := by
    rw [sepList_extract (groupSepAt vg) st.groups gPos hgPos, groupSepAt_extract_slot (vg := vg) g idx hidx]
    unfold Pure.eraseAt; sep_perm
  obtain ⟨ma, hma_mem, k, hk_lt, hmeta_eq⟩ := hgw.2.2.1
  obtain ⟨maIdx, hmaIdx, hma_get⟩ := List.mem_iff_getElem.mp hma_mem
  obtain ⟨HdrRest, hhdr_eq⟩ : ∃ HdrRest, groupHdrOnlySep g = (ptsToU64 g.groupAddr .full g.metaAddr ∗ HdrRest) := ⟨_, rfl⟩
  obtain ⟨CtxRest, hctx_eq⟩ : ∃ CtxRest, mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st =
      (ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗ CtxRest) := ⟨_, rfl⟩
  obtain ⟨MaRest, hma_eq_sep⟩ : ∃ MaRest : SepProp,
      sepList (metaAreaSep st.secret) st.metaAreas = (ptsToU64 ma.base .full st.secret ∗ MaRest) := by
    rw [sepList_extract (metaAreaSep st.secret) st.metaAreas maIdx hmaIdx, hma_get]
    unfold metaAreaSep; rw [sepConj_assoc]; exact ⟨_, rfl⟩
  rw [hgroups_eq, hslot_eq, hhdr_eq, hctx_eq, hma_eq_sep]; unfold groupMetaOnlySep
  -- Block 5 (`(ptr0 &&& 15) != 0` is false)
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  rw [and_0xf_zero_aa hptr0_al]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- Bundle untouched heap tail into one opaque `HeapRest` so every `sep_frame` is tiny.
  let HeapRest : SepProp :=
    ptsToU64 g.metaAddr .full g.prevMeta ∗ ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
    HdrRest ∗ sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
    sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
    CtxRest ∗ brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
    protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
    MaRest ∗ sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
    physMem physRem ∗ vaSlotsAt vg slotsRem ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32
  let R6 : SepProp :=
    RODataAtomLoaded malloc_size_classesAtom pl ∗
    aaMetaRestSep pl st ma g
      (activeSlotSuffixSep (ptr0 + BitVec.ofNat 64 req') (g.slotEndAddr idx) remSlack0 ∗
       ptsToUninit ptr0 req' ∗ activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
       ghostNatMapAuth γ st.allocTable ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
       HeapRest)
  have hoff_lt16 : offset16 < 2 ^ 16 := Nat.lt_of_le_of_lt hsf.offset16_le (by decide)
  have hgrp_eq := aa_groupAddr_of_offset16 hptr0 hoff_lt16 hsf.stride_mod16
  rw [ibHeaderBytes_split_b3 ptr0 idx remSlack0 offset16]
  refine Entails.trans (show _ ⊢ ptsToU8 (ptr0 - 4#64) .full 0#8 ∗
      (ptsToU8 (ptr0 - 3#64) .full (Pure.ibHdrByte idx remSlack0) ∗
       ptsToU16 (ptr0 - 2#64) .full (BitVec.ofNat 16 offset16) ∗
       ptsToU64 g.groupAddr .full g.metaAddr ∗ ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ R6) by
    dsimp only [R6, HeapRest, aaMetaRestSep, ptsToU16]; sep_frame)
    (aligned_alloc_wp_blk6_11 hidx_lt32 hoff_lt16 hgrp_eq ?_)
  -- Chain Block 13 (`aligned_alloc_wp_meta_13`) -> Block 24 (`aligned_alloc_wp_slack_24_gen`)
  refine Entails.trans (show _ ⊢ RODataAtomLoaded malloc_size_classesAtom pl ∗
      aaMetaRestSep pl st ma g
        (ptsTo (ptr0 - 4#64) .full (Pure.ibHeaderBytes idx remSlack0 offset16) ∗
         activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
         ptsToUninit ptr0 req' ∗
         activeSlotSuffixSep (ptr0 + BitVec.ofNat 64 req') (g.slotEndAddr idx) remSlack0 ∗
         ptsToU64 g.groupAddr .full g.metaAddr ∗ ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
         ghostNatMapAuth γ st.allocTable ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
         HeapRest) by
    rw [ibHeaderBytes_split_b3 ptr0 idx remSlack0 offset16]
    dsimp only [R6, aaMetaRestSep, ptsToU16]; sep_frame)
    (aligned_alloc_wp_meta_13 hpl hSymCtx hSymSc hinv hgPos hidx hsl hma_mem hk_lt hmeta_eq ?_)
  have hpref0_re : activeSlotPrefixSep (g.slotAddr idx) idx remSlack0 (idx * (g.stride / 16)) off =
      (ptsTo (ptr0 - 4#64) .full (Pure.ibHeaderBytes idx remSlack0 offset16) ∗
       activeSlotOuterPrefixSep (g.slotAddr idx) off) := by
    have hexp := activeSlotPrefixSep_expose_ibHdr (g.slotAddr idx) idx remSlack0 (idx * (g.stride / 16)) off
    dsimp only at hexp; rw [← hptr0] at hexp; exact hexp
  refine Entails.trans (show _ ⊢
      activeSlotPrefixSep (g.slotAddr idx) idx remSlack0 (idx * (g.stride / 16)) off ∗
      ptsToUninit ptr0 req' ∗
      activeSlotSuffixSep (ptr0 + BitVec.ofNat 64 req') (g.slotEndAddr idx) remSlack0 ∗
      (aaMetaRestSep pl st ma g
        (ptsToU64 g.groupAddr .full g.metaAddr ∗ ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
         ghostNatMapAuth γ st.allocTable ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
         HeapRest)) by
    rw [hpref0_re]; dsimp only [aaMetaRestSep]; sep_frame)
    (aligned_alloc_wp_slack_24_gen hinv hgPos hidx hsl hptr0 hptr0_nz hptr0_al hptr0_va ha hreq1 hreq'_eq
      hfitNew hoff16New_le hoffNew_le hremNew_lt ?_)
  -- Return: update ghost map (`info` -> `newInfo`) and repack `st'' = Pure.inPlaceResizeState st gPos idx allocId req offNew`
  let alignEff := Nat.max align 16
  let adj := ((0#64 - ptr0) &&& (BitVec.ofNat 64 alignEff - 1#64)).toNat
  let pNew := ptr0 + BitVec.ofNat 64 adj
  let offNew := off + adj / 16
  let remSlackNew := (g.stride - 4) - (16 * offNew + req)
  let st'' := Pure.inPlaceResizeState st gPos idx allocId req offNew
  let g' : Pure.GroupDesc := { g with slots := g.slots.set idx (.userAlloc allocId req offNew) }
  let newInfo : Pure.BlockInfo :=
    { ptr := pNew, reqSize := req, groupId := g.groupId, slotIdx := idx,
      offUnits := offNew, sc := g.sc, mapPages := g.mapPages }
  have hptr0_va' : ptr0.toNat + alignedAllocEffReq align req ≤ USER_VA_LIMIT := by rwa [← hreq'_eq]
  have ⟨hadj_m16, _, _, _, hpNew_nz, hpNew_16, _, _, _, hpNew_64, _⟩ :=
    aa_adj_facts ha hreq1 hptr0_nz hptr0_al hptr0_va'
  have hpNew_eq_bv : pNew = ptr0 + ((0#64 - ptr0) &&& (BitVec.ofNat 64 alignEff - 1#64)) := by
    dsimp only [pNew, adj]; exact congrArg (ptr0 + ·) (BitVec.eq_of_toNat_eq (by simp))
  rw [← hpNew_eq_bv] at hpNew_nz hpNew_16 hpNew_64
  have hpNew_eq_slot : pNew = g.slotAddr idx + BitVec.ofNat 64 (16 * offNew) := by
    dsimp only [pNew, offNew]
    rw [hptr0, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; change 16 * (adj / 16) = adj at hadj_m16; omega
  have hnewInfo_eq : { newInfo with ptr := g.slotAddr idx + BitVec.ofNat 64 (16 * offNew) } = newInfo := by
    dsimp only [newInfo]; rw [← hpNew_eq_slot]
  rw [hnewInfo_eq] at htbl''
  have hst''_meta : allocMetaStateSepAt vg pl st'' physRem slotsRem =
      allocMetaStateSepAt vg pl st physRem slotsRem := by
    have hfind : ∀ (gs : List Pure.GroupDesc) (p : Nat) (hp : p < gs.length) (gx : Pure.GroupDesc),
        gx.groupId = (gs[p]'hp).groupId → gx.metaAddr = (gs[p]'hp).metaAddr → ∀ gid : Nat,
        ((gs.set p gx).find? (fun q => q.groupId == gid)).map (·.metaAddr) =
        (gs.find? (fun q => q.groupId == gid)).map (·.metaAddr) := by
      intro gs; induction gs with
      | nil => intro _ hp; simp at hp
      | cons x xs ih =>
        intro p hp gx hgid hmeta gid
        cases p with
        | zero =>
          simp only [List.getElem_cons_zero] at hgid hmeta
          simp only [List.set_cons_zero, List.find?, hgid]
          cases (x.groupId == gid) <;> simp [hmeta]
        | succ k =>
          simp only [List.set_cons_succ, List.find?]
          cases (x.groupId == gid)
          · exact ih k (by simpa using hp) gx hgid hmeta gid
          · rfl
    have hst''_eq : st'' = { st with groups := st.groups.set gPos g' } := by
      dsimp only [st'']; unfold Pure.inPlaceResizeState
      rw [List.getElem?_eq_getElem hgPos]
    have hact : ∀ sc : Nat, activeHeadMetaAddr st'' sc = activeHeadMetaAddr st sc := by
      intro sc; rw [hst''_eq]; unfold activeHeadMetaAddr
      cases (st.activeRings.getD sc []).head? with
      | none => rfl
      | some gid =>
        have hf := hfind st.groups gPos hgPos g' rfl rfl gid
        cases h1 : (st.groups.set gPos g').find? (fun q => q.groupId == gid) <;>
          cases h2 : st.groups.find? (fun q => q.groupId == gid) <;>
          simp [h1, h2] at hf ⊢; exact hf
    have hctx_eq' : mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st'' =
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st := by
      unfold mallocCtxSep; simp only [hact]; rw [hst''_eq]
    unfold allocMetaStateSepAt; rw [hctx_eq', hst''_eq]
  have hst''_groups : sepList (groupSepAt vg) st''.groups =
      (slotSep g (.userAlloc allocId req offNew, idx) ∗ groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
        sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
        sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) := by
    have hgrps : st''.groups = st.groups.set gPos g' := by
      dsimp only [st'']; unfold Pure.inPlaceResizeState
      rw [List.getElem?_eq_getElem hgPos]
    rw [hgrps, sepList_extract (groupSepAt vg) (st.groups.set gPos g') gPos (by simpa using hgPos),
      List.getElem_set_self, List.take_set_of_le (Nat.le_refl _),
      List.drop_set_of_lt (Nat.lt_succ_self _), ← groupSepAt_replace_slot g idx hidx (.userAlloc allocId req offNew)]
    unfold Pure.eraseAt; sep_perm
  have hslot_new : slotSep g (.userAlloc allocId req offNew, idx) =
      (activeSlotPrefixSep (g.slotAddr idx) idx remSlackNew (idx * (g.stride / 16)) offNew ∗
       activeSlotSuffixSep (pNew + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlackNew) := by
    unfold slotSep; dsimp only [remSlackNew]
    rw [show g.slotAddr idx + BitVec.ofNat 64 (16 * offNew + req) = pNew + BitVec.ofNat 64 req by
      rw [hpNew_eq_slot, BitVec.add_assoc, ← BitVec.ofNat_add]]
  have hblk_intro : ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ⊢
      MallocngBlockWithId γ allocId pNew req := by
    unfold MallocngBlockWithId
    refine Entails.trans ?_ (sepExists_intro _ newInfo)
    exact pure_sepConj_intro_left ⟨hpNew_nz, hpNew_16, hpNew_64, rfl, rfl⟩ Entails.rfl
  refine Entails.trans (bupd_bind ?_) (hret hptr0)
  let RestOut : SepProp :=
    activeSlotPrefixSep (g.slotAddr idx) idx remSlackNew (idx * (g.stride / 16)) offNew ∗
    ptsToUninit pNew req ∗
    activeSlotSuffixSep (pNew + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlackNew ∗
    aaMetaRestSep pl st ma g
      (ptsToU64 g.groupAddr .full g.metaAddr ∗ ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ HeapRest)
  refine Entails.trans (show _ ⊢
      (ghostNatMapAuth γ st.allocTable ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info)) ∗ RestOut by
    dsimp only [RestOut, aaMetaRestSep]; sep_frame) ?_
  refine Entails.trans
    (sepConj_mono_left _ (ghostNatMap_update (Pure.encodeBlockInfo info) (Pure.encodeBlockInfo newInfo)))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  unfold mmapOpenHeapSepAt
  rw [hst''_meta, hst''_groups, hslot_new, htbl'']
  unfold allocMetaStateSepAt
  rw [hhdr_eq, hctx_eq, hma_eq_sep]; unfold groupMetaOnlySep
  dsimp only [RestOut, HeapRest, aaMetaRestSep]
  exact Entails.trans (by sep_frame) (sepConj_mono_right _ (sepConj_mono_left _ hblk_intro))

/-- Steps blocks `5 -> 6 -> 11 -> 13 -> 24 -> 9` over `MallocngBlockWithId` + `mmapOpenHeapSepAt vg`,
    updating the active slot from `(req', off0)` to `(req, offNew)` for arbitrary power-of-two `align`. -/
private theorem aligned_alloc_wp_after_malloc_5 {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {γ : GName} {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (hSymCtx : envCtx.symAddr 2 = pl.symAddr "__malloc_context")
    (hSymSc : envCtx.symAddr 3 = pl.symAddr "__malloc_size_classes")
    {st : Pure.MallocngState} {retiredIds : List Nat}
    {gPos0 idx0 allocId align req req' off0 physRem slotsRem : Nat} {ptr0 : BitVec 64}
    (hinv : Pure.MallocngStateInv st)
    (hgPos0 : gPos0 < st.groups.length) (hidx0 : idx0 < (st.groups[gPos0]'hgPos0).slots.length)
    (hsl0 : (st.groups[gPos0]'hgPos0).slots[idx0]'hidx0 = .userAlloc allocId req' off0)
    (hsc48 : (st.groups[gPos0]'hgPos0).sc < 48)
    (hch : SlottedSizeClassChoice req' (st.groups[gPos0]'hgPos0).sc)
    (hoff0 : off0 < 256)
    (ha : IsPow2Align align) (hreq1 : 1 ≤ req) (hreq'_eq : req' = alignedAllocEffReq align req)
    (hreq'_lt : req' < Pure.MMAP_THRESHOLD)
    (hptr0_nz : ptr0 ≠ 0#64) (hptr0_al : ptr0.toNat % 16 = 0)
    (hptr0_va : ptr0.toNat + req' ≤ USER_VA_LIMIT)
    (hret :
      ptr0 = (st.groups[gPos0]'hgPos0).slotAddr idx0 + BitVec.ofNat 64 (16 * off0) →
      let alignEff := Nat.max align 16
      let adj := ((0#64 - ptr0) &&& (BitVec.ofNat 64 alignEff - 1#64)).toNat
      let pNew := ptr0 + BitVec.ofNat 64 adj
      let offNew := off0 + adj / 16
      let st'' := Pure.inPlaceResizeState st gPos0 idx0 allocId req offNew
      (|==> (ptsToUninit pNew req ∗ MallocngBlockWithId γ allocId pNew req ∗
          mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem)) ⊢
      post [.int .w64 pNew]) :
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
      ptsToUninit ptr0 req' ∗ MallocngBlockWithId γ allocId ptr0 req' ∗
      mmapOpenHeapSepAt vg γ pl st retiredIds physRem slotsRem) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab post tailPost (fun out _ => onExit out)
      5 [.int .w64 ptr0, .int .w64 (BitVec.ofNat 64 req),
         .int .w64 (BitVec.ofNat 64 (Nat.max align 16))] := by
  refine aligned_alloc_wp_after_malloc_5_gen hpl hSymCtx hSymSc hinv hgPos0 hidx0 hsl0
    ha hreq1 hreq'_eq hptr0_nz hptr0_al hptr0_va (fun hptr0 => ?_) hret
  have hstride_lt : (st.groups[gPos0]'hgPos0).stride < 2 ^ 31 :=
    hinv.stride_lt_2pow31 _ (List.getElem_mem hgPos0) hsc48
  have ⟨hfitNew, hoffNew_lt_u, hoff16New_le, hoffNew_le, _⟩ :=
    aa_offNew_bounds hinv hgPos0 hidx0 hsl0 hsc48 hch hoff0 hptr0 ha hreq1 hreq'_eq
  have hreq_lt_thr : req < Pure.MMAP_THRESHOLD :=
    Nat.lt_of_le_of_lt (by rw [hreq'_eq]; exact alignedAllocEffReq_ge) hreq'_lt
  have ⟨_, htbl'', _, _⟩ :=
    alignedAdjust_inv hinv hgPos0 hidx0 hsl0 hsc48 hreq_lt_thr hoffNew_lt_u hfitNew
  exact ⟨hfitNew, hoff16New_le, hoffNew_le, by omega, htbl''⟩

private def mallocOpenV4Spec (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (fastSmall : Bool) : V4CallSpec SepProp where
  cc := ccId1_1
  pre := fun args =>
    match args with
    | [.int .w64 reqBv] =>
      let req := reqBv.toNat
      (match fastSmall with
       | false =>
         ⌜1 ≤ req ∧ req < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
           Pure.mallocPhysCost req ≤ physBudget ∧ Pure.mallocSlotsCost req ≤ slotsBudget ∧
           4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg ∧
           metaShiftGuardAt vg st 25⌝
       | true =>
         ⌜1 ≤ req ∧ req < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
           (∀ sc, SlottedSizeClassChoice req sc → AllocSlotFastSmallPre sc req st physBudget slotsBudget) ∧
           4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg⌝) ∗
      mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 reqBv], [.int .w64 ptr] =>
      let req := reqBv.toNat
      ∃ₛ (allocId : Nat) (st'' : Pure.MallocngState) (physRem slotsRem : Nat),
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
          SlottedOpenIdStepAt vg fastSmall req physBudget slotsBudget st st'' allocId physRem slotsRem⌝ ∗
        ptsToUninit ptr req ∗ MallocngBlockWithId γ allocId ptr req ∗
        mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem
    | _, _ => ⌜False⌝

/-- Full V4 `wpFnTerm` proof of `alignedAlloc_l2` for arbitrary power-of-two `align ≤ 65536`
    on the slotted path (`req' = req + max align 16 - 16 < MMAP_THRESHOLD`). -/
private theorem alignedAlloc_l2_allocas : alignedAlloc_l2.allocas = [] := rfl

private theorem aligned_alloc_wp_entry_0 {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {γ : GName} {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (hSymRep : envCtx.symAddr 0 = pl.symAddr "__malloc_replaced")
    (hSymCtx : envCtx.symAddr 2 = pl.symAddr "__malloc_context")
    (hSymSc : envCtx.symAddr 3 = pl.symAddr "__malloc_size_classes")
    {st : Pure.MallocngState} {retiredIds : List Nat}
    {physBudget slotsBudget : Nat} {fastSmall : Bool}
    (hCallMalloc : envCtx.calls 1 1
      (mallocOpenV4Spec vg γ pl st retiredIds physBudget slotsBudget fastSmall))
    (hmeta_guard : fastSmall = false → metaShiftGuardAt vg st 25)
    (stackNeed : Nat) (rb : MachineRegs) :
    let alignBv := rb.x0; let reqBv := rb.x1
    let postFn : List Val → SepProp := fun rets =>
      match rets with
      | [.int .w64 ptr] =>
        let align := alignBv.toNat; let req := reqBv.toNat
        ∃ₛ (allocId : Nat) (st'' : Pure.MallocngState) (physRem slotsRem : Nat),
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
            ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
            AlignedSlottedOpenIdStepAt vg fastSmall align req physBudget slotsBudget st st'' allocId physRem slotsRem⌝ ∗
          ptsToUninit ptr req ∗ MallocngBlockWithId γ allocId ptr req ∗
          mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem
      | _ => ⌜False⌝
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
      (alignedAllocPow2OpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).pre rb) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab
      (fun rets => |==> (allocaRes alignedAlloc_l2.allocas ab ∗ postFn rets))
      (fun rets => |==> (allocaRes alignedAlloc_l2.allocas ab ∗ postFn rets))
      (fun out _ => onExit out)
      [.int .w64 alignBv, .int .w64 reqBv] := by
  intro alignBv reqBv postFn
  let req' := alignedAllocEffReq alignBv.toNat reqBv.toNat
  let mPre : Prop := if fastSmall then
      ∀ sc, SlottedSizeClassChoice req' sc →
        AllocSlotFastSmallPre sc req' st physBudget slotsBudget
    else
      Pure.mallocPhysCost req' ≤ physBudget ∧ Pure.mallocSlotsCost req' ≤ slotsBudget
  have hpre_split :
      (alignedAllocPow2OpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).pre rb ⊢
      ⌜IsPow2Align alignBv.toNat ∧ 1 ≤ reqBv.toNat ∧ req' < Pure.MMAP_THRESHOLD ∧
        Pure.MallocngStateInv st ∧ mPre ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg⌝ ∗
      mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget := by
    cases fastSmall
    · dsimp only [alignedAllocPow2OpenIdSpecAt, mPre, req', alignBv, reqBv]
      exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
        pure_sepConj_intro_left ⟨h1, h2, h3, h4, ⟨h5, h6⟩, h7⟩ Entails.rfl
    · dsimp only [alignedAllocPow2OpenIdSpecAt, mPre, req', alignBv, reqBv]
      exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6⟩ =>
        pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6⟩ Entails.rfl
  refine Entails.trans (sepConj_mono_right _ hpre_split) ?_
  refine Entails.trans
    (show _ ⊢ ⌜IsPow2Align alignBv.toNat ∧ 1 ≤ reqBv.toNat ∧ req' < Pure.MMAP_THRESHOLD ∧
        Pure.MallocngStateInv st ∧ mPre ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg⌝ ∗
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
        mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget) by sep_frame)
    (pure_sepConj_elim_left fun ⟨ha, hreq1, hlt, hinv, hmpre, hcap⟩ => ?_)
  have hreq_lt : reqBv.toNat < Pure.MMAP_THRESHOLD :=
    Nat.lt_of_le_of_lt alignedAllocEffReq_ge hlt
  have hreq'1 : 1 ≤ req' := Nat.le_trans hreq1 alignedAllocEffReq_ge
  have hreq'_64 : req' < 2 ^ 64 := by
    have : Pure.MMAP_THRESHOLD = 131052 := rfl; omega
  have hreq'_toNat : (BitVec.ofNat 64 req').toNat = req' := by
    simp [Nat.mod_eq_of_lt hreq'_64]
  have ⟨hand0, hneg_and⟩ := aa_align_pow2 ha
  -- Block 0 (`align` power-of-2 check)
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  rw [hand0, hneg_and]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- Block 1 (`align + req` overflow / upper bound check)
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  simp only [BitVec.zero_or]
  have ⟨hule_not, hule_max⟩ := aa_blk1_bounds ha hreq_lt
  rw [hule_not, hule_max]
  simp only [↓reduceIte, Bool.false_and, Bool.false_eq_true]
  -- Block 2 (`__malloc_replaced == 0`)
  wp_erased_enter_l2
  wp_erased_pure
  refine Entails.trans (show _ ⊢ ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
       allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
       ghostNatMapAuth γ st.allocTable ∗
       sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
       ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
       sepList (groupSepAt vg) st.groups) by unfold mmapOpenHeapSepAt; sep_frame)
    (wpOps_load_u32_erased (addr := pl.atomAddr malloc_replacedAtom.id)
      (by change (envCtx.symAddr 0 &&& _) + (envCtx.symAddr 0 &&& _) = _
          rw [hSymRep, page_hi_add_lo, hpl.sym_malloc_replaced]) ?_)
  wp_erased_pure
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  -- Block 4 (`align_eff = max align 16`, `arg0 = req'`, call `__libc_malloc_impl`)
  wp_erased_enter_l2
  wp_erased_pure
  have halign_eff := aa_blk4_align_eff ha
  have heff_req : reqBv - 16#64 + BitVec.ofNat 64 (Nat.max alignBv.toNat 16) = BitVec.ofNat 64 req' :=
    aa_blk4_eff_req ha hlt
  refine Entails.trans ?_ (wpOps_cons_call_1_erased (P := RODataAtomLoaded malloc_size_classesAtom pl)
    (QPost := fun ptr0 =>
      ∃ₛ (allocId : Nat) (st1 : Pure.MallocngState) (physRem slotsRem : Nat),
        ⌜ptr0 ≠ 0#64 ∧ ptr0.toNat % 16 = 0 ∧ ptr0.toNat + req' ≤ USER_VA_LIMIT ∧
          ptr0.toNat + req' ≤ 2 ^ 64 ∧
          SlottedOpenIdStepAt vg fastSmall req' physBudget slotsBudget st st1 allocId physRem slotsRem⌝ ∗
        ptsToUninit ptr0 req' ∗ MallocngBlockWithId γ allocId ptr0 req' ∗
        mmapOpenHeapSepAt vg γ pl st1 retiredIds physRem slotsRem)
    hCallMalloc ?_ ?_ ?_)
  · simp only [envGetList, envGet, List.getD, List.getElem?_cons_zero,
      List.map, Option.getD, mallocOpenV4Spec]
    rw [halign_eff, heff_req, hreq'_toNat]
    refine Entails.trans (show _ ⊢ mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget ∗
        RODataAtomLoaded malloc_size_classesAtom pl by unfold mmapOpenHeapSepAt; sep_frame)
      (sepConj_mono_left _ ?_)
    cases fastSmall
    · exact pure_sepConj_intro_left ⟨hreq'1, hlt, hinv, hmpre.1, hmpre.2, hcap, hmeta_guard rfl⟩ Entails.rfl
    · exact pure_sepConj_intro_left ⟨hreq'1, hlt, hinv, hmpre, hcap⟩ Entails.rfl
  · intro ptr0
    simp only [envGetList, envGet, List.getD, List.getElem?_cons_zero,
      List.map, Option.getD, mallocOpenV4Spec]
    rw [halign_eff, heff_req, hreq'_toNat]
    exact Entails.refl _
  · intro rets hne
    simp only [envGetList, envGet, List.getD, List.getElem?_cons_zero,
      List.map, Option.getD, mallocOpenV4Spec]
    cases rets with
    | nil => exact Entails.refl _
    | cons r rs =>
      cases rs with
      | nil =>
        cases r with
        | int w v =>
          cases w
          · exact Entails.refl _
          · exact Entails.refl _
          · exact Entails.refl _
          · exact False.elim (hne v rfl)
        | v128 _ | bool _ => exact Entails.refl _
      | cons _ _ => simp only; exact Entails.refl _
  · intro ptr0
    simp only [sepExists_sepConj_left]
    refine sepExists_elim fun allocId => sepExists_elim fun st1 =>
      sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
      (pure_sepConj_elim_left fun ⟨hptr0_nz, hptr0_16, hptr0_va, _, hstep⟩ => ?_)
    obtain ⟨hinv1, hcap1, hpb_le, hsb_le, hna_le, hna_eq, sc, gPos0, st', hgPos', off0, haid_eq,
      hsc48, hch, hok, hex, ⟨hoff0_lt256, hbump⟩, hfit', hst1_eq⟩ := hstep
    obtain ⟨_, hidx0, _, _, hsc_g0, _, _, _, _, _, _, _, _, _⟩ := hok.slot_free_props hsc48
    let g0 := st'.groups[gPos0]'hgPos'
    let idx0 := Pure.ctz32Pure g0.availMask
    let g1 : Pure.GroupDesc :=
      { g0 with availMask := Pure.popLowestBit32 g0.availMask
                slots := g0.slots.set idx0 (.userAlloc st'.nextAllocId req' off0) }
    have hgPos1 : gPos0 < st1.groups.length := by
      rw [hst1_eq]; unfold Pure.commitUserAllocState; simpa using hgPos'
    have hg1_eq : st1.groups[gPos0]'hgPos1 = g1 := by
      simp only [hst1_eq, Pure.commitUserAllocState, List.getElem_set_self, g1, g0, idx0]
    have hidx1 : idx0 < (st1.groups[gPos0]'hgPos1).slots.length := by
      rw [hg1_eq]; simpa [g1, g0, idx0] using hidx0
    have hsl1 : (st1.groups[gPos0]'hgPos1).slots[idx0]'hidx1 = .userAlloc allocId req' off0 := by
      simp only [hg1_eq, g1, List.getElem_set_self, haid_eq]
    have hsc1 : (st1.groups[gPos0]'hgPos1).sc = sc := by rw [hg1_eq]; exact hsc_g0
    wp_erased_pure
    wp_erased_term
    rw [show (ptr0 == 0#64) = false from beq_false_of_ne hptr0_nz,
      show Val.int W.w64 reqBv = Val.int W.w64 (BitVec.ofNat 64 reqBv.toNat) from
        congrArg (Val.int W.w64) (BitVec.eq_of_toNat_eq (by simp)).symm,
      halign_eff]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_frame)
      (aligned_alloc_wp_after_malloc_5 hpl hSymCtx hSymSc hinv1 hgPos1 hidx1 hsl1
        (by rw [hsc1]; exact hsc48) (by rw [hsc1]; exact hch) hoff0_lt256
        ha hreq1 rfl hlt hptr0_nz hptr0_16 hptr0_va fun hptr0_slot => ?_)
    -- Assemble `AlignedSlottedOpenIdStepAt` inside the return `|==>`!
    let alignEff := Nat.max alignBv.toNat 16
    let adj := ((0#64 - ptr0) &&& (BitVec.ofNat 64 alignEff - 1#64)).toNat
    let pNew := ptr0 + BitVec.ofNat 64 adj
    let offNew := off0 + adj / 16
    let st'' := Pure.inPlaceResizeState st1 gPos0 idx0 allocId reqBv.toNat offNew
    have ⟨_, _, _, _, hpNew_nz, hpNew_16, _, hpNew_al, hpNew_va, hpNew_64, _⟩ :=
      aa_adj_facts ha hreq1 hptr0_nz hptr0_16 hptr0_va
    have hpNew_eq_bv : pNew = ptr0 + ((0#64 - ptr0) &&& (BitVec.ofNat 64 alignEff - 1#64)) := by
      dsimp only [pNew, adj]; exact congrArg (ptr0 + ·) (BitVec.eq_of_toNat_eq (by simp))
    rw [← hpNew_eq_bv] at hpNew_nz hpNew_16 hpNew_al hpNew_va hpNew_64
    have ⟨hfitNew, hoffNew_lt_u, _, _, hoffNew_le16⟩ :=
      aa_offNew_bounds hinv1 hgPos1 hidx1 hsl1 (by rw [hsc1]; exact hsc48) (by rw [hsc1]; exact hch)
        hoff0_lt256 hptr0_slot ha hreq1 rfl
    have ⟨hinv'', _, hmeta_len'', hphys_sum''⟩ :=
      alignedAdjust_inv hinv1 hgPos1 hidx1 hsl1 (by rw [hsc1]; exact hsc48) hreq_lt hoffNew_lt_u hfitNew
    have hstep'' : AlignedSlottedOpenIdStepAt vg fastSmall alignBv.toNat reqBv.toNat physBudget slotsBudget
        st st'' allocId physRem slotsRem := by
      refine ⟨hinv'', ?_, hpb_le, hsb_le, hna_le, ?_,
        sc, gPos0, st', hgPos', offNew, haid_eq, hsc48, hch, hok, hex,
        ⟨by rw [← hsc1]; exact hoffNew_lt_u, hoffNew_le16, hbump⟩, ?_, ?_⟩
      · rw [hmeta_len'', hphys_sum'']; exact hcap1
      · dsimp only [st'']; unfold Pure.inPlaceResizeState
        rw [List.getElem?_eq_getElem hgPos1]; exact hna_eq
      · have hstr_eq : (st1.groups[gPos0]'hgPos1).stride = g0.stride := by rw [hg1_eq]; rfl
        rw [← hstr_eq]; exact hfitNew
      · dsimp only [st'']; rw [hst1_eq, haid_eq]
        exact aa_commitUserAlloc_resize hgPos'
    rw [alignedAlloc_l2_allocas]
    dsimp only [allocaRes, allocaResAux, postFn]
    refine bupd_mono ?_
    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ allocId)
    refine Entails.trans ?_ (sepExists_intro _ st'')
    refine Entails.trans ?_ (sepExists_intro _ physRem)
    refine Entails.trans ?_ (sepExists_intro _ slotsRem)
    exact pure_sepConj_intro_left ⟨hpNew_nz, hpNew_16, hpNew_al, hpNew_va, hpNew_64, hstep''⟩
      (by sep_frame)

/-! ## 2b. Dead-Reloc Masking Cert & Lowering Bridge for `aligned_allocAtom` -/

private def alignedAllocMaskedAtom : CodeAtom :=
  { aligned_allocAtom with
    relocs := aligned_allocAtom.relocs.map fun r =>
      if r.offset == 0x90 then { r with target := .sym "__dead_errno_90" false }
      else if r.offset == 0xac then { r with target := .sym "__dead_errno_ac" false }
      else r }

private theorem alignedAllocMasked_cert1 :
    checkArm64Atom alignedAllocMaskedAtom alignedAlloc_ccTable alignedAlloc_hints alignedAlloc_l1 = true := by
  decide +kernel

private theorem alignedAllocMasked_no_tpidr :
    checkAtomNoTpidr alignedAllocMaskedAtom alignedAlloc_hints = true := by
  decide +kernel

private def alignedAllocMaskedPl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    symAddr := fun s =>
      if s == "__dead_errno_90" then
        (pl.veneerAt aligned_allocAtom.id 0x90).getD (pl.symAddr "___errno_location")
      else if s == "__dead_errno_ac" then
        (pl.veneerAt aligned_allocAtom.id 0xac).getD (pl.symAddr "___errno_location")
      else pl.symAddr s
    undefWeak := fun s =>
      if s == "__dead_errno_90" || s == "__dead_errno_ac" then
        pl.undefWeak "___errno_location"
      else pl.undefWeak s
    veneerAt := fun aid off =>
      if aid == aligned_allocAtom.id && (off == 0x90 || off == 0xac) then none
      else pl.veneerAt aid off }

private theorem alignedAlloc_relocs_eq :
    aligned_allocAtom.relocs =
      [⟨0x34, .adrpHi21, .sym "__malloc_replaced" false, 0⟩,
       ⟨0x38, .ldst32Lo12, .sym "__malloc_replaced" false, 0⟩,
       ⟨0x40, .adrpHi21, .sym "__aligned_alloc_replaced" false, 0⟩,
       ⟨0x44, .ldst32Lo12, .sym "__aligned_alloc_replaced" false, 0⟩,
       ⟨0x60, .call26, .sym "__libc_malloc_impl" false, 0⟩,
       ⟨0x90, .call26, .sym "___errno_location" false, 0⟩,
       ⟨0xac, .call26, .sym "___errno_location" false, 0⟩,
       ⟨0x130, .adrpHi21, .sym "__malloc_context" false, 0⟩,
       ⟨0x134, .ldst64Lo12, .sym "__malloc_context" false, 0⟩,
       ⟨0x154, .adrpHi21, .sym "__malloc_size_classes" false, 0⟩,
       ⟨0x158, .addLo12, .sym "__malloc_size_classes" false, 0⟩,
       ⟨0x1a4, .adrpHi21, .sym "__malloc_size_classes" false, 0⟩,
       ⟨0x1a8, .addLo12, .sym "__malloc_size_classes" false, 0⟩] := by
  decide

private theorem alignedAlloc_masked_relocs_eq :
    alignedAllocMaskedAtom.relocs =
      [⟨0x34, .adrpHi21, .sym "__malloc_replaced" false, 0⟩,
       ⟨0x38, .ldst32Lo12, .sym "__malloc_replaced" false, 0⟩,
       ⟨0x40, .adrpHi21, .sym "__aligned_alloc_replaced" false, 0⟩,
       ⟨0x44, .ldst32Lo12, .sym "__aligned_alloc_replaced" false, 0⟩,
       ⟨0x60, .call26, .sym "__libc_malloc_impl" false, 0⟩,
       ⟨0x90, .call26, .sym "__dead_errno_90" false, 0⟩,
       ⟨0xac, .call26, .sym "__dead_errno_ac" false, 0⟩,
       ⟨0x130, .adrpHi21, .sym "__malloc_context" false, 0⟩,
       ⟨0x134, .ldst64Lo12, .sym "__malloc_context" false, 0⟩,
       ⟨0x154, .adrpHi21, .sym "__malloc_size_classes" false, 0⟩,
       ⟨0x158, .addLo12, .sym "__malloc_size_classes" false, 0⟩,
       ⟨0x1a4, .adrpHi21, .sym "__malloc_size_classes" false, 0⟩,
       ⟨0x1a8, .addLo12, .sym "__malloc_size_classes" false, 0⟩] := by
  decide

private theorem alignedAlloc_relocSiteAt_eq_of_ne (off : Nat)
    (h90 : off ≠ 0x90) (hac : off ≠ 0xac) :
    relocSiteAt alignedAllocMaskedAtom.relocs off = relocSiteAt aligned_allocAtom.relocs off := by
  rw [relocSiteAt, relocSiteAt, alignedAlloc_masked_relocs_eq, alignedAlloc_relocs_eq]
  simp only [List.find?, beq_false_of_ne (Ne.symm h90), beq_false_of_ne (Ne.symm hac)]

private theorem alignedAlloc_code_mask (pl : LinkPlacement) :
    CodeAtomLoaded aligned_allocAtom pl ⊢
      CodeAtomLoaded alignedAllocMaskedAtom (alignedAllocMaskedPl pl) := by
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hReal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  have hReal' : codeAtomRealizesSlice alignedAllocMaskedAtom (alignedAllocMaskedPl pl) slice = true := by
    rw [← hReal]
    have hAllEq :
        alignedAllocMaskedAtom.relocs.all
          (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ aligned_allocAtom.bytes.length)) =
        aligned_allocAtom.relocs.all
          (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ aligned_allocAtom.bytes.length)) := by
      rw [alignedAlloc_masked_relocs_eq, alignedAlloc_relocs_eq]
      generalize aligned_allocAtom.bytes.length = bl
      rfl
    refine codeAtomRealizesSlice_congr alignedAllocMaskedAtom aligned_allocAtom
      (alignedAllocMaskedPl pl) pl slice rfl rfl rfl hAllEq ?_
    refine codeAtomRealizesWords_congr alignedAllocMaskedAtom aligned_allocAtom
      (alignedAllocMaskedPl pl) pl (pl.atomAddr aligned_allocAtom.id)
      (fun off => by
        unfold relaxableAdrpAddAt
        by_cases h90 : off = 0x90
        · subst h90; decide
        · by_cases hac : off = 0xac
          · subst hac; decide
          · rw [alignedAlloc_relocSiteAt_eq_of_ne off h90 hac]
            cases hR1 : relocSiteAt aligned_allocAtom.relocs off with
            | none => rfl
            | some r1 =>
              by_cases h1 : r1.kind = .adrpHi21
              · have hMem := List.mem_of_find?_eq_some hR1
                have hOff : r1.offset = off := by simpa using List.find?_some hR1
                have hAll : ∀ r ∈ aligned_allocAtom.relocs, r.kind = .adrpHi21 →
                    r.offset = 0x34 ∨ r.offset = 0x40 ∨ r.offset = 0x130 ∨
                    r.offset = 0x154 ∨ r.offset = 0x1a4 := by decide
                have hOffCases := hAll r1 hMem h1
                have hNext : off + 4 ≠ 0x90 ∧ off + 4 ≠ 0xac := by omega
                simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                  alignedAlloc_relocSiteAt_eq_of_ne (off + 4) hNext.1 hNext.2]
                rfl
              · simp [h1])
      (fun off => by
        have h1 : ∀ r ∈ alignedAllocMaskedAtom.relocs, r.kind ≠ .adrGotPage := by decide
        have h2 : ∀ r ∈ aligned_allocAtom.relocs, r.kind ≠ .adrGotPage := by decide
        have hL : relaxableGotPairAt alignedAllocMaskedAtom off = none := by
          unfold relaxableGotPairAt
          cases hR1 : relocSiteAt alignedAllocMaskedAtom.relocs off with
          | none => rfl
          | some r1 =>
            have hb : (r1.kind != .adrGotPage) = true := bne_iff_ne.mpr (h1 r1 (List.mem_of_find?_eq_some hR1))
            simp [hb]
        have hR : relaxableGotPairAt aligned_allocAtom off = none := by
          unfold relaxableGotPairAt
          cases hR2 : relocSiteAt aligned_allocAtom.relocs off with
          | none => rfl
          | some r2 =>
            have hb : (r2.kind != .adrGotPage) = true := bne_iff_ne.mpr (h2 r2 (List.mem_of_find?_eq_some hR2))
            simp [hb]
        exact hL.trans hR.symm)
      (fun off => by
        have h1 : ∀ r ∈ alignedAllocMaskedAtom.relocs, r.kind ≠ .tlsieAdrGottprelPage21 := by decide
        have h2 : ∀ r ∈ aligned_allocAtom.relocs, r.kind ≠ .tlsieAdrGottprelPage21 := by decide
        have hL : relaxableTlsIePairAt alignedAllocMaskedAtom off = none := by
          unfold relaxableTlsIePairAt
          cases hR1 : relocSiteAt alignedAllocMaskedAtom.relocs off with
          | none => rfl
          | some r1 =>
            have hb : (r1.kind != .tlsieAdrGottprelPage21) = true := bne_iff_ne.mpr (h1 r1 (List.mem_of_find?_eq_some hR1))
            simp [hb]
        have hR : relaxableTlsIePairAt aligned_allocAtom off = none := by
          unfold relaxableTlsIePairAt
          cases hR2 : relocSiteAt aligned_allocAtom.relocs off with
          | none => rfl
          | some r2 =>
            have hb : (r2.kind != .tlsieAdrGottprelPage21) = true := bne_iff_ne.mpr (h2 r2 (List.mem_of_find?_eq_some hR2))
            simp [hb]
        exact hL.trans hR.symm)
      (fun off rd r1 h => by
        unfold relaxableAdrpAddAt at h
        cases hR1 : relocSiteAt alignedAllocMaskedAtom.relocs off with
        | none => simp [hR1] at h
        | some r =>
          have hMem := List.mem_of_find?_eq_some hR1
          have hKind : r.kind = .adrpHi21 := Classical.byContradiction fun hne => by
            simp [hR1, hne] at h
          have hEqR : r1 = r := by
            simp only [hR1, hKind, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
            cases hR2 : relocSiteAt alignedAllocMaskedAtom.relocs (off + 4) with
            | none => simp [hR2] at h
            | some r2 =>
              simp only [hR2] at h
              split at h
              · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
              · cases h
          have hAllT : ∀ r ∈ alignedAllocMaskedAtom.relocs, r.kind = .adrpHi21 →
              r.target = .sym "__malloc_replaced" false ∨
              r.target = .sym "__aligned_alloc_replaced" false ∨
              r.target = .sym "__malloc_context" false ∨
              r.target = .sym "__malloc_size_classes" false := by decide
          rw [hEqR]
          rcases hAllT r hMem hKind with ht | ht | ht | ht <;>
            simp [ht, alignedAllocMaskedPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase])
      (fun off _ _ h => by
        exfalso; unfold relaxableGotPairAt at h
        have hAll : ∀ r ∈ alignedAllocMaskedAtom.relocs, r.kind ≠ .adrGotPage := by decide
        cases hR : relocSiteAt alignedAllocMaskedAtom.relocs off with
        | none => simp [hR] at h
        | some r => simp [hR, hAll r (List.mem_of_find?_eq_some hR)] at h)
      (fun off _ _ h => by
        exfalso; unfold relaxableTlsIePairAt at h
        have hAll : ∀ r ∈ alignedAllocMaskedAtom.relocs, r.kind ≠ .tlsieAdrGottprelPage21 := by decide
        cases hR : relocSiteAt alignedAllocMaskedAtom.relocs off with
        | none => simp [hR] at h
        | some r => simp [hR, hAll r (List.mem_of_find?_eq_some hR)] at h)
      (fun pc off w0 wElf => by
        by_cases h90 : off = 0x90
        · subst h90
          have hr1 : relocSiteAt alignedAllocMaskedAtom.relocs 0x90 =
              some ⟨0x90, .call26, .sym "__dead_errno_90" false, 0⟩ := by decide
          have hr2 : relocSiteAt aligned_allocAtom.relocs 0x90 =
              some ⟨0x90, .call26, .sym "___errno_location" false, 0⟩ := by decide
          rw [hr1, hr2]
          change singleRelocRealizesWord aligned_allocAtom.id (alignedAllocMaskedPl pl) pc 0x90 w0 wElf _ = _
          simp [singleRelocRealizesWord, alignedAllocMaskedPl, LinkPlacement.resolveTarget,
            LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget]
        · by_cases hac : off = 0xac
          · subst hac
            have hr1 : relocSiteAt alignedAllocMaskedAtom.relocs 0xac =
                some ⟨0xac, .call26, .sym "__dead_errno_ac" false, 0⟩ := by decide
            have hr2 : relocSiteAt aligned_allocAtom.relocs 0xac =
                some ⟨0xac, .call26, .sym "___errno_location" false, 0⟩ := by decide
            rw [hr1, hr2]
            change singleRelocRealizesWord aligned_allocAtom.id (alignedAllocMaskedPl pl) pc 0xac w0 wElf _ = _
            simp [singleRelocRealizesWord, alignedAllocMaskedPl, LinkPlacement.resolveTarget,
              LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget]
          · rw [alignedAlloc_relocSiteAt_eq_of_ne off h90 hac]
            cases hR : relocSiteAt aligned_allocAtom.relocs off with
            | none => rfl
            | some r =>
              have hMem := List.mem_of_find?_eq_some hR
              have hAllT : ∀ r ∈ aligned_allocAtom.relocs,
                  r.target = .sym "__malloc_replaced" false ∨
                  r.target = .sym "__aligned_alloc_replaced" false ∨
                  r.target = .sym "__libc_malloc_impl" false ∨
                  r.target = .sym "___errno_location" false ∨
                  r.target = .sym "__malloc_context" false ∨
                  r.target = .sym "__malloc_size_classes" false := by decide
              have hTargets := hAllT r hMem
              have hRes : (alignedAllocMaskedPl pl).resolveTarget r.target r.addend =
                  pl.resolveTarget r.target r.addend := by
                rcases hTargets with ht | ht | ht | ht | ht | ht <;>
                  simp [ht, alignedAllocMaskedPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
              have hWeak : (alignedAllocMaskedPl pl).isUndefWeakTarget r.target =
                  pl.isUndefWeakTarget r.target := by
                rcases hTargets with ht | ht | ht | ht | ht | ht <;>
                  simp [ht, LinkPlacement.isUndefWeakTarget]
              have hVen : (alignedAllocMaskedPl pl).veneerAt aligned_allocAtom.id off =
                  pl.veneerAt aligned_allocAtom.id off := by
                dsimp only [alignedAllocMaskedPl]
                rw [beq_false_of_ne h90, beq_false_of_ne hac]; rfl
              have hGotSlot : (alignedAllocMaskedPl pl).gotSlot r.target = pl.gotSlot r.target := rfl
              change singleRelocRealizesWord aligned_allocAtom.id (alignedAllocMaskedPl pl) pc off w0 wElf r = _
              unfold singleRelocRealizesWord
              dsimp only
              rw [hRes]
              cases r.kind <;> first | rfl | (rw [hWeak, hVen]) | (rw [hGotSlot]))
      _ _ _ _
  exact pure_sepConj_intro_left hReal' (Entails.refl _)

private theorem alignedAlloc_veneers_mask (pl : LinkPlacement)
    (hVen60 : pl.veneerAt aligned_allocAtom.id 0x60 = none) :
    emp ⊢ AtomVeneersLoaded alignedAllocMaskedAtom (alignedAllocMaskedPl pl) := by
  refine atomVeneersLoaded_of_relocs fun r hMem hKind => ?_
  have hAll : ∀ r ∈ alignedAllocMaskedAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset = 0x60 ∨ r.offset = 0x90 ∨ r.offset = 0xac := by decide
  rcases hAll r hMem hKind with h | h | h
  · rw [h]; dsimp only [alignedAllocMaskedPl, alignedAllocMaskedAtom]; simpa using hVen60
  · rw [h]; simp [alignedAllocMaskedPl, alignedAllocMaskedAtom]
  · rw [h]; simp [alignedAllocMaskedPl, alignedAllocMaskedAtom]

private theorem aligned_alloc_lower_l2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (mallocStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hVen60 : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hSymRep : envCtx.symAddr 0 = pl.symAddr "__malloc_replaced")
    (hSymCtx : envCtx.symAddr 2 = pl.symAddr "__malloc_context")
    (hSymSc : envCtx.symAddr 3 = pl.symAddr "__malloc_size_classes")
    (hCallMalloc : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 1 1 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__libc_malloc_impl")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 mallocStack .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr aligned_allocAtom.id) ctx envCtx
      alignedAlloc_cc (32 + mallocStack) .sysv
      (FrameChunksAbLayout alignedAlloc_hints.frameSize alignedAlloc_hints.chunks)
      alignedAlloc_l2 := by
  let pl' := alignedAllocMaskedPl pl
  have hCode' : ctx ⊢ CodeAtomLoaded alignedAllocMaskedAtom pl' :=
    Entails.trans hCode (alignedAlloc_code_mask pl)
  have hVen' : ctx ⊢ AtomVeneersLoaded alignedAllocMaskedAtom pl' :=
    Entails.trans (by sep_frame) (alignedAlloc_veneers_mask pl hVen60)
  have hLowerL1 :
      Arm64AbiLowerSoundTermNoTpidrWith onExit (pl'.atomAddr alignedAllocMaskedAtom.id) ctx envCtx
        alignedAlloc_cc (alignedAlloc_hints.frameSize + mallocStack) .sysv
        (FrameChunksAbLayout alignedAlloc_hints.frameSize alignedAlloc_hints.chunks)
        alignedAlloc_l1 := by
    refine arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit alignedAllocMaskedAtom pl' ctx
      alignedAlloc_ccTable alignedAlloc_cc alignedAlloc_hints alignedAlloc_l1 envCtx
      mallocStack (fun _ => mallocStack)
      rfl (fun _ hl => hl) hCode' hVen' alignedAllocMasked_cert1 alignedAllocMasked_no_tpidr
      (fun _ _ => Nat.le_refl _) ?_ ?_ (hSyms := ?_)
    · intro desc calleeCc sig spec hMem hCc hSig hCall
      simp only [alignedAlloc_hints, List.mem_singleton] at hMem
      subst hMem
      have hCcEq : calleeCc = cc1_1 := Option.some.inj (hCc.symm.trans rfl)
      subst hCcEq
      have hSigEq : sig = CallSig.c 1 1 mallocStack .sysv := Option.some.inj (hSig.symm.trans rfl)
      subst hSigEq
      refine ⟨rfl, ?_⟩
      have hRes : pl'.resolveTarget (.sym "__libc_malloc_impl" false) 0 =
          pl.symAddr "__libc_malloc_impl" := by
        simp [pl', alignedAllocMaskedPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      rw [hRes]
      exact hCallMalloc spec hCall
    · intro desc hMem
      simp only [alignedAlloc_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · simp [hSymRep, pl', alignedAllocMaskedPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      · simp [hSymCtx, pl', alignedAllocMaskedPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
    · intro desc hMem
      simp only [alignedAlloc_hints, List.mem_singleton] at hMem
      subst hMem
      simp [hSymSc, pl', alignedAllocMaskedPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := alignedAlloc_l2) (fnLo := alignedAlloc_l1)
    (hPers := hPers) rfl (Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers alignedAlloc_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    hLowerL1

/-! ## 3. Closed `aligned_alloc` & `posix_memalign` Contracts -/

public section

/-- Core (non-`mremap`, non-`realloc`) closed ID-exposing open-state `AbiCallOk` for
    `aligned_allocAtom` supporting arbitrary power-of-two `align ≤ 65536` on the slotted path
    (`req' = req + max align 16 - 16 < MMAP_THRESHOLD`). -/
theorem aligned_alloc_pow2_open_id_core_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4912) (fastSmall : Bool := false)
    (hsp_need : 928 ≤ stackNeed := by decide)
    (hmeta_guard : fastSmall = false → metaShiftGuardAt vg st 25 := by
      intros
      simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
        metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
      first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocPow2OpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall) := by
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  let mSpec := mallocOpenV4Spec vg γ pl st retiredIds physBudget slotsBudget fastSmall
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun sid =>
        match sid with
        | 0 => pl.symAddr "__malloc_replaced"
        | 2 => pl.symAddr "__malloc_context"
        | 3 => pl.symAddr "__malloc_size_classes"
        | _ => 0#64
      callConvs := alignedAlloc_ccTable
      calls := fun sym ccId sp => sym = 1 ∧ ccId = 1 ∧ sp = mSpec
      callsInd := fun _ _ _ => False }
  have hmalloc := libc_malloc_impl_slotted_id_open_core_ok_at (vg := vg) (γ := γ) hpl deps hctx
    st retiredIds physBudget slotsBudget (stackNeed - 32) fastSmall (by omega)
  have hCallMallocFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "__libc_malloc_impl")
      (V4CallSpec.toCallSpec (CallSig.c 1 1 (stackNeed - 32) .sysv) mSpec) := by
    refine fnSpecAt_of_abiCallOk_v4_cc (callConvToCallSig?_cc1_1 (stackNeed - 32)) rfl (Nat.le_refl _)
      (fun rb => by
        dsimp only [mSpec, mallocOpenV4Spec, readCallConvArgs, cc1_1, aapcs64CallConv, mallocImplSlottedOpenIdSpecAt]
        exact Entails.refl _)
      (fun rb rb' => by
        dsimp only [mSpec, mallocOpenV4Spec, readCallConvArgs, readCallConvRets, cc1_1, aapcs64CallConv,
          mallocImplSlottedOpenIdSpecAt]
        exact Entails.refl _)
      hmalloc
  have hLower := aligned_alloc_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx)
    envCtx (stackNeed - 32) hcode_aa hven_aa_malloc rfl rfl rfl
    (fun spec ⟨_, _, hEq⟩ => by subst hEq; exact hCallMallocFn)
  let baseSpec := alignedAllocPow2OpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall
  let augSpec : AbiSpec :=
    { stackNeed := stackNeed
      pre := fun rb => RODataAtomLoaded malloc_size_classesAtom pl ∗ baseSpec.pre rb
      post := baseSpec.post }
  have hAux : AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx augSpec := by
    refine abiCallOk_of_v4_noTpidrWith_rb
      (post := fun rb rets =>
        match rets with
        | [.int .w64 ptr] =>
          let align := rb.x0.toNat; let req := rb.x1.toNat
          ∃ₛ (allocId : Nat) (st'' : Pure.MallocngState) (physRem slotsRem : Nat),
            ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
              ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
              AlignedSlottedOpenIdStepAt vg fastSmall align req physBudget slotsBudget st st'' allocId physRem slotsRem⌝ ∗
            ptsToUninit ptr req ∗ MallocngBlockWithId γ allocId ptr req ∗
            mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem
        | _ => ⌜False⌝)
      (by dsimp only [augSpec]; omega)
      (fun rb rb' _ => by
        dsimp only [augSpec, baseSpec, alignedAllocPow2OpenIdSpecAt, readCallConvRets, alignedAlloc_cc, Arm64Loc.x0]
        exact Entails.refl _)
      hLower
      (fun rb ab _ => by
        rw [alignedAlloc_l2_allocas]
        dsimp only [augSpec, baseSpec, readCallConvArgs, alignedAlloc_cc, Arm64Loc.x0, Arm64Loc.x1,
          allocaRes, allocaResAux]
        refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
        exact aligned_alloc_wp_entry_0 hpl rfl rfl rfl (show envCtx.calls 1 1 mSpec from ⟨rfl, rfl, rfl⟩)
          hmeta_guard stackNeed rb)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  refine Reaches.dupl_pers (Reaches.mono_pre ?_ (hAux rb0 stackNeed hsp0 (Nat.le_refl _)))
  exact Entails.trans (sepConj_mono_left _ hsc_ro) (by dsimp only [augSpec, baseSpec]; sep_frame)

/-- Closed ID-exposing open-state `AbiCallOk` for `aligned_allocAtom` (arbitrary pow2 `align ≤ 65536`). -/
theorem aligned_alloc_pow2_open_id_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4912) (fastSmall : Bool := false)
    (hsp_need : 928 ≤ stackNeed := by decide)
    (hmeta_guard : fastSmall = false → metaShiftGuardAt vg st 25 := by
      intros
      simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
        metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
      first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocPow2OpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall) :=
  aligned_alloc_pow2_open_id_core_atom_ok_at hpl deps.toCore
    (Entails.trans hctx (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte))
    hcode_aa hven_aa_malloc st retiredIds physBudget slotsBudget stackNeed fastSmall hsp_need hmeta_guard

/-- Core closed open-state `AbiCallOk` for `aligned_allocAtom` (arbitrary pow2 `align ≤ 65536`). -/
theorem aligned_alloc_pow2_open_core_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4912) (fastSmall : Bool := false)
    (hsp_need : 928 ≤ stackNeed := by decide)
    (hmeta_guard : fastSmall = false → metaShiftGuardAt vg st 25 := by
      intros
      simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
        metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
      first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocPow2OpenSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  refine Reaches.mono_post (fun retPc => ?_)
    (aligned_alloc_pow2_open_id_core_atom_ok_at hpl deps hctx hcode_aa hven_aa_malloc
      st retiredIds physBudget slotsBudget stackNeed fastSmall hsp_need hmeta_guard rb0 stackNeed hsp0 (Nat.le_refl _))
  refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
  dsimp only [alignedAllocPow2OpenIdSpecAt, alignedAllocPow2OpenSpecAt]
  refine sepExists_elim fun allocId => sepExists_mono fun st'' =>
    sepExists_mono fun physRem => sepExists_mono fun slotsRem => ?_
  refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, hstep⟩ =>
    pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, hstep.to_step⟩
      (sepConj_mono_right _ (sepConj_mono_left _ MallocngBlockWithId_to_block))

/-- Closed open-state `AbiCallOk` for `aligned_allocAtom` (arbitrary pow2 `align ≤ 65536`). -/
theorem aligned_alloc_pow2_open_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4912) (fastSmall : Bool := false)
    (hsp_need : 928 ≤ stackNeed := by decide)
    (hmeta_guard : fastSmall = false → metaShiftGuardAt vg st 25 := by
      intros
      simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
        metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
      first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocPow2OpenSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall) :=
  aligned_alloc_pow2_open_core_atom_ok_at hpl deps.toCore
    (Entails.trans hctx (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte))
    hcode_aa hven_aa_malloc st retiredIds physBudget slotsBudget stackNeed fastSmall hsp_need hmeta_guard

/-- Core closed `MallocngHeapPAt vg` (`P → Q`) `AbiCallOk` for `aligned_allocAtom`
    (arbitrary pow2 `align ≤ 65536`, `stackNeed := 4912`). -/
theorem aligned_alloc_pow2_pq_core_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (physAvail slotsAvail : Nat)
    (hslot : ∀ (st st'' : Pure.MallocngState) (pe se align req physRem slotsRem : Nat),
      IsPow2Align align → 1 ≤ req → alignedAllocEffReq align req < Pure.MMAP_THRESHOLD →
      Pure.mallocPhysCost (alignedAllocEffReq align req) ≤ physAvail →
      Pure.mallocSlotsCost (alignedAllocEffReq align req) ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      AlignedSlottedOpenStepAt vg false align req (physAvail + pe) (slotsAvail + se) st st'' physRem slotsRem →
      Q st'' (physAvail - Pure.mallocPhysCost (alignedAllocEffReq align req))
        (physRem - (physAvail - Pure.mallocPhysCost (alignedAllocEffReq align req)))
        (slotsAvail - Pure.mallocSlotsCost (alignedAllocEffReq align req))
        (slotsRem - (slotsAvail - Pure.mallocSlotsCost (alignedAllocEffReq align req))))
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe se : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocPow2StepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) physAvail slotsAvail (Pure.MMAP_THRESHOLD - 1) 4912) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [alignedAllocPow2StepSpec, alignedAllocPow2NonOomSpec]
  let align := rb0.x0.toNat; let req := rb0.x1.toNat
  let req' := alignedAllocEffReq align req
  refine Reaches.assert_pure
    (φ := IsPow2Align align ∧ 1 ≤ req ∧ req' ≤ Pure.MMAP_THRESHOLD - 1 ∧
      Pure.mallocPhysCost req' ≤ physAvail ∧ Pure.mallocSlotsCost req' ≤ slotsAvail)
    (by sep_frame) fun ⟨ha, hreq1, hreq'_hi, hpcost, hscost⟩ => ?_
  have hlt : req' < Pure.MMAP_THRESHOLD := by have : Pure.MMAP_THRESHOLD = 131052 := rfl; omega
  have hreq'1 : 1 ≤ req' := Nat.le_trans hreq1 alignedAllocEffReq_ge
  conv => lhs; unfold MallocngHeapPAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg ∧
      P st physAvail pe slotsAvail se)
    (by sep_frame) fun ⟨hinv, hcap, hP⟩ => ?_
  have hopen := aligned_alloc_pow2_open_core_atom_ok_at (vg := vg) (γ := γ) hpl deps hctx hcode_aa hven_aa_malloc
    st retiredIds (physAvail + pe) (slotsAvail + se) 4912 false (by decide)
    (fun _ => hmeta_guard st pe se hinv hcap hP) rb0 4912 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
  · dsimp only [alignedAllocPow2OpenSpecAt, alignedAllocPow2OpenIdSpecAt]; unfold mmapOpenHeapSepAt allocMetaStateSepAt
    have hp_in : IsPow2Align align ∧ 1 ≤ req ∧ req' < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
        Pure.mallocPhysCost req' ≤ physAvail + pe ∧ Pure.mallocSlotsCost req' ≤ slotsAvail + se ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + (physAvail + pe) ≤ maxHeapPhysInit vg :=
      ⟨ha, hreq1, hlt, hinv, by omega, by omega, by omega⟩
    sep_frame
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [alignedAllocPow2OpenSpecAt]
    refine sepExists_elim fun st'' => sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
    refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_al, hptr_va, hptr_64, hstep⟩ => ?_
    have ⟨hinv'', hcap'', _, _, sc, _, _, _, _, hsc48, hchoice, _, hextra, _, _, _⟩ := hstep
    have ⟨hpb_rem, hsb_rem, _⟩ := hextra.2.2.2.2.2.2
    have hneed_p := Pure.allocSlotPhysNeed_le_mallocPhysCost hreq'1 hlt hsc48 hchoice.to_or
    have hneed_s := Pure.allocSlotSlotsNeed_le_mallocSlotsCost sc req' hlt
    let pa' := physAvail - Pure.mallocPhysCost req'
    let sa' := slotsAvail - Pure.mallocSlotsCost req'
    have hp_eq : pa' + (physRem - pa') = physRem := by
      dsimp only [pa', req', align, req] at hneed_p hpcost ⊢; omega
    have hs_eq : sa' + (slotsRem - sa') = slotsRem := by
      dsimp only [sa', req', align, req] at hneed_s hscost ⊢; omega
    have hQ'' := hslot st st'' pe se align req physRem slotsRem ha hreq1 hlt hpcost hscost hinv hcap hP hstep
    have hfold : mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem ⊢ MallocngHeapPAt vg Q γ pl pa' sa' := by
      rw [← hp_eq, ← hs_eq]
      exact mmapOpenHeapSepAt_to_heapPAt hinv'' (by rw [Nat.add_assoc _ pa', hp_eq]; exact hcap'') hQ''
    exact pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_al, hptr_va, hptr_64⟩
      (sepConj_mono_right _ (sepConj_mono_right _ hfold))

/-- Closed `MallocngHeapPAt vg` (`P → Q`) `AbiCallOk` for `aligned_allocAtom`
    (arbitrary pow2 `align ≤ 65536`, `stackNeed := 4912`). -/
theorem aligned_alloc_pow2_pq_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (physAvail slotsAvail : Nat)
    (hslot : ∀ (st st'' : Pure.MallocngState) (pe se align req physRem slotsRem : Nat),
      IsPow2Align align → 1 ≤ req → alignedAllocEffReq align req < Pure.MMAP_THRESHOLD →
      Pure.mallocPhysCost (alignedAllocEffReq align req) ≤ physAvail →
      Pure.mallocSlotsCost (alignedAllocEffReq align req) ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      AlignedSlottedOpenStepAt vg false align req (physAvail + pe) (slotsAvail + se) st st'' physRem slotsRem →
      Q st'' (physAvail - Pure.mallocPhysCost (alignedAllocEffReq align req))
        (physRem - (physAvail - Pure.mallocPhysCost (alignedAllocEffReq align req)))
        (slotsAvail - Pure.mallocSlotsCost (alignedAllocEffReq align req))
        (slotsRem - (slotsAvail - Pure.mallocSlotsCost (alignedAllocEffReq align req))))
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe se : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocPow2StepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) physAvail slotsAvail (Pure.MMAP_THRESHOLD - 1) 4912) :=
  aligned_alloc_pow2_pq_core_atom_ok_at hpl deps.toCore
    (Entails.trans hctx (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte))
    hcode_aa hven_aa_malloc physAvail slotsAvail hslot hmeta_guard

/-- Closed `AbiCallOk` for `aligned_allocAtom` over `MallocngHeapAt vg`
    (arbitrary pow2 `align ≤ 65536`, `stackNeed := 4912`). -/
theorem aligned_alloc_pow2_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none) (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocPow2NonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4912) := by
  have h0 := aligned_alloc_pow2_pq_atom_ok_at (vg := vg) (P := fun _ _ _ _ _ => True)
    (Q := fun _ _ _ _ _ => True) (γ := γ) hpl deps hctx hcode_aa hven_aa_malloc physAvail slotsAvail
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun st pe _ hinv hcap _ => hmeta_guard st pe hinv hcap)
  rw [MallocngHeapPAt_true_fn_eq vg γ pl, alignedAllocPow2StepSpec_self] at h0; exact h0

/-- Closed symbol-level `AbiCallOk` for `aligned_alloc` over `MallocngHeapAt vg`
    (arbitrary pow2 `align ≤ 65536`, `stackNeed := 4912`). -/
theorem aligned_alloc_pow2_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none) (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocPow2NonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4912) := by
  rw [hsym_aa]
  exact aligned_alloc_pow2_atom_ok_at hpl deps hctx hcode_aa hven_aa_malloc physAvail slotsAvail hmeta_guard

/-- Symbol-level `AbiCallOk` for `aligned_alloc(align, req)` on `.gib64`
    supporting arbitrary power-of-two `align ≤ 65536` (`stackNeed := 4912`). -/
theorem aligned_alloc_pow2_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocPow2NonOomSpec (MallocngHeap γ pl) (MallocngBlock γ) physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4912) := by
  simpa only [MallocngHeapAt_gib64] using
    aligned_alloc_pow2_sym_ok_at (vg := .gib64) hpl deps.toAtGib64 hctx hsym_aa hcode_aa hven_aa_malloc
      physAvail slotsAvail

/-- Generic symbol-level `posix_memalign` lifter (`ptsToUninit memptr 8`, arbitrary pow2 `align ≥ 8`). -/
theorem posix_memalign_uninit_pow2_of_aligned_alloc_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq alignedAllocStack : Nat}
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (haa : AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocPow2NonOomSpec heap block physAvail slotsAvail maxReq alignedAllocStack)) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignUninitPow2NonOomSpec heap block physAvail slotsAvail maxReq (alignedAllocStack + 32)) := by
  rw [hsym_pm]
  exact posix_memalign_uninit_pow2_of_aligned_alloc_atom_ok hcode_pm hven_pm haa

/-- Generic symbol-level `posix_memalign` lifter (`ptsToU64 memptr .full oldVal`, arbitrary pow2 `align ≥ 8`). -/
theorem posix_memalign_pow2_of_aligned_alloc_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq alignedAllocStack : Nat} (oldVal : BitVec 64)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (haa : AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocPow2NonOomSpec heap block physAvail slotsAvail maxReq alignedAllocStack)) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignPow2NonOomSpec heap block oldVal physAvail slotsAvail maxReq (alignedAllocStack + 32)) := by
  rw [hsym_pm]
  exact posix_memalign_pow2_of_aligned_alloc_atom_ok oldVal hcode_pm hven_pm haa

/-- Closed `AbiCallOk` for `posix_memalignAtom` (`ptsToUninit memptr 8`, arbitrary pow2 `align ≥ 8`, `stackNeed := 4944`). -/
theorem posix_memalign_uninit_pow2_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none) (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr posix_memalignAtom.id) ctx
      (posixMemalignUninitPow2NonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4944) :=
  posix_memalign_uninit_pow2_of_aligned_alloc_atom_ok hcode_pm hven_pm
    (aligned_alloc_pow2_sym_ok_at hpl deps hctx hsym_aa hcode_aa hven_aa_malloc physAvail slotsAvail hmeta_guard)

/-- Closed `AbiCallOk` for `posix_memalignAtom` (`ptsToU64 memptr .full oldVal`, arbitrary pow2 `align ≥ 8`, `stackNeed := 4944`). -/
theorem posix_memalign_pow2_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (oldVal : BitVec 64) (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr posix_memalignAtom.id) ctx
      (posixMemalignPow2NonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) oldVal physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4944) :=
  posix_memalign_pow2_of_aligned_alloc_atom_ok oldVal hcode_pm hven_pm
    (aligned_alloc_pow2_sym_ok_at hpl deps hctx hsym_aa hcode_aa hven_aa_malloc physAvail slotsAvail hmeta_guard)

/-- Closed symbol-level `AbiCallOk` for `posix_memalign` (`ptsToUninit memptr 8`, arbitrary pow2 `align ≥ 8`, `stackNeed := 4944`). -/
theorem posix_memalign_uninit_pow2_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none) (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignUninitPow2NonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4944) := by
  rw [hsym_pm]
  exact posix_memalign_uninit_pow2_atom_ok_at hpl deps hctx hsym_aa hcode_aa hven_aa_malloc hcode_pm hven_pm
    physAvail slotsAvail hmeta_guard

/-- Closed symbol-level `AbiCallOk` for `posix_memalign` (`ptsToU64 memptr .full oldVal`, arbitrary pow2 `align ≥ 8`, `stackNeed := 4944`). -/
theorem posix_memalign_pow2_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (oldVal : BitVec 64) (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignPow2NonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) oldVal physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4944) := by
  rw [hsym_pm]
  exact posix_memalign_pow2_atom_ok_at hpl deps hctx hsym_aa hcode_aa hven_aa_malloc hcode_pm hven_pm
    oldVal physAvail slotsAvail hmeta_guard

/-- Symbol-level `AbiCallOk` for `posix_memalign` (`ptsToUninit memptr 8`, arbitrary pow2 `align ≥ 8`, `.gib64`, `stackNeed := 4944`). -/
theorem posix_memalign_uninit_pow2_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignUninitPow2NonOomSpec (MallocngHeap γ pl) (MallocngBlock γ) physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4944) := by
  simpa only [MallocngHeapAt_gib64] using
    posix_memalign_uninit_pow2_sym_ok_at (vg := .gib64) hpl deps.toAtGib64 hctx hsym_aa hcode_aa hven_aa_malloc
      hsym_pm hcode_pm hven_pm physAvail slotsAvail

/-- Symbol-level `AbiCallOk` for `posix_memalign` (`ptsToU64 memptr .full oldVal`, arbitrary pow2 `align ≥ 8`, `.gib64`, `stackNeed := 4944`). -/
theorem posix_memalign_pow2_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (oldVal : BitVec 64) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignPow2NonOomSpec (MallocngHeap γ pl) (MallocngBlock γ) oldVal physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4944) := by
  simpa only [MallocngHeapAt_gib64] using
    posix_memalign_pow2_sym_ok_at (vg := .gib64) hpl deps.toAtGib64 hctx hsym_aa hcode_aa hven_aa_malloc
      hsym_pm hcode_pm hven_pm oldVal physAvail slotsAvail

/-- Core (non-`mremap`, non-`realloc`) closed ID-exposing open-state `AbiCallOk` for
    `aligned_allocAtom` (`1 ≤ req < MMAP_THRESHOLD`, `align ∈ {1, 2, 4, 8, 16}`). -/
theorem aligned_alloc_open_id_core_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4912) (fastSmall : Bool := false)
    (hsp_need : 928 ≤ stackNeed := by decide)
    (hmeta_guard : fastSmall = false → metaShiftGuardAt vg st 25 := by
      intros
      simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
        metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
      first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall) := by
  have hpow2 := aligned_alloc_pow2_open_id_core_atom_ok_at (vg := vg) (γ := γ) hpl deps hctx
    hcode_aa hven_aa_malloc st retiredIds physBudget slotsBudget stackNeed fastSmall hsp_need hmeta_guard
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  have ha_le16 : ∀ h : (rb0.x0.toNat = 1 ∨ rb0.x0.toNat = 2 ∨ rb0.x0.toNat = 4 ∨ rb0.x0.toNat = 8 ∨ rb0.x0.toNat = 16),
      IsPow2Align rb0.x0.toNat ∧ rb0.x0.toNat ≤ 16 ∧ alignedAllocEffReq rb0.x0.toNat rb0.x1.toNat = rb0.x1.toNat := by
    intro h
    have hle : rb0.x0.toNat ≤ 16 := by rcases h with h | h | h | h | h <;> omega
    exact ⟨IsPow2Align.of_le16 h, hle, alignedAllocEffReq_of_le16 hle⟩
  have hpull : ∀ (A B C D : SepProp) (φ₁ φ₂ : Prop),
      (A ∗ B ∗ C ∗ (⌜φ₁ ∧ φ₂⌝ ∗ D)) ⊢ ⌜φ₁⌝ := fun A B C D φ₁ φ₂ =>
    Entails.trans (Entails.of_eq (by sep_perm : (A ∗ B ∗ C ∗ (⌜φ₁ ∧ φ₂⌝ ∗ D)) = (⌜φ₁ ∧ φ₂⌝ ∗ (A ∗ B ∗ C ∗ D))))
      (pure_sepConj_elim_left fun h => pure_intro h.1)
  refine Reaches.assert_pure
    (φ := rb0.x0.toNat = 1 ∨ rb0.x0.toNat = 2 ∨ rb0.x0.toNat = 4 ∨ rb0.x0.toNat = 8 ∨ rb0.x0.toNat = 16)
    (by cases fastSmall <;> dsimp only [alignedAllocOpenIdSpecAt] <;> exact hpull _ _ _ _ _ _)
    fun ha => ?_
  have ⟨hap, hale, heff⟩ := ha_le16 ha
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hpow2 rb0 stackNeed hsp0 (Nat.le_refl _)))
  · cases fastSmall <;> dsimp only [alignedAllocOpenIdSpecAt, alignedAllocPow2OpenIdSpecAt] <;>
      rw [heff] <;>
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    · exact pure_sepConj_elim_left fun ⟨_, h2, h3, h4, h5, h6, h7⟩ =>
        pure_sepConj_intro_left ⟨hap, h2, h3, h4, h5, h6, h7⟩ Entails.rfl
    · exact pure_sepConj_elim_left fun ⟨_, h2, h3, h4, h5, h6⟩ =>
        pure_sepConj_intro_left ⟨hap, h2, h3, h4, h5, h6⟩ Entails.rfl
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [alignedAllocPow2OpenIdSpecAt, alignedAllocOpenIdSpecAt]
    refine sepExists_mono fun allocId => sepExists_mono fun st'' =>
      sepExists_mono fun physRem => sepExists_mono fun slotsRem => ?_
    refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, hstep⟩ =>
      pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, hstep.to_slotted_of_le16 hale⟩ Entails.rfl

/-- Closed ID-exposing open-state `AbiCallOk` for `aligned_allocAtom` (`1 ≤ req < MMAP_THRESHOLD`). -/
theorem aligned_alloc_open_id_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4912) (fastSmall : Bool := false)
    (hsp_need : 928 ≤ stackNeed := by decide)
    (hmeta_guard : fastSmall = false → metaShiftGuardAt vg st 25 := by
      intros
      simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
        metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
      first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall) :=
  aligned_alloc_open_id_core_atom_ok_at hpl deps.toCore
    (Entails.trans hctx (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte))
    hcode_aa hven_aa_malloc st retiredIds physBudget slotsBudget stackNeed fastSmall hsp_need hmeta_guard

/-- Core closed open-state `AbiCallOk` for `aligned_allocAtom` (`1 ≤ req < MMAP_THRESHOLD`). -/
theorem aligned_alloc_open_core_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4912) (fastSmall : Bool := false)
    (hsp_need : 928 ≤ stackNeed := by decide)
    (hmeta_guard : fastSmall = false → metaShiftGuardAt vg st 25 := by
      intros
      simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
        metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
      first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  refine Reaches.mono_post (fun retPc => ?_)
    (aligned_alloc_open_id_core_atom_ok_at hpl deps hctx hcode_aa hven_aa_malloc
      st retiredIds physBudget slotsBudget stackNeed fastSmall hsp_need hmeta_guard rb0 stackNeed hsp0 (Nat.le_refl _))
  refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
  dsimp only [alignedAllocOpenIdSpecAt, alignedAllocOpenSpecAt]
  refine sepExists_elim fun allocId => sepExists_mono fun st'' =>
    sepExists_mono fun physRem => sepExists_mono fun slotsRem => ?_
  refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, hstep⟩ =>
    pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, hstep.to_step⟩
      (sepConj_mono_right _ (sepConj_mono_left _ MallocngBlockWithId_to_block))

/-- Closed open-state `AbiCallOk` for `aligned_allocAtom` (`1 ≤ req < MMAP_THRESHOLD`). -/
theorem aligned_alloc_open_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4912) (fastSmall : Bool := false)
    (hsp_need : 928 ≤ stackNeed := by decide)
    (hmeta_guard : fastSmall = false → metaShiftGuardAt vg st 25 := by
      intros
      simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
        metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
      first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall) :=
  aligned_alloc_open_core_atom_ok_at hpl deps.toCore
    (Entails.trans hctx (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte))
    hcode_aa hven_aa_malloc st retiredIds physBudget slotsBudget stackNeed fastSmall hsp_need hmeta_guard

/-- Core closed `MallocngHeapPAt vg` (`P → Q`) `AbiCallOk` for `aligned_allocAtom` (`stackNeed := 4912`). -/
theorem aligned_alloc_pq_core_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (physAvail slotsAvail : Nat)
    (hslot : ∀ (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      1 ≤ req → req < Pure.MMAP_THRESHOLD →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      SlottedOpenStepAt vg false req (physAvail + pe) (slotsAvail + se) st st'' physRem slotsRem →
      Q st'' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe se : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) physAvail slotsAvail (Pure.MMAP_THRESHOLD - 1) 4912) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [alignedAllocStepSpec, alignedAllocNonOomSpec]
  refine Reaches.assert_pure
    (φ := (rb0.x0.toNat = 1 ∨ rb0.x0.toNat = 2 ∨ rb0.x0.toNat = 4 ∨ rb0.x0.toNat = 8 ∨ rb0.x0.toNat = 16) ∧
      1 ≤ rb0.x1.toNat ∧ rb0.x1.toNat ≤ Pure.MMAP_THRESHOLD - 1 ∧
      Pure.mallocPhysCost rb0.x1.toNat ≤ physAvail ∧ Pure.mallocSlotsCost rb0.x1.toNat ≤ slotsAvail)
    (by sep_frame) fun ⟨ha, hreq1, hreq_hi, hpcost, hscost⟩ => ?_
  have hlt : rb0.x1.toNat < Pure.MMAP_THRESHOLD := by have : Pure.MMAP_THRESHOLD = 131052 := rfl; omega
  conv => lhs; unfold MallocngHeapPAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg ∧
      P st physAvail pe slotsAvail se)
    (by sep_frame) fun ⟨hinv, hcap, hP⟩ => ?_
  have hopen := aligned_alloc_open_core_atom_ok_at (vg := vg) (γ := γ) hpl deps hctx hcode_aa hven_aa_malloc
    st retiredIds (physAvail + pe) (slotsAvail + se) 4912 false (by decide)
    (fun _ => hmeta_guard st pe se hinv hcap hP) rb0 4912 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
  · dsimp only [alignedAllocOpenSpecAt, alignedAllocOpenIdSpecAt]; unfold mmapOpenHeapSepAt allocMetaStateSepAt
    have hp_in : (rb0.x0.toNat = 1 ∨ rb0.x0.toNat = 2 ∨ rb0.x0.toNat = 4 ∨ rb0.x0.toNat = 8 ∨ rb0.x0.toNat = 16) ∧
        1 ≤ rb0.x1.toNat ∧ rb0.x1.toNat < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
        Pure.mallocPhysCost rb0.x1.toNat ≤ physAvail + pe ∧ Pure.mallocSlotsCost rb0.x1.toNat ≤ slotsAvail + se ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + (physAvail + pe) ≤ maxHeapPhysInit vg :=
      ⟨ha, hreq1, hlt, hinv, by omega, by omega, by omega⟩
    sep_frame
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [alignedAllocOpenSpecAt]
    refine sepExists_elim fun st'' => sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
    refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_al, hptr_va, hptr_64, hstep⟩ => ?_
    have ⟨hinv'', hcap'', _, _, sc, _, _, _, _, hsc48, hchoice, _, hextra, _, _, _⟩ := hstep
    have ⟨hpb_rem, hsb_rem, _⟩ := hextra.2.2.2.2.2.2
    have hneed_p := Pure.allocSlotPhysNeed_le_mallocPhysCost hreq1 hlt hsc48 hchoice.to_or
    have hneed_s := Pure.allocSlotSlotsNeed_le_mallocSlotsCost sc rb0.x1.toNat hlt
    let pa' := physAvail - Pure.mallocPhysCost rb0.x1.toNat
    let sa' := slotsAvail - Pure.mallocSlotsCost rb0.x1.toNat
    have hp_eq : pa' + (physRem - pa') = physRem := by dsimp only [pa']; omega
    have hs_eq : sa' + (slotsRem - sa') = slotsRem := by dsimp only [sa']; omega
    have hQ'' := hslot st st'' pe se rb0.x1.toNat physRem slotsRem hreq1 hlt hpcost hscost hinv hcap hP hstep
    have hfold : mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem ⊢ MallocngHeapPAt vg Q γ pl pa' sa' := by
      rw [← hp_eq, ← hs_eq]
      exact mmapOpenHeapSepAt_to_heapPAt hinv'' (by rw [Nat.add_assoc _ pa', hp_eq]; exact hcap'') hQ''
    exact pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_al, hptr_va, hptr_64⟩
      (sepConj_mono_right _ (sepConj_mono_right _ hfold))

/-- Closed `MallocngHeapPAt vg` (`P → Q`) `AbiCallOk` for `aligned_allocAtom` (`stackNeed := 4912`). -/
theorem aligned_alloc_pq_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (physAvail slotsAvail : Nat)
    (hslot : ∀ (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      1 ≤ req → req < Pure.MMAP_THRESHOLD →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      SlottedOpenStepAt vg false req (physAvail + pe) (slotsAvail + se) st st'' physRem slotsRem →
      Q st'' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe se : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) physAvail slotsAvail (Pure.MMAP_THRESHOLD - 1) 4912) :=
  aligned_alloc_pq_core_atom_ok_at hpl deps.toCore
    (Entails.trans hctx (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte))
    hcode_aa hven_aa_malloc physAvail slotsAvail hslot hmeta_guard

/-- Closed `AbiCallOk` for `aligned_allocAtom` over `MallocngHeapAt vg` (`stackNeed := 4912`). -/
theorem aligned_alloc_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none) (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4912) := by
  have h0 := aligned_alloc_pq_atom_ok_at (vg := vg) (P := fun _ _ _ _ _ => True)
    (Q := fun _ _ _ _ _ => True) (γ := γ) hpl deps hctx hcode_aa hven_aa_malloc physAvail slotsAvail
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun st pe _ hinv hcap _ => hmeta_guard st pe hinv hcap)
  rw [MallocngHeapPAt_true_fn_eq vg γ pl, alignedAllocStepSpec_self] at h0; exact h0

/-- Closed symbol-level `AbiCallOk` for `aligned_alloc` over `MallocngHeapAt vg` (`stackNeed := 4912`). -/
theorem aligned_alloc_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none) (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4912) := by
  rw [hsym_aa]; exact aligned_alloc_atom_ok_at hpl deps hctx hcode_aa hven_aa_malloc physAvail slotsAvail hmeta_guard

/-- Symbol-level `@[fn_spec]` contract for `aligned_alloc(align, req)` on `.gib64` (`stackNeed := 4912`). -/
@[fn_spec "aligned_alloc"]
theorem aligned_alloc_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNonOomSpec (MallocngHeap γ pl) (MallocngBlock γ) physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4912) := by
  simpa only [MallocngHeapAt_gib64] using
    aligned_alloc_sym_ok_at (vg := .gib64) hpl deps.toAtGib64 hctx hsym_aa hcode_aa hven_aa_malloc physAvail slotsAvail

/-- Generic symbol-level `posix_memalign` lifter (`ptsToUninit memptr 8`). -/
theorem posix_memalign_uninit_of_aligned_alloc_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq alignedAllocStack : Nat}
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (haa : AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNonOomSpec heap block physAvail slotsAvail maxReq alignedAllocStack))
    (hHeapTpidr :
      (heap physAvail slotsAvail ⊢
        ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ heap physAvail slotsAvail) ∨
      (SepNoTpidr (heap physAvail slotsAvail) ∧
        ∀ ptr req, SepNoTpidr (block ptr req) ∧
          SepNoTpidr (heap (physAvail - Pure.mallocPhysCost req) (slotsAvail - Pure.mallocSlotsCost req))) := by
      first
      | exact Or.inl (aa_mallocngHeapPAt_dup_tpidr _ _ _ _ _ _)
      | exact Or.inl (aa_mallocngHeapAt_dup_tpidr _ _ _ _ _)
      | exact Or.inl (mallocngHeap_dup_tpidr _ _ _ _)
      | exact Or.inr ⟨inferInstance, fun _ _ => ⟨inferInstance, inferInstance⟩⟩) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignUninitNonOomSpec heap block physAvail slotsAvail maxReq (alignedAllocStack + 32)) := by
  rw [hsym_pm]; exact posix_memalign_uninit_of_aligned_alloc_atom_ok hcode_pm hven_pm haa hHeapTpidr

/-- Generic symbol-level `posix_memalign` lifter (`ptsToU64 memptr .full oldVal`). -/
theorem posix_memalign_of_aligned_alloc_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq alignedAllocStack : Nat} (oldVal : BitVec 64)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (haa : AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNonOomSpec heap block physAvail slotsAvail maxReq alignedAllocStack))
    (hHeapTpidr :
      (heap physAvail slotsAvail ⊢
        ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ heap physAvail slotsAvail) ∨
      (SepNoTpidr (heap physAvail slotsAvail) ∧
        ∀ ptr req, SepNoTpidr (block ptr req) ∧
          SepNoTpidr (heap (physAvail - Pure.mallocPhysCost req) (slotsAvail - Pure.mallocSlotsCost req))) := by
      first
      | exact Or.inl (aa_mallocngHeapPAt_dup_tpidr _ _ _ _ _ _)
      | exact Or.inl (aa_mallocngHeapAt_dup_tpidr _ _ _ _ _)
      | exact Or.inl (mallocngHeap_dup_tpidr _ _ _ _)
      | exact Or.inr ⟨inferInstance, fun _ _ => ⟨inferInstance, inferInstance⟩⟩) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignNonOomSpec heap block oldVal physAvail slotsAvail maxReq (alignedAllocStack + 32)) := by
  rw [hsym_pm]; exact posix_memalign_of_aligned_alloc_atom_ok oldVal hcode_pm hven_pm haa hHeapTpidr

/-- Closed `AbiCallOk` for `posix_memalignAtom` (`ptsToUninit memptr 8`, `stackNeed := 4944`). -/
theorem posix_memalign_uninit_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none) (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr posix_memalignAtom.id) ctx
      (posixMemalignUninitNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4944) :=
  posix_memalign_uninit_of_aligned_alloc_atom_ok hcode_pm hven_pm
    (aligned_alloc_sym_ok_at hpl deps hctx hsym_aa hcode_aa hven_aa_malloc physAvail slotsAvail hmeta_guard)

/-- Closed `AbiCallOk` for `posix_memalignAtom` (`ptsToU64 memptr .full oldVal`, `stackNeed := 4944`). -/
theorem posix_memalign_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (oldVal : BitVec 64) (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr posix_memalignAtom.id) ctx
      (posixMemalignNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) oldVal physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4944) :=
  posix_memalign_of_aligned_alloc_atom_ok oldVal hcode_pm hven_pm
    (aligned_alloc_sym_ok_at hpl deps hctx hsym_aa hcode_aa hven_aa_malloc physAvail slotsAvail hmeta_guard)

/-- Closed symbol-level `AbiCallOk` for `posix_memalign` (`ptsToUninit memptr 8`, `stackNeed := 4944`). -/
theorem posix_memalign_uninit_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none) (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignUninitNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4944) := by
  rw [hsym_pm]
  exact posix_memalign_uninit_atom_ok_at hpl deps hctx hsym_aa hcode_aa hven_aa_malloc hcode_pm hven_pm
    physAvail slotsAvail hmeta_guard

/-- Closed symbol-level `AbiCallOk` for `posix_memalign` (`ptsToU64 memptr .full oldVal`, `stackNeed := 4944`). -/
theorem posix_memalign_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (oldVal : BitVec 64) (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) oldVal physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4944) := by
  rw [hsym_pm]
  exact posix_memalign_atom_ok_at hpl deps hctx hsym_aa hcode_aa hven_aa_malloc hcode_pm hven_pm
    oldVal physAvail slotsAvail hmeta_guard

/-- Symbol-level `@[fn_spec]` contract for `posix_memalign` (`ptsToUninit memptr 8`, `.gib64`, `stackNeed := 4944`). -/
@[fn_spec "posix_memalign"]
theorem posix_memalign_uninit_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignUninitNonOomSpec (MallocngHeap γ pl) (MallocngBlock γ) physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4944) := by
  simpa only [MallocngHeapAt_gib64] using
    posix_memalign_uninit_sym_ok_at (vg := .gib64) hpl deps.toAtGib64 hctx hsym_aa hcode_aa hven_aa_malloc
      hsym_pm hcode_pm hven_pm physAvail slotsAvail

/-- Symbol-level `@[fn_spec]` contract for `posix_memalign` (`ptsToU64 memptr .full oldVal`, `.gib64`, `stackNeed := 4944`). -/
@[fn_spec "posix_memalign"]
theorem posix_memalign_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (oldVal : BitVec 64) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignNonOomSpec (MallocngHeap γ pl) (MallocngBlock γ) oldVal physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4944) := by
  simpa only [MallocngHeapAt_gib64] using
    posix_memalign_sym_ok_at (vg := .gib64) hpl deps.toAtGib64 hctx hsym_aa hcode_aa hven_aa_malloc
      hsym_pm hcode_pm hven_pm oldVal physAvail slotsAvail

/-! ## 4. Individual-`mmap` (`sc = 63`, `MMAP_SC`) `aligned_alloc` (`align ≤ 4096`) -/

/-- Power-of-two alignment up to `PAGE_SIZE` (`a ∈ {1, 2, 4, ..., 4096}`), supported across BOTH
    slotted (`sc < 48`) and individual-`mmap` (`sc = MMAP_SC`) paths of `aligned_alloc`. -/
@[expose] def IsPow2AlignPage (a : Nat) : Prop :=
  1 ≤ a ∧ a ≤ 4096 ∧ ∃ k : Nat, a = 2 ^ k

theorem IsPow2AlignPage.toPow2 {a : Nat} (h : IsPow2AlignPage a) : IsPow2Align a :=
  ⟨h.1, Nat.le_trans h.2.1 (by decide : 4096 ≤ 65536), h.2.2⟩

theorem IsPow2AlignPage.of_pow2 {k : Nat} (hk : k ≤ 12) : IsPow2AlignPage (2 ^ k) :=
  ⟨Nat.one_le_two_pow,
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hk) (by decide), k, rfl⟩

/-- Pure state-transition relation for individual-`mmap` (`sc = MMAP_SC`) `aligned_alloc(align, req)`
    (`IsPow2AlignPage align`, `MMAP_THRESHOLD ≤ alignedAllocEffReq align req`). -/
@[expose] def AlignedMmapOpenIdStepAt (vg : VaGranularity) (fastOnly : Bool)
    (align req physBudget slotsBudget : Nat)
    (st st'' : Pure.MallocngState) (newG : Pure.GroupDesc) (physRem slotsRem : Nat) : Prop :=
  Pure.MallocngStateInv st'' ∧
  4096 * st''.metaAreas.length + (st''.groups.map Pure.GroupDesc.physBytes).sum +
    physRem ≤ maxHeapPhysInit vg ∧
  ∃ (st1 : Pure.MallocngState) (offNew : Nat),
    Mmap63OpenStepAt vg fastOnly (alignedAllocEffReq align req) physBudget slotsBudget
      st st1 newG physRem slotsRem ∧
    offNew ≤ 255 ∧
    st'' = Pure.inPlaceResizeState st1 st.groups.length 0 st.nextAllocId req offNew

/-- Open-state ID-exposing `AbiSpec` for non-OOM individual-`mmap` (`sc = 63`) `aligned_alloc`
    (`IsPow2AlignPage align`, `MMAP_THRESHOLD ≤ req' ≤ maxMmapSlotReqAtBudget vg slotsBudget`). -/
@[expose] def alignedAllocMmapOpenIdSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4912) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb0 =>
    let align := rb0.x0.toNat; let req := rb0.x1.toNat
    let req' := alignedAllocEffReq align req
    ⌜IsPow2AlignPage align ∧ 1 ≤ req ∧
      Pure.MMAP_THRESHOLD ≤ req' ∧ req' ≤ maxMmapSlotReqAtBudget vg slotsBudget ∧
      Pure.MallocngStateInv st ∧
      Pure.mallocPhysCost req' ≤ physBudget ∧ Pure.mallocSlotsCost req' ≤ slotsBudget ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg ∧
      metaShiftGuardAt vg st 0⌝ ∗
    mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget
  post := fun rb0 rb' =>
    let align := rb0.x0.toNat; let req := rb0.x1.toNat; let ptr := rb'.x0
    ∃ₛ (st'' : Pure.MallocngState) (newG : Pure.GroupDesc) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
        AlignedMmapOpenIdStepAt vg false align req physBudget slotsBudget st st'' newG physRem slotsRem⌝ ∗
      ptsToUninit ptr req ∗ MallocngBlockWithId γ st.nextAllocId ptr req ∗
      mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem

#derive_abi_frames alignedAllocMmapOpenIdSpecAt

/-- `.oomAllowed` open-state ID-exposing `AbiSpec` for individual-`mmap` (`sc = 63`) `aligned_alloc`
    (`IsPow2AlignPage align`, `MMAP_THRESHOLD ≤ req' ≤ 2 ^ 62` at `.gib64`). -/
@[expose] def alignedAllocMmapOomOpenIdSpec (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4912) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb0 =>
    let align := rb0.x0.toNat; let req := rb0.x1.toNat
    let req' := alignedAllocEffReq align req
    ⌜IsPow2AlignPage align ∧ 1 ≤ req ∧
      Pure.MMAP_THRESHOLD ≤ req' ∧ req' ≤ 2 ^ 62 ∧
      Pure.MallocngStateInv st ∧
      Pure.mallocPhysCost req' ≤ physBudget ∧ Pure.mallocSlotsCost req' ≤ slotsBudget ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ Pure.MAX_HEAP_PHYS_INIT⌝ ∗
    mmapOpenHeapSep γ pl st retiredIds physBudget slotsBudget
  post := fun rb0 rb' =>
    let align := rb0.x0.toNat; let req := rb0.x1.toNat; let ptr := rb'.x0
    ∃ₛ (st'' : Pure.MallocngState) (newG : Pure.GroupDesc) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
        AlignedMmapOpenIdStepAt .gib64 false align req physBudget slotsBudget st st'' newG physRem slotsRem⌝ ∗
      ptsToUninit ptr req ∗ MallocngBlockWithId γ st.nextAllocId ptr req ∗
      mmapOpenHeapSep γ pl st'' retiredIds physRem slotsRem

#derive_abi_frames alignedAllocMmapOomOpenIdSpec

/-- Full-range (`1 ≤ req`, `alignedAllocEffReq align req ≤ maxReq`) non-OOM `aligned_alloc` contract
    for page-bounded power-of-two alignments (`IsPow2AlignPage align`, i.e. `align ≤ 4096`), covering
    BOTH slotted (`sc < 48`) and individual-`mmap` (`sc = 63`) paths. -/
@[expose] def alignedAllocPageNonOomSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (maxReq : Nat := Pure.MAX_MALLOC_REQ)
    (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let align := rb.x0.toNat; let req := rb.x1.toNat
    let req' := alignedAllocEffReq align req
    ⌜IsPow2AlignPage align ∧ 1 ≤ req ∧ req' ≤ maxReq ∧
      Pure.mallocPhysCost req' ≤ physAvail ∧ Pure.mallocSlotsCost req' ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let align := rb.x0.toNat; let req := rb.x1.toNat; let ptr := rb'.x0
    let req' := alignedAllocEffReq align req
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗ block ptr req ∗
    heap (physAvail - Pure.mallocPhysCost req') (slotsAvail - Pure.mallocSlotsCost req')

#derive_abi_frames alignedAllocPageNonOomSpec

end

private def mallocMmapOpenV4Spec (vg : VaGranularity) (oomMode : Bool) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) : V4CallSpec SepProp where
  cc := ccId1_1
  pre := fun args =>
    match args with
    | [.int .w64 reqBv] =>
      let req := reqBv.toNat
      (if oomMode then
        ⌜Pure.MMAP_THRESHOLD ≤ req ∧ req ≤ 2 ^ 62 ∧
          Pure.MallocngStateInv st ∧
          Pure.mallocPhysCost req ≤ physBudget ∧ Pure.mallocSlotsCost req ≤ slotsBudget ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ Pure.MAX_HEAP_PHYS_INIT⌝
       else
        ⌜Pure.MMAP_THRESHOLD ≤ req ∧ req ≤ maxMmapSlotReqAtBudget vg slotsBudget ∧
          Pure.MallocngStateInv st ∧
          Pure.mallocPhysCost req ≤ physBudget ∧ Pure.mallocSlotsCost req ≤ slotsBudget ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg ∧
          metaShiftGuardAt vg st 0⌝) ∗
      mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 reqBv], [.int .w64 ptr] =>
      let req := reqBv.toNat
      ∃ₛ (st1 : Pure.MallocngState) (newG : Pure.GroupDesc) (physRem slotsRem : Nat),
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
          Mmap63OpenStepAt vg false req physBudget slotsBudget st st1 newG physRem slotsRem⌝ ∗
        ptsToUninit ptr req ∗ MallocngBlockWithId γ st.nextAllocId ptr req ∗
        mmapOpenHeapSepAt vg γ pl st1 retiredIds physRem slotsRem
    | _, _ => ⌜False⌝

private theorem aligned_alloc_mmap_wp_entry_0 {vg : VaGranularity} {oomMode : Bool}
    {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {γ : GName} {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (hSymRep : envCtx.symAddr 0 = pl.symAddr "__malloc_replaced")
    (hSymCtx : envCtx.symAddr 2 = pl.symAddr "__malloc_context")
    (hSymSc : envCtx.symAddr 3 = pl.symAddr "__malloc_size_classes")
    {st : Pure.MallocngState} {retiredIds : List Nat}
    {physBudget slotsBudget : Nat}
    (hCallMalloc : envCtx.calls 1 1
      (mallocMmapOpenV4Spec vg oomMode γ pl st retiredIds physBudget slotsBudget))
    (rb : MachineRegs) :
    let alignBv := rb.x0; let reqBv := rb.x1
    let req' := alignedAllocEffReq alignBv.toNat reqBv.toNat
    let prePure : Prop :=
      IsPow2AlignPage alignBv.toNat ∧ 1 ≤ reqBv.toNat ∧
      Pure.MMAP_THRESHOLD ≤ req' ∧
      (if oomMode then req' ≤ 2 ^ 62 else req' ≤ maxMmapSlotReqAtBudget vg slotsBudget) ∧
      Pure.MallocngStateInv st ∧
      Pure.mallocPhysCost req' ≤ physBudget ∧ Pure.mallocSlotsCost req' ≤ slotsBudget ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤
        (if oomMode then Pure.MAX_HEAP_PHYS_INIT else maxHeapPhysInit vg) ∧
      (oomMode = false → metaShiftGuardAt vg st 0)
    let postFn : List Val → SepProp := fun rets =>
      match rets with
      | [.int .w64 ptr] =>
        let align := alignBv.toNat; let req := reqBv.toNat
        ∃ₛ (st'' : Pure.MallocngState) (newG : Pure.GroupDesc) (physRem slotsRem : Nat),
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
            ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
            AlignedMmapOpenIdStepAt vg false align req physBudget slotsBudget st st'' newG physRem slotsRem⌝ ∗
          ptsToUninit ptr req ∗ MallocngBlockWithId γ st.nextAllocId ptr req ∗
          mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem
      | _ => ⌜False⌝
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
      ⌜prePure⌝ ∗ mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab
      (fun rets => |==> (allocaRes alignedAlloc_l2.allocas ab ∗ postFn rets))
      (fun rets => |==> (allocaRes alignedAlloc_l2.allocas ab ∗ postFn rets))
      (fun out _ => onExit out)
      [.int .w64 alignBv, .int .w64 reqBv] := by
  intro alignBv reqBv req' prePure postFn
  refine Entails.trans (show _ ⊢ ⌜prePure⌝ ∗ (RODataAtomLoaded malloc_size_classesAtom pl ∗
      mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget) by sep_frame)
    (pure_sepConj_elim_left fun ⟨hap, hreq1, hge_thr, hle_hi, hinv, hpc, hsc, hcap, hmg⟩ => ?_)
  have ha : IsPow2Align alignBv.toNat := hap.toPow2
  have ha4096 : alignBv.toNat ≤ 4096 := hap.2.1
  have hreq'_le2p62 : req' ≤ 2 ^ 62 := by
    cases oomMode
    · simp only [Bool.false_eq_true, ↓reduceIte] at hle_hi
      have h1 := maxMmapSlotReqAtBudget_le_maxMmapSlotReqAt vg slotsBudget
      have h2 := maxMmapSlotReqAt_le_max vg
      have h3 : Pure.MAX_MALLOC_REQ ≤ 2 ^ 62 := by decide
      omega
    · simpa only [↓reduceIte] using hle_hi
  have hreq'_lt64 : req' < 2 ^ 64 := by omega
  have hreq'_toNat : (BitVec.ofNat 64 req').toNat = req' := by
    simp [Nat.mod_eq_of_lt hreq'_lt64]
  have hreq_le_not : reqBv.toNat ≤ 2 ^ 64 - 1 - alignBv.toNat := by
    have : reqBv.toNat ≤ req' := alignedAllocEffReq_ge; omega
  have ⟨hand0, hneg_and⟩ := aa_align_pow2 ha
  -- Block 0 (`align` power-of-2 check)
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  rw [hand0, hneg_and]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- Block 1 (`align + req` overflow / upper bound check)
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  simp only [BitVec.zero_or]
  have ⟨hule_not, hule_max⟩ := aa_blk1_bounds_of_le ha hreq_le_not
  rw [hule_not, hule_max]
  simp only [↓reduceIte, Bool.false_and, Bool.false_eq_true]
  -- Block 2 (`__malloc_replaced == 0`)
  wp_erased_enter_l2
  wp_erased_pure
  refine Entails.trans (show _ ⊢ ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
       allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
       ghostNatMapAuth γ st.allocTable ∗
       sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
       ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
       sepList (groupSepAt vg) st.groups) by unfold mmapOpenHeapSepAt; sep_frame)
    (wpOps_load_u32_erased (addr := pl.atomAddr malloc_replacedAtom.id)
      (by change (envCtx.symAddr 0 &&& _) + (envCtx.symAddr 0 &&& _) = _
          rw [hSymRep, page_hi_add_lo, hpl.sym_malloc_replaced]) ?_)
  wp_erased_pure
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  -- Block 4 (`align_eff = max align 16`, `arg0 = req'`, call `__libc_malloc_impl`)
  wp_erased_enter_l2
  wp_erased_pure
  have halign_eff := aa_blk4_align_eff ha
  have heff_req : reqBv - 16#64 + BitVec.ofNat 64 (Nat.max alignBv.toNat 16) = BitVec.ofNat 64 req' :=
    aa_blk4_eff_req_of_lt ha hreq'_lt64
  refine Entails.trans ?_ (wpOps_cons_call_1_erased (P := RODataAtomLoaded malloc_size_classesAtom pl)
    (QPost := fun ptr0 =>
      ∃ₛ (st1 : Pure.MallocngState) (newG : Pure.GroupDesc) (physRem slotsRem : Nat),
        ⌜ptr0 ≠ 0#64 ∧ ptr0.toNat % 16 = 0 ∧ ptr0.toNat + req' ≤ USER_VA_LIMIT ∧
          ptr0.toNat + req' ≤ 2 ^ 64 ∧
          Mmap63OpenStepAt vg false req' physBudget slotsBudget st st1 newG physRem slotsRem⌝ ∗
        ptsToUninit ptr0 req' ∗ MallocngBlockWithId γ st.nextAllocId ptr0 req' ∗
        mmapOpenHeapSepAt vg γ pl st1 retiredIds physRem slotsRem)
    hCallMalloc ?_ ?_ ?_)
  · simp only [envGetList, envGet, List.getD, List.getElem?_cons_zero,
      List.map, Option.getD, mallocMmapOpenV4Spec]
    rw [halign_eff, heff_req, hreq'_toNat]
    refine Entails.trans (show _ ⊢ mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget ∗
        RODataAtomLoaded malloc_size_classesAtom pl by unfold mmapOpenHeapSepAt; sep_frame)
      (sepConj_mono_left _ ?_)
    cases oomMode
    · simp only [Bool.false_eq_true, ↓reduceIte] at hle_hi hcap ⊢
      exact pure_sepConj_intro_left ⟨hge_thr, hle_hi, hinv, hpc, hsc, hcap, hmg rfl⟩ Entails.rfl
    · simp only [↓reduceIte] at hle_hi hcap ⊢
      exact pure_sepConj_intro_left ⟨hge_thr, hle_hi, hinv, hpc, hsc, hcap⟩ Entails.rfl
  · intro ptr0
    simp only [envGetList, envGet, List.getD, List.getElem?_cons_zero,
      List.map, Option.getD, mallocMmapOpenV4Spec]
    rw [halign_eff, heff_req, hreq'_toNat]
    exact Entails.refl _
  · intro rets hne
    simp only [envGetList, envGet, List.getD, List.getElem?_cons_zero,
      List.map, Option.getD, mallocMmapOpenV4Spec]
    cases rets with
    | nil => exact Entails.refl _
    | cons r rs =>
      cases rs with
      | nil =>
        cases r with
        | int w v =>
          cases w
          · exact Entails.refl _
          · exact Entails.refl _
          · exact Entails.refl _
          · exact False.elim (hne v rfl)
        | v128 _ | bool _ => exact Entails.refl _
      | cons _ _ => simp only; exact Entails.refl _
  · intro ptr0
    simp only [sepExists_sepConj_left]
    refine sepExists_elim fun st1 => sepExists_elim fun newG =>
      sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
      (pure_sepConj_elim_left fun ⟨hptr0_nz, hptr0_16, hptr0_va, _, hstep1⟩ => ?_)
    have hinv1 : Pure.MallocngStateInv st1 := hstep1.1
    have hcap1 : 4096 * st1.metaAreas.length + (st1.groups.map Pure.GroupDesc.physBytes).sum +
        physRem ≤ maxHeapPhysInit vg := hstep1.2.1
    have hsc63_newG : newG.sc = Pure.MMAP_SC := hstep1.2.2.2.2.2.2.1
    have hphys_newG : newG.physBytes = Arm64.pageAlignUp (req' + 20) := hstep1.2.2.2.2.2.2.2.2.2.1
    have ⟨off0, hsl_newG⟩ := hstep1.2.2.2.2.2.2.2.2.2.2.1
    have hgrps1 : st1.groups = st.groups ++ [newG] := hstep1.2.2.2.2.2.2.2.2.2.2.2.1
    let gPos1 := st.groups.length
    have hgPos1 : gPos1 < st1.groups.length := by rw [hgrps1]; simp [gPos1]
    have hg1_eq : st1.groups[gPos1]'hgPos1 = newG := by simp [hgrps1, gPos1]
    have hidx1 : 0 < (st1.groups[gPos1]'hgPos1).slots.length := by rw [hg1_eq, hsl_newG]; simp
    have hsl1 : (st1.groups[gPos1]'hgPos1).slots[0]'hidx1 = .userAlloc st.nextAllocId req' off0 := by
      simp [hg1_eq, hsl_newG]
    have hsc63_1 : (st1.groups[gPos1]'hgPos1).sc = Pure.MMAP_SC := by rw [hg1_eq]; exact hsc63_newG
    have hmp_eq1 : (st1.groups[gPos1]'hgPos1).mapPages * 4096 = Arm64.pageAlignUp (req' + 20) := by
      rw [hg1_eq]; simpa [Pure.GroupDesc.physBytes] using hphys_newG
    wp_erased_pure
    wp_erased_term
    rw [show (ptr0 == 0#64) = false from beq_false_of_ne hptr0_nz,
      show Val.int W.w64 reqBv = Val.int W.w64 (BitVec.ofNat 64 reqBv.toNat) from
        congrArg (Val.int W.w64) (BitVec.eq_of_toNat_eq (by simp)).symm,
      halign_eff]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_frame)
      (aligned_alloc_wp_after_malloc_5_gen hpl hSymCtx hSymSc hinv1 hgPos1 hidx1 hsl1
        ha hreq1 rfl hptr0_nz hptr0_16 hptr0_va (fun hptr0_slot => ?_) (fun hptr0_slot => ?_))
    · have ⟨hfitNew, hoff_le255, hslack_lt, hrem_lt⟩ :=
        aa_mmap_offNew_bounds hinv1 hgPos1 hidx1 hsl1 hsc63_1 hmp_eq1 hptr0_slot ha ha4096 hreq1 rfl
      have ⟨_, htbl'', _, _⟩ :=
        alignedAdjust_mmap_inv hinv1 hgPos1 hidx1 hsl1 hsc63_1 hoff_le255 hfitNew hslack_lt
      exact ⟨hfitNew, by simp only [Nat.zero_mul, Nat.zero_add]; omega, by omega, hrem_lt, htbl''⟩
    · let alignEff := Nat.max alignBv.toNat 16
      let adj := ((0#64 - ptr0) &&& (BitVec.ofNat 64 alignEff - 1#64)).toNat
      let pNew := ptr0 + BitVec.ofNat 64 adj
      let offNew := off0 + adj / 16
      let st'' := Pure.inPlaceResizeState st1 gPos1 0 st.nextAllocId reqBv.toNat offNew
      have ⟨_, _, _, _, hpNew_nz, hpNew_16, _, hpNew_al, hpNew_va, hpNew_64, _⟩ :=
        aa_adj_facts ha hreq1 hptr0_nz hptr0_16 hptr0_va
      have hpNew_eq_bv : pNew = ptr0 + ((0#64 - ptr0) &&& (BitVec.ofNat 64 alignEff - 1#64)) := by
        dsimp only [pNew, adj]; exact congrArg (ptr0 + ·) (BitVec.eq_of_toNat_eq (by simp))
      rw [← hpNew_eq_bv] at hpNew_nz hpNew_16 hpNew_al hpNew_va hpNew_64
      have ⟨hfitNew, hoff_le255, hslack_lt, _⟩ :=
        aa_mmap_offNew_bounds hinv1 hgPos1 hidx1 hsl1 hsc63_1 hmp_eq1 hptr0_slot ha ha4096 hreq1 rfl
      have ⟨hinv'', _, hmeta_len'', hphys_sum''⟩ :=
        alignedAdjust_mmap_inv hinv1 hgPos1 hidx1 hsl1 hsc63_1 hoff_le255 hfitNew hslack_lt
      have hstep'' : AlignedMmapOpenIdStepAt vg false alignBv.toNat reqBv.toNat physBudget slotsBudget
          st st'' newG physRem slotsRem :=
        ⟨hinv'', by rw [hmeta_len'', hphys_sum'']; exact hcap1, st1, offNew, hstep1, hoff_le255, rfl⟩
      rw [alignedAlloc_l2_allocas]
      dsimp only [allocaRes, allocaResAux, postFn]
      refine bupd_mono ?_
      refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_right _ ?_)
      refine Entails.trans ?_ (sepExists_intro _ st'')
      refine Entails.trans ?_ (sepExists_intro _ newG)
      refine Entails.trans ?_ (sepExists_intro _ physRem)
      refine Entails.trans ?_ (sepExists_intro _ slotsRem)
      exact pure_sepConj_intro_left ⟨hpNew_nz, hpNew_16, hpNew_al, hpNew_va, hpNew_64, hstep''⟩
        (by sep_frame)

public section

/-- Open-state ID-exposing `AbiCallOk` for `aligned_allocAtom` on the individual-`mmap` (`sc = 63`)
    path (`IsPow2AlignPage align`, `MMAP_THRESHOLD ≤ req' ≤ maxMmapSlotReqAtBudget vg slotsBudget`). -/
theorem aligned_alloc_mmap_open_id_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4912)
    (hsp_need : 256 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocMmapOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed) := by
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  let mSpec := mallocMmapOpenV4Spec vg false γ pl st retiredIds physBudget slotsBudget
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun sid =>
        match sid with
        | 0 => pl.symAddr "__malloc_replaced"
        | 2 => pl.symAddr "__malloc_context"
        | 3 => pl.symAddr "__malloc_size_classes"
        | _ => 0#64
      callConvs := alignedAlloc_ccTable
      calls := fun sym ccId sp => sym = 1 ∧ ccId = 1 ∧ sp = mSpec
      callsInd := fun _ _ _ => False }
  have hmalloc := libc_malloc_impl_mmap_id_open_ok_at (vg := vg) (γ := γ) hpl deps hctx
    st retiredIds physBudget slotsBudget (stackNeed - 32) false (by omega)
  have hCallMallocFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "__libc_malloc_impl")
      (V4CallSpec.toCallSpec (CallSig.c 1 1 (stackNeed - 32) .sysv) mSpec) := by
    refine fnSpecAt_of_abiCallOk_v4_cc (callConvToCallSig?_cc1_1 (stackNeed - 32)) rfl (Nat.le_refl _)
      (fun rb => by
        dsimp only [mSpec, mallocMmapOpenV4Spec, readCallConvArgs, cc1_1, aapcs64CallConv,
          mallocImplMmapOpenIdSpecAt]
        exact Entails.refl _)
      (fun rb rb' => by
        dsimp only [mSpec, mallocMmapOpenV4Spec, readCallConvArgs, readCallConvRets, cc1_1, aapcs64CallConv,
          mallocImplMmapOpenIdSpecAt]
        exact Entails.refl _)
      hmalloc
  have hLower := aligned_alloc_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx)
    envCtx (stackNeed - 32) hcode_aa hven_aa_malloc rfl rfl rfl
    (fun spec ⟨_, _, hEq⟩ => by subst hEq; exact hCallMallocFn)
  let baseSpec := alignedAllocMmapOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed
  let augSpec : AbiSpec :=
    { stackNeed := stackNeed
      pre := fun rb => RODataAtomLoaded malloc_size_classesAtom pl ∗ baseSpec.pre rb
      post := baseSpec.post }
  have hAux : AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx augSpec := by
    refine abiCallOk_of_v4_noTpidrWith_rb (post := fun rb rets =>
        match rets with
        | [.int .w64 ptr] => baseSpec.post rb { rb with x0 := ptr }
        | _ => ⌜False⌝)
      (by dsimp only [augSpec]; omega)
      (fun _ _ _ => Entails.refl _)
      hLower
      (fun rb ab _ => by
        rw [alignedAlloc_l2_allocas]
        dsimp only [augSpec, baseSpec, alignedAllocMmapOpenIdSpecAt, readCallConvArgs, alignedAlloc_cc,
          Arm64Loc.x0, Arm64Loc.x1, allocaRes, allocaResAux]
        refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
        refine Entails.trans ?_ (aligned_alloc_mmap_wp_entry_0 (vg := vg) (oomMode := false)
          (envCtx := envCtx) hpl rfl rfl rfl ⟨rfl, rfl, rfl⟩ rb)
        exact sepConj_mono_right _ (pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
          pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun _ => h9⟩ Entails.rfl))
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  refine Reaches.mono_pre ?_ (hAux rb0 stackNeed hsp0 (Nat.le_refl _))
  dsimp only [augSpec, baseSpec]
  refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ hsc_ro)) ?_
  sep_frame

/-- `.oomAllowed` open-state ID-exposing `AbiCallOk` for `aligned_allocAtom` on the individual-`mmap`
    (`sc = 63`) path (`IsPow2AlignPage align`, `MMAP_THRESHOLD ≤ req' ≤ 2 ^ 62` at `.gib64`). -/
theorem aligned_alloc_mmap_oom_open_id_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hoom : ctx ⊢ oomAllowed)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4912)
    (hsp_need : 256 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocMmapOomOpenIdSpec γ pl st retiredIds physBudget slotsBudget stackNeed) := by
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  let mSpec := mallocMmapOpenV4Spec .gib64 true γ pl st retiredIds physBudget slotsBudget
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun sid =>
        match sid with
        | 0 => pl.symAddr "__malloc_replaced"
        | 2 => pl.symAddr "__malloc_context"
        | 3 => pl.symAddr "__malloc_size_classes"
        | _ => 0#64
      callConvs := alignedAlloc_ccTable
      calls := fun sym ccId sp => sym = 1 ∧ ccId = 1 ∧ sp = mSpec
      callsInd := fun _ _ _ => False }
  have hmalloc := libc_malloc_impl_mmap_oom_id_open_ok (γ := γ) hpl deps hctx hoom
    st retiredIds physBudget slotsBudget (stackNeed - 32) (by omega)
  have hCallMallocFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "__libc_malloc_impl")
      (V4CallSpec.toCallSpec (CallSig.c 1 1 (stackNeed - 32) .sysv) mSpec) := by
    refine fnSpecAt_of_abiCallOk_v4_cc (callConvToCallSig?_cc1_1 (stackNeed - 32)) rfl (Nat.le_refl _)
      (fun rb => by
        dsimp only [mSpec, mallocMmapOpenV4Spec, readCallConvArgs, cc1_1, aapcs64CallConv,
          mallocImplMmapOomOpenIdSpec]
        rw [mmapOpenHeapSepAt_gib64]; exact Entails.refl _)
      (fun rb rb' => by
        dsimp only [mSpec, mallocMmapOpenV4Spec, readCallConvArgs, readCallConvRets, cc1_1, aapcs64CallConv,
          mallocImplMmapOomOpenIdSpec]
        refine sepExists_mono fun _ => sepExists_mono fun _ => sepExists_mono fun _ => sepExists_mono fun _ => ?_
        rw [mmapOpenHeapSepAt_gib64]; exact Entails.refl _)
      hmalloc
  have hLower := aligned_alloc_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx)
    envCtx (stackNeed - 32) hcode_aa hven_aa_malloc rfl rfl rfl
    (fun spec ⟨_, _, hEq⟩ => by subst hEq; exact hCallMallocFn)
  let baseSpec := alignedAllocMmapOomOpenIdSpec γ pl st retiredIds physBudget slotsBudget stackNeed
  let augSpec : AbiSpec :=
    { stackNeed := stackNeed
      pre := fun rb => RODataAtomLoaded malloc_size_classesAtom pl ∗ baseSpec.pre rb
      post := baseSpec.post }
  have hAux : AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx augSpec := by
    refine abiCallOk_of_v4_noTpidrWith_rb (post := fun rb rets =>
        match rets with
        | [.int .w64 ptr] => baseSpec.post rb { rb with x0 := ptr }
        | _ => ⌜False⌝)
      (by dsimp only [augSpec]; omega)
      (fun _ _ _ => Entails.refl _)
      hLower
      (fun rb ab _ => by
        rw [alignedAlloc_l2_allocas]
        dsimp only [augSpec, baseSpec, alignedAllocMmapOomOpenIdSpec, readCallConvArgs, alignedAlloc_cc,
          Arm64Loc.x0, Arm64Loc.x1, allocaRes, allocaResAux]
        refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
        simp only [← mmapOpenHeapSepAt_gib64]
        refine Entails.trans ?_ (aligned_alloc_mmap_wp_entry_0 (vg := .gib64) (oomMode := true)
          (envCtx := envCtx) hpl rfl rfl rfl ⟨rfl, rfl, rfl⟩ rb)
        exact sepConj_mono_right _ (pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
          pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun h => nomatch h⟩ Entails.rfl))
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  refine Reaches.mono_pre ?_ (hAux rb0 stackNeed hsp0 (Nat.le_refl _))
  dsimp only [augSpec, baseSpec]
  refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ hsc_ro)) ?_
  sep_frame

/-- Closed `.oomAllowed` symbol-level `AbiCallOk` for `aligned_alloc(align, req)` with
    `IsPow2AlignPage align` (`align ≤ 4096`) and `1 ≤ req`, `alignedAllocEffReq align req ≤ 2 ^ 62`
    over `MallocngHeap γ pl` (unifying BOTH slotted and individual-`mmap` paths). -/
theorem aligned_alloc_page_oom_2p62_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hoom : ctx ⊢ oomAllowed)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocPageNonOomSpec (MallocngHeap γ pl) (MallocngBlock γ) physAvail slotsAvail (2 ^ 62) 4912) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [alignedAllocPageNonOomSpec]
  let align := rb0.x0.toNat; let req := rb0.x1.toNat
  let req' := alignedAllocEffReq align req
  refine Reaches.assert_pure
    (φ := IsPow2AlignPage align ∧ 1 ≤ req ∧ req' ≤ 2 ^ 62 ∧
      Pure.mallocPhysCost req' ≤ physAvail ∧ Pure.mallocSlotsCost req' ≤ slotsAvail)
    (by sep_frame) fun ⟨hap, hreq1, hle2p62, hpc, hsc⟩ => ?_
  by_cases hlt : req' < Pure.MMAP_THRESHOLD
  · have hok := aligned_alloc_pow2_sym_ok (γ := γ) hpl deps hctx hsym_aa hcode_aa hven_aa_malloc
      physAvail slotsAvail rb0 4912 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ hok
    dsimp only [alignedAllocPow2NonOomSpec]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_elim_left fun _ =>
        pure_sepConj_intro_left ⟨hap.toPow2, hreq1, Nat.le_sub_one_of_lt hlt, hpc, hsc⟩ Entails.rfl)))
  · have hge : Pure.MMAP_THRESHOLD ≤ req' := Nat.not_lt.mp hlt
    rw [hsym_aa]
    conv => arg 3; rw [← MallocngHeapAt_gib64, ← MallocngHeapPAt_true_fn_eq]; unfold MallocngHeapPAt
    refine Reaches.mono_pre (by simp only [sepExists_sepConj_right]; exact Entails.rfl) ?_
    refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
      Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
    refine Reaches.assert_pure
      (φ := Pure.MallocngStateInv st ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
          physAvail + pe ≤ maxHeapPhysInit .gib64 ∧ True)
      (by sep_frame) fun ⟨hinv, hcap, _⟩ => ?_
    have hopen := aligned_alloc_mmap_oom_open_id_atom_ok (γ := γ) hpl deps hctx hoom
      hcode_aa hven_aa_malloc st retiredIds (physAvail + pe) (slotsAvail + se) 4912 (by decide)
      rb0 4912 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
    · dsimp only [alignedAllocMmapOomOpenIdSpec]
      unfold mmapOpenHeapSep allocMetaStateSep
      have hcap' : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
          (physAvail + pe) ≤ Pure.MAX_HEAP_PHYS_INIT := by
        change 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
          physAvail + pe ≤ Pure.MAX_HEAP_PHYS_INIT at hcap
        omega
      have hp_in : IsPow2AlignPage align ∧ 1 ≤ req ∧ Pure.MMAP_THRESHOLD ≤ req' ∧ req' ≤ 2 ^ 62 ∧
          Pure.MallocngStateInv st ∧ Pure.mallocPhysCost req' ≤ physAvail + pe ∧
          Pure.mallocSlotsCost req' ≤ slotsAvail + se ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
            (physAvail + pe) ≤ Pure.MAX_HEAP_PHYS_INIT :=
        ⟨hap, hreq1, hge, hle2p62, hinv, by omega, by omega, hcap'⟩
      simp only [vaSlotsAt_gib64, groupSepAt_gib64]
      sep_frame
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [alignedAllocMmapOomOpenIdSpec]
      refine sepExists_elim fun st'' => sepExists_elim fun newG =>
        sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
      refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_al, hptr_va, hptr_64, hstep''⟩ => ?_
      obtain ⟨hinv'', hcap'', st1, _, hstep1, _, _⟩ := hstep''
      have hout := Mmap63OpenStepAt.slot_outcome hstep1
      have hcost_p : Pure.mallocPhysCost req' = Arm64.pageAlignUp (req' + 20) + 16384 := by
        unfold Pure.mallocPhysCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]; rfl
      have hcost_s : Pure.mallocSlotsCost req' = 12 := by
        unfold Pure.mallocSlotsCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]
      have hsc_le10 : vmaTokenSlotCost .gib64 (Arm64.pageAlignUp (req' + 20)) ≤ 10 :=
        vmaTokenSlotCost_le_ten .gib64 (Arm64.pageAlignUp (req' + 20))
      have hrem_le : physAvail - Pure.mallocPhysCost req' ≤ physRem ∧
          slotsAvail - Pure.mallocSlotsCost req' ≤ slotsRem := by
        dsimp only [req', align, req] at hcost_p hcost_s hsc_le10 hpc hsc ⊢
        rcases hout with ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, hpb_lo, _, hsb_lo, _⟩ <;> omega
      let pa' := physAvail - Pure.mallocPhysCost req'
      let sa' := slotsAvail - Pure.mallocSlotsCost req'
      have hp_eq : pa' + (physRem - pa') = physRem := by dsimp only [pa']; omega
      have hs_eq : sa' + (slotsRem - sa') = slotsRem := by dsimp only [sa']; omega
      have hfold : mmapOpenHeapSep γ pl st'' retiredIds physRem slotsRem ⊢
          MallocngHeap γ pl pa' sa' := by
        rw [← mmapOpenHeapSepAt_gib64, ← MallocngHeapAt_gib64, ← MallocngHeapPAt_true_fn_eq, ← hp_eq, ← hs_eq]
        exact mmapOpenHeapSepAt_to_heapPAt hinv'' (by rw [Nat.add_assoc _ pa', hp_eq]; exact hcap'') trivial
      refine pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_al, hptr_va, hptr_64⟩ ?_
      exact sepConj_mono_right _ (sepConj_mono MallocngBlockWithId_to_block hfold)

/-- Closed non-OOM symbol-level `AbiCallOk` for `aligned_alloc(align, req)` with
    `IsPow2AlignPage align` (`align ≤ 4096`) and `1 ≤ req`, `alignedAllocEffReq align req ≤ Pure.MAX_MALLOC_REQ`
    over `MallocngHeap γ pl` (unifying BOTH slotted and individual-`mmap` paths). -/
theorem aligned_alloc_page_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocPageNonOomSpec (MallocngHeap γ pl) (MallocngBlock γ) physAvail slotsAvail Pure.MAX_MALLOC_REQ 4912) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [alignedAllocPageNonOomSpec]
  let align := rb0.x0.toNat; let req := rb0.x1.toNat
  let req' := alignedAllocEffReq align req
  refine Reaches.assert_pure
    (φ := IsPow2AlignPage align ∧ 1 ≤ req ∧ req' ≤ Pure.MAX_MALLOC_REQ ∧
      Pure.mallocPhysCost req' ≤ physAvail ∧ Pure.mallocSlotsCost req' ≤ slotsAvail)
    (by sep_frame) fun ⟨hap, hreq1, hleMax, hpc, hsc⟩ => ?_
  by_cases hlt : req' < Pure.MMAP_THRESHOLD
  · have hok := aligned_alloc_pow2_sym_ok (γ := γ) hpl deps hctx hsym_aa hcode_aa hven_aa_malloc
      physAvail slotsAvail rb0 4912 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ hok
    dsimp only [alignedAllocPow2NonOomSpec]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_elim_left fun _ =>
        pure_sepConj_intro_left ⟨hap.toPow2, hreq1, Nat.le_sub_one_of_lt hlt, hpc, hsc⟩ Entails.rfl)))
  · have hge : Pure.MMAP_THRESHOLD ≤ req' := Nat.not_lt.mp hlt
    rw [hsym_aa]
    conv => arg 3; rw [← MallocngHeapAt_gib64, ← MallocngHeapPAt_true_fn_eq]; unfold MallocngHeapPAt
    refine Reaches.mono_pre (by simp only [sepExists_sepConj_right]; exact Entails.rfl) ?_
    refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
      Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
    refine Reaches.assert_pure
      (φ := Pure.MallocngStateInv st ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
          physAvail + pe ≤ maxHeapPhysInit .gib64 ∧ True)
      (by sep_frame) fun ⟨hinv, hcap, _⟩ => ?_
    have hopen := aligned_alloc_mmap_open_id_atom_ok_at (vg := .gib64) (γ := γ) hpl deps.toAtGib64 hctx
      hcode_aa hven_aa_malloc st retiredIds (physAvail + pe) (slotsAvail + se) 4912 (by decide)
      rb0 4912 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
    · dsimp only [alignedAllocMmapOpenIdSpecAt]
      unfold mmapOpenHeapSepAt allocMetaStateSepAt
      have hcap' : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
          (physAvail + pe) ≤ maxHeapPhysInit .gib64 := by omega
      have hp_in : IsPow2AlignPage align ∧ 1 ≤ req ∧ Pure.MMAP_THRESHOLD ≤ req' ∧
          req' ≤ maxMmapSlotReqAtBudget .gib64 (slotsAvail + se) ∧
          Pure.MallocngStateInv st ∧ Pure.mallocPhysCost req' ≤ physAvail + pe ∧
          Pure.mallocSlotsCost req' ≤ slotsAvail + se ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
            (physAvail + pe) ≤ maxHeapPhysInit .gib64 ∧ metaShiftGuardAt .gib64 st 0 :=
        ⟨hap, hreq1, hge, hleMax, hinv, by omega, by omega, hcap', trivial⟩
      sep_frame
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [alignedAllocMmapOpenIdSpecAt]
      refine sepExists_elim fun st'' => sepExists_elim fun newG =>
        sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
      refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_al, hptr_va, hptr_64, hstep''⟩ => ?_
      obtain ⟨hinv'', hcap'', st1, _, hstep1, _, _⟩ := hstep''
      have hout := Mmap63OpenStepAt.slot_outcome hstep1
      have hcost_p : Pure.mallocPhysCost req' = Arm64.pageAlignUp (req' + 20) + 16384 := by
        unfold Pure.mallocPhysCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]; rfl
      have hcost_s : Pure.mallocSlotsCost req' = 12 := by
        unfold Pure.mallocSlotsCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]
      have hsc_le10 : vmaTokenSlotCost .gib64 (Arm64.pageAlignUp (req' + 20)) ≤ 10 :=
        vmaTokenSlotCost_le_ten .gib64 (Arm64.pageAlignUp (req' + 20))
      have hrem_le : physAvail - Pure.mallocPhysCost req' ≤ physRem ∧
          slotsAvail - Pure.mallocSlotsCost req' ≤ slotsRem := by
        dsimp only [req', align, req] at hcost_p hcost_s hsc_le10 hpc hsc ⊢
        rcases hout with ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, hpb_lo, _, hsb_lo, _⟩ <;> omega
      let pa' := physAvail - Pure.mallocPhysCost req'
      let sa' := slotsAvail - Pure.mallocSlotsCost req'
      have hp_eq : pa' + (physRem - pa') = physRem := by dsimp only [pa']; omega
      have hs_eq : sa' + (slotsRem - sa') = slotsRem := by dsimp only [sa']; omega
      have hfold : mmapOpenHeapSepAt .gib64 γ pl st'' retiredIds physRem slotsRem ⊢
          MallocngHeap γ pl pa' sa' := by
        rw [← MallocngHeapAt_gib64, ← MallocngHeapPAt_true_fn_eq, ← hp_eq, ← hs_eq]
        exact mmapOpenHeapSepAt_to_heapPAt hinv'' (by rw [Nat.add_assoc _ pa', hp_eq]; exact hcap'') trivial
      refine pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_al, hptr_va, hptr_64⟩ ?_
      exact sepConj_mono_right _ (sepConj_mono MallocngBlockWithId_to_block hfold)

end

end VerifiedLibraries.Mallocng
