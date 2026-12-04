/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.AllocShims
public import CaseStudies.Hashbrown.Proofs.MapSpecs

/-!
# `hashbrown_drop` Machine Proof & Table Reclamation (`CaseStudies.Hashbrown.Proofs.Drop`)

Proves `hb_drop_ok` (`HashbrownMapOps.drop_ok`) over `hbDropAtom` (`0x225c24..0x225c4c`, 11
instructions) together with reusable view-shift (`|==>`) reclamation lemmas converting
`rawMapHdrOwn` and allocated `TableBucketsOwn + mirrorCtrlBytes` slices back into `ptsToUninit`
for `Drop` and `ReserveRehash`.
-/

set_option autoImplicit false

@[expose] public section

namespace CaseStudies.Hashbrown

open Arm64 Arm64.Process Carbon Carbon.ObjLink
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Pure

attribute [local simp]
  freeTablePoolSpec_frameX16 freeTablePoolSpec_frameX30
  hbDropSpec_frameX16 hbDropSpec_frameX30

/-! ## 1. Reusable Header & Backing-Table Reclamation Lemmas (`|==> ptsToUninit`) -/

/-- Apply a local view shift `A ⊢ |==> B` inside a `Reaches` precondition while preserving `Pre`
    (`ctx ∗ regsOwn rb ∗ ...`) at the front. -/
theorem reaches_bupd_replace {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Pre A B : SepProp} {post : BitVec 64 → SepProp}
    (hpull : P ⊢ Pre ∗ A)
    (hupd : A ⊢ |==> B)
    (hcont : Reaches onExit pc (Pre ∗ B) post) :
    Reaches onExit pc P post :=
  Reaches.bupd_left
    (Entails.trans hpull (Entails.trans (sepConj_mono_right Pre hupd) (bupd_frame_l Pre B)))
    hcont

theorem pow2_ge4_cases {k : Nat} (hk2 : 2 ≤ k) : 2 ^ k = 4 ∨ 8 ≤ 2 ^ k := by
  by_cases h2 : k = 2
  · subst h2; left; decide
  · right
    have hk3 : 3 ≤ k := by omega
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk3

theorem pow2_bounds_of_inv {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    4 ≤ 2 ^ k ∧ 2 ^ k ≤ 2 ^ 30 :=
  ⟨Nat.pow_le_pow_right (by decide : 0 < 2) hk2, Nat.pow_le_pow_right (by decide : 0 < 2) hk30⟩

theorem mirrorCtrlBytes_length {buckets : Nat} {primary : List (BitVec 8)}
    (hlen : primary.length = buckets) (hb : buckets = 4 ∨ 8 ≤ buckets) :
    (Pure.mirrorCtrlBytes buckets primary).length = buckets + 8 := by
  unfold Pure.mirrorCtrlBytes
  rcases hb with rfl | hb8
  · simp [hlen]
  · have hne4 : buckets ≠ 4 := by omega
    simp [hne4, hlen, Nat.min_eq_left hb8]

theorem ptsToU64_to_uninit (addr : BitVec 64) (v : BitVec 64) :
    ptsToU64 addr .full v ⊢ |==> ptsToUninit addr 8 := by
  unfold ptsToU64
  have hlen : (leBytes64 v).length = 8 := by simp
  rw [← hlen]
  exact ptsTo_uninit_of_full addr (leBytes64 v)

/-- Reclaim a 32-byte `rawMapHdrOwn mapPtr .full h` back into `ptsToUninit mapPtr 32`. -/
theorem rawMapHdrOwn_to_uninit (mapPtr : BitVec 64) (h : RawMapHdr) :
    rawMapHdrOwn mapPtr .full h ⊢ |==> ptsToUninit mapPtr 32 := by
  dsimp only [rawMapHdrOwn]
  have h0 := ptsToU64_to_uninit mapPtr h.ctrl
  have h1 := ptsToU64_to_uninit (mapPtr + 8#64) h.bucketMask
  have h2 := ptsToU64_to_uninit (mapPtr + 16#64) h.growthLeft
  have h3 := ptsToU64_to_uninit (mapPtr + 24#64) h.items
  have h23 :
      (ptsToU64 (mapPtr + 16#64) .full h.growthLeft ∗
        ptsToU64 (mapPtr + 24#64) .full h.items) ⊢
        |==> ptsToUninit (mapPtr + 16#64) 16 := by
    refine Entails.trans (Entails.trans (sepConj_mono h2 h3) (bupd_sepConj _ _)) (bupd_mono ?_)
    rw [ptsToUninit_remerge_eq (outCap := 16) (by decide) (by rw [BitVec.add_assoc]; rfl) rfl]
    exact Entails.rfl
  have h123 :
      (ptsToU64 (mapPtr + 8#64) .full h.bucketMask ∗
        (ptsToU64 (mapPtr + 16#64) .full h.growthLeft ∗
          ptsToU64 (mapPtr + 24#64) .full h.items)) ⊢
        |==> ptsToUninit (mapPtr + 8#64) 24 := by
    refine Entails.trans (Entails.trans (sepConj_mono h1 h23) (bupd_sepConj _ _)) (bupd_mono ?_)
    rw [ptsToUninit_remerge_eq (outCap := 24) (by decide) (by rw [BitVec.add_assoc]; rfl) rfl]
    exact Entails.rfl
  refine Entails.trans (Entails.trans (sepConj_mono h0 h123) (bupd_sepConj _ _)) (bupd_mono ?_)
  rw [ptsToUninit_remerge_eq (outCap := 32) (by decide) rfl rfl]
  exact Entails.rfl

/-- Reclaim `TableBucketsPrefixOwn ctrl entries n` (`[ctrl - 16*n, ctrl)`) into `ptsToUninit`. -/
theorem tableBucketsPrefixOwn_to_uninit (ctrl : BitVec 64) (entries : List Pure.BucketEntry) :
    ∀ (n : Nat), 16 * n ≤ ctrl.toNat →
      TableBucketsPrefixOwn ctrl entries n ⊢
        |==> ptsToUninit (ctrl - BitVec.ofNat 64 (16 * n)) (16 * n)
  | 0, _ => by
    simp only [TableBucketsPrefixOwn, Nat.mul_zero, BitVec.sub_zero, ptsToUninit_zero]
    exact bupd_intro emp
  | n + 1, hn => by
    dsimp only [TableBucketsPrefixOwn]
    have hctrl64 : ctrl.toNat < 2 ^ 64 := ctrl.isLt
    have hn' : 16 * n ≤ ctrl.toNat := by omega
    have hih := tableBucketsPrefixOwn_to_uninit ctrl entries n hn'
    have hslot := bucketSlotOwn_to_uninit (bucketSlotAddr ctrl n) (entries[n]?.getD .empty)
    refine Entails.trans (Entails.trans (sepConj_mono hih hslot) (bupd_sepConj _ _)) (bupd_mono ?_)
    have haddr1 : bucketSlotAddr ctrl n = ctrl - BitVec.ofNat 64 (16 * (n + 1)) := rfl
    have haddr2 :
        (ctrl - BitVec.ofNat 64 (16 * (n + 1))) + BitVec.ofNat 64 16 =
          ctrl - BitVec.ofNat 64 (16 * n) := by
      apply BitVec.eq_of_toNat_eq
      have hsub1 : (BitVec.ofNat 64 (16 * (n + 1))).toNat = 16 * (n + 1) :=
        Nat.mod_eq_of_lt (by omega)
      have hsub0 : (BitVec.ofNat 64 (16 * n)).toNat = 16 * n :=
        Nat.mod_eq_of_lt (by omega)
      have hle1 : (BitVec.ofNat 64 (16 * (n + 1))) ≤ ctrl := by
        rw [BitVec.le_def, hsub1]; exact hn
      have hle0 : (BitVec.ofNat 64 (16 * n)) ≤ ctrl := by
        rw [BitVec.le_def, hsub0]; exact hn'
      rw [BitVec.toNat_add, BitVec.toNat_sub_of_le hle1, BitVec.toNat_sub_of_le hle0,
        hsub1, hsub0]
      change (ctrl.toNat - 16 * (n + 1) + 16) % 2 ^ 64 = ctrl.toNat - 16 * n
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [haddr1, sepConj_comm,
      ptsToUninit_remerge_eq (outCap := 16 * (n + 1)) (by omega) haddr2 (by omega)]
    exact Entails.rfl

/-- Reclaim `TableBucketsOwn ctrl entries` together with `[ctrl, ctrl + buckets + 8)` holding any
    `(buckets + 8)`-byte control slice into `ptsToUninit (ctrl - 16 * buckets) (17 * buckets + 8)`. -/
theorem allocatedTableRaw_to_uninit (ctrl : BitVec 64) (entries : List Pure.BucketEntry)
    (ctrlBytes : List (BitVec 8))
    (hctrl : 16 * entries.length ≤ ctrl.toNat)
    (hreq64 : Pure.tableAllocBytes entries.length ≤ 2 ^ 64)
    (hcb_len : ctrlBytes.length = entries.length + 8) :
    (TableBucketsOwn ctrl entries ∗ ptsTo ctrl .full ctrlBytes) ⊢
      |==> ptsToUninit (ctrl - BitVec.ofNat 64 (16 * entries.length))
        (Pure.tableAllocBytes entries.length) := by
  dsimp only [TableBucketsOwn]
  have hbuckets := tableBucketsPrefixOwn_to_uninit ctrl entries entries.length hctrl
  have hctrl_uninit : ptsTo ctrl .full ctrlBytes ⊢ |==> ptsToUninit ctrl (entries.length + 8) := by
    rw [← hcb_len]
    exact ptsTo_uninit_of_full ctrl ctrlBytes
  refine Entails.trans (Entails.trans (sepConj_mono hbuckets hctrl_uninit) (bupd_sepConj _ _))
    (bupd_mono ?_)
  unfold Pure.tableAllocBytes at hreq64 ⊢
  have haddr :
      (ctrl - BitVec.ofNat 64 (16 * entries.length)) + BitVec.ofNat 64 (16 * entries.length) =
        ctrl :=
    BitVec.sub_add_cancel ctrl (BitVec.ofNat 64 (16 * entries.length))
  rw [ptsToUninit_remerge_eq (outCap := 17 * entries.length + 8) hreq64 haddr (by omega)]
  exact Entails.rfl

/-! ## 2. `hashbrown_drop` Machine Proof (`hb_drop_ok`) -/

private theorem drop_dealloc_base_eq (ctrl : BitVec 64) (buckets : Nat)
    (hb4 : 4 ≤ buckets) (hctrl : 16 * buckets ≤ ctrl.toNat) :
    (ctrl - (BitVec.ofNat 64 (buckets - 1) <<< 4)) - 16#64 =
      ctrl - BitVec.ofNat 64 (16 * buckets) := by
  have hctrl64 : ctrl.toNat < 2 ^ 64 := ctrl.isLt
  apply BitVec.eq_of_toNat_eq
  have hm1 : (BitVec.ofNat 64 (buckets - 1)).toNat = buckets - 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hlsl : (BitVec.ofNat 64 (buckets - 1) <<< 4).toNat = (buckets - 1) * 16 := by
    rw [BitVec.toNat_shiftLeft, hm1, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have h16b : (BitVec.ofNat 64 (16 * buckets)).toNat = 16 * buckets :=
    Nat.mod_eq_of_lt (by omega)
  have hle_a : (BitVec.ofNat 64 (buckets - 1) <<< 4) ≤ ctrl := by
    rw [BitVec.le_def, hlsl]; omega
  have hle_b : (16#64 : BitVec 64) ≤ ctrl - (BitVec.ofNat 64 (buckets - 1) <<< 4) := by
    rw [BitVec.le_def, BitVec.toNat_sub_of_le hle_a, hlsl]
    change 16 ≤ ctrl.toNat - (buckets - 1) * 16
    omega
  have hle_c : BitVec.ofNat 64 (16 * buckets) ≤ ctrl := by
    rw [BitVec.le_def, h16b]; exact hctrl
  rw [BitVec.toNat_sub_of_le hle_b, BitVec.toNat_sub_of_le hle_a,
    BitVec.toNat_sub_of_le hle_c, hlsl, h16b]
  change ctrl.toNat - (buckets - 1) * 16 - 16 = ctrl.toNat - 16 * buckets
  omega

/-- Atom-level proof of `hashbrown_drop` (`hbDropAtom`). -/
theorem hb_drop_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (mapPtr : BitVec 64) (entries : List Pure.BucketEntry) (mapM : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool)
    (hpl_rs : RustStdPlacement pl) (hpl_app : HashbrownAppPlacement pl)
    (hdrop_code : ctx ⊢ CodeAtomLoaded hbDropAtom pl)
    (hshim_dealloc : ctx ⊢ CodeAtomLoaded rustDeallocShimAtom pl)
    (hrdl_dealloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hm_ctx : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr hbDropAtom.id) ctx
      (hbDropSpec ta.Pool m.Block mapPtr entries mapM netBudget liveUsed sc m.freeStackNeed) := by
  have hven_drop : pl.veneerAt hbDropAtom.id 0x24 = none := hpl_app.ven_hb_drop
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [hbDropSpec]
  apply Reaches.assert_pure
    (φ := rb.x0 = mapPtr ∧ liveTableCost entries ≤ liveUsed ∧ liveUsed ≤ netBudget)
    (by sep_frame)
  intro ⟨hx0, hcost_le, hlu_le⟩
  subst mapPtr
  conv =>
    arg 3
    dsimp only [U64MapOwn]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun h => ?_
  apply Reaches.assert_pure
    (φ := rb.x0 ≠ 0#64 ∧ rb.x0.toNat % 8 = 0 ∧ rb.x0.toNat + 32 ≤ 2 ^ 64 ∧
      Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
      Pure.RefinesAssocMap entries mapM)
    (by sep_frame)
  intro ⟨_hmap_ne, _hmap_align, _hmap_bnd, hinv, _href⟩
  by_cases hempty : entries.isEmpty
  · -- Case 1: unallocated empty map (`entries = []`, `bucketMask = 0`)
    have hent_nil : entries = [] := List.isEmpty_iff.mp hempty
    subst hent_nil
    conv => arg 3; dsimp only [TableBackingOwn]; simp only [List.isEmpty_nil, ↓reduceIte]
    apply Reaches.assert_pure
      (φ := True ∧ h.bucketMask = 0#64 ∧ h.growthLeft = 0#64 ∧ h.items = 0#64 ∧
        h.ctrl ≠ 0#64 ∧ h.ctrl.toNat % 8 = 0 ∧ h.ctrl.toNat + 8 ≤ 2 ^ 64)
      (by sep_frame)
    intro ⟨_, hmask0, _⟩
    dsimp only [rawMapHdrOwn]
    sym_steps 1
    sym_branch hbr
    · -- `cbz x8, +0x28` taken (`x8 = 0`)
      have hcost0 : liveTableCost ([] : List Pure.BucketEntry) = 0 := rfl
      have hcnt0 : liveTableCount ([] : List Pure.BucketEntry) = 0 := rfl
      rw [hcost0, hcnt0, Nat.sub_zero]
      refine reaches_bupd_replace
        (A := rawMapHdrOwn rb.x0 .full h)
        (B := ptsToUninit rb.x0 32)
        (Pre := ctx ∗ regsOwn { rb with x8 := h.bucketMask } ∗
          StackBelow rb.sp (64 + m.freeStackNeed) ∗ ta.Pool netBudget liveUsed 0 sc)
        (by dsimp only [rawMapHdrOwn]; sep_frame)
        (rawMapHdrOwn_to_uninit rb.x0 h) ?_
      sym_ret
    · exfalso
      simp [hmask0] at hbr
  · -- Case 2: allocated map (`entries.length = 2^k ≥ 4`, `bucketMask = buckets - 1 ≠ 0`)
    have hempty_f : entries.isEmpty = false := Bool.eq_false_iff.mpr hempty
    have hent_ne : entries ≠ [] := fun hnil => hempty (List.isEmpty_iff.mpr hnil)
    rcases hinv with ⟨hnil, _⟩ | ⟨k, hk2, hk30, hlen_pow, _hitems, _hcap, _hnodup, _hprobe⟩
    · exact False.elim (hent_ne hnil)
    have ⟨hb4, hb_max⟩ := pow2_bounds_of_inv hk2 hk30
    have hbuckets_ge4 : 4 ≤ entries.length := by omega
    have hbuckets_max : entries.length ≤ 2 ^ 30 := by omega
    conv => arg 3; dsimp only [TableBackingOwn]; simp only [hempty_f, Bool.false_eq_true, ↓reduceIte]
    apply Reaches.assert_pure
      (φ := h.bucketMask = BitVec.ofNat 64 (entries.length - 1) ∧
        h.growthLeft = BitVec.ofNat 64 h.growthLeft.toNat ∧
        h.items = BitVec.ofNat 64 h.items.toNat ∧
        h.ctrl - BitVec.ofNat 64 (16 * entries.length) ≠ 0#64 ∧
        (h.ctrl - BitVec.ofNat 64 (16 * entries.length)).toNat % 16 = 0 ∧
        h.ctrl.toNat = (h.ctrl - BitVec.ofNat 64 (16 * entries.length)).toNat + 16 * entries.length ∧
        (h.ctrl - BitVec.ofNat 64 (16 * entries.length)).toNat + Pure.tableAllocBytes entries.length ≤ USER_VA_LIMIT ∧
        (h.ctrl - BitVec.ofNat 64 (16 * entries.length)).toNat + Pure.tableAllocBytes entries.length ≤ 2 ^ 64)
      (by sep_frame)
    intro ⟨hmask_eq, _, _, halloc_ne, _, hctrl_nat, _, halloc_bnd64⟩
    have hmask_ne0 : h.bucketMask ≠ 0#64 := by
      rw [hmask_eq]
      intro h0
      have hnat := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat] at hnat
      have hm1 : (entries.length - 1) % 2 ^ 64 = entries.length - 1 := Nat.mod_eq_of_lt (by omega)
      omega
    dsimp only [rawMapHdrOwn]
    sym_steps 1
    sym_branch hbr
    · exfalso
      exact hmask_ne0 (beq_iff_eq.mp hbr)
    · sym_steps
      have hcost_eq : liveTableCost entries = Pure.tableAllocCost (Pure.tableAllocBytes entries.length) := by
        simp [liveTableCost, hempty_f]
      have hcnt_eq : liveTableCount entries = 1 := by
        simp [liveTableCount, hempty_f]
      have hreq_ok : IsSwissTableReq (Pure.tableAllocBytes entries.length) :=
        ⟨k, hk2, hk30, by rw [hlen_pow]⟩
      have hcb_len :
          (Pure.mirrorCtrlBytes entries.length (entries.map Pure.BucketEntry.ctrlByte)).length =
            entries.length + 8 :=
        mirrorCtrlBytes_length (by simp) (hlen_pow ▸ pow2_ge4_cases hk2)
      have htable_uninit :=
        allocatedTableRaw_to_uninit h.ctrl entries
          (Pure.mirrorCtrlBytes entries.length (entries.map Pure.BucketEntry.ctrlByte))
          (by omega) (by unfold Pure.tableAllocBytes at halloc_bnd64 ⊢; omega) hcb_len
      have hboth_uninit :
          (rawMapHdrOwn rb.x0 .full h ∗
            (TableBucketsOwn h.ctrl entries ∗
              ptsTo h.ctrl .full
                (Pure.mirrorCtrlBytes entries.length (entries.map Pure.BucketEntry.ctrlByte)))) ⊢
            |==> (ptsToUninit rb.x0 32 ∗
              ptsToUninit (h.ctrl - BitVec.ofNat 64 (16 * entries.length))
                (Pure.tableAllocBytes entries.length)) :=
        Entails.trans (sepConj_mono (rawMapHdrOwn_to_uninit rb.x0 h) htable_uninit)
          (bupd_sepConj _ _)
      rw [hcnt_eq]
      refine reaches_bupd_replace
        (A := rawMapHdrOwn rb.x0 .full h ∗
          (TableBucketsOwn h.ctrl entries ∗
            ptsTo h.ctrl .full
              (Pure.mirrorCtrlBytes entries.length (entries.map Pure.BucketEntry.ctrlByte))))
        (B := ptsToUninit rb.x0 32 ∗
          ptsToUninit (h.ctrl - BitVec.ofNat 64 (16 * entries.length))
            (Pure.tableAllocBytes entries.length))
        (Pre := ctx ∗
          regsOwn
            { rb with
              x0 := (h.ctrl - (h.bucketMask <<< 4)) - 16#64
              x1 := ((h.bucketMask <<< 4) + h.bucketMask) + 25#64
              x2 := 8#64
              x8 := (h.bucketMask <<< 4) + h.bucketMask
              x9 := h.ctrl - (h.bucketMask <<< 4)
              x10 := h.bucketMask <<< 4 } ∗
          StackBelow rb.sp (64 + m.freeStackNeed) ∗
          m.Block (h.ctrl - BitVec.ofNat 64 (16 * entries.length))
            (Pure.tableAllocBytes entries.length) ∗
          ta.Pool netBudget liveUsed 1 sc)
        (by dsimp only [rawMapHdrOwn]; sep_frame)
        hboth_uninit ?_
      rw [hcost_eq]
      have hcost_le' : Pure.tableAllocCost (Pure.tableAllocBytes entries.length) ≤ liveUsed :=
        hcost_eq ▸ hcost_le
      have hx0_alloc :
          (h.ctrl - (h.bucketMask <<< 4)) - 16#64 =
            h.ctrl - BitVec.ofNat 64 (16 * entries.length) := by
        rw [hmask_eq]
        exact drop_dealloc_base_eq h.ctrl entries.length hbuckets_ge4 (by omega)
      have hpre_dealloc :
          (h.ctrl - (h.bucketMask <<< 4)) - 16#64 =
            h.ctrl - BitVec.ofNat 64 (16 * entries.length) ∧
          h.ctrl - BitVec.ofNat 64 (16 * entries.length) ≠ 0#64 ∧
          IsSwissTableReq (Pure.tableAllocBytes entries.length) ∧
          1 ≤ 1 ∧
          Pure.tableAllocCost (Pure.tableAllocBytes entries.length) ≤ liveUsed ∧
          liveUsed ≤ netBudget :=
        ⟨hx0_alloc, halloc_ne, hreq_ok, Nat.le_refl 1, hcost_le', hlu_le⟩
      have hdealloc :=
        rust_dealloc_table_ok m ta (h.ctrl - BitVec.ofNat 64 (16 * entries.length))
          (Pure.tableAllocBytes entries.length) netBudget liveUsed 1 sc
          hpl_rs hpl_app hshim_dealloc hrdl_dealloc hm_ctx
      sym_call hdealloc

/-- Public symbol-level proof of `hashbrown_drop` matching `HashbrownMapOps.drop_ok`. -/
@[fn_spec "hashbrown_drop"]
theorem hb_drop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (mapPtr : BitVec 64) (entries : List Pure.BucketEntry) (mapM : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool)
    (hpl_rs : RustStdPlacement pl) (hpl_app : HashbrownAppPlacement pl)
    (hdrop_code : ctx ⊢ CodeAtomLoaded hbDropAtom pl)
    (hshim_dealloc : ctx ⊢ CodeAtomLoaded rustDeallocShimAtom pl)
    (hrdl_dealloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hm_ctx : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr "hashbrown_drop") ctx
      (hbDropSpec ta.Pool m.Block mapPtr entries mapM netBudget liveUsed sc m.freeStackNeed) := by
  rw [hpl_app.sym_hb_drop]
  exact hb_drop_atom_ok m ta mapPtr entries mapM netBudget liveUsed sc
    hpl_rs hpl_app hdrop_code hshim_dealloc hrdl_dealloc hm_ctx

end CaseStudies.Hashbrown

end