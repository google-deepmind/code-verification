/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.AllocShims
public import CaseStudies.Hashbrown.Proofs.MapSpecs
import ProofLib.Arm64.V5
import CaseStudies.Hashbrown.Generated.DropDecomp

/-!
# `hashbrown_drop` Machine Proof & Table Reclamation (`CaseStudies.Hashbrown.Proofs.Drop`)

Proves `hb_drop_ok` (`HashbrownMapOps.drop_ok`) over `hbDropAtom` (11 instructions, branch on empty
vs. allocated table + tail call to `__rust_dealloc`) via ProofLib V5 (`MidProg`), together with
reusable view-shift (`|==>`) reclamation lemmas converting `rawMapHdrOwn` and allocated
`TableBucketsOwn + mirrorCtrlBytes` slices back into `ptsToUninit` for `Drop` and `ReserveRehash`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V2

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Pure
open CaseStudies.Hashbrown.Generated.DropDecomp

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

section DropV5

open ProofLib.Core.V5 ProofLib.Arm64.V5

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

private def freeTableAnyPtrSpec (pool : Nat → Nat → Nat → Bool → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (req netBudget liveUsed liveTables : Nat) (sc : Bool) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 ≠ 0#64 ∧
      IsSwissTableReq req ∧
      1 ≤ liveTables ∧
      Pure.tableAllocCost req ≤ liveUsed ∧
      liveUsed ≤ netBudget⌝ ∗
    ptsToUninit rb.x0 req ∗
    block rb.x0 req ∗
    pool netBudget liveUsed liveTables sc
  post := fun _ _ =>
    pool netBudget (liveUsed - Pure.tableAllocCost req) (liveTables - 1) sc

private theorem rawMapHdr_uninit_wand (mapPtr : BitVec 64) (h : RawMapHdr) :
    ptsToU64 mapPtr .full h.ctrl ⊢
      ptsToU64 (mapPtr + 8#64) .full h.bucketMask -∗
      ptsToU64 (mapPtr + 16#64) .full h.growthLeft -∗
      ptsToU64 (mapPtr + 24#64) .full h.items -∗
      |==> ptsToUninit mapPtr 32 := by
  refine sepImp_intro (sepImp_intro (sepImp_intro ?_))
  refine Entails.trans ?_ (rawMapHdrOwn_to_uninit mapPtr h)
  dsimp only [rawMapHdrOwn]; sep_perm

private theorem allocatedTableRaw_uninit_wand (ctrl : BitVec 64)
    (entries : List Pure.BucketEntry) (ctrlBytes : List (BitVec 8))
    (hctrl : 16 * entries.length ≤ ctrl.toNat)
    (hreq64 : Pure.tableAllocBytes entries.length ≤ 2 ^ 64)
    (hcb_len : ctrlBytes.length = entries.length + 8) :
    TableBucketsOwn ctrl entries ⊢
      ptsTo ctrl .full ctrlBytes -∗
      |==> ptsToUninit (ctrl - BitVec.ofNat 64 (16 * entries.length))
        (Pure.tableAllocBytes entries.length) :=
  sepImp_intro (allocatedTableRaw_to_uninit ctrl entries ctrlBytes hctrl hreq64 hcb_len)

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
  have hvenLoaded : ctx ⊢ AtomVeneersLoaded hbDropAtom pl :=
    Entails.trans (affine_elim ctx) <|
      atomVeneersLoaded_of_relocs fun r hr _ => by
        simp only [hbDropAtom, hashbrown_dropAtom, List.mem_singleton] at hr
        subst hr
        exact hpl_app.ven_hb_drop
  let req := Pure.tableAllocBytes entries.length
  have hDeallocAny :
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeTableAnyPtrSpec ta.Pool m.Block req netBudget liveUsed 1 sc m.freeStackNeed) :=
    AbiCallOk.def_iff.mpr fun rb cap hsp hcap => by
      have h1 := AbiCallOk.def_iff.mp
        (rust_dealloc_table_ok m ta rb.x0 req netBudget liveUsed 1 sc
          hpl_rs hpl_app hshim_dealloc hrdl_dealloc hm_ctx) rb cap hsp hcap
      refine Reaches.bupd_left (Entails.trans ?_ (bupd_intro _)) h1
      dsimp only [freeTableAnyPtrSpec, freeTablePoolSpec]
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      refine pure_sepConj_elim_left fun ⟨hne, hreq, hlt, hcost, hlu⟩ => ?_
      exact pure_sepConj_intro_left ⟨rfl, hne, hreq, hlt, hcost, hlu⟩ Entails.rfl
  let callees : List (Arm64ExtCallee onExit ctx hbDrop_ccTable .sysv) :=
    [ Arm64ExtCallee.ofAbiCallOk 0 1 3 0 (pl.symAddr rustDeallocSym)
        (fun xs => match xs with
          | [ptr, _, _] =>
              ⌜ptr ≠ 0#64 ∧ IsSwissTableReq req ∧ 1 ≤ 1 ∧
                Pure.tableAllocCost req ≤ liveUsed ∧ liveUsed ≤ netBudget⌝ ∗
              ptsToUninit ptr req ∗ m.Block ptr req ∗
              ta.Pool netBudget liveUsed 1 sc
          | _ => ⌜False⌝)
        (fun _ _ => ta.Pool netBudget (liveUsed - Pure.tableAllocCost req) 0 sc)
        (by intro rb; dsimp only [aapcs64GprVals, freeTableAnyPtrSpec]; exact Entails.rfl)
        (by intro rb rb'; dsimp only [aapcs64GprVals, freeTableAnyPtrSpec]; exact Entails.rfl)
        hDeallocAny ]
  refine AbiCallOk.elim_post_bupd ?_
  refine abiCallOk_of_midFn_ext (ccTable := hbDrop_ccTable) 1 0 1 0 hbDrop_l2
    callees
    (hNodup := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hSelfNotIn := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hbDrop_hints.frameSize + m.freeStackNeed)
    (hStack := by dsimp only [hbDrop_hints, hbDropSpec]; omega)
    (fun xs => match xs with
      | [x0] =>
          ⌜x0 = mapPtr ∧ liveTableCost entries ≤ liveUsed ∧ liveUsed ≤ netBudget⌝ ∗
          U64MapOwn m.Block mapPtr entries mapM ∗
          ta.Pool netBudget liveUsed (liveTableCount entries) sc
      | _ => ⌜False⌝)
    (fun _ _ =>
      |==> (ptsToUninit mapPtr 32 ∗
        ta.Pool netBudget (liveUsed - liveTableCost entries) 0 sc))
    (by intro rb; dsimp only [aapcs64GprVals, hbDropSpec]; exact Entails.rfl)
    (by intro rb rb'; dsimp only [aapcs64GprVals, hbDropSpec]; exact Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      hbDrop_lowerSoundWith onExit pl ctx envCtx m.freeStackNeed _
        hdrop_code hvenLoaded
        (by
          intro d hd
          simp only [hbDrop_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          simp [callees, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, freeTableAnyPtrSpec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [hbDrop_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          exact ⟨rfl, rfl, by
            simp [callees, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, rustDeallocSym]⟩)))
    (fun xs hLen => by
      match xs with
      | [x0] =>
        dsimp only
        refine Entails.trans (sepConj_elim_right ctx _) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, hcost_le, hlu_le⟩ => ?_
        subst x0
        dsimp only [U64MapOwn]
        rw [sepExists_sepConj_left]
        refine sepExists_elim fun h => ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨_hmap_ne, _hmap_al, _hmap_bnd, hinv, _href⟩ => ?_
        dsimp only [rawMapHdrOwn]
        prog_inline; intro ab _
        prog_steps_block
        prog_branch
        · rename_i hzero
          have hmask0 : h.bucketMask = 0#64 := eq_of_beq hzero
          cases entries with
          | nil =>
            prog_steps_block
            simp only [matchGprList, liveTableCost, liveTableCount, List.isEmpty_nil, ↓reduceIte,
              Nat.sub_zero]
            have hhdr_u :
                (ptsToU64 mapPtr .full h.ctrl ∗ ptsToU64 (mapPtr + 8#64) .full h.bucketMask ∗
                  ptsToU64 (mapPtr + 16#64) .full h.growthLeft ∗
                  ptsToU64 (mapPtr + 24#64) .full h.items) ⊢ |==> ptsToUninit mapPtr 32 :=
              rawMapHdrOwn_to_uninit mapPtr h
            ipm enter as [[hhdr, _hback], hpool]
            ipm update huninit by hhdr_u
            ipm update intro
            ipm frame!
          | cons e es =>
            rcases hinv with ⟨hnil, _⟩ | ⟨k, hk2, hk30, hlen_pow, _⟩
            · exact absurd hnil (List.cons_ne_nil _ _)
            · dsimp only [TableBackingOwn]
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
              ipm enter as [[_hhdr, [pure hback_pure, _hblk, _hbuckets, _hcb]], _hpool]
              have ⟨hb4, hb_max⟩ := pow2_bounds_of_inv hk2 hk30
              have ht := congrArg BitVec.toNat (hmask0.symm.trans hback_pure.1)
              simp only [BitVec.toNat_ofNat] at ht
              rw [Nat.mod_eq_of_lt (by omega)] at ht
              omega
        · rename_i hnz
          by_cases hempty : entries.isEmpty
          · have hnil : entries = [] := List.isEmpty_iff.mp hempty
            subst hnil
            dsimp only [TableBackingOwn]
            simp only [List.isEmpty_nil, ↓reduceIte]
            ipm enter as [[_hhdr, [pure hback_pure, _hemp]], _hpool]
            simp [hback_pure.2.1] at hnz
          · have hempty_f : entries.isEmpty = false := Bool.eq_false_iff.mpr hempty
            have hent_ne : entries ≠ [] := fun hnil => hempty (List.isEmpty_iff.mpr hnil)
            rcases hinv with ⟨hnil, _⟩ | ⟨k, hk2, hk30, hlen_pow, _⟩
            · exact absurd hnil hent_ne
            have ⟨hb4, hb_max⟩ := pow2_bounds_of_inv hk2 hk30
            dsimp only [TableBackingOwn]
            rw [hempty_f]
            simp only [Bool.false_eq_true, ↓reduceIte]
            ipm enter as [[hhdr, [pure hback_pure, hblk, hbuckets, hctrl_bytes]], hpool]
            rcases hback_pure with ⟨hmask_eq, _, _, halloc_ne, _, hctrl_nat, _, halloc_bnd64⟩
            ipm exit
            prog_steps_block
            have hcb_len :
                (Pure.mirrorCtrlBytes entries.length (entries.map Pure.BucketEntry.ctrlByte)).length =
                  entries.length + 8 :=
              mirrorCtrlBytes_length (by simp) (hlen_pow ▸ pow2_ge4_cases hk2)
            have hcost_eq : liveTableCost entries = Pure.tableAllocCost req := by
              simp [liveTableCost, hempty_f, req]
            have hcnt_eq : liveTableCount entries = 1 := by
              simp [liveTableCount, hempty_f]
            have hptr_eq :
                h.ctrl - (h.bucketMask <<< 4) - 16#64 =
                  h.ctrl - BitVec.ofNat 64 (16 * entries.length) := by
              rw [hmask_eq]
              exact drop_dealloc_base_eq h.ctrl entries.length (by omega) (by omega)
            rw [hcnt_eq]
            ipm enter
            ipm have hw1 by rawMapHdr_uninit_wand mapPtr h
            ipm have hbu from hyp hw1 with [hyp H15, hyp H151, hyp H1511]
            ipm update huninit from hyp hbu
            ipm have htbl_bu by allocatedTableRaw_uninit_wand h.ctrl entries
              (Pure.mirrorCtrlBytes entries.length (entries.map Pure.BucketEntry.ctrlByte))
              (by omega) (by unfold Pure.tableAllocBytes at halloc_bnd64 ⊢; omega) hcb_len
            ipm have htbl_bu2 from hyp htbl_bu with [hyp H12]
            ipm update htbl_uninit from hyp htbl_bu2
            ipm exit
            rw [← hptr_eq]
            prog_ext_call! => _
            · exact ⟨hptr_eq ▸ halloc_ne, ⟨k, hk2, hk30, by dsimp only [req]; rw [hlen_pow]⟩,
                Nat.le_refl 1, hcost_eq ▸ hcost_le, hlu_le⟩
            · dsimp only [matchGprList]
              rw [hcost_eq]
              refine Entails.trans ?_ (bupd_intro _)
              sep_perm)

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

end DropV5

end CaseStudies.Hashbrown.Proofs.V2

end
