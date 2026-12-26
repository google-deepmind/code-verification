/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableControl
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableModel
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableRehashPure
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableResizePure
public import VerifiedLibraries.RustStd.Proofs.Collections.SwissTableAt
public import VerifiedLibraries.RustStd.Proofs.TableAllocBase
public import VerifiedLibraries.RustStd.Proofs.Alloc.PoolExtra

/-!
# Layout- & Allocator-Parametric `RawTable` Growth Specifications (`RawTableGrowthDefs`)

Provides V5-free, layout- and allocator-polymorphic separation-logic definitions, bucket
focusing/partial-move helpers, and `AbiSpec` / V2 `CallSpec` contracts for `hashbrown`'s
`RawTable::with_capacity` and `RawTable::reserve_rehash` monomorphizations:

1. **Header & table ownership**: `RawTableHdr`, `rawTableHdrOwn`, `EmptyCtrlAt`,
   `RawTableBackingAt`, `RawTableAt`, and bidirectional bridges to `SwissTableAt`.
2. **Pool-polymorphic allocator bundles**: `RawTableAllocOnlyOps` and `RawTableAllocOps`
   parameterized over an arbitrary pool state `B`, with turnkey adapters from `AllocOnlyPoolOps`
   and `HashbrownTableAlloc`.
3. **Bucket hole, swap, and partial-move helpers**: single-slot (`SwissBucketsHoleAt`),
   two-slot (`SwissBucketsHole2At`), and resize scan-prefix (`SwissBucketsMovePrefixAt`)
   lemmas over `SwissBucketsBelowAt`, plus backing split/merge and `memset` control helpers.
4. **Top-level contracts**: `rawTableWithCapacitySpec` / `rawTableWithCapacityCallSpec` and
   `rawTableReserveRehashSpec` / `rawTableReserveRehashCallSpec`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Collections

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.Mallocng
open VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.Pure.SwissTable

/-! ## 0. Private Separation-Logic & List Helpers -/

private theorem abiCallOk_conseq_pure {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec spec' : AbiSpec} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx spec flavor)
    (P : MachineRegs → Prop) (hneed : spec.stackNeed ≤ spec'.stackNeed)
    (hpre : ∀ rb, spec'.pre rb ⊢ ⌜P rb⌝ ∗ spec.pre rb)
    (hpost : ∀ rb rb', P rb → spec.post rb rb' ⊢ spec'.post rb rb') :
    AbiCallOk onExit entry ctx spec' flavor := by
  refine AbiCallOk.def_iff.mpr fun rb cap hsp hle => ?_
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpre rb)))) ?_
  refine Reaches.mono_pre
    (by sep_perm : _ ⊢ ⌜P rb⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb)) ?_
  refine Reaches.pure_left fun hP => ?_
  exact Reaches.mono_post (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' =>
    sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb' hP)))))
    (AbiCallOk.def_iff.mp hok rb cap hsp (Nat.le_trans hneed hle))

private theorem ptsToUninit_join_uncond (a : BitVec 64) (m n : Nat) :
    (ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n) ⊢ ptsToUninit a (m + n) := by
  by_cases hm : m = 0
  · subst hm; simp only [ptsToUninit_zero, emp_sepConj, BitVec.add_zero,
      Nat.zero_add]; exact Entails.rfl
  · by_cases hn : n = 0
    · subst hn; simp only [ptsToUninit_zero, sepConj_emp, Nat.add_zero]; exact Entails.rfl
    · refine Entails.trans (sepConj_mono_left _ (assert_pure_left (ptsToUninit_va_bound (by omega)))) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜a.toNat + m ≤ USER_VA_LIMIT⌝ ∗ (ptsToUninit (a + BitVec.ofNat 64 m) n ∗ ptsToUninit a m)) ?_
      refine pure_sepConj_elim_left fun hm' => ?_
      refine Entails.trans (sepConj_mono_left _ (assert_pure_left (ptsToUninit_va_bound (by omega)))) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜(a + BitVec.ofNat 64 m).toNat + n ≤ USER_VA_LIMIT⌝ ∗
          (ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n)) ?_
      refine pure_sepConj_elim_left fun hn' => ?_
      have hmn : m + n ≤ 2 ^ 64 := by unfold USER_VA_LIMIT at hm' hn'; omega
      rw [ptsToUninit_split a m n hmn]; exact Entails.rfl

private theorem list_drop_eq_cons {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length) :
    xs.drop i = xs[i]'hi :: xs.drop (i + 1) := by
  apply List.ext_getElem
  · simp
  · intro n hn1 hn2
    cases n with
    | zero => simp
    | succ k => simp

/-! ## 1. `RawTableHdr`, `RawTableBackingAt`, `RawTableAt`, & `SwissTableAt` Bridges -/

/-- 32-byte `RawTableInner` header: `+0x00` `ctrl`, `+0x08` `bucketMask`,
    `+0x10` `growthLeft`, `+0x18` `items`. -/
structure RawTableHdr where
  ctrl : BitVec 64
  bucketMask : BitVec 64
  growthLeft : BitVec 64
  items : BitVec 64
  deriving DecidableEq, Repr

/-- Ownership of the 32-byte `RawTable` header at `tablePtr` as 4 contiguous `u64` words. -/
@[expose] def rawTableHdrOwn (tablePtr : BitVec 64) (dq : Dfrac) (h : RawTableHdr) : SepProp :=
  ptsToU64 tablePtr dq h.ctrl ∗
  ptsToU64 (tablePtr + 8#64) dq h.bucketMask ∗
  ptsToU64 (tablePtr + 16#64) dq h.growthLeft ∗
  ptsToU64 (tablePtr + 24#64) dq h.items

/-- Combine two adjacent 16-byte `stp` writes into `rawTableHdrOwn`. -/
theorem ptsTo16_pair_eq_rawTableHdrOwn (tablePtr : BitVec 64) (h : RawTableHdr) :
    (ptsTo tablePtr .full (leBytes64 h.ctrl ++ leBytes64 h.bucketMask) ∗
     ptsTo (tablePtr + 16#64) .full (leBytes64 h.growthLeft ++ leBytes64 h.items)) =
      rawTableHdrOwn tablePtr .full h := by
  rw [ptsToU64_pair_eq, ptsToU64_pair_eq]
  have h24 : tablePtr + 16#64 + 8#64 = tablePtr + 24#64 := by bv_omega
  rw [h24, rawTableHdrOwn, sepConj_assoc]

/-- Reclaim a 32-byte `rawTableHdrOwn` into `ptsToUninit tablePtr 32`. -/
theorem rawTableHdrOwn_to_uninit (tablePtr : BitVec 64) (h : RawTableHdr) :
    rawTableHdrOwn tablePtr .full h ⊢ |==> ptsToUninit tablePtr 32 := by
  rw [← ptsTo16_pair_eq_rawTableHdrOwn]
  have h1 : ptsTo tablePtr .full (leBytes64 h.ctrl ++ leBytes64 h.bucketMask) ⊢
      |==> ptsToUninit tablePtr 16 := by
    have hlen : (leBytes64 h.ctrl ++ leBytes64 h.bucketMask).length = 16 := by simp
    rw [← hlen]; exact ptsTo_uninit_of_full _ _
  have h2 : ptsTo (tablePtr + 16#64) .full (leBytes64 h.growthLeft ++ leBytes64 h.items) ⊢
      |==> ptsToUninit (tablePtr + 16#64) 16 := by
    have hlen : (leBytes64 h.growthLeft ++ leBytes64 h.items).length = 16 := by simp
    rw [← hlen]; exact ptsTo_uninit_of_full _ _
  exact Entails.trans (Entails.trans (sepConj_mono h1 h2) (bupd_sepConj _ _))
    (bupd_mono (ptsToUninit_join_uncond tablePtr 16 16))

/-- Persistent ownership of the 8-byte static `TAG_EMPTY` control group used by empty tables. -/
@[expose] def EmptyCtrlAt (emptyCtrlAddr : BitVec 64) : SepProp :=
  ⌜emptyCtrlAddr ≠ 0#64 ∧
    emptyCtrlAddr.toNat % 8 = 0 ∧
    emptyCtrlAddr.toNat + 8 ≤ 2 ^ 64⌝ ∗
  ptsTo emptyCtrlAddr .discarded (List.replicate 8 TAG_EMPTY)

instance instSepPersistentEmptyCtrlAt (emptyCtrlAddr : BitVec 64) :
    SepPersistent (EmptyCtrlAt emptyCtrlAddr) := by
  unfold EmptyCtrlAt; infer_instance

/-- Backing heap ownership & pointer geometry for a `RawTable` matching header `h`:
    empty tables point to persistent `EmptyCtrlAt`; non-empty tables own `block`,
    `SwissBucketsBelowAt`, and mirrored control bytes at `h.ctrl`. -/
@[expose] def RawTableBackingAt {K V : Type} (elemSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (validAlloc : BitVec 64 → Nat → Prop) (block : BitVec 64 → Nat → SepProp)
    (h : RawTableHdr) (entries : List (BucketEntry K V)) : SepProp :=
  if entries.isEmpty then
    ⌜entries = [] ∧ h.bucketMask = 0#64 ∧ h.growthLeft = 0#64 ∧ h.items = 0#64 ∧
      h.ctrl ≠ 0#64 ∧ h.ctrl.toNat % 8 = 0 ∧ h.ctrl.toNat + 8 ≤ 2 ^ 64⌝ ∗
    ptsTo h.ctrl .discarded (List.replicate 8 TAG_EMPTY)
  else
    let buckets := entries.length
    let req := tableAllocBytes elemSize 8 buckets
    let allocBase := h.ctrl - BitVec.ofNat 64 (elemSize * buckets)
    ⌜h.bucketMask = BitVec.ofNat 64 (buckets - 1) ∧
      validAlloc allocBase req ∧
      h.ctrl = allocBase + BitVec.ofNat 64 (elemSize * buckets)⌝ ∗
    block allocBase req ∗
    SwissBucketsBelowAt elemSize entryRep h.ctrl entries ∗
    ptsTo h.ctrl .full (mirrorCtrlBytes buckets (entries.map (BucketEntry.ctrlByte hash)))

/-- Complete representation predicate for a valid `RawTable` at `tablePtr` refining `st`. -/
@[expose] def RawTableAt {K V : Type} (elemSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (validAlloc : BitVec 64 → Nat → Prop) (block : BitVec 64 → Nat → SepProp)
    (tablePtr : BitVec 64) (st : SwissTableState K V) : SepProp :=
  ∃ₛ h : RawTableHdr,
    ⌜tablePtr ≠ 0#64 ∧ tablePtr.toNat % 8 = 0 ∧ tablePtr.toNat + 32 ≤ 2 ^ 64 ∧
      h.growthLeft.toNat = st.growthLeft ∧ h.items.toNat = st.items ∧ st.Inv hash⌝ ∗
    rawTableHdrOwn tablePtr .full h ∗
    RawTableBackingAt elemSize entryRep hash validAlloc block h st.entries

/-- Pure bounds on `st.buckets`, `st.growthLeft`, and `st.items` from `st.Inv hash`. -/
theorem swissTableState_bounds_of_inv {K V : Type} {hash : K → BitVec 64}
    {st : SwissTableState K V} (hinv : st.Inv hash) :
    st.buckets ≤ 2 ^ 30 ∧ st.growthLeft < 2 ^ 64 ∧ st.items < 2 ^ 64 := by
  rcases hinv with ⟨hnil, hgl, hit⟩ | ⟨k, hk2, hk30, hlen, _, hsum, _, _⟩
  · simp [SwissTableState.buckets, hnil, hgl, hit]
  · have hlt := bucketToGrowthLeft_lt_pow2 hk2
    have hpow : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
    refine ⟨by simp [SwissTableState.buckets, hlen]; exact hpow, ?_, ?_⟩ <;> omega

/-- Non-wrapping pointer arithmetic for a non-empty `RawTableBackingAt` whose `validAlloc`
    guarantees `p.toNat + req < 2 ^ 63`. -/
theorem rawTableBackingAt_nonempty_geom {elemSize buckets : Nat} {ctrl : BitVec 64}
    {validAlloc : BitVec 64 → Nat → Prop}
    (hvalid_basic : ∀ p req, validAlloc p req →
      p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ p.toNat + req < 2 ^ 63)
    (hva : validAlloc (ctrl - BitVec.ofNat 64 (elemSize * buckets))
      (tableAllocBytes elemSize 8 buckets)) :
    let allocBase := ctrl - BitVec.ofNat 64 (elemSize * buckets)
    allocBase ≠ 0#64 ∧ allocBase.toNat % 8 = 0 ∧
    ctrl.toNat = allocBase.toNat + elemSize * buckets ∧
    elemSize * buckets ≤ ctrl.toNat ∧ ctrl.toNat + buckets + GROUP_WIDTH < 2 ^ 63 := by
  intro allocBase
  obtain ⟨hne0, hmod8, hlt63⟩ := hvalid_basic allocBase (tableAllocBytes elemSize 8 buckets) hva
  have hle_off : elemSize * buckets ≤ tableCtrlOffset elemSize 8 buckets :=
    le_alignUp (elemSize * buckets) (tableCtrlAlign 8)
  have hreq_def : tableAllocBytes elemSize 8 buckets =
      tableCtrlOffset elemSize 8 buckets + buckets + GROUP_WIDTH := rfl
  have hctrl_eq : allocBase + BitVec.ofNat 64 (elemSize * buckets) = ctrl := by
    dsimp only [allocBase]; bv_omega
  have hctrl_nat : ctrl.toNat = allocBase.toNat + elemSize * buckets := by
    rw [← hctrl_eq, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact ⟨hne0, hmod8, hctrl_nat, by omega, by omega⟩

private theorem tableCtrlOffset_align8 {elemSize buckets : Nat} (hdvd : 8 ∣ elemSize * buckets) :
    tableCtrlOffset elemSize 8 buckets = elemSize * buckets :=
  tableCtrlOffset_of_dvd (by change 8 ∣ elemSize * buckets; exact hdvd)

/-- Forward bridge: non-empty `RawTableBackingAt` entails `SwissTableAt` (`bucketAlign = 8`). -/
theorem rawTableBackingAt_to_swissTableAt {K V : Type} (elemSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (validAlloc : BitVec 64 → Nat → Prop) (block : BitVec 64 → Nat → SepProp)
    (h : RawTableHdr) (st : SwissTableState K V)
    (hvalid_basic : ∀ p req, validAlloc p req →
      p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ p.toNat + req < 2 ^ 63)
    (hinv : st.Inv hash) (hne : st.entries ≠ []) (hsz : 0 < elemSize)
    (hdvd : 8 ∣ elemSize * st.buckets) :
    RawTableBackingAt elemSize entryRep hash validAlloc block h st.entries ⊢
      SwissTableAt block elemSize 8 hash entryRep h.ctrl st := by
  have hisEmpty : st.entries.isEmpty = false := by
    cases he : st.entries with | nil => exact absurd he hne | cons _ _ => rfl
  simp only [RawTableBackingAt, hisEmpty, Bool.false_eq_true, ↓reduceIte, SwissTableAt]
  have hoff := tableCtrlOffset_align8 hdvd
  have hpos_b : 0 < st.buckets := by
    cases he : st.entries with
    | nil => exact absurd he hne
    | cons _ _ => simp [SwissTableState.buckets, he]
  refine pure_sepConj_elim_left fun ⟨_, hva, _⟩ => ?_
  obtain ⟨_, hmod8, _, hle_ctrl, hlt63⟩ := rawTableBackingAt_nonempty_geom hvalid_basic hva
  have hpure : st.Inv hash ∧ 0 < elemSize ∧ 0 < 8 ∧ 0 < st.buckets ∧
      tableCtrlOffset elemSize 8 st.buckets ≤ h.ctrl.toNat ∧
      h.ctrl.toNat + st.buckets + GROUP_WIDTH < 2 ^ 63 ∧
      (h.ctrl - BitVec.ofNat 64 (tableCtrlOffset elemSize 8 st.buckets)).toNat %
        tableCtrlAlign 8 = 0 := by
    rw [hoff]
    exact ⟨hinv, hsz, by omega, hpos_b, hle_ctrl, hlt63, hmod8⟩
  refine pure_sepConj_intro_left hpure ?_
  rw [hoff, Nat.sub_self, ptsToUninit_zero]
  simp only [SwissTableState.mirroredCtrl, SwissTableState.ctrlBytes, SwissTableState.buckets]
  sep_perm

/-- Backward bridge: non-empty `SwissTableAt` entails `RawTableBackingAt` (`bucketAlign = 8`). -/
theorem swissTableAt_to_rawTableBackingAt {K V : Type} (elemSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (validAlloc : BitVec 64 → Nat → Prop) (block : BitVec 64 → Nat → SepProp)
    (h : RawTableHdr) (st : SwissTableState K V)
    (hne : st.entries ≠ []) (hdvd : 8 ∣ elemSize * st.buckets)
    (hmask : h.bucketMask = BitVec.ofNat 64 (st.buckets - 1))
    (hva : validAlloc (h.ctrl - BitVec.ofNat 64 (elemSize * st.buckets))
      (tableAllocBytes elemSize 8 st.buckets)) :
    SwissTableAt block elemSize 8 hash entryRep h.ctrl st ⊢
      RawTableBackingAt elemSize entryRep hash validAlloc block h st.entries := by
  have hisEmpty : st.entries.isEmpty = false := by
    cases he : st.entries with | nil => exact absurd he hne | cons _ _ => rfl
  simp only [RawTableBackingAt, hisEmpty, Bool.false_eq_true, ↓reduceIte, SwissTableAt]
  have hoff := tableCtrlOffset_align8 hdvd
  refine pure_sepConj_elim_left fun _ => ?_
  have hctrl_add : h.ctrl =
      (h.ctrl - BitVec.ofNat 64 (elemSize * st.entries.length)) +
        BitVec.ofNat 64 (elemSize * st.entries.length) := by bv_omega
  refine pure_sepConj_intro_left ⟨hmask, hva, hctrl_add⟩ ?_
  rw [hoff, Nat.sub_self, ptsToUninit_zero]
  simp only [SwissTableState.mirroredCtrl, SwissTableState.ctrlBytes, SwissTableState.buckets]
  sep_perm

/-! ## 2. Pool-Polymorphic Allocator Capabilities & Adapters -/

/-- Pool-polymorphic `__rust_alloc(req, 8)` contract for a `RawTable` backing allocation. -/
@[expose] def rawTableAllocSpec {B : Type} (pool : B → SepProp)
    (block : BitVec 64 → Nat → SepProp) (validAlloc : BitVec 64 → Nat → Prop)
    (afterAlloc : B → Nat → B) (b : B) (req : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = BitVec.ofNat 64 req ∧ rb.x1 = 8#64⌝ ∗ pool b
  post := fun _ rb' =>
    ∃ₛ p : BitVec 64,
      ⌜rb'.x0 = p ∧ validAlloc p req⌝ ∗ block p req ∗ ptsToUninit p req ∗ pool (afterAlloc b req)

/-- Pool-polymorphic `__rust_dealloc(ptr, req, 8)` contract for a `RawTable` backing allocation. -/
@[expose] def rawTableDeallocSpec {B : Type} (pool : B → SepProp)
    (block : BitVec 64 → Nat → SepProp) (afterDealloc : B → Nat → B)
    (b : B) (ptr : BitVec 64) (req : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 req ∧ rb.x2 = 8#64⌝ ∗
    block ptr req ∗ ptsToUninit ptr req ∗ pool b
  post := fun _ _ => pool (afterDealloc b req)

#derive_abi_frames rawTableAllocSpec
#derive_abi_frames rawTableDeallocSpec

/-- V2 `CallSpec` for `__rust_no_alloc_shim_is_unstable_v2`. -/
@[expose] def rawTableNoAllocShimCallSpec : CallSpec :=
  CallSpec.fn0_void 0 (pre := emp) (post := emp)

/-- V2 `CallSpec` for `rawTableAllocSpec`. -/
@[expose] def rawTableAllocCallSpec {B : Type} (pool : B → SepProp)
    (block : BitVec 64 → Nat → SepProp) (validAlloc : BitVec 64 → Nat → Prop)
    (afterAlloc : B → Nat → B) (b : B) (req : Nat) (stackNeed : Nat := 0) : CallSpec :=
  CallSpec.fn2 stackNeed
    (pre := fun size align => ⌜size = BitVec.ofNat 64 req ∧ align = 8#64⌝ ∗ pool b)
    (post := fun _ _ p =>
      ⌜validAlloc p req⌝ ∗ block p req ∗ ptsToUninit p req ∗ pool (afterAlloc b req))

/-- V2 `CallSpec` for `rawTableDeallocSpec`. -/
@[expose] def rawTableDeallocCallSpec {B : Type} (pool : B → SepProp)
    (block : BitVec 64 → Nat → SepProp) (afterDealloc : B → Nat → B)
    (b : B) (ptr : BitVec 64) (req : Nat) (stackNeed : Nat := 0) : CallSpec :=
  CallSpec.fn3_void stackNeed
    (pre := fun x0 x1 x2 =>
      ⌜x0 = ptr ∧ x1 = BitVec.ofNat 64 req ∧ x2 = 8#64⌝ ∗
      block ptr req ∗ ptsToUninit ptr req ∗ pool b)
    (post := fun _ _ _ => pool (afterDealloc b req))

/-- Allocation-only pool capability bundle for `RawTable::with_capacity` (`align = 8`). -/
structure RawTableAllocOnlyOps (B : Type) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) where
  Ctx : SepProp
  [ctx_persistent : SepPersistent Ctx]
  Pool : B → SepProp
  Block : BitVec 64 → Nat → SepProp
  ValidAlloc : BitVec 64 → Nat → Prop
  validAlloc_basic : ∀ p req, ValidAlloc p req →
    p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ p.toNat + req < 2 ^ 63
  CanAlloc : B → Nat → Prop
  afterAlloc : B → Nat → B
  noAllocSym : String
  allocSym : String
  mallocStackNeed : Nat
  no_alloc_shim_ok :
    AbiCallOk onExit (pl.symAddr noAllocSym) Ctx rustNoAllocShimSpec
  rust_alloc_ok : ∀ (b : B) (req : Nat), CanAlloc b req →
    AbiCallOk onExit (pl.symAddr allocSym) Ctx
      (rawTableAllocSpec Pool Block ValidAlloc afterAlloc b req mallocStackNeed)

attribute [instance] RawTableAllocOnlyOps.ctx_persistent

/-- Allocation-and-deallocation pool capability bundle for `RawTable::reserve_rehash`. -/
structure RawTableAllocOps (B : Type) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) extends RawTableAllocOnlyOps B onExit pl where
  CanDealloc : B → Nat → Prop
  afterDealloc : B → Nat → B
  deallocSym : String
  freeStackNeed : Nat
  rust_dealloc_ok : ∀ (b : B) (ptr : BitVec 64) (req : Nat),
    ValidAlloc ptr req → CanDealloc b req →
    AbiCallOk onExit (pl.symAddr deallocSym) Ctx
      (rawTableDeallocSpec Pool Block afterDealloc b ptr req freeStackNeed)

/-- Lift `RawTableAllocOnlyOps.no_alloc_shim_ok` to V2 `FnSpecAt`. -/
theorem RawTableAllocOnlyOps.no_alloc_shim_fnSpecAt {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawTableAllocOnlyOps B onExit pl) :
    ops.Ctx ⊢ FnSpecAt onExit (pl.symAddr ops.noAllocSym) rawTableNoAllocShimCallSpec :=
  fnSpecAt_of_abiCallOk <| AbiCallOk.conseq (Nat.le_refl _)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ops.no_alloc_shim_ok

/-- Lift `RawTableAllocOnlyOps.rust_alloc_ok` to V2 `FnSpecAt`. -/
theorem RawTableAllocOnlyOps.rust_alloc_fnSpecAt {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawTableAllocOnlyOps B onExit pl)
    (b : B) (req : Nat) (hcan : ops.CanAlloc b req) :
    ops.Ctx ⊢ FnSpecAt onExit (pl.symAddr ops.allocSym)
      (rawTableAllocCallSpec ops.Pool ops.Block ops.ValidAlloc ops.afterAlloc b req
        ops.mallocStackNeed) := by
  refine fnSpecAt_of_abiCallOk (AbiCallOk.conseq
    (spec := rawTableAllocSpec ops.Pool ops.Block ops.ValidAlloc ops.afterAlloc b req ops.mallocStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) ?_ (ops.rust_alloc_ok b req hcan))
  intro _ rb'
  refine sepExists_elim fun p => pure_sepConj_elim_left fun ⟨hp, hv⟩ => ?_
  subst hp; exact pure_sepConj_intro_left hv Entails.rfl

/-- Lift `RawTableAllocOps.rust_dealloc_ok` to V2 `FnSpecAt`. -/
theorem RawTableAllocOps.rust_dealloc_fnSpecAt {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawTableAllocOps B onExit pl)
    (b : B) (ptr : BitVec 64) (req : Nat) (hv : ops.ValidAlloc ptr req)
    (hcan : ops.CanDealloc b req) :
    ops.Ctx ⊢ FnSpecAt onExit (pl.symAddr ops.deallocSym)
      (rawTableDeallocCallSpec ops.Pool ops.Block ops.afterDealloc b ptr req ops.freeStackNeed) :=
  fnSpecAt_of_abiCallOk <| (ops.rust_dealloc_ok b ptr req hv hcan).conseq
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)

/-- Turnkey adapter from `AllocOnlyPoolOps` (`Alloc/PoolExtra.lean`) to `RawTableAllocOnlyOps`. -/
@[expose] def RawTableAllocOnlyOps.ofAllocOnlyPoolOps {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AllocOnlyPoolOps B onExit pl) :
    RawTableAllocOnlyOps B onExit pl where
  Ctx := ops.Ctx
  ctx_persistent := ops.ctx_persistent
  Pool := ops.Heap
  Block := ops.Block
  ValidAlloc p req := p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + req ≤ USER_VA_LIMIT
  validAlloc_basic p req h :=
    ⟨h.1, by omega, by have := h.2.2; unfold USER_VA_LIMIT at this; omega⟩
  CanAlloc b req := 8 ≤ req ∧ req ≤ 2 ^ 62 ∧ ops.CanAlloc b req 8
  afterAlloc := ops.afterAlloc
  noAllocSym := "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"
  allocSym := "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc"
  mallocStackNeed := ops.allocStackNeed
  no_alloc_shim_ok := ops.no_alloc_shim_ok
  rust_alloc_ok b req hcan := by
    obtain ⟨h8, h62, hcan'⟩ := hcan
    refine abiCallOk_conseq_pure (ops.rust_alloc_ok b)
      (fun rb => rb.x0.toNat = req) (Nat.le_refl _) ?_ ?_
    · intro rb
      simp only [rawTableAllocSpec, rustAllocPoolSpec]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_
      have hreq : rb.x0.toNat = req := by
        rw [hx0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hal : rb.x1.toNat = 8 := by rw [hx1]; rfl
      refine pure_sepConj_intro_left hreq (pure_sepConj_intro_left ?_ Entails.rfl)
      rw [hreq, hal]; exact ⟨by omega, h62, by omega, h8, hcan'⟩
    · intro rb rb' hreq
      simp only [rawTableAllocSpec, rustAllocPoolSpec, hreq]
      refine pure_sepConj_elim_left fun ⟨hne, h16, hva, _⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro (fun p =>
        ⌜rb'.x0 = p ∧ p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + req ≤ USER_VA_LIMIT⌝ ∗
        ops.Block p req ∗ ptsToUninit p req ∗ ops.Heap (ops.afterAlloc b req)) rb'.x0)
      refine pure_sepConj_intro_left ⟨rfl, hne, h16, hva⟩ ?_
      sep_perm

/-- Budget state for `HashbrownTableAlloc.Pool netBudget liveUsed liveTables stdoutCredit`. -/
structure TablePoolBudget where
  netBudget : Nat
  liveUsed : Nat
  liveTables : Nat
  stdoutCredit : Bool
  deriving DecidableEq, Repr

/-- Turnkey allocation-only adapter from `HashbrownTableAlloc` (`TableAllocBase.lean`). -/
@[expose] def RawTableAllocOnlyOps.ofHashbrownTableAlloc {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (ctx : SepProp) [SepPersistent ctx] (noAllocSym allocSym : String)
    (hno_alloc : AbiCallOk onExit (pl.symAddr noAllocSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ netBudget liveUsed liveTables sc,
      AbiCallOk onExit (pl.symAddr allocSym) ctx
        (rustAllocTablePoolSpec ta.Pool m.Block netBudget liveUsed liveTables sc m.mallocStackNeed)) :
    RawTableAllocOnlyOps TablePoolBudget onExit pl where
  Ctx := ctx
  Pool b := ta.Pool b.netBudget b.liveUsed b.liveTables b.stdoutCredit
  Block := m.Block
  ValidAlloc p req := p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + req ≤ USER_VA_LIMIT
  validAlloc_basic p req h :=
    ⟨h.1, by omega, by have := h.2.2; unfold USER_VA_LIMIT at this; omega⟩
  CanAlloc b req :=
    IsSwissTableReq req ∧ b.liveTables < 2 ∧ b.liveUsed + Pure.tableAllocCost req ≤ b.netBudget
  afterAlloc b req :=
    { b with liveUsed := b.liveUsed + Pure.tableAllocCost req, liveTables := b.liveTables + 1 }
  noAllocSym := noAllocSym
  allocSym := allocSym
  mallocStackNeed := m.mallocStackNeed
  no_alloc_shim_ok := hno_alloc
  rust_alloc_ok b req hcan := by
    obtain ⟨hswiss, hlt2, hbud⟩ := hcan
    have hbounds := isSwissTableReq_bounds hswiss
    refine abiCallOk_conseq_pure
      (halloc b.netBudget b.liveUsed b.liveTables b.stdoutCredit)
      (fun rb => rb.x0.toNat = req) (Nat.le_refl _) ?_ ?_
    · intro rb
      simp only [rawTableAllocSpec, rustAllocTablePoolSpec]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_
      have hlt64 : req < 2 ^ 64 := by
        have := hbounds.2; unfold Mallocng.Pure.MAX_MALLOC_REQ at this; omega
      have hreq : rb.x0.toNat = req := by
        rw [hx0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
      have hal : rb.x1.toNat = 8 := by rw [hx1]; rfl
      refine pure_sepConj_intro_left hreq (pure_sepConj_intro_left ?_ Entails.rfl)
      rw [hreq, hal]; exact ⟨hswiss, by omega, hlt2, hbud⟩
    · intro rb rb' hreq
      simp only [rawTableAllocSpec, rustAllocTablePoolSpec, hreq]
      refine pure_sepConj_elim_left fun ⟨hne, h16, hva, _⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro (fun p =>
        ⌜rb'.x0 = p ∧ p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + req ≤ USER_VA_LIMIT⌝ ∗
        m.Block p req ∗ ptsToUninit p req ∗
        ta.Pool b.netBudget (b.liveUsed + Pure.tableAllocCost req) (b.liveTables + 1) b.stdoutCredit)
        rb'.x0)
      refine pure_sepConj_intro_left ⟨rfl, hne, h16, hva⟩ ?_
      sep_perm

/-- Turnkey full alloc/dealloc adapter from `HashbrownTableAlloc` (`TableAllocBase.lean`). -/
@[expose] def RawTableAllocOps.ofHashbrownTableAlloc {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (ctx : SepProp) [SepPersistent ctx] (noAllocSym allocSym deallocSym : String)
    (hno_alloc : AbiCallOk onExit (pl.symAddr noAllocSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ netBudget liveUsed liveTables sc,
      AbiCallOk onExit (pl.symAddr allocSym) ctx
        (rustAllocTablePoolSpec ta.Pool m.Block netBudget liveUsed liveTables sc m.mallocStackNeed))
    (hdealloc : ∀ ptr req netBudget liveUsed liveTables sc,
      AbiCallOk onExit (pl.symAddr deallocSym) ctx
        (freeTablePoolSpec ta.Pool m.Block ptr req netBudget liveUsed liveTables sc m.freeStackNeed)) :
    RawTableAllocOps TablePoolBudget onExit pl where
  toRawTableAllocOnlyOps :=
    RawTableAllocOnlyOps.ofHashbrownTableAlloc m ta ctx noAllocSym allocSym hno_alloc halloc
  CanDealloc b req :=
    IsSwissTableReq req ∧ 1 ≤ b.liveTables ∧
      Pure.tableAllocCost req ≤ b.liveUsed ∧ b.liveUsed ≤ b.netBudget
  afterDealloc b req :=
    { b with liveUsed := b.liveUsed - Pure.tableAllocCost req, liveTables := b.liveTables - 1 }
  deallocSym := deallocSym
  freeStackNeed := m.freeStackNeed
  rust_dealloc_ok b ptr req hv hcan := by
    refine AbiCallOk.conseq
      (spec := freeTablePoolSpec ta.Pool m.Block ptr req b.netBudget b.liveUsed b.liveTables
        b.stdoutCredit m.freeStackNeed)
      (Nat.le_refl _) ?_ (fun _ _ => Entails.rfl)
      (hdealloc ptr req b.netBudget b.liveUsed b.liveTables b.stdoutCredit)
    intro rb
    simp only [rawTableDeallocSpec, freeTablePoolSpec]
    refine pure_sepConj_elim_left fun ⟨hx0, _, _⟩ => ?_
    refine pure_sepConj_intro_left ⟨hx0, hv.1, hcan.1, hcan.2.1, hcan.2.2.1, hcan.2.2.2⟩ ?_
    dsimp only [RawTableAllocOnlyOps.ofHashbrownTableAlloc]
    sep_perm

/-! ## 3. `SwissBucketsBelowAt` Hole, Two-Slot Swap, & Move-Prefix Helpers -/

/-- Address `ctrl - elemSize * (idx + 1)` of bucket slot `idx` below `ctrl`. -/
@[expose] def swissBucketAddr (elemSize : Nat) (ctrl : BitVec 64) (idx : Nat) : BitVec 64 :=
  ctrl - BitVec.ofNat 64 (elemSize * (idx + 1))

/-- Single-slot hole in `SwissBucketsBelowAt` omitting bucket `idx`. -/
@[expose] def SwissBucketsHoleAt {K V : Type} (elemSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrl : BitVec 64)
    (entries : List (BucketEntry K V)) (idx : Nat) : SepProp :=
  SwissBucketsBelowFrom elemSize entryRep ctrl 0 (entries.take idx) ∗
  SwissBucketsBelowFrom elemSize entryRep ctrl (idx + 1) (entries.drop (idx + 1))

/-- Focus single bucket slot `idx < entries.length` out of `SwissBucketsBelowAt`. -/
theorem swissBucketsBelowAt_focus {K V : Type} (elemSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrl : BitVec 64)
    (entries : List (BucketEntry K V)) {idx : Nat} (hidx : idx < entries.length) :
    SwissBucketsBelowAt elemSize entryRep ctrl entries ⊢
      SwissBucketAt elemSize entryRep (swissBucketAddr elemSize ctrl idx) (entries[idx]'hidx) ∗
      SwissBucketsHoleAt elemSize entryRep ctrl entries idx := by
  have hsplit : entries = entries.take idx ++ (entries[idx]'hidx :: entries.drop (idx + 1)) := by
    rw [← list_drop_eq_cons entries hidx, List.take_append_drop]
  have hlen : (entries.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx)
  unfold SwissBucketsBelowAt SwissBucketsHoleAt swissBucketAddr
  conv => lhs; rw [hsplit]
  rw [SwissBucketsBelowFrom_append, Nat.zero_add, hlen, SwissBucketsBelowFrom_cons]
  sep_perm

/-- Unfocus single bucket slot `idx < entries.length` with updated entry `e'`. -/
theorem swissBucketsBelowAt_unfocus {K V : Type} (elemSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrl : BitVec 64)
    (entries : List (BucketEntry K V)) {idx : Nat} (hidx : idx < entries.length)
    (e' : BucketEntry K V) :
    (SwissBucketAt elemSize entryRep (swissBucketAddr elemSize ctrl idx) e' ∗
     SwissBucketsHoleAt elemSize entryRep ctrl entries idx) ⊢
      SwissBucketsBelowAt elemSize entryRep ctrl (entries.set idx e') := by
  have hsplit : entries.set idx e' = entries.take idx ++ (e' :: entries.drop (idx + 1)) := by
    apply List.ext_getElem
    · simp; omega
    · intro n hn1 hn2
      have htk : (entries.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx)
      by_cases hlt : n < idx
      · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by omega), List.getElem_take]
      · by_cases heq : n = idx
        · subst heq
          rw [List.getElem_set_self, List.getElem_append_right (by omega)]
          simp [htk]
        · rw [List.getElem_set_ne (by omega), List.getElem_append_right (by omega)]
          simp only [List.getElem_cons, htk, show n - idx ≠ 0 by omega, ↓reduceDIte,
            List.getElem_drop]
          congr 1; omega
  have hlen : (entries.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx)
  unfold SwissBucketsBelowAt SwissBucketsHoleAt swissBucketAddr
  rw [hsplit, SwissBucketsBelowFrom_append, Nat.zero_add, hlen, SwissBucketsBelowFrom_cons]
  sep_perm

/-- Two-slot hole in `SwissBucketsBelowAt` omitting distinct buckets `i ≠ j` (symmetric in `i, j`). -/
@[expose] def SwissBucketsHole2At {K V : Type} (elemSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrl : BitVec 64)
    (entries : List (BucketEntry K V)) (i j : Nat) : SepProp :=
  let lo := min i j
  let hi := max i j
  SwissBucketsBelowFrom elemSize entryRep ctrl 0 (entries.take lo) ∗
  SwissBucketsBelowFrom elemSize entryRep ctrl (lo + 1)
    ((entries.drop (lo + 1)).take (hi - (lo + 1))) ∗
  SwissBucketsBelowFrom elemSize entryRep ctrl (hi + 1) (entries.drop (hi + 1))

private theorem swissBucketsBelowAt_focus2_ordered {K V : Type} (elemSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrl : BitVec 64)
    (entries : List (BucketEntry K V)) {lo hi : Nat} (hlt : lo < hi) (hhi : hi < entries.length) :
    SwissBucketsBelowAt elemSize entryRep ctrl entries =
      (SwissBucketAt elemSize entryRep (swissBucketAddr elemSize ctrl lo)
          (entries[lo]'(Nat.lt_trans hlt hhi)) ∗
       SwissBucketAt elemSize entryRep (swissBucketAddr elemSize ctrl hi) (entries[hi]'hhi) ∗
       SwissBucketsBelowFrom elemSize entryRep ctrl 0 (entries.take lo) ∗
       SwissBucketsBelowFrom elemSize entryRep ctrl (lo + 1)
         ((entries.drop (lo + 1)).take (hi - (lo + 1))) ∗
       SwissBucketsBelowFrom elemSize entryRep ctrl (hi + 1) (entries.drop (hi + 1))) := by
  have h1 : entries = entries.take lo ++
      (entries[lo]'(Nat.lt_trans hlt hhi) :: entries.drop (lo + 1)) := by
    rw [← list_drop_eq_cons entries (Nat.lt_trans hlt hhi), List.take_append_drop]
  have h2 : entries.drop (lo + 1) =
      (entries.drop (lo + 1)).take (hi - (lo + 1)) ++ (entries[hi]'hhi :: entries.drop (hi + 1)) := by
    have hidx : hi - (lo + 1) < (entries.drop (lo + 1)).length := by simp; omega
    have hget : (entries.drop (lo + 1))[hi - (lo + 1)]'hidx = entries[hi]'hhi := by
      rw [List.getElem_drop]; congr 1; omega
    have hdrop : (entries.drop (lo + 1)).drop (hi - (lo + 1) + 1) = entries.drop (hi + 1) := by
      rw [List.drop_drop]; congr 1; omega
    rw [← hget, ← hdrop, ← list_drop_eq_cons (entries.drop (lo + 1)) hidx, List.take_append_drop]
  have hlen1 : (entries.take lo).length = lo := List.length_take_of_le (by omega)
  have hlen2 : ((entries.drop (lo + 1)).take (hi - (lo + 1))).length = hi - (lo + 1) := by
    rw [List.length_take_of_le]; simp; omega
  unfold SwissBucketsBelowAt swissBucketAddr
  conv => lhs; rw [h1, h2]
  rw [SwissBucketsBelowFrom_append, Nat.zero_add, hlen1, SwissBucketsBelowFrom_cons,
    SwissBucketsBelowFrom_append, hlen2]
  have hsum : lo + 1 + (hi - (lo + 1)) = hi := by omega
  rw [hsum, SwissBucketsBelowFrom_cons]
  exact Entails.antisymm (by sep_perm) (by sep_perm)

/-- Focus two distinct bucket slots `i ≠ j` simultaneously out of `SwissBucketsBelowAt`. -/
theorem swissBucketsBelowAt_hole2_focus {K V : Type} (elemSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrl : BitVec 64)
    (entries : List (BucketEntry K V)) {i j : Nat}
    (hi : i < entries.length) (hj : j < entries.length) (hne : i ≠ j) :
    SwissBucketsBelowAt elemSize entryRep ctrl entries ⊢
      SwissBucketAt elemSize entryRep (swissBucketAddr elemSize ctrl i) (entries[i]'hi) ∗
      SwissBucketAt elemSize entryRep (swissBucketAddr elemSize ctrl j) (entries[j]'hj) ∗
      SwissBucketsHole2At elemSize entryRep ctrl entries i j := by
  unfold SwissBucketsHole2At; dsimp only
  by_cases hij : i < j
  · rw [Nat.min_eq_left (Nat.le_of_lt hij), Nat.max_eq_right (Nat.le_of_lt hij),
      swissBucketsBelowAt_focus2_ordered elemSize entryRep ctrl entries hij hj]
    sep_perm
  · have hji : j < i := by omega
    rw [Nat.min_eq_right (Nat.le_of_lt hji), Nat.max_eq_left (Nat.le_of_lt hji),
      swissBucketsBelowAt_focus2_ordered elemSize entryRep ctrl entries hji hi]
    sep_perm

/-- Unfocus two distinct bucket slots `i ≠ j` with updated entries `ei'`, `ej'`. -/
theorem swissBucketsBelowAt_unfocus2 {K V : Type} (elemSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrl : BitVec 64)
    (entries : List (BucketEntry K V)) {i j : Nat}
    (hi : i < entries.length) (hj : j < entries.length) (hne : i ≠ j)
    (ei' ej' : BucketEntry K V) :
    (SwissBucketAt elemSize entryRep (swissBucketAddr elemSize ctrl i) ei' ∗
     SwissBucketAt elemSize entryRep (swissBucketAddr elemSize ctrl j) ej' ∗
     SwissBucketsHole2At elemSize entryRep ctrl entries i j) ⊢
      SwissBucketsBelowAt elemSize entryRep ctrl ((entries.set i ei').set j ej') := by
  let entries' := (entries.set i ei').set j ej'
  have hlen' : entries'.length = entries.length := by simp [entries']
  have hi' : i < entries'.length := by omega
  have hj' : j < entries'.length := by omega
  have hgi : entries'[i]'hi' = ei' := by
    simp only [entries', List.getElem_set_ne hne.symm, List.getElem_set_self]
  have hgj : entries'[j]'hj' = ej' := by simp only [entries', List.getElem_set_self]
  have htake : entries'.take (min i j) = entries.take (min i j) := by
    apply List.ext_getElem
    · simp [hlen']
    · intro n hn1 _; have : n < min i j := by simp [hlen'] at hn1; omega
      simp only [List.getElem_take, entries',
        List.getElem_set_ne (show j ≠ n by omega), List.getElem_set_ne (show i ≠ n by omega)]
  have hmid : (entries'.drop (min i j + 1)).take (max i j - (min i j + 1)) =
      (entries.drop (min i j + 1)).take (max i j - (min i j + 1)) := by
    apply List.ext_getElem
    · simp [hlen']
    · intro n hn1 _; have : n < max i j - (min i j + 1) := by simp [hlen'] at hn1; omega
      simp only [List.getElem_take, List.getElem_drop, entries']
      rw [List.getElem_set_ne (show j ≠ min i j + 1 + n by omega),
        List.getElem_set_ne (show i ≠ min i j + 1 + n by omega)]
  have hdrop : entries'.drop (max i j + 1) = entries.drop (max i j + 1) := by
    apply List.ext_getElem
    · simp [hlen']
    · intro n _ _
      simp only [List.getElem_drop, entries']
      rw [List.getElem_set_ne (show j ≠ max i j + 1 + n by omega),
        List.getElem_set_ne (show i ≠ max i j + 1 + n by omega)]
  unfold SwissBucketsHole2At; dsimp only
  rw [← htake, ← hmid, ← hdrop]
  by_cases hij : i < j
  · have heq := swissBucketsBelowAt_focus2_ordered elemSize entryRep ctrl entries' hij hj'
    rw [hgi, hgj] at heq
    rw [heq, Nat.min_eq_left (Nat.le_of_lt hij), Nat.max_eq_right (Nat.le_of_lt hij)]
    sep_perm
  · have hji : j < i := by omega
    have heq := swissBucketsBelowAt_focus2_ordered elemSize entryRep ctrl entries' hji hi'
    rw [hgi, hgj] at heq
    rw [heq, Nat.min_eq_right (Nat.le_of_lt hji), Nat.max_eq_left (Nat.le_of_lt hji)]
    sep_perm

/-- Partial-move ownership during table resize: slots `0 .. scanned - 1` hold uninitialized bytes,
    while slots `scanned .. entries.length - 1` still hold `SwissBucketsBelowFrom`. -/
@[expose] def SwissBucketsMovePrefixAt {K V : Type} (elemSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrl : BitVec 64)
    (entries : List (BucketEntry K V)) (scanned : Nat) : SepProp :=
  ptsToUninit (ctrl - BitVec.ofNat 64 (elemSize * scanned)) (elemSize * scanned) ∗
  SwissBucketsBelowFrom elemSize entryRep ctrl scanned (entries.drop scanned)

/-- Initialize `SwissBucketsMovePrefixAt` at `scanned = 0` from `SwissBucketsBelowAt`. -/
theorem swissBucketsMovePrefixAt_zero {K V : Type} (elemSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrl : BitVec 64)
    (entries : List (BucketEntry K V)) :
    SwissBucketsBelowAt elemSize entryRep ctrl entries ⊢
      SwissBucketsMovePrefixAt elemSize entryRep ctrl entries 0 := by
  simp only [SwissBucketsMovePrefixAt, SwissBucketsBelowAt, Nat.mul_zero, ptsToUninit_zero,
    List.drop_zero, emp_sepConj]
  exact Entails.rfl

private theorem ptsToUninit_prefix_step (elemSize : Nat) (ctrl : BitVec 64) (scanned : Nat) :
    (ptsToUninit (ctrl - BitVec.ofNat 64 (elemSize * (scanned + 1))) elemSize ∗
     ptsToUninit (ctrl - BitVec.ofNat 64 (elemSize * scanned)) (elemSize * scanned)) ⊢
      ptsToUninit (ctrl - BitVec.ofNat 64 (elemSize * (scanned + 1))) (elemSize * (scanned + 1)) := by
  have haddr : ctrl - BitVec.ofNat 64 (elemSize * (scanned + 1)) + BitVec.ofNat 64 elemSize =
      ctrl - BitVec.ofNat 64 (elemSize * scanned) := by
    rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]; bv_omega
  have hmul : elemSize + elemSize * scanned = elemSize * (scanned + 1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  rw [← haddr, ← hmul]
  exact ptsToUninit_join_uncond _ _ _

/-- Advance `SwissBucketsMovePrefixAt` past one vacant (`.empty` or `.deleted`) bucket slot. -/
theorem swissBucketsMovePrefixAt_step_vacant {K V : Type} (elemSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrl : BitVec 64)
    (entries : List (BucketEntry K V)) {scanned : Nat} (hscan : scanned < entries.length)
    (hvac : (entries[scanned]'hscan).isFull = false) :
    SwissBucketsMovePrefixAt elemSize entryRep ctrl entries scanned ⊢
      SwissBucketsMovePrefixAt elemSize entryRep ctrl entries (scanned + 1) := by
  unfold SwissBucketsMovePrefixAt
  rw [list_drop_eq_cons entries hscan, SwissBucketsBelowFrom_cons,
    SwissBucketAt_of_isFull_false _ _ _ hvac]
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsToUninit (ctrl - BitVec.ofNat 64 (elemSize * (scanned + 1))) elemSize ∗
      ptsToUninit (ctrl - BitVec.ofNat 64 (elemSize * scanned)) (elemSize * scanned)) ∗
     SwissBucketsBelowFrom elemSize entryRep ctrl (scanned + 1) (entries.drop (scanned + 1)))) ?_
  exact sepConj_mono_left _ (ptsToUninit_prefix_step elemSize ctrl scanned)

/-- Advance `SwissBucketsMovePrefixAt` across a contiguous range `[scanned, target)` of vacant
    slots (matching `ResizeScanInv.step_skip_range`). -/
theorem swissBucketsMovePrefixAt_skip_range {K V : Type} (elemSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrl : BitVec 64)
    (entries : List (BucketEntry K V)) :
    ∀ {scanned target : Nat}, scanned ≤ target → target ≤ entries.length →
      (∀ i : Nat, scanned ≤ i → i < target →
        (entries[i]?.map BucketEntry.isFull).getD false = false) →
      SwissBucketsMovePrefixAt elemSize entryRep ctrl entries scanned ⊢
        SwissBucketsMovePrefixAt elemSize entryRep ctrl entries target := by
  intro scanned target hle htarget hskip
  induction target with
  | zero => rw [show scanned = 0 by omega]; exact Entails.rfl
  | succ t ih =>
    by_cases heq : scanned = t + 1
    · subst heq; exact Entails.rfl
    · have hvac : (entries[t]'(by omega)).isFull = false := by
        have hs := hskip t (by omega) (by omega)
        simp only [List.getElem?_eq_getElem (by omega : t < entries.length),
          Option.map_some, Option.getD_some] at hs
        exact hs
      exact Entails.trans (ih (by omega) (by omega) fun i h1 h2 => hskip i h1 (by omega))
        (swissBucketsMovePrefixAt_step_vacant elemSize entryRep ctrl entries (by omega) hvac)

/-- Extract a full bucket slot `(k, v)` at `scanned` from `SwissBucketsMovePrefixAt`, returning a
    wand that advances `scanned → scanned + 1` once the moved slot becomes `ptsToUninit`. -/
theorem swissBucketsMovePrefixAt_extract_full {K V : Type} (elemSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrl : BitVec 64)
    (entries : List (BucketEntry K V)) {scanned : Nat} {k : K} {v : V}
    (hscan : scanned < entries.length) (hfull : entries[scanned]'hscan = .full k v) :
    SwissBucketsMovePrefixAt elemSize entryRep ctrl entries scanned ⊢
      entryRep (swissBucketAddr elemSize ctrl scanned) k v ∗
      (ptsToUninit (swissBucketAddr elemSize ctrl scanned) elemSize -∗
        SwissBucketsMovePrefixAt elemSize entryRep ctrl entries (scanned + 1)) := by
  unfold SwissBucketsMovePrefixAt swissBucketAddr
  rw [list_drop_eq_cons entries hscan, hfull, SwissBucketsBelowFrom_cons, SwissBucketAt_full]
  refine Entails.trans (by sep_perm : _ ⊢
    entryRep (ctrl - BitVec.ofNat 64 (elemSize * (scanned + 1))) k v ∗
    (ptsToUninit (ctrl - BitVec.ofNat 64 (elemSize * scanned)) (elemSize * scanned) ∗
     SwissBucketsBelowFrom elemSize entryRep ctrl (scanned + 1) (entries.drop (scanned + 1)))) ?_
  refine sepConj_mono_right _ (sepImp_intro ?_)
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsToUninit (ctrl - BitVec.ofNat 64 (elemSize * (scanned + 1))) elemSize ∗
      ptsToUninit (ctrl - BitVec.ofNat 64 (elemSize * scanned)) (elemSize * scanned)) ∗
     SwissBucketsBelowFrom elemSize entryRep ctrl (scanned + 1) (entries.drop (scanned + 1)))) ?_
  exact sepConj_mono_left _ (ptsToUninit_prefix_step elemSize ctrl scanned)

/-- Finish `SwissBucketsMovePrefixAt` at `scanned = entries.length`, yielding the full uninitialized
    bucket array `[ctrl - elemSize * entries.length, ctrl)` ready to merge with control bytes. -/
theorem swissBucketsMovePrefixAt_finish {K V : Type} (elemSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrl : BitVec 64)
    (entries : List (BucketEntry K V)) :
    SwissBucketsMovePrefixAt elemSize entryRep ctrl entries entries.length ⊢
      ptsToUninit (ctrl - BitVec.ofNat 64 (elemSize * entries.length))
        (elemSize * entries.length) := by
  simp only [SwissBucketsMovePrefixAt, List.drop_length, SwissBucketsBelowFrom_nil, sepConj_emp]
  exact Entails.rfl

/-- Split a freshly allocated `tableAllocBytes elemSize 8 buckets` uninitialized block into an empty
    `SwissBucketsBelowAt` array below `ctrl` and `ptsToUninit ctrl (buckets + 8)` for `memset`. -/
theorem ptsToUninit_split_tableBacking {K V : Type} (elemSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (allocBase : BitVec 64) (buckets : Nat)
    (hdvd : 8 ∣ elemSize * buckets) :
    let ctrl := allocBase + BitVec.ofNat 64 (elemSize * buckets)
    ptsToUninit allocBase (tableAllocBytes elemSize 8 buckets) ⊢
      SwissBucketsBelowAt elemSize entryRep ctrl (List.replicate buckets .empty) ∗
      ptsToUninit ctrl (buckets + 8) := by
  intro ctrl
  have htot : tableAllocBytes elemSize 8 buckets = elemSize * buckets + (buckets + 8) := by
    unfold tableAllocBytes GROUP_WIDTH; rw [tableCtrlOffset_align8 hdvd, Nat.add_assoc]
  refine Entails.trans (assert_pure_left (ptsToUninit_length_le _ _))
    (pure_sepConj_elim_left fun hle => ?_)
  rw [htot] at hle ⊢
  rw [ptsToUninit_split allocBase (elemSize * buckets) (buckets + 8) hle]
  have hbase : ctrl - BitVec.ofNat 64 (elemSize * buckets) = allocBase := by
    dsimp only [ctrl]; bv_omega
  refine sepConj_mono_left _ ?_
  rw [← hbase]; exact SwissBucketsBelowAt_of_uninit_replicate elemSize entryRep ctrl buckets

/-- Merge reclaimed uninitialized bucket bytes and control bytes back into the full
    `tableAllocBytes elemSize 8 buckets` uninitialized allocation for `__rust_dealloc`. -/
theorem ptsToUninit_merge_tableBacking (elemSize : Nat) (ctrl : BitVec 64) (buckets : Nat)
    (hdvd : 8 ∣ elemSize * buckets) :
    let allocBase := ctrl - BitVec.ofNat 64 (elemSize * buckets)
    (ptsToUninit allocBase (elemSize * buckets) ∗ ptsToUninit ctrl (buckets + 8)) ⊢
      ptsToUninit allocBase (tableAllocBytes elemSize 8 buckets) := by
  intro allocBase
  have htot : tableAllocBytes elemSize 8 buckets = elemSize * buckets + (buckets + 8) := by
    unfold tableAllocBytes GROUP_WIDTH; rw [tableCtrlOffset_align8 hdvd, Nat.add_assoc]
  have hctrl : allocBase + BitVec.ofNat 64 (elemSize * buckets) = ctrl := by
    dsimp only [allocBase]; bv_omega
  rw [htot, ← hctrl]; exact ptsToUninit_join_uncond allocBase (elemSize * buckets) (buckets + 8)

/-- Convert `memset(ctrl, 0xff, 2^k + 8)` output into mirrored control bytes of an empty `2^k` table. -/
theorem ptsTo_ctrl_from_memset {K V : Type} (hash : K → BitVec 64) (ctrl : BitVec 64)
    {k : Nat} (hk2 : 2 ≤ k) :
    ptsTo ctrl .full (List.replicate (2 ^ k + 8) TAG_EMPTY) ⊢
      ptsTo ctrl .full
        (mirrorCtrlBytes (2 ^ k)
          ((List.replicate (2 ^ k) (BucketEntry.empty : BucketEntry K V)).map
            (BucketEntry.ctrlByte hash))) := by
  rw [List.map_replicate, BucketEntry.ctrlByte, mirrorCtrlBytes_replicate_empty hk2]
  exact Entails.rfl

/-! ## 4. Public `AbiSpec` & V2 `CallSpec` Contracts for `with_capacity` & `reserve_rehash` -/

/-- Updated pool state after `RawTable::with_capacity(cap)`: unchanged when `cap = 0`, otherwise
    updated by `afterAlloc b (tableAllocBytes elemSize 8 (capacityToBuckets cap.toNat))`. -/
@[expose] def rawTableWithCapacityAfterPool {B : Type}
    (afterAlloc : B → Nat → B) (elemSize : Nat) (b : B) (cap : BitVec 64) : B :=
  if cap = 0#64 then b
  else afterAlloc b (tableAllocBytes elemSize 8 (capacityToBuckets cap.toNat))

/-- Layout- and allocator-parametric `AbiSpec` for `RawTable::with_capacity(cap)`
    (`x8 = tablePtr`, `x0 = cap`, `cap.toNat ≤ maxCap`). -/
@[expose] def rawTableWithCapacitySpec {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (elemSize : Nat) (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (allocOps : RawTableAllocOnlyOps B onExit pl)
    (emptyCtrlAddr tablePtr cap : BitVec 64) (b : B)
    (maxCap : Nat := 7 * 2 ^ 27) : AbiSpec where
  stackNeed := 128 + allocOps.mallocStackNeed
  pre := fun rb =>
    let buckets := capacityToBuckets cap.toNat
    ⌜rb.x8 = tablePtr ∧ rb.x0 = cap ∧ cap.toNat ≤ maxCap ∧ cap.toNat ≤ 7 * 2 ^ 27 ∧
      tablePtr ≠ 0#64 ∧ tablePtr.toNat % 8 = 0 ∧ tablePtr.toNat + 32 ≤ 2 ^ 64 ∧
      (cap = 0#64 ∨ allocOps.CanAlloc b (tableAllocBytes elemSize 8 buckets))⌝ ∗
    EmptyCtrlAt emptyCtrlAddr ∗ ptsToUninit tablePtr 32 ∗ allocOps.Pool b
  post := fun _ _ =>
    let buckets := capacityToBuckets cap.toNat
    RawTableAt elemSize entryRep hash allocOps.ValidAlloc allocOps.Block tablePtr
      (SwissTableState.replicateEmpty buckets) ∗
    allocOps.Pool (rawTableWithCapacityAfterPool allocOps.afterAlloc elemSize b cap)

#derive_abi_frames rawTableWithCapacitySpec

/-- V2 `CallSpec` (`sret1`: `x8 = tablePtr`, `x0 = cap`) for `RawTable::with_capacity`. -/
@[expose] def rawTableWithCapacityCallSpec {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (elemSize : Nat) (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (allocOps : RawTableAllocOnlyOps B onExit pl)
    (emptyCtrlAddr tablePtr cap : BitVec 64) (b : B)
    (maxCap : Nat := 7 * 2 ^ 27) : CallSpec :=
  CallSpec.sret1 (128 + allocOps.mallocStackNeed)
    (pre := fun x8 x0 =>
      let buckets := capacityToBuckets cap.toNat
      ⌜x8 = tablePtr ∧ x0 = cap ∧ cap.toNat ≤ maxCap ∧ cap.toNat ≤ 7 * 2 ^ 27 ∧
        tablePtr ≠ 0#64 ∧ tablePtr.toNat % 8 = 0 ∧ tablePtr.toNat + 32 ≤ 2 ^ 64 ∧
        (cap = 0#64 ∨ allocOps.CanAlloc b (tableAllocBytes elemSize 8 buckets))⌝ ∗
      EmptyCtrlAt emptyCtrlAddr ∗ ptsToUninit tablePtr 32 ∗ allocOps.Pool b)
    (post := fun _ _ =>
      (rawTableWithCapacitySpec elemSize entryRep hash allocOps emptyCtrlAddr tablePtr cap b
        maxCap).post default default)

/-- Convert a V2 `rawTableWithCapacityCallSpec.toAbiSpec` proof into `rawTableWithCapacitySpec`. -/
theorem rawTableWithCapacity_of_callSpec {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64} {ctx : SepProp}
    (elemSize : Nat) (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (allocOps : RawTableAllocOnlyOps B onExit pl)
    (emptyCtrlAddr tablePtr cap : BitVec 64) (b : B) (maxCap : Nat := 7 * 2 ^ 27)
    (hok : AbiCallOk onExit entry ctx
      (rawTableWithCapacityCallSpec elemSize entryRep hash allocOps emptyCtrlAddr tablePtr cap b
        maxCap).toAbiSpec) :
    AbiCallOk onExit entry ctx
      (rawTableWithCapacitySpec elemSize entryRep hash allocOps emptyCtrlAddr tablePtr cap b
        maxCap) :=
  AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hok

/-- Absorb `EmptyCtrlAt emptyCtrlAddr` from a persistent `ctx` (`ctx ⊢ EmptyCtrlAt emptyCtrlAddr`)
    so callers do not need to supply `EmptyCtrlAt` in the precondition. -/
theorem rawTableWithCapacity_elim_emptyCtrl {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64} {ctx : SepProp}
    [SepPersistent ctx]
    (elemSize : Nat) (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (allocOps : RawTableAllocOnlyOps B onExit pl)
    (emptyCtrlAddr tablePtr cap : BitVec 64) (b : B) (maxCap : Nat := 7 * 2 ^ 27)
    (hempty : ctx ⊢ EmptyCtrlAt emptyCtrlAddr)
    (hok : AbiCallOk onExit entry ctx
      (rawTableWithCapacitySpec elemSize entryRep hash allocOps emptyCtrlAddr tablePtr cap b
        maxCap)) :
    AbiCallOk onExit entry ctx
      { stackNeed := 128 + allocOps.mallocStackNeed
        pre := fun rb =>
          let buckets := capacityToBuckets cap.toNat
          ⌜rb.x8 = tablePtr ∧ rb.x0 = cap ∧ cap.toNat ≤ maxCap ∧ cap.toNat ≤ 7 * 2 ^ 27 ∧
            tablePtr ≠ 0#64 ∧ tablePtr.toNat % 8 = 0 ∧ tablePtr.toNat + 32 ≤ 2 ^ 64 ∧
            (cap = 0#64 ∨ allocOps.CanAlloc b (tableAllocBytes elemSize 8 buckets))⌝ ∗
          ptsToUninit tablePtr 32 ∗ allocOps.Pool b
        post := (rawTableWithCapacitySpec elemSize entryRep hash allocOps emptyCtrlAddr tablePtr
          cap b maxCap).post } := by
  refine AbiCallOk.def_iff.mpr fun rb spCap hsp hle => ?_
  have hctx_dup : ctx ⊢ ctx ∗ ctx :=
    Entails.trans SepPersistent.persistent
      (Entails.trans (Entails.of_eq (pers_dup_box ctx)) (sepConj_mono (pers_elim _) (pers_elim _)))
  have hdup : ctx ⊢ ctx ∗ EmptyCtrlAt emptyCtrlAddr :=
    Entails.trans hctx_dup (sepConj_mono_right ctx hempty)
  refine Reaches.mono_pre (sepConj_mono_left _ hdup) ?_
  refine Reaches.mono_pre (by
    simp only [rawTableWithCapacitySpec]
    sep_perm : _ ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp spCap ∗
      (rawTableWithCapacitySpec elemSize entryRep hash allocOps emptyCtrlAddr tablePtr cap b
        maxCap).pre rb) ?_
  exact AbiCallOk.def_iff.mp hok rb spCap hsp hle

/-- Target capacity (`max (st.items + additional) (fullCapacity st.buckets + 1)`) on resize. -/
@[expose] def reserveRehashNewCap {K V : Type} (st : SwissTableState K V) (additional : Nat) :
    Nat :=
  max (st.items + additional) (fullCapacity st.buckets + 1)

/-- Whether `RawTable::reserve_rehash` takes the in-place rehash branch (`st.entries ≠ []` and
    `st.items + additional ≤ fullCapacity st.buckets / 2`). -/
@[expose] def reserveRehashInPlace {K V : Type} (st : SwissTableState K V) (additional : Nat) :
    Prop :=
  st.entries ≠ [] ∧ st.items + additional ≤ fullCapacity st.buckets / 2

/-- Budget and capacity precondition for `RawTable::reserve_rehash`. -/
@[expose] def ReserveRehashBudgetOk {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (elemSize : Nat) (allocOps : RawTableAllocOps B onExit pl)
    (st : SwissTableState K V) (additional : Nat) (b : B) : Prop :=
  1 ≤ additional ∧
  (¬ reserveRehashInPlace st additional →
    let newCap := reserveRehashNewCap st additional
    let newBuckets := capacityToBuckets newCap
    let newReq := tableAllocBytes elemSize 8 newBuckets
    newCap ≤ 7 * 2 ^ 27 ∧
    allocOps.CanAlloc b newReq ∧
    (st.entries ≠ [] →
      allocOps.CanDealloc (allocOps.afterAlloc b newReq)
        (tableAllocBytes elemSize 8 st.buckets)))

/-- Output allocator pool state after `RawTable::reserve_rehash`: unchanged on in-place rehash,
    allocated-only when growing from empty, or allocated-then-deallocated when resizing. -/
@[expose] def reserveRehashAfterPool {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (elemSize : Nat) (allocOps : RawTableAllocOps B onExit pl)
    (st : SwissTableState K V) (additional : Nat) (b : B) : B :=
  if !st.entries.isEmpty && decide (st.items + additional ≤ fullCapacity st.buckets / 2) then b
  else
    let newReq := tableAllocBytes elemSize 8 (capacityToBuckets (reserveRehashNewCap st additional))
    let b1 := allocOps.afterAlloc b newReq
    if st.entries.isEmpty then b1
    else allocOps.afterDealloc b1 (tableAllocBytes elemSize 8 st.buckets)

/-- Layout- and allocator-parametric `AbiSpec` for infallible `RawTable::reserve_rehash`
    (`x0 = tablePtr`, `x1 = additional`, `x3 = 1#64`). -/
@[expose] def rawTableReserveRehashSpec {K V B : Type} [DecidableEq K]
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (elemSize : Nat) (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (allocOps : RawTableAllocOps B onExit pl)
    (tablePtr additional : BitVec 64) (st : SwissTableState K V) (b : B) : AbiSpec where
  stackNeed := 192 + Nat.max allocOps.mallocStackNeed allocOps.freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = tablePtr ∧ rb.x1 = additional ∧ rb.x3 = 1#64 ∧
      ReserveRehashBudgetOk elemSize allocOps st additional.toNat b⌝ ∗
    RawTableAt elemSize entryRep hash allocOps.ValidAlloc allocOps.Block tablePtr st ∗
    allocOps.Pool b
  post := fun _ _ =>
    ∃ₛ st' : SwissTableState K V,
      ⌜st'.entries ≠ [] ∧ additional.toNat ≤ st'.growthLeft ∧
        st'.entries.countP BucketEntry.isDeleted = 0 ∧ st'.items = st.items ∧
        st'.growthLeft = bucketToGrowthLeft st'.buckets - st.items ∧
        (∀ k : K, lookupKey k st'.entries = lookupKey k st.entries) ∧
        (∀ (k : K) (v : V),
          (∃ i : Nat, st'.entries[i]? = some (.full k v)) ↔
            (∃ i : Nat, st.entries[i]? = some (.full k v)))⌝ ∗
      RawTableAt elemSize entryRep hash allocOps.ValidAlloc allocOps.Block tablePtr st' ∗
      allocOps.Pool (reserveRehashAfterPool elemSize allocOps st additional.toNat b)

#derive_abi_frames rawTableReserveRehashSpec

/-- V2 `CallSpec` (`fn4`: `x0 = tablePtr`, `x1 = additional`, `x2 = _`, `x3 = 1#64`, ret `x0`)
    for infallible `RawTable::reserve_rehash`. -/
@[expose] def rawTableReserveRehashCallSpec {K V B : Type} [DecidableEq K]
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (elemSize : Nat) (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (allocOps : RawTableAllocOps B onExit pl)
    (tablePtr additional : BitVec 64) (st : SwissTableState K V) (b : B) : CallSpec :=
  CallSpec.fn4 (192 + Nat.max allocOps.mallocStackNeed allocOps.freeStackNeed)
    (pre := fun x0 x1 _ x3 =>
      ⌜x0 = tablePtr ∧ x1 = additional ∧ x3 = 1#64 ∧
        ReserveRehashBudgetOk elemSize allocOps st additional.toNat b⌝ ∗
      RawTableAt elemSize entryRep hash allocOps.ValidAlloc allocOps.Block tablePtr st ∗
      allocOps.Pool b)
    (post := fun _ _ _ _ _ =>
      (rawTableReserveRehashSpec elemSize entryRep hash allocOps tablePtr additional st b).post
        default default)

/-- Convert a V2 `rawTableReserveRehashCallSpec.toAbiSpec` proof into `rawTableReserveRehashSpec`. -/
theorem rawTableReserveRehash_of_callSpec {K V B : Type} [DecidableEq K]
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64} {ctx : SepProp}
    (elemSize : Nat) (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (allocOps : RawTableAllocOps B onExit pl)
    (tablePtr additional : BitVec 64) (st : SwissTableState K V) (b : B)
    (hok : AbiCallOk onExit entry ctx
      (rawTableReserveRehashCallSpec elemSize entryRep hash allocOps tablePtr additional st
        b).toAbiSpec) :
    AbiCallOk onExit entry ctx
      (rawTableReserveRehashSpec elemSize entryRep hash allocOps tablePtr additional st b) :=
  AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hok

end VerifiedLibraries.RustStd.Collections

end
