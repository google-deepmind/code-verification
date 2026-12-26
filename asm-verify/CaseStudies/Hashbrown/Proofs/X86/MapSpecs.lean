/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.Base

/-!
# System V AMD64 `FnSpec` Contracts for `hashbrown` v0.17.1 (`CaseStudies.Hashbrown.Proofs.X86.MapSpecs`)

Defines the abstract `TablePool`-compatible allocator model (`HbAllocModel`, `IsSwissTableReq16`,
`tableAllocCost16`, `liveTableCount`), `memset` and Rust alloc-shim V4/ABI contracts, and canonical
System V AMD64 `V4CallSpec` / `FnSpec` contracts for all 10 `U64Map` operations (`new`, `len`,
`is_empty`, `clear`, `drop`, `with_capacity`, `contains_key`, `get`, `remove`, `insert`).
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.X86

open _root_.X86.ObjLink (LinkPlacement)
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open CaseStudies.Hashbrown.Pure
open scoped X86.SepNotation

/-! ## 1. Abstract `TablePool`-Compatible Allocator & `memset` Contracts -/

/-- Valid x86-64 SSE2 `SwissTable` backing-allocation byte size (`17 * 2^k + 16` for `2 ≤ k ≤ 30`,
    ranging from `84` B up to `18,253,611,024` B). -/
@[expose] def IsSwissTableReq16 (req : Nat) : Prop :=
  ∃ k : Nat, 2 ≤ k ∧ k ≤ 30 ∧ req = tableAllocBytes16 (2 ^ k)

/-- Dynamic physical-memory cost charged to `TablePool` for a live SSE2 `SwissTable` backing
    allocation of byte size `req = 17 * 2^k + 16` (`2 ≤ k ≤ 30`), matching ARM64 `tableAllocCost`
    for every `2 ≤ k ≤ 30`. -/
@[expose] def tableAllocCost16 (req : Nat) : Nat :=
  if req < 8000 then 0
  else if req = 8720 then 65536
  else if req = 17424 then 131072
  else if req = 34832 then 262144
  else if req = 69648 then 524288
  else ((req + 20 + 4095) / 4096) * 4096

theorem tableAllocCost16_eq_tableAllocCost {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    tableAllocCost16 (tableAllocBytes16 (2 ^ k)) =
      Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ k)) := by
  by_cases hk12 : k ≤ 12
  · have hcases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
        k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hk13 : 13 ≤ k := by omega
    have hpowSplit : 2 ^ k = 4096 * (2 * 2 ^ (k - 13)) := by
      have hkEq : k = 13 + (k - 13) := by omega
      conv => lhs; rw [hkEq, Nat.pow_add]
      have h13 : 2 ^ 13 = 4096 * 2 := by decide
      rw [h13, Nat.mul_assoc]
    have hpowPos : 1 ≤ 2 * 2 ^ (k - 13) := by
      have := Nat.pow_pos (a := 2) (n := k - 13) (by omega); omega
    have hge16 : 139280 ≤ tableAllocBytes16 (2 ^ k) := by
      unfold tableAllocBytes16; rw [hpowSplit]; omega
    have hge8 : 139272 ≤ Pure.tableAllocBytes (2 ^ k) := by
      unfold Pure.tableAllocBytes; rw [hpowSplit]; omega
    unfold tableAllocCost16 Pure.tableAllocCost
    have c16_1 : ¬(tableAllocBytes16 (2 ^ k) < 8000) := by omega
    have c16_2 : tableAllocBytes16 (2 ^ k) ≠ 8720 := by omega
    have c16_3 : tableAllocBytes16 (2 ^ k) ≠ 17424 := by omega
    have c16_4 : tableAllocBytes16 (2 ^ k) ≠ 34832 := by omega
    have c16_5 : tableAllocBytes16 (2 ^ k) ≠ 69648 := by omega
    have c8_1 : ¬(Pure.tableAllocBytes (2 ^ k) < 8000) := by omega
    have c8_2 : Pure.tableAllocBytes (2 ^ k) ≠ 8712 := by omega
    have c8_3 : Pure.tableAllocBytes (2 ^ k) ≠ 17416 := by omega
    have c8_4 : Pure.tableAllocBytes (2 ^ k) ≠ 34824 := by omega
    have c8_5 : Pure.tableAllocBytes (2 ^ k) ≠ 69640 := by omega
    simp only [c16_1, c16_2, c16_3, c16_4, c16_5, c8_1, c8_2, c8_3, c8_4, c8_5, ↓reduceIte]
    unfold tableAllocBytes16 Pure.tableAllocBytes
    rw [hpowSplit]
    have hq16 : (17 * (4096 * (2 * 2 ^ (k - 13))) + 16 + 20 + 4095) / 4096 =
        17 * (2 * 2 ^ (k - 13)) + 1 := by omega
    have hq8 : (17 * (4096 * (2 * 2 ^ (k - 13))) + 8 + 20 + 4095) / 4096 =
        17 * (2 * 2 ^ (k - 13)) + 1 := by omega
    rw [hq16, hq8]

/-- Abstract `TablePool`-compatible heap/block allocator interface over `X86.SepProp`, indexed by
    `(netBudget, liveUsed, liveTables, sc)` so `Hashbrown` machine proofs compose directly with
    `MallocngX86`'s bounded `TablePool` (or `.oomAllowed` with `cost := fun _ => 0`). -/
structure HbAllocModel where
  Pool : Nat → Nat → Nat → Bool → X86.SepProp
  Block : BitVec 64 → Nat → X86.SepProp
  cost : Nat → Nat

/-- Live cost charged for a backing table with `entries` (`0` when unallocated). -/
@[expose] def HbAllocModel.liveCost (M : HbAllocModel) (entries : List Pure.BucketEntry) : Nat :=
  if entries.isEmpty then 0 else M.cost (tableAllocBytes16 entries.length)

/-- Number of live backing tables (`0` when unallocated, `1` when allocated). -/
@[expose] def liveTableCount (entries : List Pure.BucketEntry) : Nat :=
  if entries.isEmpty then 0 else 1

@[simp] theorem liveTableCount_nil : liveTableCount [] = 0 := rfl

theorem liveTableCount_of_length_eq {e1 e2 : List Pure.BucketEntry} (h : e1.length = e2.length) :
    liveTableCount e1 = liveTableCount e2 := by
  unfold liveTableCount
  cases e1 <;> cases e2 <;> simp at h ⊢

theorem liveCost_of_length_eq (M : HbAllocModel) {e1 e2 : List Pure.BucketEntry}
    (h : e1.length = e2.length) :
    M.liveCost e1 = M.liveCost e2 := by
  unfold HbAllocModel.liveCost
  cases e1 <;> cases e2 <;> simp at h ⊢
  rw [h]

/-- V4 contract for `memset(dst, c, n)` overwriting `n` uninitialized bytes with `c.truncate 8`. -/
@[expose] def memsetUninitV4Spec (dst : BitVec 64) (b : BitVec 8) (n : Nat) :
    V4CallSpec X86.SepProp where
  cc := ccSysv6
  pre := fun args => match args with
    | [.int .w64 p, .int .w64 c, .int .w64 len, _, _, _] =>
      ⌜p = dst ∧ c.truncate 8 = b ∧ len.toNat = n⌝ ∗ X86.ptsToUninit dst n
    | _ => ⌜False⌝
  post := fun _ rets =>
    ⌜rets = [.int .w64 dst]⌝ ∗ X86.ptsTo dst .full (List.replicate n b)

/-- V4 contract for `memset(dst, c, n)` overwriting `oldBs` (`oldBs.length = n`) with `b`. -/
@[expose] def memsetFullV4Spec (dst : BitVec 64) (b : BitVec 8) (oldBs : List (BitVec 8)) :
    V4CallSpec X86.SepProp where
  cc := ccSysv6
  pre := fun args => match args with
    | [.int .w64 p, .int .w64 c, .int .w64 len, _, _, _] =>
      ⌜p = dst ∧ c.truncate 8 = b ∧ len.toNat = oldBs.length⌝ ∗ X86.ptsTo dst .full oldBs
    | _ => ⌜False⌝
  post := fun _ rets =>
    ⌜rets = [.int .w64 dst]⌝ ∗ X86.ptsTo dst .full (List.replicate oldBs.length b)

/-- ABI `FnSpec` for `memset` over uninitialized bytes. -/
@[expose] def memsetUninitFnSpec (dst : BitVec 64) (b : BitVec 8) (n : Nat)
    (stackNeed : Nat := 32) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec := memsetUninitV4Spec dst b n

/-- ABI `FnSpec` for `memset` over initialized bytes. -/
@[expose] def memsetFullFnSpec (dst : BitVec 64) (b : BitVec 8) (oldBs : List (BitVec 8))
    (stackNeed : Nat := 32) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec := memsetFullV4Spec dst b oldBs

/-- V4 contract for `__rust_no_alloc_shim_is_unstable_v2()` (pure `ret` no-op). -/
@[expose] def rustNoAllocShimV4Spec : V4CallSpec X86.SepProp where
  cc := ccSysv6
  pre := fun _ => X86.emp
  post := fun _ rets => ⌜∃ v, rets = [v]⌝

/-- ABI `FnSpec` for `__rust_no_alloc_shim_is_unstable_v2()`. -/
@[expose] def rustNoAllocShimFnSpec (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  tls := tls
  spec := rustNoAllocShimV4Spec

/-- V4 contract for `__rust_alloc(size, align)` / `__rdl_alloc(size, align)` over `M.Pool`,
    succeeding with a 16-byte-aligned non-null allocation when `IsSwissTableReq16 size.toNat`,
    `liveTables < 2`, and `liveUsed + M.cost size.toNat ≤ netBudget`. -/
@[expose] def rustAllocV4Spec (M : HbAllocModel) (size align : BitVec 64)
    (netBudget liveUsed liveTables : Nat) (sc : Bool) : V4CallSpec X86.SepProp where
  cc := ccSysv6
  pre := fun args => match args with
    | [.int .w64 sz, .int .w64 al, _, _, _, _] =>
      ⌜sz = size ∧ al = align ∧ align = 16#64 ∧
        IsSwissTableReq16 size.toNat ∧
        liveTables < 2 ∧
        liveUsed + M.cost size.toNat ≤ netBudget⌝ ∗
      M.Pool netBudget liveUsed liveTables sc
    | _ => ⌜False⌝
  post := fun _ rets =>
    ∃ₛ ptr : BitVec 64,
      ⌜rets = [.int .w64 ptr] ∧
        ptr ≠ 0#64 ∧
        ptr.toNat % 16 = 0 ∧
        ptr.toNat + size.toNat ≤ X86.X86_USER_VA_LIMIT.toNat ∧
        ptr.toNat + size.toNat ≤ 2 ^ 64⌝ ∗
      M.Block ptr size.toNat ∗
      X86.ptsToUninit ptr size.toNat ∗
      M.Pool netBudget (liveUsed + M.cost size.toNat) (liveTables + 1) sc

/-- ABI `FnSpec` for `__rust_alloc` / `__rdl_alloc`. -/
@[expose] def rustAllocFnSpec (M : HbAllocModel) (size align : BitVec 64)
    (netBudget liveUsed liveTables : Nat) (sc : Bool)
    (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec := rustAllocV4Spec M size align netBudget liveUsed liveTables sc

/-- V4 contract for `__rust_dealloc(ptr, size, align)` / `__rdl_dealloc(ptr, size, align)` over
    `M.Pool`. -/
@[expose] def rustDeallocV4Spec (M : HbAllocModel) (ptr size align : BitVec 64)
    (netBudget liveUsed liveTables : Nat) (sc : Bool) : V4CallSpec X86.SepProp where
  cc := ccSysv6
  pre := fun args => match args with
    | [.int .w64 p, .int .w64 sz, .int .w64 al, _, _, _] =>
      ⌜p = ptr ∧ sz = size ∧ al = align ∧ ptr ≠ 0#64 ∧ align = 16#64 ∧
        IsSwissTableReq16 size.toNat ∧
        1 ≤ liveTables ∧
        M.cost size.toNat ≤ liveUsed ∧
        liveUsed ≤ netBudget⌝ ∗
      M.Block ptr size.toNat ∗ X86.ptsToUninit ptr size.toNat ∗
      M.Pool netBudget liveUsed liveTables sc
    | _ => ⌜False⌝
  post := fun _ _ =>
    M.Pool netBudget (liveUsed - M.cost size.toNat) (liveTables - 1) sc

/-- ABI `FnSpec` for `__rust_dealloc` / `__rdl_dealloc`. -/
@[expose] def rustDeallocFnSpec (M : HbAllocModel) (ptr size align : BitVec 64)
    (netBudget liveUsed liveTables : Nat) (sc : Bool)
    (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec := rustDeallocV4Spec M ptr size align netBudget liveUsed liveTables sc

/-! ## 2. Canonical System V AMD64 `U64Map` Contracts -/

/-- V4 contract for `hashbrown_len(map: &U64Map) -> usize`. -/
@[expose] def hbLenV4Spec (block : BitVec 64 → Nat → X86.SepProp) (mapPtr : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap) : V4CallSpec X86.SepProp where
  cc := ccSysv6
  pre := fun args => match args with
    | [.int .w64 p, _, _, _, _, _] => ⌜p = mapPtr⌝ ∗ U64MapOwn block mapPtr entries m
    | _ => ⌜False⌝
  post := fun _ rets =>
    ⌜rets = [.int .w64 (BitVec.ofNat 64 m.length)]⌝ ∗ U64MapOwn block mapPtr entries m

@[expose] def hbLenFnSpec (block : BitVec 64 → Nat → X86.SepProp) (mapPtr : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  tls := tls
  spec := hbLenV4Spec block mapPtr entries m

/-- V4 contract for `hashbrown_is_empty(map: &U64Map) -> bool` (`0`/`1` in `al`/`rax`). -/
@[expose] def hbIsEmptyV4Spec (block : BitVec 64 → Nat → X86.SepProp) (mapPtr : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap) : V4CallSpec X86.SepProp where
  cc := ccSysv6
  pre := fun args => match args with
    | [.int .w64 p, _, _, _, _, _] => ⌜p = mapPtr⌝ ∗ U64MapOwn block mapPtr entries m
    | _ => ⌜False⌝
  post := fun _ rets =>
    ∃ₛ r : BitVec 64,
      ⌜rets = [.int .w64 r] ∧ r.truncate 8 = (if m.isEmpty then 1#8 else 0#8)⌝ ∗
      U64MapOwn block mapPtr entries m

@[expose] def hbIsEmptyFnSpec (block : BitVec 64 → Nat → X86.SepProp) (mapPtr : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  tls := tls
  spec := hbIsEmptyV4Spec block mapPtr entries m

/-- V4 contract for `hashbrown_new() -> U64Map` (sret pointer in `rdi`, returned in `rax`). -/
@[expose] def hbNewV4Spec (block : BitVec 64 → Nat → X86.SepProp) (mapPtr : BitVec 64) :
    V4CallSpec X86.SepProp where
  cc := ccSysv6
  pre := fun args => match args with
    | [.int .w64 p, _, _, _, _, _] =>
      ⌜p = mapPtr ∧ mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      X86.ptsToUninit mapPtr 32
    | _ => ⌜False⌝
  post := fun _ rets =>
    ⌜rets = [.int .w64 mapPtr]⌝ ∗ U64MapOwn block mapPtr [] []

@[expose] def hbNewFnSpec (block : BitVec 64 → Nat → X86.SepProp) (mapPtr : BitVec 64)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  tls := tls
  spec := hbNewV4Spec block mapPtr

/-- V4 contract for `hashbrown_clear(map: &mut U64Map)`: erases all elements (`m' = []`),
    preserving `entries.length` (`liveCost`/`liveTableCount`) and never increasing `.deleted`
    tombstones. -/
@[expose] def hbClearV4Spec (block : BitVec 64 → Nat → X86.SepProp) (mapPtr : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap) : V4CallSpec X86.SepProp where
  cc := ccSysv6
  pre := fun args => match args with
    | [.int .w64 p, _, _, _, _, _] => ⌜p = mapPtr⌝ ∗ U64MapOwn block mapPtr entries m
    | _ => ⌜False⌝
  post := fun _ _ =>
    ∃ₛ entries' : List Pure.BucketEntry,
      ⌜entries'.length = entries.length ∧
        entries'.countP Pure.BucketEntry.isDeleted ≤ entries.countP Pure.BucketEntry.isDeleted⌝ ∗
      U64MapOwn block mapPtr entries' []

@[expose] def hbClearFnSpec (block : BitVec 64 → Nat → X86.SepProp) (mapPtr : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap)
    (memsetStackNeed : Nat := 32) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := max 32 (24 + 8 + memsetStackNeed)
  tls := tls
  spec := hbClearV4Spec block mapPtr entries m

/-- V4 contract for `hashbrown_drop(map: U64Map)` (pointer passed in `rdi` per Rust ABI): frees
    any allocated backing table into `M.Pool` and leaves `ptsToUninit mapPtr 32`. -/
@[expose] def hbDropV4Spec (M : HbAllocModel) (mapPtr : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool) : V4CallSpec X86.SepProp where
  cc := ccSysv6
  pre := fun args => match args with
    | [.int .w64 p, _, _, _, _, _] =>
      ⌜p = mapPtr ∧ M.liveCost entries ≤ liveUsed ∧ liveUsed ≤ netBudget⌝ ∗
      U64MapOwn M.Block mapPtr entries m ∗
      M.Pool netBudget liveUsed (liveTableCount entries) sc
    | _ => ⌜False⌝
  post := fun _ _ =>
    X86.ptsToUninit mapPtr 32 ∗
    M.Pool netBudget (liveUsed - M.liveCost entries) 0 sc

@[expose] def hbDropFnSpec (M : HbAllocModel) (mapPtr : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool)
    (deallocStackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := deallocStackNeed
  tls := tls
  spec := hbDropV4Spec M mapPtr entries m netBudget liveUsed sc

/-- V4 contract for `hashbrown_with_capacity(capacity: usize) -> U64Map`
    (`rdi = sret`, `rsi = cap`, returns `rax = mapPtr`): initializes an empty `U64MapOwn` with
    `capacityToBuckets cap.toNat` buckets (`0` tombstones). -/
@[expose] def hbWithCapacityV4Spec (M : HbAllocModel) (mapPtr cap : BitVec 64)
    (netBudget liveUsed : Nat) (sc : Bool) : V4CallSpec X86.SepProp where
  cc := ccSysv6
  pre := fun args => match args with
    | [.int .w64 p, .int .w64 c, _, _, _, _] =>
      let b := capacityToBuckets c.toNat
      let entries' := List.replicate b Pure.BucketEntry.empty
      ⌜p = mapPtr ∧ c = cap ∧
        mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
        cap.toNat ≤ 7 * 2 ^ 27 ∧
        liveUsed + M.liveCost entries' ≤ netBudget⌝ ∗
      X86.ptsToUninit mapPtr 32 ∗
      M.Pool netBudget liveUsed 0 sc
    | _ => ⌜False⌝
  post := fun _ rets =>
    let b := capacityToBuckets cap.toNat
    let entries' := List.replicate b Pure.BucketEntry.empty
    ⌜rets = [.int .w64 mapPtr]⌝ ∗
    U64MapOwn M.Block mapPtr entries' [] ∗
    M.Pool netBudget (liveUsed + M.liveCost entries') (liveTableCount entries') sc

@[expose] def hbWithCapacityFnSpec (M : HbAllocModel) (mapPtr cap : BitVec 64)
    (netBudget liveUsed : Nat) (sc : Bool)
    (allocStackNeed memsetStackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := max 64 (64 + max allocStackNeed memsetStackNeed)
  tls := tls
  spec := hbWithCapacityV4Spec M mapPtr cap netBudget liveUsed sc

/-- V4 contract for `hashbrown_contains_key(map: &U64Map, k: u64) -> bool`. -/
@[expose] def hbContainsKeyV4Spec (block : BitVec 64 → Nat → X86.SepProp) (mapPtr k : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap) : V4CallSpec X86.SepProp where
  cc := ccSysv6
  pre := fun args => match args with
    | [.int .w64 p, .int .w64 key, _, _, _, _] =>
      ⌜p = mapPtr ∧ key = k⌝ ∗ U64MapOwn block mapPtr entries m
    | _ => ⌜False⌝
  post := fun _ rets =>
    ∃ₛ r : BitVec 64,
      ⌜rets = [.int .w64 r] ∧ r.truncate 8 = (if (assocLookup k m).isSome then 1#8 else 0#8)⌝ ∗
      U64MapOwn block mapPtr entries m

@[expose] def hbContainsKeyFnSpec (block : BitVec 64 → Nat → X86.SepProp) (mapPtr k : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  tls := tls
  spec := hbContainsKeyV4Spec block mapPtr k entries m

/-- V4 contract for `hashbrown_get(map: &U64Map, k: u64) -> Option<u64>` (`rax = tag, rdx = val`). -/
@[expose] def hbGetV4Spec (block : BitVec 64 → Nat → X86.SepProp) (mapPtr k : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap) : V4CallSpec X86.SepProp where
  cc := ccSysv6Ret2
  pre := fun args => match args with
    | [.int .w64 p, .int .w64 key, _, _, _, _] =>
      ⌜p = mapPtr ∧ key = k⌝ ∗ U64MapOwn block mapPtr entries m
    | _ => ⌜False⌝
  post := fun _ rets =>
    ∃ₛ tag val : BitVec 64,
      ⌜rets = [.int .w64 tag, .int .w64 val] ∧
        match assocLookup k m with
        | none => tag = 0#64
        | some v => tag = 1#64 ∧ val = v⌝ ∗
      U64MapOwn block mapPtr entries m

@[expose] def hbGetFnSpec (block : BitVec 64 → Nat → X86.SepProp) (mapPtr k : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Ret2Cc
  stackNeed := 0
  tls := tls
  spec := hbGetV4Spec block mapPtr k entries m

/-- V4 contract for `hashbrown_remove(map: &mut U64Map, k: u64) -> Option<u64>`: erases `k` from
    `m`, preserving `entries.length` and adding at most `1` `.deleted` tombstone iff `k` was
    present in `m` (`0` tombstones added when `k` was absent). -/
@[expose] def hbRemoveV4Spec (block : BitVec 64 → Nat → X86.SepProp) (mapPtr k : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap) : V4CallSpec X86.SepProp where
  cc := ccSysv6Ret2
  pre := fun args => match args with
    | [.int .w64 p, .int .w64 key, _, _, _, _] =>
      ⌜p = mapPtr ∧ key = k⌝ ∗ U64MapOwn block mapPtr entries m
    | _ => ⌜False⌝
  post := fun _ rets =>
    ∃ₛ tag val : BitVec 64, ∃ₛ entries' : List Pure.BucketEntry,
      ⌜rets = [.int .w64 tag, .int .w64 val] ∧
        entries'.length = entries.length ∧
        entries'.countP Pure.BucketEntry.isDeleted ≤
          entries.countP Pure.BucketEntry.isDeleted + (if (assocLookup k m).isSome then 1 else 0) ∧
        match assocLookup k m with
        | none => tag = 0#64
        | some v => tag = 1#64 ∧ val = v⌝ ∗
      U64MapOwn block mapPtr entries' (cliMapErase k m)

@[expose] def hbRemoveFnSpec (block : BitVec 64 → Nat → X86.SepProp) (mapPtr k : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Ret2Cc
  stackNeed := 16
  tls := tls
  spec := hbRemoveV4Spec block mapPtr k entries m

/-- Budget side-condition guaranteeing `hashbrown_insert` never overflows capacity (`k ≤ 29` when
    doubling) or exceeds `netBudget` during `reserve_rehash`:
    - `M.liveCost entries ≤ liveUsed ≤ netBudget`;
    - if `entries = []`: `liveUsed + M.cost (tableAllocBytes16 4) ≤ netBudget`;
    - if `entries` has `growthLeft = 0` (`countP isFull + countP isDeleted = fullCapacity entries.length`)
      and `reserve_rehash(1)` takes the `resize` branch (`fullCapacity entries.length / 2 < countP isFull + 1`):
      `entries.length ≤ 2 ^ 29` (`2 * entries.length ≤ 2 ^ 30`) and
      `liveUsed + M.cost (tableAllocBytes16 (2 * entries.length)) ≤ netBudget`. -/
@[expose] def InsertBudgetOk (M : HbAllocModel) (entries : List Pure.BucketEntry)
    (netBudget liveUsed : Nat) : Prop :=
  M.liveCost entries ≤ liveUsed ∧
  liveUsed ≤ netBudget ∧
  (entries = [] → liveUsed + M.cost (tableAllocBytes16 4) ≤ netBudget) ∧
  (Pure.fullCapacity entries.length / 2 < entries.countP Pure.BucketEntry.isFull + 1 →
    entries ≠ [] →
    entries.countP Pure.BucketEntry.isFull + entries.countP Pure.BucketEntry.isDeleted =
      Pure.fullCapacity entries.length →
    entries.length ≤ 2 ^ 29 ∧
      liveUsed + M.cost (tableAllocBytes16 (2 * entries.length)) ≤ netBudget)

/-- V4 contract for `hashbrown_insert(map: &mut U64Map, k: u64, v: u64) -> Option<u64>`: inserts
    or overwrites `(k, v)` in `m`, never increasing `.deleted` tombstone count, and updating
    `M.Pool`'s `liveUsed` and `liveTableCount`. -/
@[expose] def hbInsertV4Spec (M : HbAllocModel) (mapPtr k v : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool) : V4CallSpec X86.SepProp where
  cc := ccSysv6Ret2
  pre := fun args => match args with
    | [.int .w64 p, .int .w64 key, .int .w64 val, _, _, _] =>
      ⌜p = mapPtr ∧ key = k ∧ val = v ∧ InsertBudgetOk M entries netBudget liveUsed⌝ ∗
      U64MapOwn M.Block mapPtr entries m ∗
      M.Pool netBudget liveUsed (liveTableCount entries) sc
    | _ => ⌜False⌝
  post := fun _ rets =>
    ∃ₛ tag prev : BitVec 64, ∃ₛ entries' : List Pure.BucketEntry,
      ⌜rets = [.int .w64 tag, .int .w64 prev] ∧
        entries'.countP Pure.BucketEntry.isDeleted ≤ entries.countP Pure.BucketEntry.isDeleted ∧
        liveUsed - M.liveCost entries + M.liveCost entries' ≤ netBudget ∧
        match assocLookup k m with
        | none => tag = 0#64
        | some oldV => tag = 1#64 ∧ prev = oldV⌝ ∗
      U64MapOwn M.Block mapPtr entries' (cliMapInsert k v m) ∗
      M.Pool netBudget (liveUsed - M.liveCost entries + M.liveCost entries')
        (liveTableCount entries') sc

@[expose] def hbInsertFnSpec (M : HbAllocModel) (mapPtr k v : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool) (stackNeed : Nat)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Ret2Cc
  stackNeed := stackNeed
  tls := tls
  spec := hbInsertV4Spec M mapPtr k v entries m netBudget liveUsed sc

end CaseStudies.Hashbrown.X86
