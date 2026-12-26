/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortDefs
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortV5Helpers
import ProofLib.Arm64.Sep.Tactics

/-!
# Shared ProofLib V5 Helpers for Rust 1.98.1 `driftsort` Proofs (`DriftsortV5Helpers`)

Provides:
1. `u8` decode/encode round-trips, slice update (`updateBytes_u8ListBytes`), Tier-1 `BufCell`
   read/write lemmas (`bufCell_read_u8List_addr`, `bufCell_write_u8List_addr`), and VA bound
   (`ptsTo_u8List_va_bound`), mirroring `IpnsortV5Helpers.lean`.
2. Reusable `ptsToUninit` stack-probe reclamation (`ptsToUninit_4096_of_probe_bytes`,
   `ptsToUninit_4096_of_probe_u64`, `ptsToUninit_of_write_head`, `bufCell_write_uninit_4096_zero`),
   4096-byte stack-buffer padding split/merge lemmas (`ptsToUninit_4096_split`,
   `ptsToUninit_4096_split_ent`, `ptsToUninit_4096_merge_ent`), and scalar array uninit
   reclamation helpers.
3. Scalar `StableSortedByKey` helpers: injective-key stability (`stableSortedByKey_of_injective`),
   `BitVec n` specialization (`stableSortedByKey_bv_of_perm_sorted`,
   `stableSortedByKey_bv_of_unstable`), and short-slice stability (`stableSortedByKey_of_lt_two`).

Imported **privately** by `Sort/Driftsort*.lean` and `Sort/Sort8*.lean` so `ProofLib.Arm64.V5`
stays out of downstream callers' public `.olean` cones.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.Driftsort

/-! ## 1. `u8` Decode / Encode, Slice Update, Tier-1 `BufCell`, & VA Bound -/

theorem val_decodeLE_w8_singleton (v : BitVec 8) :
    Val.decodeLE .w8 [v] = .int .w8 v := by
  rfl

theorem val_encodeLE_w8 (v : BitVec 8) :
    Val.encodeLE .w8 (.int .w8 v) = [v] := rfl

theorem u8ListBytes_drop_take_one (xs : List (BitVec 8)) {i : Nat} (hi : i < xs.length) :
    ((u8ListBytes xs).drop i).take 1 = [xs[i]] := by
  rw [u8ListBytes, List.drop_eq_getElem_cons hi]; rfl

theorem updateBytes_u8ListBytes (xs : List (BitVec 8)) {i : Nat} (hi : i < xs.length)
    (v : BitVec 8) :
    updateBytes (u8ListBytes xs) i [v] = u8ListBytes (xs.set i v) := by
  unfold updateBytes
  have hdecomp := list_decompose xs i hi
  have hset := list_set_decompose xs i v hi
  have hlenTake : (u8ListBytes (xs.take i)).length = i := by
    rw [u8ListBytes_length, List.length_take]; omega
  have hlen1 : ([xs[i]] : List (BitVec 8)).length = 1 := rfl
  have hlen1v : ([v] : List (BitVec 8)).length = 1 := rfl
  have hlenPre : (u8ListBytes (xs.take i) ++ [xs[i]]).length = i + 1 := by
    rw [List.length_append, hlenTake, hlen1]
  rw [hset, u8ListBytes_append, u8ListBytes_append, u8ListBytes_cons, u8ListBytes_nil,
    List.append_nil]
  have hbytes : u8ListBytes xs =
      (u8ListBytes (xs.take i) ++ [xs[i]]) ++ u8ListBytes (xs.drop (i + 1)) := by
    conv => lhs; rw [hdecomp]
    rw [u8ListBytes_append, u8ListBytes_append, u8ListBytes_cons, u8ListBytes_nil,
      List.append_nil]
  have htake : (u8ListBytes xs).take i = u8ListBytes (xs.take i) := by
    rw [hbytes, List.append_assoc, List.take_left' hlenTake]
  have hdrop : (u8ListBytes xs).drop (i + ([v] : List (BitVec 8)).length) =
      u8ListBytes (xs.drop (i + 1)) := by
    rw [hlen1v, hbytes, List.drop_left' hlenPre]
  rw [htake, hdrop, List.append_assoc]

theorem bufCell_read_u8List_addr (base addr : BitVec 64) (dq : Dfrac) (xs : List (BitVec 8))
    {i : Nat} (hAddr : addr = base + BitVec.ofNat 64 i)
    (hi : i < xs.length) (hBound : xs.length ≤ 2 ^ 64) :
    (BufCell.init base dq (u8ListBytes xs)).read addr .w8 = some (.int .w8 xs[i]) := by
  subst hAddr
  unfold BufCell.read
  have hlen : (u8ListBytes xs).length = xs.length := u8ListBytes_length xs
  have hoff : ((base + BitVec.ofNat 64 i) - base).toNat = i := by
    have h1 := bv64_sub_base_stride_mul base (stride := 1) (i := i) (by omega)
    simpa only [Nat.one_mul] using h1
  simp only [hoff, MemW.bytes, hlen]
  have hcond : xs.length ≤ 2 ^ 64 ∧ i + 1 ≤ xs.length := ⟨hBound, by omega⟩
  simp only [hcond, and_self, ↓reduceIte]
  rw [u8ListBytes_drop_take_one xs hi, val_decodeLE_w8_singleton]

theorem bufCell_write_u8List_addr (base addr : BitVec 64) (xs : List (BitVec 8))
    {i : Nat} (v : BitVec 8) (hAddr : addr = base + BitVec.ofNat 64 i)
    (hi : i < xs.length) (hBound : xs.length ≤ 2 ^ 64) :
    (BufCell.init base .full (u8ListBytes xs)).write addr .w8 (.int .w8 v) =
      some [BufCell.init base .full (u8ListBytes (xs.set i v))] := by
  subst hAddr
  unfold BufCell.write
  have hlen : (u8ListBytes xs).length = xs.length := u8ListBytes_length xs
  have hoff : ((base + BitVec.ofNat 64 i) - base).toNat = i := by
    have h1 := bv64_sub_base_stride_mul base (stride := 1) (i := i) (by omega)
    simpa only [Nat.one_mul] using h1
  simp only [hoff, MemW.bytes, hlen]
  have hcond : xs.length ≤ 2 ^ 64 ∧ i + 1 ≤ xs.length := ⟨hBound, by omega⟩
  simp only [hcond, and_self, ↓reduceIte, val_encodeLE_w8]
  rw [updateBytes_u8ListBytes xs hi v]

theorem ptsTo_u8List_va_bound (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 8)) :
    ptsTo base dq (u8ListBytes xs) ⊢ ⌜xs.length ≤ 2 ^ 48⌝ := by
  cases xs with
  | nil => exact pure_intro (by simp)
  | cons a rest =>
    have hne : u8ListBytes (a :: rest) ≠ [] := by simp [u8ListBytes]
    refine Entails.trans (ptsTo_va_bound hne) (pure_elim fun h => ?_)
    rw [u8ListBytes_length] at h
    unfold USER_VA_LIMIT at h
    exact pure_intro (by omega)

/-! ## 2. `ptsToUninit` Stack-Probe Reclamation & Padding Split / Merge -/

/-- Reclaim a `ptsTo` prefix plus trailing `ptsToUninit` back into a single `ptsToUninit`. -/
theorem ptsToUninit_of_write_head (addr : BitVec 64) (n k : Nat) (bs : List (BitVec 8))
    (hLen : bs.length = k) (hk : k ≤ n) (hn : n ≤ 2 ^ 64) :
    (ptsTo addr .full bs ∗ ptsToUninit (addr + BitVec.ofNat 64 k) (n - k)) ⊢
      |==> ptsToUninit addr n := by
  have h1 : ptsTo addr .full bs ⊢ |==> ptsToUninit addr k := by
    rw [← hLen]; exact ptsTo_uninit_of_full addr bs
  have h2 : ptsToUninit (addr + BitVec.ofNat 64 k) (n - k) ⊢
      |==> ptsToUninit (addr + BitVec.ofNat 64 k) (n - k) := bupd_intro _
  refine Entails.trans (Entails.trans (sepConj_mono h1 h2) (bupd_sepConj _ _)) (bupd_mono ?_)
  have hsplit := ptsToUninit_split addr k (n - k) (by omega)
  rw [Nat.add_sub_cancel' hk] at hsplit
  rw [hsplit]
  exact Entails.rfl

/-- Reclaim `driftsort_main`'s 8-byte stack probe (`str xzr, [sp]`) over `ptsTo` bytes back into
    `ptsToUninit addr 4096`. -/
theorem ptsToUninit_4096_of_probe_bytes (addr : BitVec 64) (v : BitVec 64) :
    (ptsTo addr .full (Arm64.leBytes64 v) ∗ ptsToUninit (addr + 8#64) 4088) ⊢
      |==> ptsToUninit addr 4096 :=
  ptsToUninit_of_write_head addr 4096 8 (Arm64.leBytes64 v) rfl (by omega) (by omega)

/-- Reclaim `driftsort_main`'s 8-byte stack probe (`str xzr, [sp]`) over `ptsToU64` back into
    `ptsToUninit addr 4096`. -/
theorem ptsToUninit_4096_of_probe_u64 (addr : BitVec 64) (v : BitVec 64) :
    (ptsToU64 addr .full v ∗ ptsToUninit (addr + 8#64) 4088) ⊢
      |==> ptsToUninit addr 4096 :=
  ptsToUninit_4096_of_probe_bytes addr v

/-- Tier-1 `BufCell.write` evaluation for `driftsort_main`'s stack probe `str xzr, [ab 0]`. -/
theorem bufCell_write_uninit_4096_zero (base : BitVec 64) (v : BitVec 64) :
    (BufCell.uninit base 4096).write base .w64 (.int .w64 v) =
      some [.init base .full (Arm64.leBytes64 v), .uninit (base + 8#64) 4088] := by
  exact BufCell.write_uninit_w64_zero_gt base 4096 v (by omega) (by omega)

/-- Split `ptsToUninit addr n` into `[0, m)` and `[m, n)`. -/
theorem ptsToUninit_split_ent (addr : BitVec 64) (m n : Nat) (hmn : m ≤ n) (hn : n ≤ 2 ^ 64) :
    ptsToUninit addr n ⊢
      ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) (n - m) := by
  have hsplit := ptsToUninit_split addr m (n - m) (by omega)
  rw [Nat.add_sub_cancel' hmn] at hsplit
  rw [hsplit]
  exact Entails.rfl

/-- Merge `[0, m)` and `[m, n)` back into `ptsToUninit addr n`. -/
theorem ptsToUninit_merge_ent (addr : BitVec 64) (m n : Nat) (hmn : m ≤ n) (hn : n ≤ 2 ^ 64) :
    (ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) (n - m)) ⊢
      ptsToUninit addr n := by
  have hsplit := ptsToUninit_split addr m (n - m) (by omega)
  rw [Nat.add_sub_cancel' hmn] at hsplit
  rw [hsplit]
  exact Entails.rfl

/-- Exact equality splitting `driftsort_main`'s 4096-byte stack scratch buffer into
    `elemSize * driftsortStackCap elemSize` usable bytes plus trailing padding bytes. -/
theorem ptsToUninit_4096_split (addr : BitVec 64) (elemSize : Nat) :
    ptsToUninit addr 4096 =
      (ptsToUninit addr (elemSize * driftsortStackCap elemSize) ∗
       ptsToUninit (addr + BitVec.ofNat 64 (elemSize * driftsortStackCap elemSize))
         (4096 - elemSize * driftsortStackCap elemSize)) := by
  have hle := driftsortStackCap_mul_le_4096 elemSize
  have hsplit := ptsToUninit_split addr (elemSize * driftsortStackCap elemSize)
    (4096 - elemSize * driftsortStackCap elemSize) (by omega)
  rw [Nat.add_sub_cancel' hle] at hsplit
  exact hsplit

theorem ptsToUninit_4096_split_ent (addr : BitVec 64) (elemSize : Nat) :
    ptsToUninit addr 4096 ⊢
      ptsToUninit addr (elemSize * driftsortStackCap elemSize) ∗
      ptsToUninit (addr + BitVec.ofNat 64 (elemSize * driftsortStackCap elemSize))
        (4096 - elemSize * driftsortStackCap elemSize) := by
  rw [ptsToUninit_4096_split addr elemSize]; exact Entails.rfl

theorem ptsToUninit_4096_merge_ent (addr : BitVec 64) (elemSize : Nat) :
    (ptsToUninit addr (elemSize * driftsortStackCap elemSize) ∗
     ptsToUninit (addr + BitVec.ofNat 64 (elemSize * driftsortStackCap elemSize))
       (4096 - elemSize * driftsortStackCap elemSize)) ⊢
      ptsToUninit addr 4096 := by
  rw [ptsToUninit_4096_split addr elemSize]; exact Entails.rfl

/-- Reclaim full `u8`/`u32`/`u64` array ownership to `ptsToUninit`. -/
theorem ptsTo_u8List_to_uninit (base : BitVec 64) (xs : List (BitVec 8)) :
    ptsTo base .full (u8ListBytes xs) ⊢ |==> ptsToUninit base xs.length := by
  simpa only [u8ListBytes_length] using ptsTo_uninit_of_full base (u8ListBytes xs)

theorem ptsTo_u32List_to_uninit (base : BitVec 64) (xs : List (BitVec 32)) :
    ptsTo base .full (u32ListBytes xs) ⊢ |==> ptsToUninit base (4 * xs.length) := by
  simpa only [u32ListBytes_length] using ptsTo_uninit_of_full base (u32ListBytes xs)

theorem ptsTo_u64List_to_uninit (base : BitVec 64) (xs : List (BitVec 64)) :
    ptsTo base .full (u64ListBytes xs) ⊢ |==> ptsToUninit base (8 * xs.length) := by
  simpa only [u64ListBytes_length] using ptsTo_uninit_of_full base (u64ListBytes xs)

/-! ## 3. Scalar `StableSortedByKey` Helpers (Injective Keys) -/

private theorem list_eq_of_perm_all_eq {α : Type} {xs ys : List α} (hperm : ys.Perm xs)
    (hall : ∀ x ∈ xs, ∀ y ∈ ys, x = y) : ys = xs := by
  apply List.ext_getElem hperm.length_eq
  intro i hi1 hi2
  exact (hall xs[i] (List.getElem_mem hi2) ys[i] (List.getElem_mem hi1)).symm

/-- For any injective key `key : α → Nat`, any sorted permutation is automatically stably sorted. -/
theorem stableSortedByKey_of_injective {α : Type} {key : α → Nat}
    (hinj : Function.Injective key) {xs ys : List α}
    (hperm : ys.Perm xs) (hsort : SortedByKey key ys) :
    StableSortedByKey key xs ys := by
  refine ⟨hperm, hsort, fun k => ?_⟩
  refine list_eq_of_perm_all_eq (hperm.filter _) fun x hx y hy => ?_
  simp only [List.mem_filter, beq_iff_eq] at hx hy
  exact hinj (hx.2.trans hy.2.symm)

/-- Specialization of `stableSortedByKey_of_injective` to `BitVec n` with `BitVec.toNat`. -/
theorem stableSortedByKey_bv_of_perm_sorted {n : Nat} {xs ys : List (BitVec n)}
    (hperm : ys.Perm xs) (hsort : SortedByKey BitVec.toNat ys) :
    StableSortedByKey BitVec.toNat xs ys :=
  stableSortedByKey_of_injective (fun _ _ h => BitVec.eq_of_toNat_eq h) hperm hsort

/-- Bridge from `UnstableSortedByKey BitVec.toNat` to `StableSortedByKey BitVec.toNat`. -/
theorem stableSortedByKey_bv_of_unstable {n : Nat} {xs ys : List (BitVec n)}
    (h : UnstableSortedByKey BitVec.toNat xs ys) :
    StableSortedByKey BitVec.toNat xs ys :=
  stableSortedByKey_bv_of_perm_sorted h.1 h.2

/-- Any slice of length `< 2` is already stably sorted. -/
theorem stableSortedByKey_of_lt_two {α : Type} {key : α → Nat} {xs : List α}
    (h : xs.length < 2) : StableSortedByKey key xs xs := by
  cases xs with
  | nil => exact StableSortedByKey.nil
  | cons a rest =>
    cases rest with
    | nil => exact StableSortedByKey.singleton a
    | cons _ _ => simp at h; omega

end VerifiedLibraries.RustStd.Sort

end
