/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Pure
public import VerifiedLibraries.Musl.Proofs.Pure.Qsort

/-!
# Pure BlockQuicksort & Fallback Heapsort Invariants (`VerifiedLibraries.Musl.Proofs.Pure.QsortAlgo`)

ISA-free pure algorithmic invariants and step lemmas for Zig/musl `qsort` (`std.sort.pdq`):
1. Pivot partition postcondition (`PivotPartitioned`, `pivotPartitioned_of_swap_head`)
2. Scratch offset-buffer byte updates (`offBufPut` and length/indexing lemmas)
3. Unified BlockQuicksort partition invariant (`BlockPartInv`, `init`, `reset_left`, `reset_right`,
   `step_scan_left`, `step_scan_right`, `step_swap_pair`, `step_clean_left`, `step_clean_right`,
   `finish_pivotPartitioned`)
4. Fallback binary max-heap (`MaxHeapFrom`) and sift-down (`HeapHoleInv`) invariants and
   extract-max step (`extract_max_step`).

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.Musl.Proofs.Pure.Qsort`
(`pure-import-boundary`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure

public section

/-! ## 1. Pivot Partitioning & Offset-Buffer Byte Updates -/

/-- Elements in `[a, p)` are `≤ cur[p]` and elements in `(p, b)` are `≥ cur[p]`. -/
@[expose] def PivotPartitioned {α : Type} (E : QsortElem α) (cur : List α) (a b p : Nat) : Prop :=
  (∀ (i : Nat) (hi : i < cur.length) (hp : p < cur.length),
    a ≤ i → i < p → E.le (cur[i]'hi) (cur[p]'hp)) ∧
  (∀ (j : Nat) (hp : p < cur.length) (hj : j < cur.length),
    p < j → j < b → E.le (cur[p]'hp) (cur[j]'hj))

theorem pivotPartitioned_of_swap_head {α : Type} {E : QsortElem α} {cur : List α} {a b p : Nat}
    {piv : α}
    (hap : a ≤ p) (hpb : p < b) (hb_len : b ≤ cur.length)
    (hpiv : ∀ (ha : a < cur.length), (cur[a]'ha) = piv)
    (hL : ∀ i (hi : i < cur.length), a + 1 ≤ i → i ≤ p → E.le (cur[i]'hi) piv)
    (hR : ∀ j (hj : j < cur.length), p < j → j < b → E.le piv (cur[j]'hj)) :
    PivotPartitioned E (listSwap cur a p) a b p := by
  have ha_lt : a < cur.length := by omega
  have hp_lt : p < cur.length := by omega
  have hpiv_p : ((listSwap cur a p)[p]'(by simp [hp_lt])) = piv := by
    rw [listSwap_getElem cur ha_lt hp_lt hp_lt]
    simp [hpiv ha_lt]
  refine ⟨?_, ?_⟩
  · intro i hi _ hai hip
    rw [hpiv_p]
    have hi0 : i < cur.length := by simp at hi; exact hi
    rw [listSwap_getElem cur ha_lt hp_lt hi0]
    have hip_ne : i ≠ p := by omega
    simp only [hip_ne, ↓reduceIte]
    by_cases hia : i = a
    · subst hia
      simp only [↓reduceIte]
      exact hL p hp_lt (by omega) (Nat.le_refl p)
    · simp only [hia, ↓reduceIte]
      exact hL i hi0 (by omega) (by omega)
  · intro j _ hj hpj hjb
    rw [hpiv_p]
    have hj0 : j < cur.length := by simp at hj; exact hj
    rw [listSwap_getElem cur ha_lt hp_lt hj0]
    have hjp_ne : j ≠ p := by omega
    have hja_ne : j ≠ a := by omega
    simp only [hjp_ne, hja_ne, ↓reduceIte]
    exact hR j hj0 hpj hjb

/-- Pure byte-list update matching `strb` at `idx` when `idx ≤ vals.length ≤ idx + 1`. -/
@[expose] def offBufPut (vals : List (BitVec 8)) (idx : Nat) (v : BitVec 8) : List (BitVec 8) :=
  if idx < vals.length then vals.set idx v else vals ++ [v]

theorem offBufPut_length {vals : List (BitVec 8)} {idx : Nat} (v : BitVec 8)
    (hlo : idx ≤ vals.length) (hhi : vals.length ≤ idx + 1) :
    (offBufPut vals idx v).length = idx + 1 := by
  unfold offBufPut
  by_cases h : idx < vals.length
  · simp only [h, ↓reduceIte, List.length_set]; omega
  · simp only [h, ↓reduceIte, List.length_append, List.length_singleton]; omega

theorem offBufPut_take_eq {vals : List (BitVec 8)} {idx : Nat} (v : BitVec 8)
    (hlo : idx ≤ vals.length) (hhi : vals.length ≤ idx + 1) :
    vals.take idx ++ [v] = offBufPut vals idx v := by
  unfold offBufPut
  by_cases h : idx < vals.length
  · simp only [h, ↓reduceIte]
    apply List.ext_getElem
    · simp only [List.length_append, List.length_take_of_le hlo, List.length_singleton, List.length_set]
      omega
    · intro k hk1 _
      by_cases hk_lt : k < idx
      · rw [List.getElem_append_left (by simp [List.length_take_of_le hlo, hk_lt]),
            List.getElem_take, List.getElem_set_ne (by omega)]
      · have hkeq : k = idx := by
          simp only [List.length_append, List.length_take_of_le hlo, List.length_singleton] at hk1
          omega
        subst hkeq
        rw [List.getElem_append_right (by simp [List.length_take_of_le hlo])]
        simp [List.length_take_of_le hlo]
  · simp [h, List.take_of_length_le (by omega : vals.length ≤ idx)]

theorem offBufPut_getElem_self {vals : List (BitVec 8)} {idx : Nat} (v : BitVec 8)
    (hlo : idx ≤ vals.length) (_hhi : vals.length ≤ idx + 1)
    (hidx : idx < (offBufPut vals idx v).length) :
    (offBufPut vals idx v)[idx]'hidx = v := by
  unfold offBufPut at hidx ⊢
  by_cases h : idx < vals.length
  · simp [h]
  · have heq : vals.length = idx := by omega
    simp only [h, ↓reduceIte] at hidx ⊢
    rw [List.getElem_append_right (by omega)]
    simp [heq]

theorem offBufPut_getElem_lt {vals : List (BitVec 8)} {idx u : Nat} (v : BitVec 8)
    (hlo : idx ≤ vals.length) (_hhi : vals.length ≤ idx + 1) (hu : u < idx)
    (hu' : u < (offBufPut vals idx v).length) :
    (offBufPut vals idx v)[u]'hu' = vals[u]'(by omega) := by
  have hu_v : u < vals.length := Nat.lt_of_lt_of_le hu hlo
  by_cases h : idx < vals.length
  · simp only [offBufPut, h, ↓reduceIte] at hu' ⊢
    exact List.getElem_set_ne (by omega) hu'
  · simp only [offBufPut, h, ↓reduceIte] at hu' ⊢
    exact @List.getElem_append_left _ u vals [v] hu_v hu'

/-! ## 2. BlockQuicksort Partition Invariant (`BlockPartInv`) -/

/-- Unified invariant for BlockQuicksort's scan, pairwise-swap, and cleanup loops.
    Uses `u + sL` / `u + sR` so `sL = 0` / `sR = 0` simplifies `u + 0` to `u` definitionally. -/
structure BlockPartInv {α : Type} (E : QsortElem α) (piv : α) (a b : Nat) (cur : List α)
    (baseL first last baseR sL cntL sR cntR : Nat) (valsL valsR : List (BitVec 8)) : Prop where
  len_b      : b ≤ cur.length
  piv_eq     : ∀ (ha : a < cur.length), (cur[a]'ha) = piv
  bounds     : a ≤ last ∧ a + 1 ≤ first ∧ first ≤ last + 1 ∧ last < b ∧ baseR < b
  baseL_le   : a + 1 ≤ baseL ∧ (0 < cntL → baseL ≤ first)
  bufL_len   : cntL + sL ≤ valsL.length ∧ valsL.length ≤ 64
  bufR_len   : cntR + sR ≤ valsR.length ∧ valsR.length ≤ 64
  incL       : ∀ u v (hu : u + sL < valsL.length) (hv : v + sL < valsL.length),
                 u < v → v < cntL → (valsL[u + sL]'hu).toNat < (valsL[v + sL]'hv).toNat
  bndL       : ∀ u (hu : u + sL < valsL.length),
                 u < cntL → baseL + (valsL[u + sL]'hu).toNat < first
  incR       : ∀ u v (hu : u + sR < valsR.length) (hv : v + sR < valsR.length),
                 u < v → v < cntR → (valsR[u + sR]'hu).toNat < (valsR[v + sR]'hv).toNat
  bndR       : ∀ u (hu : u + sR < valsR.length),
                 u < cntR → last < baseR - (valsR[u + sR]'hu).toNat ∧ (valsR[u + sR]'hu).toNat ≤ baseR
  left_bad   : ∀ u (hu : u + sL < valsL.length)
                 (hi : baseL + (valsL[u + sL]'hu).toNat < cur.length),
                 u < cntL → E.le piv (cur[baseL + (valsL[u + sL]'hu).toNat]'hi)
  left_good  : ∀ i (hi : i < cur.length), a + 1 ≤ i → i < first →
                 (∀ u (hu : u + sL < valsL.length), u < cntL → i ≠ baseL + (valsL[u + sL]'hu).toNat) →
                 E.le (cur[i]'hi) piv
  right_bad  : ∀ u (hu : u + sR < valsR.length)
                 (hj : baseR - (valsR[u + sR]'hu).toNat < cur.length),
                 u < cntR → E.le (cur[baseR - (valsR[u + sR]'hu).toNat]'hj) piv
  right_good : ∀ j (hj : j < cur.length), last < j → j < b →
                 (∀ u (hu : u + sR < valsR.length), u < cntR → j ≠ baseR - (valsR[u + sR]'hu).toNat) →
                 E.le piv (cur[j]'hj)

theorem BlockPartInv.init {α : Type} {E : QsortElem α} {piv : α} {a b : Nat} {cur : List α}
    (hab : a + 1 ≤ b) (hb_len : b ≤ cur.length)
    (hpiv : ∀ (ha : a < cur.length), (cur[a]'ha) = piv) :
    BlockPartInv E piv a b cur (a + 1) (a + 1) (b - 1) (b - 1) 0 0 0 0 [] [] where
  len_b := hb_len
  piv_eq := hpiv
  bounds := ⟨by omega, Nat.le_refl _, by omega, by omega, by omega⟩
  baseL_le := ⟨Nat.le_refl _, fun h => nomatch h⟩
  bufL_len := ⟨Nat.le_refl 0, by decide⟩
  bufR_len := ⟨Nat.le_refl 0, by decide⟩
  incL _ _ _ _ _ h := nomatch h
  bndL _ _ h := nomatch h
  incR _ _ _ _ _ h := nomatch h
  bndR _ _ h := nomatch h
  left_bad _ _ _ h := nomatch h
  left_good _ _ _ _ _ := by omega
  right_bad _ _ _ h := nomatch h
  right_good _ _ _ _ _ := by omega

theorem BlockPartInv.reset_left {α : Type} {E : QsortElem α} {piv : α} {a b : Nat} {cur : List α}
    {baseL first last baseR sL sR cntR : Nat} {valsL valsR : List (BitVec 8)}
    (hinv : BlockPartInv E piv a b cur baseL first last baseR sL 0 sR cntR valsL valsR) :
    BlockPartInv E piv a b cur first first last baseR 0 0 sR cntR [] valsR where
  len_b := hinv.len_b
  piv_eq := hinv.piv_eq
  bounds := hinv.bounds
  baseL_le := ⟨hinv.bounds.2.1, fun h => nomatch h⟩
  bufL_len := ⟨Nat.le_refl 0, by decide⟩
  bufR_len := hinv.bufR_len
  incL _ _ _ _ _ h := nomatch h
  bndL _ _ h := nomatch h
  incR := hinv.incR
  bndR := hinv.bndR
  left_bad _ _ _ h := nomatch h
  left_good i hi hai hif _ := hinv.left_good i hi hai hif (fun _ _ h => nomatch h)
  right_bad := hinv.right_bad
  right_good := hinv.right_good

theorem BlockPartInv.reset_right {α : Type} {E : QsortElem α} {piv : α} {a b : Nat} {cur : List α}
    {baseL first last baseR sL cntL sR : Nat} {valsL valsR : List (BitVec 8)}
    (hinv : BlockPartInv E piv a b cur baseL first last baseR sL cntL sR 0 valsL valsR) :
    BlockPartInv E piv a b cur baseL first last last sL cntL 0 0 valsL [] where
  len_b := hinv.len_b
  piv_eq := hinv.piv_eq
  bounds := ⟨hinv.bounds.1, hinv.bounds.2.1, hinv.bounds.2.2.1, hinv.bounds.2.2.2.1, hinv.bounds.2.2.2.1⟩
  baseL_le := hinv.baseL_le
  bufL_len := hinv.bufL_len
  bufR_len := ⟨Nat.le_refl 0, by decide⟩
  incL := hinv.incL
  bndL := hinv.bndL
  incR _ _ _ _ _ h := nomatch h
  bndR _ _ h := nomatch h
  left_bad := hinv.left_bad
  left_good := hinv.left_good
  right_bad _ _ _ h := nomatch h
  right_good j hj hlj hjb _ := hinv.right_good j hj hlj hjb (fun _ _ h => nomatch h)

theorem BlockPartInv.finish_pivotPartitioned {α : Type} {E : QsortElem α} {piv : α} {a b : Nat}
    {cur : List α} {baseL last baseR sL sR : Nat} {valsL valsR : List (BitVec 8)}
    (hinv : BlockPartInv E piv a b cur baseL (last + 1) last baseR sL 0 sR 0 valsL valsR) :
    PivotPartitioned E (listSwap cur a last) a b last :=
  pivotPartitioned_of_swap_head hinv.bounds.1 hinv.bounds.2.2.2.1 hinv.len_b hinv.piv_eq
    (fun i hi hai hil => hinv.left_good i hi hai (by omega) (fun _ _ h => nomatch h))
    (fun j hj hlj hjb => hinv.right_good j hj hlj hjb (fun _ _ h => nomatch h))

theorem BlockPartInv.step_scan_left {α : Type} {E : QsortElem α} {piv : α} {a b : Nat} {cur : List α}
    {origFirst last baseR cntL sR cntR t : Nat} {valsL valsR : List (BitVec 8)}
    (hinv : BlockPartInv E piv a b cur origFirst (origFirst + t) last baseR 0 cntL sR cntR valsL valsR)
    (ht64 : t < 64) (hcnt_le_t : cntL ≤ t)
    (hcur_le : origFirst + t ≤ last)
    (hv_lo : cntL ≤ valsL.length) (hv_hi : valsL.length ≤ cntL + 1)
    {isGe : Bool}
    (hcmp : if isGe then
        E.le piv (cur[origFirst + t]'(by have := hinv.len_b; have := hinv.bounds; omega))
      else
        E.le (cur[origFirst + t]'(by have := hinv.len_b; have := hinv.bounds; omega)) piv) :
    BlockPartInv E piv a b cur origFirst (origFirst + (t + 1)) last baseR
      0 (cntL + if isGe then 1 else 0) sR cntR (offBufPut valsL cntL (BitVec.ofNat 8 t)) valsR := by
  have hb_len := hinv.len_b
  have hbnds := hinv.bounds
  have hbL := hinv.baseL_le
  have hv'_len : (offBufPut valsL cntL (BitVec.ofNat 8 t)).length = cntL + 1 :=
    offBufPut_length _ hv_lo hv_hi
  have ht_bv : (BitVec.ofNat 8 t).toNat = t := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  cases isGe
  · simp only [Bool.false_eq_true, ↓reduceIte] at hcmp ⊢
    exact {
      len_b := hb_len
      piv_eq := hinv.piv_eq
      bounds := ⟨hbnds.1, by omega, by omega, hbnds.2.2.2.1, hbnds.2.2.2.2⟩
      baseL_le := ⟨hbL.1, fun hp => by have := hbL.2 hp; omega⟩
      bufL_len := ⟨by omega, by omega⟩
      bufR_len := hinv.bufR_len
      incL := fun u v hu hv huv hvc => by
        dsimp only [Nat.add_zero] at hu hv hvc ⊢
        rw [offBufPut_getElem_lt _ hv_lo hv_hi (by omega) hu,
            offBufPut_getElem_lt _ hv_lo hv_hi (by omega) hv]
        exact hinv.incL u v (by omega) (by omega) huv hvc
      bndL := fun u hu huc => by
        dsimp only [Nat.add_zero] at hu huc ⊢
        rw [offBufPut_getElem_lt _ hv_lo hv_hi huc hu]
        have hb0 := hinv.bndL u (by omega) huc
        dsimp only [Nat.add_zero] at hb0; omega
      incR := hinv.incR
      bndR := hinv.bndR
      left_bad := fun u hu hi huc => by
        dsimp only [Nat.add_zero] at hu hi huc ⊢
        have heq_u := offBufPut_getElem_lt (BitVec.ofNat 8 t) hv_lo hv_hi huc hu
        simp only [heq_u] at hi ⊢
        exact hinv.left_bad u (by omega) hi huc
      left_good := fun i hi hai hif hnot => by
        by_cases hit : i = origFirst + t
        · subst hit; exact hcmp
        · apply hinv.left_good i hi hai (by omega)
          intro u hu huc
          have hu' : u + 0 < (offBufPut valsL cntL (BitVec.ofNat 8 t)).length := by omega
          have hne := hnot u hu' huc
          dsimp only [Nat.add_zero] at hu hu' hne ⊢
          rw [offBufPut_getElem_lt _ hv_lo hv_hi huc hu'] at hne
          exact hne
      right_bad := hinv.right_bad
      right_good := hinv.right_good
    }
  · simp only [↓reduceIte] at hcmp ⊢
    exact {
      len_b := hb_len
      piv_eq := hinv.piv_eq
      bounds := ⟨hbnds.1, by omega, by omega, hbnds.2.2.2.1, hbnds.2.2.2.2⟩
      baseL_le := ⟨hbL.1, fun _ => by omega⟩
      bufL_len := ⟨by omega, by omega⟩
      bufR_len := hinv.bufR_len
      incL := fun u v hu hv huv hvc => by
        dsimp only [Nat.add_zero] at hu hv ⊢
        by_cases hvc' : v = cntL
        · subst hvc'
          rw [offBufPut_getElem_lt _ hv_lo hv_hi huv hu,
              offBufPut_getElem_self _ hv_lo hv_hi hv, ht_bv]
          have hb0 := hinv.bndL u (by omega) huv
          dsimp only [Nat.add_zero] at hb0; omega
        · have hv_lt : v < cntL := by omega
          rw [offBufPut_getElem_lt _ hv_lo hv_hi (by omega) hu,
              offBufPut_getElem_lt _ hv_lo hv_hi hv_lt hv]
          exact hinv.incL u v (by omega) (by omega) huv hv_lt
      bndL := fun u hu huc => by
        dsimp only [Nat.add_zero] at hu ⊢
        by_cases huc' : u = cntL
        · subst huc'
          rw [offBufPut_getElem_self _ hv_lo hv_hi hu, ht_bv]; omega
        · have hu_lt : u < cntL := by omega
          rw [offBufPut_getElem_lt _ hv_lo hv_hi hu_lt hu]
          have hb0 := hinv.bndL u (by omega) hu_lt
          dsimp only [Nat.add_zero] at hb0; omega
      incR := hinv.incR
      bndR := hinv.bndR
      left_bad := fun u hu hi huc => by
        dsimp only [Nat.add_zero] at hu hi ⊢
        by_cases huc' : u = cntL
        · subst huc'
          have hself := offBufPut_getElem_self (BitVec.ofNat 8 t) hv_lo hv_hi hu
          simp only [hself, ht_bv] at hi ⊢
          exact hcmp
        · have hu_lt : u < cntL := by omega
          have hlt_u := offBufPut_getElem_lt (BitVec.ofNat 8 t) hv_lo hv_hi hu_lt hu
          simp only [hlt_u] at hi ⊢
          exact hinv.left_bad u (by omega) hi hu_lt
      left_good := fun i hi hai hif hnot => by
        by_cases hit : i = origFirst + t
        · exfalso
          have hc' : cntL + 0 < (offBufPut valsL cntL (BitVec.ofNat 8 t)).length := by omega
          have hne := hnot cntL hc' (by omega)
          dsimp only [Nat.add_zero] at hc' hne
          rw [offBufPut_getElem_self _ hv_lo hv_hi hc', ht_bv] at hne
          exact hne hit
        · apply hinv.left_good i hi hai (by omega)
          intro u hu huc
          have hu' : u + 0 < (offBufPut valsL cntL (BitVec.ofNat 8 t)).length := by omega
          have hne := hnot u hu' (by omega)
          dsimp only [Nat.add_zero] at hu hu' hne ⊢
          rw [offBufPut_getElem_lt _ hv_lo hv_hi huc hu'] at hne
          exact hne
      right_bad := hinv.right_bad
      right_good := hinv.right_good
    }

theorem BlockPartInv.step_scan_right {α : Type} {E : QsortElem α} {piv : α} {a b : Nat} {cur : List α}
    {baseL first origLast sL cntL cntR t : Nat} {valsL valsR : List (BitVec 8)}
    (hinv : BlockPartInv E piv a b cur baseL first (origLast - t) origLast sL cntL 0 cntR valsL valsR)
    (ht64 : t < 64) (hcnt_le_t : cntR ≤ t)
    (hcur_ge : first ≤ origLast - t)
    (hv_lo : cntR ≤ valsR.length) (hv_hi : valsR.length ≤ cntR + 1)
    {isLt : Bool}
    (hcmp : if isLt then
        E.le (cur[origLast - t]'(by have := hinv.len_b; have := hinv.bounds; omega)) piv
      else
        E.le piv (cur[origLast - t]'(by have := hinv.len_b; have := hinv.bounds; omega))) :
    BlockPartInv E piv a b cur baseL first (origLast - (t + 1)) origLast
      sL cntL 0 (cntR + if isLt then 1 else 0) valsL (offBufPut valsR cntR (BitVec.ofNat 8 t)) := by
  have hb_len := hinv.len_b
  have hbnds := hinv.bounds
  have hv'_len : (offBufPut valsR cntR (BitVec.ofNat 8 t)).length = cntR + 1 :=
    offBufPut_length _ hv_lo hv_hi
  have ht_bv : (BitVec.ofNat 8 t).toNat = t := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  cases isLt
  · simp only [Bool.false_eq_true, ↓reduceIte] at hcmp ⊢
    exact {
      len_b := hb_len
      piv_eq := hinv.piv_eq
      bounds := ⟨by omega, hbnds.2.1, by omega, by omega, hbnds.2.2.2.2⟩
      baseL_le := hinv.baseL_le
      bufL_len := hinv.bufL_len
      bufR_len := ⟨by omega, by omega⟩
      incL := hinv.incL
      bndL := hinv.bndL
      incR := fun u v hu hv huv hvc => by
        dsimp only [Nat.add_zero] at hu hv hvc ⊢
        rw [offBufPut_getElem_lt _ hv_lo hv_hi (by omega) hu,
            offBufPut_getElem_lt _ hv_lo hv_hi (by omega) hv]
        exact hinv.incR u v (by omega) (by omega) huv hvc
      bndR := fun u hu huc => by
        dsimp only [Nat.add_zero] at hu huc ⊢
        rw [offBufPut_getElem_lt _ hv_lo hv_hi huc hu]
        have hb0 := hinv.bndR u (by omega) huc
        dsimp only [Nat.add_zero] at hb0; omega
      left_bad := hinv.left_bad
      left_good := hinv.left_good
      right_bad := fun u hu hj huc => by
        dsimp only [Nat.add_zero] at hu hj huc ⊢
        have heq_u := offBufPut_getElem_lt (BitVec.ofNat 8 t) hv_lo hv_hi huc hu
        simp only [heq_u] at hj ⊢
        exact hinv.right_bad u (by omega) hj huc
      right_good := fun j hj hlj hjb hnot => by
        by_cases hjt : j = origLast - t
        · subst hjt; exact hcmp
        · apply hinv.right_good j hj (by omega) hjb
          intro u hu huc
          have hu' : u + 0 < (offBufPut valsR cntR (BitVec.ofNat 8 t)).length := by omega
          have hne := hnot u hu' huc
          dsimp only [Nat.add_zero] at hu hu' hne ⊢
          rw [offBufPut_getElem_lt _ hv_lo hv_hi huc hu'] at hne
          exact hne
    }
  · simp only [↓reduceIte] at hcmp ⊢
    exact {
      len_b := hb_len
      piv_eq := hinv.piv_eq
      bounds := ⟨by omega, hbnds.2.1, by omega, by omega, hbnds.2.2.2.2⟩
      baseL_le := hinv.baseL_le
      bufL_len := hinv.bufL_len
      bufR_len := ⟨by omega, by omega⟩
      incL := hinv.incL
      bndL := hinv.bndL
      incR := fun u v hu hv huv hvc => by
        dsimp only [Nat.add_zero] at hu hv ⊢
        by_cases hvc' : v = cntR
        · subst hvc'
          rw [offBufPut_getElem_lt _ hv_lo hv_hi huv hu,
              offBufPut_getElem_self _ hv_lo hv_hi hv, ht_bv]
          have hb0 := hinv.bndR u (by omega) huv
          dsimp only [Nat.add_zero] at hb0; omega
        · have hv_lt : v < cntR := by omega
          rw [offBufPut_getElem_lt _ hv_lo hv_hi (by omega) hu,
              offBufPut_getElem_lt _ hv_lo hv_hi hv_lt hv]
          exact hinv.incR u v (by omega) (by omega) huv hv_lt
      bndR := fun u hu huc => by
        dsimp only [Nat.add_zero] at hu ⊢
        by_cases huc' : u = cntR
        · subst huc'
          rw [offBufPut_getElem_self _ hv_lo hv_hi hu, ht_bv]; omega
        · have hu_lt : u < cntR := by omega
          rw [offBufPut_getElem_lt _ hv_lo hv_hi hu_lt hu]
          have hb0 := hinv.bndR u (by omega) hu_lt
          dsimp only [Nat.add_zero] at hb0; omega
      left_bad := hinv.left_bad
      left_good := hinv.left_good
      right_bad := fun u hu hj huc => by
        dsimp only [Nat.add_zero] at hu hj ⊢
        by_cases huc' : u = cntR
        · subst huc'
          have hself := offBufPut_getElem_self (BitVec.ofNat 8 t) hv_lo hv_hi hu
          simp only [hself, ht_bv] at hj ⊢
          exact hcmp
        · have hu_lt : u < cntR := by omega
          have hlt_u := offBufPut_getElem_lt (BitVec.ofNat 8 t) hv_lo hv_hi hu_lt hu
          simp only [hlt_u] at hj ⊢
          exact hinv.right_bad u (by omega) hj hu_lt
      right_good := fun j hj hlj hjb hnot => by
        by_cases hjt : j = origLast - t
        · exfalso
          have hc' : cntR + 0 < (offBufPut valsR cntR (BitVec.ofNat 8 t)).length := by omega
          have hne := hnot cntR hc' (by omega)
          dsimp only [Nat.add_zero] at hc' hne
          rw [offBufPut_getElem_self _ hv_lo hv_hi hc', ht_bv] at hne
          exact hne hjt
        · apply hinv.right_good j hj (by omega) hjb
          intro u hu huc
          have hu' : u + 0 < (offBufPut valsR cntR (BitVec.ofNat 8 t)).length := by omega
          have hne := hnot u hu' (by omega)
          dsimp only [Nat.add_zero] at hu hu' hne ⊢
          rw [offBufPut_getElem_lt _ hv_lo hv_hi huc hu'] at hne
          exact hne
    }

theorem BlockPartInv.step_swap_pair {α : Type} {E : QsortElem α} {piv : α} {a b : Nat} {cur : List α}
    {baseL first last baseR sL cntL sR cntR : Nat} {valsL valsR : List (BitVec 8)}
    (hinv : BlockPartInv E piv a b cur baseL first last baseR sL (cntL + 1) sR (cntR + 1) valsL valsR) :
    BlockPartInv E piv a b
      (listSwap cur
        (baseR - (valsR[sR]'(by have := hinv.bufR_len; omega)).toNat)
        (baseL + (valsL[sL]'(by have := hinv.bufL_len; omega)).toNat))
      baseL first last baseR (sL + 1) cntL (sR + 1) cntR valsL valsR := by
  have hb_len := hinv.len_b
  have hbnds := hinv.bounds
  have hbL := hinv.baseL_le
  have hbufL := hinv.bufL_len
  have hbufR := hinv.bufR_len
  have hsL0 : 0 + sL = sL := Nat.zero_add sL
  have hsR0 : 0 + sR = sR := Nat.zero_add sR
  let idxL := baseL + (valsL[sL]'(by omega)).toNat
  let idxR := baseR - (valsR[sR]'(by omega)).toNat
  have hidxL_f : idxL < first := by
    have h := hinv.bndL 0 (by omega) (by omega)
    simpa only [hsL0] using h
  have hidxR_b : last < idxR ∧ (valsR[sR]'(by omega)).toNat ≤ baseR := by
    have h := hinv.bndR 0 (by omega) (by omega)
    simpa only [hsR0] using h
  have hidxL_a : a + 1 ≤ idxL := by dsimp only [idxL]; omega
  have hidxR_lt_b : idxR < b := by dsimp only [idxR]; omega
  have hL_lt_R : idxL < idxR := by omega
  have hL_cur : idxL < cur.length := by omega
  have hR_cur : idxR < cur.length := by omega
  have hbadL0 : E.le piv (cur[idxL]'hL_cur) := by
    have h := hinv.left_bad 0 (by omega) (by simp only [hsL0]; exact hL_cur) (by omega)
    simpa only [hsL0] using h
  have hbadR0 : E.le (cur[idxR]'hR_cur) piv := by
    have h := hinv.right_bad 0 (by omega) (by simp only [hsR0]; exact hR_cur) (by omega)
    simpa only [hsR0] using h
  exact {
    len_b := by simp [hb_len]
    piv_eq := fun ha => by
      have ha0 : a < cur.length := by simp at ha; exact ha
      rw [listSwap_getElem cur hR_cur hL_cur ha0]
      have haL : a ≠ idxL := by omega
      have haR : a ≠ idxR := by omega
      simp [haL, haR, hinv.piv_eq ha0]
    bounds := hbnds
    baseL_le := ⟨hbL.1, fun _ => hbL.2 (by omega)⟩
    bufL_len := ⟨by omega, hbufL.2⟩
    bufR_len := ⟨by omega, hbufR.2⟩
    incL := fun u v hu hv huv hvc => by
      have h := hinv.incL (u + 1) (v + 1) (by omega) (by omega) (by omega) (by omega)
      simpa only [Nat.add_assoc, Nat.add_comm 1 sL] using h
    bndL := fun u hu huc => by
      have h := hinv.bndL (u + 1) (by omega) (by omega)
      simpa only [Nat.add_assoc, Nat.add_comm 1 sL] using h
    incR := fun u v hu hv huv hvc => by
      have h := hinv.incR (u + 1) (v + 1) (by omega) (by omega) (by omega) (by omega)
      simpa only [Nat.add_assoc, Nat.add_comm 1 sR] using h
    bndR := fun u hu huc => by
      have h := hinv.bndR (u + 1) (by omega) (by omega)
      simpa only [Nat.add_assoc, Nat.add_comm 1 sR] using h
    left_bad := fun u hu hi huc => by
      have hu1 : (u + 1) + sL < valsL.length := by omega
      have hsu : u + (sL + 1) = (u + 1) + sL := by omega
      have hinc := hinv.incL 0 (u + 1) (by omega) hu1 (by omega) (by omega)
      simp only [hsL0] at hinc
      let iu := baseL + (valsL[u + (sL + 1)]'hu).toNat
      have hiu_gt : idxL < iu := by
        dsimp only [idxL, iu]; simp only [hsu]; omega
      have hiu_f : iu < first := by
        dsimp only [iu]; simp only [hsu]; exact hinv.bndL (u + 1) hu1 (by omega)
      have hiu_cur : iu < cur.length := by simp at hi; exact hi
      rw [listSwap_getElem cur hR_cur hL_cur hiu_cur]
      have hne1 : iu ≠ idxL := by omega
      have hne2 : iu ≠ idxR := by omega
      simp only [hne1, hne2, ↓reduceIte]
      dsimp only [iu]; simp only [hsu]
      exact hinv.left_bad (u + 1) hu1 (by simp only [← hsu]; exact hiu_cur) (by omega)
    left_good := fun i hi hai hif hnot => by
      have hi0 : i < cur.length := by simp at hi; exact hi
      rw [listSwap_getElem cur hR_cur hL_cur hi0]
      have hiR : i ≠ idxR := by omega
      by_cases hiL : i = idxL
      · simp only [hiL, ↓reduceIte]; exact hbadR0
      · simp only [hiL, hiR, ↓reduceIte]
        apply hinv.left_good i hi0 hai hif
        intro u hu huc
        cases u with
        | zero => simpa only [hsL0] using hiL
        | succ u' =>
          have hsu : u' + (sL + 1) = (u' + 1) + sL := by omega
          simpa only [← hsu] using hnot u' (by omega) (by omega)
    right_bad := fun u hu hj huc => by
      have hu1 : (u + 1) + sR < valsR.length := by omega
      have hsu : u + (sR + 1) = (u + 1) + sR := by omega
      have hinc := hinv.incR 0 (u + 1) (by omega) hu1 (by omega) (by omega)
      simp only [hsR0] at hinc
      have hbnd_u := hinv.bndR (u + 1) hu1 (by omega)
      let ju := baseR - (valsR[u + (sR + 1)]'hu).toNat
      have hju_lt : ju < idxR := by
        dsimp only [idxR, ju]; simp only [hsu]; omega
      have hju_gt : last < ju := by
        dsimp only [ju]; simp only [hsu]; exact hbnd_u.1
      have hju_cur : ju < cur.length := by simp at hj; exact hj
      rw [listSwap_getElem cur hR_cur hL_cur hju_cur]
      have hne1 : ju ≠ idxL := by omega
      have hne2 : ju ≠ idxR := by omega
      simp only [hne1, hne2, ↓reduceIte]
      dsimp only [ju]; simp only [hsu]
      exact hinv.right_bad (u + 1) hu1 (by simp only [← hsu]; exact hju_cur) (by omega)
    right_good := fun j hj hlj hjb hnot => by
      have hj0 : j < cur.length := by simp at hj; exact hj
      rw [listSwap_getElem cur hR_cur hL_cur hj0]
      by_cases hjR : j = idxR
      · have hjL_ne : idxR ≠ idxL := by omega
        simp only [hjR, hjL_ne, ↓reduceIte]; exact hbadL0
      · have hjL : j ≠ idxL := by omega
        simp only [hjL, hjR, ↓reduceIte]
        apply hinv.right_good j hj0 hlj hjb
        intro u hu huc
        cases u with
        | zero => simpa only [hsR0] using hjR
        | succ u' =>
          have hsu : u' + (sR + 1) = (u' + 1) + sR := by omega
          simpa only [← hsu] using hnot u' (by omega) (by omega)
  }

theorem BlockPartInv.step_clean_left {α : Type} {E : QsortElem α} {piv : α} {a b : Nat} {cur : List α}
    {baseL last baseR sL k : Nat} {valsL valsR : List (BitVec 8)}
    (hinv : BlockPartInv E piv a b cur baseL (last + 1) last baseR sL (k + 1) 0 0 valsL valsR) :
    BlockPartInv E piv a b
      (listSwap cur last (baseL + (valsL[k + sL]'(by have := hinv.bufL_len; omega)).toNat))
      baseL last (last - 1) baseR sL k 0 0 valsL valsR := by
  have hb_len := hinv.len_b
  have hbnds := hinv.bounds
  have hbL := hinv.baseL_le
  have hbufL := hinv.bufL_len
  let idxL := baseL + (valsL[k + sL]'(by omega)).toNat
  have hidxL_le : idxL ≤ last := by
    have := hinv.bndL k (by omega) (by omega); dsimp only [idxL]; omega
  have hbaseL_le_last : baseL ≤ last := by dsimp only [idxL] at hidxL_le; omega
  have ha1_last : a + 1 ≤ last := by omega
  have hlast_cur : last < cur.length := by omega
  have hidxL_cur : idxL < cur.length := by omega
  have hbad_k : E.le piv (cur[idxL]'hidxL_cur) :=
    hinv.left_bad k (by omega) hidxL_cur (by omega)
  have hu_lt_idxL : ∀ u (hu : u + sL < valsL.length), u < k →
      baseL + (valsL[u + sL]'hu).toNat < idxL := by
    intro u hu huk
    have hinc := hinv.incL u k hu (by omega) huk (by omega)
    dsimp only [idxL]; omega
  exact {
    len_b := by simp [hb_len]
    piv_eq := fun ha => by
      have ha0 : a < cur.length := by simp at ha; exact ha
      rw [listSwap_getElem cur hlast_cur hidxL_cur ha0]
      have ha1 : a ≠ idxL := by dsimp only [idxL]; omega
      have ha2 : a ≠ last := by omega
      simp [ha1, ha2, hinv.piv_eq ha0]
    bounds := ⟨by omega, ha1_last, by omega, by omega, hbnds.2.2.2.2⟩
    baseL_le := ⟨hbL.1, fun _ => hbaseL_le_last⟩
    bufL_len := ⟨by omega, hbufL.2⟩
    bufR_len := hinv.bufR_len
    incL := fun u v hu hv huv hvk => hinv.incL u v hu hv huv (by omega)
    bndL := fun u hu huk => Nat.lt_of_lt_of_le (hu_lt_idxL u hu huk) hidxL_le
    incR := hinv.incR
    bndR := fun _ _ h => nomatch h
    left_bad := fun u hu hi huk => by
      have hlt := hu_lt_idxL u hu huk
      have hi0 : baseL + (valsL[u + sL]'hu).toNat < cur.length := by simp at hi; exact hi
      rw [listSwap_getElem cur hlast_cur hidxL_cur hi0]
      have hne1 : baseL + (valsL[u + sL]'hu).toNat ≠ idxL := by omega
      have hne2 : baseL + (valsL[u + sL]'hu).toNat ≠ last := by omega
      simp only [hne1, hne2, ↓reduceIte]
      exact hinv.left_bad u hu hi0 (by omega)
    left_good := fun i hi hai hil hnot => by
      have hi0 : i < cur.length := by simp at hi; exact hi
      rw [listSwap_getElem cur hlast_cur hidxL_cur hi0]
      have hi_ne_last : i ≠ last := by omega
      by_cases hi_eq : i = idxL
      · simp only [hi_eq, ↓reduceIte]
        have hlast_ne_idxL : last ≠ idxL := by omega
        apply hinv.left_good last hlast_cur ha1_last (by omega)
        intro u hu huk1
        by_cases huk : u = k
        · subst huk; exact hlast_ne_idxL
        · have := hu_lt_idxL u hu (by omega); omega
      · simp only [hi_eq, hi_ne_last, ↓reduceIte]
        apply hinv.left_good i hi0 hai (by omega)
        intro u hu huk1
        by_cases huk : u = k
        · subst huk; exact hi_eq
        · exact hnot u hu (by omega)
    right_bad := fun _ _ _ h => nomatch h
    right_good := fun j hj hlj hjb _ => by
      have hj0 : j < cur.length := by simp at hj; exact hj
      rw [listSwap_getElem cur hlast_cur hidxL_cur hj0]
      by_cases hj_last : j = last
      · rcases hj_last with rfl
        by_cases heq_li : j = idxL
        · simp only [heq_li, ↓reduceIte] at hbad_k ⊢; exact hbad_k
        · simp only [heq_li, ↓reduceIte]; exact hbad_k
      · have hj_gt : last < j := by omega
        have hne1 : j ≠ idxL := by omega
        simp only [hne1, hj_last, ↓reduceIte]
        exact hinv.right_good j hj0 hj_gt hjb (fun _ _ h => nomatch h)
  }

theorem BlockPartInv.step_clean_right {α : Type} {E : QsortElem α} {piv : α} {a b : Nat} {cur : List α}
    {baseL first baseR sR k : Nat} {valsL valsR : List (BitVec 8)}
    (hinv : BlockPartInv E piv a b cur baseL first (first - 1) baseR 0 0 sR (k + 1) valsL valsR) :
    BlockPartInv E piv a b
      (listSwap cur first (baseR - (valsR[k + sR]'(by have := hinv.bufR_len; omega)).toNat))
      baseL (first + 1) first baseR 0 0 sR k valsL valsR := by
  have hb_len := hinv.len_b
  have hbnds := hinv.bounds
  have hbL := hinv.baseL_le
  have hbufR := hinv.bufR_len
  let idxR := baseR - (valsR[k + sR]'(by omega)).toNat
  have hbnd_k := hinv.bndR k (by omega) (by omega)
  have hfirst_le : first ≤ idxR := by dsimp only [idxR]; omega
  have hidxR_lt_b : idxR < b := by dsimp only [idxR]; omega
  have hfirst_lt_b : first < b := by omega
  have hfirst_cur : first < cur.length := by omega
  have hidxR_cur : idxR < cur.length := by omega
  have hbad_k : E.le (cur[idxR]'hidxR_cur) piv :=
    hinv.right_bad k (by omega) hidxR_cur (by omega)
  have hu_gt_idxR : ∀ u (hu : u + sR < valsR.length), u < k →
      idxR < baseR - (valsR[u + sR]'hu).toNat := by
    intro u hu huk
    have hinc := hinv.incR u k hu (by omega) huk (by omega)
    dsimp only [idxR]; omega
  exact {
    len_b := by simp [hb_len]
    piv_eq := fun ha => by
      have ha0 : a < cur.length := by simp at ha; exact ha
      rw [listSwap_getElem cur hfirst_cur hidxR_cur ha0]
      have ha1 : a ≠ idxR := by omega
      have ha2 : a ≠ first := by omega
      simp [ha1, ha2, hinv.piv_eq ha0]
    bounds := ⟨by omega, by omega, by omega, hfirst_lt_b, hbnds.2.2.2.2⟩
    baseL_le := ⟨hbL.1, fun h => nomatch h⟩
    bufL_len := hinv.bufL_len
    bufR_len := ⟨by omega, hbufR.2⟩
    incL := hinv.incL
    bndL := fun _ _ h => nomatch h
    incR := fun u v hu hv huv hvk => hinv.incR u v hu hv huv (by omega)
    bndR := fun u hu huk => ⟨Nat.lt_of_le_of_lt hfirst_le (hu_gt_idxR u hu huk), (hinv.bndR u hu (by omega)).2⟩
    left_bad := fun _ _ _ h => nomatch h
    left_good := fun i hi hai hif _ => by
      have hi0 : i < cur.length := by simp at hi; exact hi
      rw [listSwap_getElem cur hfirst_cur hidxR_cur hi0]
      by_cases hi_f : i = first
      · rcases hi_f with rfl
        by_cases heq_fi : i = idxR
        · simp only [heq_fi, ↓reduceIte] at hbad_k ⊢; exact hbad_k
        · simp only [heq_fi, ↓reduceIte]; exact hbad_k
      · have hi_lt : i < first := by omega
        have hne1 : i ≠ idxR := by omega
        simp only [hne1, hi_f, ↓reduceIte]
        exact hinv.left_good i hi0 hai hi_lt (fun _ _ h => nomatch h)
    right_bad := fun u hu hj huk => by
      have hgt := hu_gt_idxR u hu huk
      have hj0 : baseR - (valsR[u + sR]'hu).toNat < cur.length := by simp at hj; exact hj
      rw [listSwap_getElem cur hfirst_cur hidxR_cur hj0]
      have hne1 : baseR - (valsR[u + sR]'hu).toNat ≠ idxR := by omega
      have hne2 : baseR - (valsR[u + sR]'hu).toNat ≠ first := by omega
      simp only [hne1, hne2, ↓reduceIte]
      exact hinv.right_bad u hu hj0 (by omega)
    right_good := fun j hj hfj hjb hnot => by
      have hj0 : j < cur.length := by simp at hj; exact hj
      rw [listSwap_getElem cur hfirst_cur hidxR_cur hj0]
      have hj_ne_f : j ≠ first := by omega
      by_cases hj_eq : j = idxR
      · simp only [hj_eq, ↓reduceIte]
        have hf_ne_idxR : first ≠ idxR := by omega
        apply hinv.right_good first hfirst_cur (by omega) hfirst_lt_b
        intro u hu huk1
        by_cases huk : u = k
        · subst huk; exact hf_ne_idxR
        · have := hu_gt_idxR u hu (by omega); omega
      · simp only [hj_eq, hj_ne_f, ↓reduceIte]
        apply hinv.right_good j hj0 (by omega) hjb
        intro u hu huk1
        by_cases huk : u = k
        · subst huk; exact hj_eq
        · exact hnot u hu (by omega)
  }

/-! ## 3. Fallback Binary Max-Heap & Extract-Max Invariants -/

/-- Max-heap ordering on indices `[lo, hi)` within a `0`-based binary heap rooted at `a`. -/
@[expose] def MaxHeapFrom {α : Type} (E : QsortElem α) (cur : List α) (a lo hi : Nat) : Prop :=
  ∀ p ch (hp : p < cur.length) (hch : ch < cur.length),
    lo ≤ p → p < ch → ch < hi →
    (ch = a + 2 * (p - a) + 1 ∨ ch = a + 2 * (p - a) + 2) →
    E.le (cur[ch]'hch) (cur[p]'hp)

/-- Sift-down invariant with active `hole ∈ [lo, hi)` inside a `0`-based heap rooted at `a`. -/
structure HeapHoleInv {α : Type} (E : QsortElem α) (cur : List α) (a lo hi hole : Nat) : Prop where
  edges_ok : ∀ p ch (hp : p < cur.length) (hch : ch < cur.length),
    lo ≤ p → p ≠ hole → p < ch → ch < hi →
    (ch = a + 2 * (p - a) + 1 ∨ ch = a + 2 * (p - a) + 2) →
    E.le (cur[ch]'hch) (cur[p]'hp)
  grand_ok : ∀ p ch (hp : p < cur.length) (hch : ch < cur.length),
    lo ≤ p → (hole = a + 2 * (p - a) + 1 ∨ hole = a + 2 * (p - a) + 2) →
    ch < hi → (ch = a + 2 * (hole - a) + 1 ∨ ch = a + 2 * (hole - a) + 2) →
    E.le (cur[ch]'hch) (cur[p]'hp)

theorem maxHeapFrom_high {α : Type} {E : QsortElem α} (cur : List α) {a lo hi : Nat}
    (h : hi ≤ a + 2 * (lo - a) + 1) : MaxHeapFrom E cur a lo hi := by
  intro p ch _ _ _ _ _ _; omega

theorem HeapHoleInv.of_root {α : Type} {E : QsortElem α} {cur : List α} {a lo hi : Nat}
    (_hal : a ≤ lo) (hmh : MaxHeapFrom E cur a (lo + 1) hi) :
    HeapHoleInv E cur a lo hi lo where
  edges_ok p ch hp hch hlo hne hpch hch_hi hrel :=
    hmh p ch hp hch (by omega) hpch hch_hi hrel
  grand_ok _ _ _ _ _ _ _ _ := by omega

theorem HeapHoleInv_nonvacuous {α : Type} (E : QsortElem α) :
    ∃ cur a lo hi hole, HeapHoleInv E cur a lo hi hole :=
  ⟨[], 0, 0, 0, 0, HeapHoleInv.of_root (Nat.le_refl 0) (maxHeapFrom_high [] (by omega))⟩

theorem HeapHoleInv.finish_leaf {α : Type} {E : QsortElem α} {cur : List α} {a lo hi hole : Nat}
    (hleaf : hi ≤ a + 2 * (hole - a) + 1) (hinv : HeapHoleInv E cur a lo hi hole) :
    MaxHeapFrom E cur a lo hi := by
  intro p ch hp hch hlo hpch hch_hi hrel
  by_cases hph : p = hole
  · subst hph; omega
  · exact hinv.edges_ok p ch hp hch hlo hph hpch hch_hi hrel

theorem HeapHoleInv.finish_dom {α : Type} {E : QsortElem α} {cur : List α} {a lo hi hole c : Nat}
    (hc_lt : c < cur.length) (hhole_lt : hole < cur.length)
    (hdom_c : ∀ ch (hch : ch < cur.length), ch < hi →
      (ch = a + 2 * (hole - a) + 1 ∨ ch = a + 2 * (hole - a) + 2) →
      E.le (cur[ch]'hch) (cur[c]'hc_lt))
    (hle : E.le (cur[c]'hc_lt) (cur[hole]'hhole_lt))
    (hinv : HeapHoleInv E cur a lo hi hole) :
    MaxHeapFrom E cur a lo hi := by
  intro p ch hp hch hlo hpch hch_hi hrel
  by_cases hph : p = hole
  · subst hph
    exact E.le_trans' (hdom_c ch hch hch_hi hrel) hle
  · exact hinv.edges_ok p ch hp hch hlo hph hpch hch_hi hrel

theorem HeapHoleInv.step_swap {α : Type} {E : QsortElem α} {cur : List α} {a lo hi hole c : Nat}
    (_hal : a ≤ lo) (_hlh : lo ≤ hole) (hc_hi : c < hi) (hhi : hi ≤ cur.length)
    (hc_child : c = a + 2 * (hole - a) + 1 ∨ c = a + 2 * (hole - a) + 2)
    (hdom_c : ∀ ch (hch : ch < cur.length), ch < hi →
      (ch = a + 2 * (hole - a) + 1 ∨ ch = a + 2 * (hole - a) + 2) →
      E.le (cur[ch]'hch) (cur[c]'(by omega)))
    (hle : E.le (cur[hole]'(by omega)) (cur[c]'(by omega)))
    (hinv : HeapHoleInv E cur a lo hi hole) :
    HeapHoleInv E (listSwap cur hole c) a lo hi c where
  edges_ok p ch hp' hch' hlo hpc hpch hch_hi hrel := by
    have hhole_w : hole < cur.length := by omega
    have hc_w : c < cur.length := by omega
    have hp : p < cur.length := by simpa using hp'
    have hch : ch < cur.length := by simpa using hch'
    rw [listSwap_getElem cur hhole_w hc_w hch, listSwap_getElem cur hhole_w hc_w hp]
    by_cases hph : p = hole
    · subst hph
      simp only [show p ≠ c by omega, ↓reduceIte]
      by_cases hch_c : ch = c
      · subst hch_c; simp only [↓reduceIte]; exact hle
      · simp only [hch_c, show ch ≠ p by omega, ↓reduceIte]
        exact hdom_c ch hch hch_hi hrel
    · simp only [hpc, hph, ↓reduceIte]
      have hch_ne_c : ch ≠ c := by omega
      simp only [hch_ne_c, ↓reduceIte]
      by_cases hch_h : ch = hole
      · subst hch_h; simp only [↓reduceIte]
        exact hinv.grand_ok p c hp hc_w hlo hrel hc_hi hc_child
      · simp only [hch_h, ↓reduceIte]
        exact hinv.edges_ok p ch hp hch hlo hph hpch hch_hi hrel
  grand_ok p ch hp' hch' _ hp_rel hch_hi hgc_rel := by
    have hp_eq : p = hole := by omega
    subst hp_eq
    have hhole_w : p < cur.length := by omega
    have hc_w : c < cur.length := by omega
    have hch : ch < cur.length := by simpa using hch'
    rw [listSwap_getElem cur hhole_w hc_w hch, listSwap_getElem cur hhole_w hc_w hhole_w]
    simp only [show ch ≠ c by omega, show ch ≠ p by omega, show p ≠ c by omega, ↓reduceIte]
    exact hinv.edges_ok c ch hc_w hch (by omega) (by omega) (by omega) hch_hi hgc_rel

theorem maxHeapFrom_root_max {α : Type} {E : QsortElem α} {cur : List α} {a hi : Nat}
    (_ha_hi : a < hi) (hhi : hi ≤ cur.length) (hmh : MaxHeapFrom E cur a a hi) :
    ∀ k (hk : k < cur.length), a ≤ k → k < hi →
      E.le (cur[k]'hk) (cur[a]'(by omega)) := by
  intro k
  suffices h : ∀ d, ∀ k (hk : k < cur.length), k - a = d → a ≤ k → k < hi →
      E.le (cur[k]'hk) (cur[a]'(by omega)) from
    fun hk hak hkhi => h (k - a) k hk rfl hak hkhi
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro k hk hkd hak hkhi
    by_cases hka : k = a
    · subst hka; exact E.le_refl _
    · let p := a + (k - a - 1) / 2
      have hp_lo : a ≤ p := Nat.le_add_right _ _
      have hp_lt_k : p < k := by omega
      have hrel : k = a + 2 * (p - a) + 1 ∨ k = a + 2 * (p - a) + 2 := by omega
      have hp_w : p < cur.length := by omega
      have hstep := hmh p k hp_w hk hp_lo hp_lt_k hkhi hrel
      have hroot := ih (p - a) (by omega) p hp_w rfl hp_lo (by omega)
      exact E.le_trans' hstep hroot

theorem extract_max_step {α : Type} {E : QsortElem α} {cur : List α} {a hi b : Nat}
    (ha_hi : a < hi) (_hhi_b : hi ≤ b) (hb_len : b ≤ cur.length)
    (hmh : MaxHeapFrom E cur a a hi)
    (hsr : SortedRange E cur hi b)
    (hpart : ∀ u v (hu : u < cur.length) (hv : v < cur.length),
      a ≤ u → u < hi → hi ≤ v → v < b →
      E.le (cur[u]'hu) (cur[v]'hv)) :
    let cur1 := listSwap cur (hi - 1) a
    SortedRange E cur1 (hi - 1) b ∧
    (∀ u v (hu : u < cur1.length) (hv : v < cur1.length),
      a ≤ u → u < hi - 1 → hi - 1 ≤ v → v < b →
      E.le (cur1[u]'hu) (cur1[v]'hv)) ∧
    (a < hi - 1 → HeapHoleInv E cur1 a a (hi - 1) a) := by
  have hmax := maxHeapFrom_root_max ha_hi (by omega) hmh
  have ha_w : a < cur.length := by omega
  have hm1_w : hi - 1 < cur.length := by omega
  dsimp only []
  refine ⟨?_, ?_, ?_⟩
  · intro u v hu' hv' hlo huv hvb
    have hu : u < cur.length := by simpa using hu'
    have hv : v < cur.length := by simpa using hv'
    rw [listSwap_getElem cur hm1_w ha_w hu, listSwap_getElem cur hm1_w ha_w hv]
    simp only [show v ≠ a by omega, show v ≠ hi - 1 by omega, ↓reduceIte]
    by_cases hu_m1 : u = hi - 1
    · subst hu_m1
      by_cases ha_eq : hi - 1 = a
      · simp only [ha_eq, ↓reduceIte]
        exact hpart a v ha_w hv (Nat.le_refl _) ha_hi (by omega) hvb
      · simp only [ha_eq, ↓reduceIte]
        exact hpart a v ha_w hv (Nat.le_refl _) ha_hi (by omega) hvb
    · simp only [hu_m1, show u ≠ a by omega, ↓reduceIte]
      exact hsr u v hu hv (by omega) huv hvb
  · intro u v hu' hv' hau huh hv_lo hvb
    have hu : u < cur.length := by simpa using hu'
    have hv : v < cur.length := by simpa using hv'
    rw [listSwap_getElem cur hm1_w ha_w hu, listSwap_getElem cur hm1_w ha_w hv]
    have hu_ne_m1 : u ≠ hi - 1 := by omega
    simp only [hu_ne_m1, ↓reduceIte]
    by_cases hv_m1 : v = hi - 1
    · subst hv_m1
      simp only [show ¬ (hi - 1 = a) by omega, ↓reduceIte]
      by_cases hua : u = a
      · subst hua; simp only [↓reduceIte]
        exact hmax (hi - 1) hm1_w (by omega) (by omega)
      · simp only [hua, ↓reduceIte]
        exact hmax u hu hau (by omega)
    · simp only [hv_m1, show v ≠ a by omega, ↓reduceIte]
      by_cases hua : u = a
      · subst hua; simp only [↓reduceIte]
        exact hpart (hi - 1) v hm1_w hv (by omega) (by omega) (by omega) hvb
      · simp only [hua, ↓reduceIte]
        exact hpart u v hu hv hau (by omega) (by omega) hvb
  · intro _
    refine ⟨?_, fun _ _ _ _ _ _ _ _ => by omega⟩
    intro p ch hp' hch' hlo hne hpch hch_hi hrel
    have hp : p < cur.length := by simpa using hp'
    have hch : ch < cur.length := by simpa using hch'
    rw [listSwap_getElem cur hm1_w ha_w hch, listSwap_getElem cur hm1_w ha_w hp]
    simp only [hne, show p ≠ hi - 1 by omega, show ch ≠ a by omega,
      show ch ≠ hi - 1 by omega, ↓reduceIte]
    exact hmh p ch hp hch hlo hpch (by omega) hrel

end

end VerifiedLibraries.Musl.Pure
