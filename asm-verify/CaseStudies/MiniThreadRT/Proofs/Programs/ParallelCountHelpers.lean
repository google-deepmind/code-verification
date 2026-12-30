/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Lib.Ghost
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import ProofLib.Arm64.Concurrent.Lib.AtomicBitset
public import ProofLib.Arm64.Concurrent.Lib.FutexBarrier
public import CaseStudies.MiniThreadRT.Proofs.Pure.Models
public import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
public import CaseStudies.MiniThreadRT.Proofs.Programs.ParallelCountMemSteps
import Iris.BI.DerivedLaws
import ProofLib.Core.BV.FlagsCore
import ProofLib.Arm64.Concurrent.Lib.Ipm

/-!
# Helpers for `parallel_count` Whole-Binary Concurrency Proof

Provides three modular building blocks used by `ParallelCount.lean` (all parametric over the
sealed `MiniThreadRTIface` interface with zero dependency on runtime internals):
1. Pure partition and boolean-mask sum algebra linking worker chunks to `countLines` and `sumBytes`.
2. Parametric atomic-sum ghost protocol (`ParAtomInv` over `rt.AtomicI64`) and mutex + timeless
   `ParDoneBoxInv` ghost reclamation protocol (over `rt.Mutex`, using `GhostVarUR Nat`,
   `AuthSetUR Nat`, `ExclTokUR`, `AuthNatUR`).
3. Placement-generic specification `count_chunk_spec` for `count_chunk` (15 insns, arbitrary `dq`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000
local stepindex Nat

open AsmCore AsmCore.Process Arm64 Arm64.Process
open AtomSep.MtIris
open AtomSep (MachineRegs)
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT.Proofs.Pure
open CaseStudies.MiniThreadRT.Proofs.Runtime
open Iris Iris.BI

namespace CaseStudies.MiniThreadRT.Proofs.Programs.ParallelCountHelpers

/-! ## 1. Pure Partition & Boolean-Mask Sum Algebra -/

section PureAlgebra

@[expose] public def chunkStart (len workers w : Nat) : Nat := (w * len) / workers
@[expose] public def chunkEnd (len workers w : Nat) : Nat := ((w + 1) * len) / workers
@[expose] public def chunkLen (len workers w : Nat) : Nat := chunkEnd len workers w - chunkStart len workers w
@[expose] public def chunkSlice (bs : List (BitVec 8)) (workers w : Nat) : List (BitVec 8) :=
  (bs.drop (chunkStart bs.length workers w)).take (chunkLen bs.length workers w)

public theorem chunkStart_le_end (len workers w : Nat) :
    chunkStart len workers w ≤ chunkEnd len workers w :=
  Nat.div_le_div_right (Nat.mul_le_mul_right len (Nat.le_succ w))

public theorem chunkEnd_le_len {len workers w : Nat} (hw : w < workers) :
    chunkEnd len workers w ≤ len := by
  have hpos : 0 < workers := by omega
  have h1 : (w + 1) * len ≤ workers * len := Nat.mul_le_mul_right len (by omega)
  exact Nat.le_trans (Nat.div_le_div_right h1) (by rw [Nat.mul_div_cancel_left len hpos])

public theorem chunkSlice_length (bs : List (BitVec 8)) {workers w : Nat} (hw : w < workers) :
    (chunkSlice bs workers w).length = chunkLen bs.length workers w := by
  have h1 := chunkStart_le_end bs.length workers w
  have h2 := chunkEnd_le_len (len := bs.length) hw
  simp only [chunkSlice, chunkLen, List.length_take, List.length_drop]; omega

@[expose] public def sumFinNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + sumFinNat n (fun i => f i.succ)

@[expose] public def sumFinBv : (n : Nat) → (Fin n → BitVec 64) → BitVec 64
  | 0, _ => 0#64
  | n + 1, f => f 0 + sumFinBv n (fun i => f i.succ)

public theorem sumFinBv_zero (n : Nat) : sumFinBv n (fun _ => 0#64) = 0#64 := by
  induction n with | zero => rfl | succ k ih => simp [sumFinBv, ih]

public theorem sumFinNat_zero (n : Nat) : sumFinNat n (fun _ => 0) = 0 := by
  induction n with | zero => rfl | succ k ih => simp [sumFinNat, ih]

public theorem sumFinNat_ones (n : Nat) : sumFinNat n (fun _ => 1) = n := by
  induction n with | zero => rfl | succ k ih => simp [sumFinNat, ih]; omega

public theorem sumFinBv_update_add {n : Nat} (f : Fin n → BitVec 64) (i : Fin n) (d : BitVec 64) :
    sumFinBv n (fun j => if j = i then f j + d else f j) = sumFinBv n f + d := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      have htail : (fun j : Fin k => if j.succ = (0 : Fin (k + 1)) then f j.succ + d else f j.succ) =
          (fun j : Fin k => f j.succ) := funext fun j => by simp [Fin.succ_ne_zero]
      simp only [sumFinBv, ↓reduceIte, htail]; bv_omega
    | succ i' =>
      have h0 : (0 : Fin (k + 1)) ≠ i'.succ := (Fin.succ_ne_zero i').symm
      have htail : (fun j : Fin k => if j.succ = i'.succ then f j.succ + d else f j.succ) =
          (fun j : Fin k => if j = i' then f j.succ + d else f j.succ) :=
        funext fun j => by by_cases h : j = i' <;> simp [h]
      simp only [sumFinBv, h0, ↓reduceIte, htail, ih (fun j => f j.succ) i']; bv_omega

public theorem sumFinNat_update_add {n : Nat} (f : Fin n → Nat) (i : Fin n) (d : Nat) :
    sumFinNat n (fun j => if j = i then f j + d else f j) = sumFinNat n f + d := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      have htail : (fun j : Fin k => if j.succ = (0 : Fin (k + 1)) then f j.succ + d else f j.succ) =
          (fun j : Fin k => f j.succ) := funext fun j => by simp [Fin.succ_ne_zero]
      simp only [sumFinNat, ↓reduceIte, htail]; omega
    | succ i' =>
      have h0 : (0 : Fin (k + 1)) ≠ i'.succ := (Fin.succ_ne_zero i').symm
      have htail : (fun j : Fin k => if j.succ = i'.succ then f j.succ + d else f j.succ) =
          (fun j : Fin k => if j = i' then f j.succ + d else f j.succ) :=
        funext fun j => by by_cases h : j = i' <;> simp [h]
      simp only [sumFinNat, h0, ↓reduceIte, htail, ih (fun j => f j.succ) i']; omega

private theorem foldl_range_shift_bv (g : Nat → BitVec 64) (base n : Nat) :
    ((List.range n).map (· + base)).foldl (fun acc w => acc + g w) 0#64 =
      sumFinBv n (fun i => g (i.val + base)) := by
  induction n generalizing base with
  | zero => simp [sumFinBv]
  | succ k ih =>
    have hrange : (List.range (k + 1)).map (· + base) =
        base :: (List.range k).map (· + (base + 1)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.zero_add]
      congr 1; apply List.map_congr_left; intro x _; simp only [Function.comp]; omega
    have hshift : ∀ (acc : BitVec 64) (xs : List Nat),
        xs.foldl (fun a w => a + g w) acc = acc + xs.foldl (fun a w => a + g w) 0#64 := by
      intro acc xs; induction xs generalizing acc with
      | nil => simp
      | cons x xs ihs => simp only [List.foldl_cons, BitVec.zero_add]; rw [ihs (acc + g x), ihs (g x), BitVec.add_assoc]
    rw [hrange, List.foldl_cons, BitVec.zero_add, hshift, ih (base + 1)]
    simp only [sumFinBv, Fin.val_zero, Nat.zero_add, Fin.val_succ]
    congr 1
    have hfn : (fun i : Fin k => g (i.val + (base + 1))) = (fun i : Fin k => g (i.val + 1 + base)) :=
      funext fun i => congrArg g (by omega)
    rw [hfn]

private theorem foldl_range_shift_nat (g : Nat → Nat) (base n : Nat) :
    ((List.range n).map (· + base)).foldl (fun acc w => acc + g w) 0 =
      sumFinNat n (fun i => g (i.val + base)) := by
  induction n generalizing base with
  | zero => simp [sumFinNat]
  | succ k ih =>
    have hrange : (List.range (k + 1)).map (· + base) =
        base :: (List.range k).map (· + (base + 1)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.zero_add]
      congr 1; apply List.map_congr_left; intro x _; simp only [Function.comp]; omega
    have hshift : ∀ (acc : Nat) (xs : List Nat),
        xs.foldl (fun a w => a + g w) acc = acc + xs.foldl (fun a w => a + g w) 0 := by
      intro acc xs; induction xs generalizing acc with
      | nil => simp
      | cons x xs ihs => simp only [List.foldl_cons, Nat.zero_add]; rw [ihs (acc + g x), ihs (g x), Nat.add_assoc]
    rw [hrange, List.foldl_cons, Nat.zero_add, hshift, ih (base + 1)]
    simp only [sumFinNat, Fin.val_zero, Nat.zero_add, Fin.val_succ]
    congr 1
    have hfn : (fun i : Fin k => g (i.val + (base + 1))) = (fun i : Fin k => g (i.val + 1 + base)) :=
      funext fun i => congrArg g (by omega)
    rw [hfn]

private theorem countLines_flatten (chunks : List (List (BitVec 8))) :
    countLines chunks.flatten = chunks.foldl (fun acc c => acc + countLines c) 0#64 := by
  suffices h : ∀ acc, acc + countLines chunks.flatten = chunks.foldl (fun a c => a + countLines c) acc by
    simpa using h 0#64
  induction chunks with
  | nil => intro acc; simp [countLines]
  | cons c cs ih => intro acc; simp only [List.flatten_cons, List.foldl_cons, countLines_append, ← ih]; bv_omega

private theorem sumBytes_flatten (chunks : List (List (BitVec 8))) :
    sumBytes chunks.flatten = chunks.foldl (fun acc c => acc + sumBytes c) 0#64 := by
  suffices h : ∀ acc, acc + sumBytes chunks.flatten = chunks.foldl (fun a c => a + sumBytes c) acc by
    simpa using h 0#64
  induction chunks with
  | nil => intro acc; simp [sumBytes]
  | cons c cs ih => intro acc; simp only [List.flatten_cons, List.foldl_cons, sumBytes_append, ← ih]; bv_omega

private theorem length_flatten_foldl (chunks : List (List (BitVec 8))) :
    chunks.flatten.length = chunks.foldl (fun acc c => acc + c.length) 0 := by
  suffices h : ∀ acc, acc + chunks.flatten.length = chunks.foldl (fun a c => a + c.length) acc by
    simpa using h 0
  induction chunks with
  | nil => intro acc; simp
  | cons c cs ih => intro acc; simp only [List.flatten_cons, List.length_append, List.foldl_cons, ← ih]; omega

public theorem sumFinBv_countLines_chunks (bs : List (BitVec 8)) {workers : Nat} (hw : 0 < workers) :
    sumFinBv workers (fun i => countLines (chunkSlice bs workers i.val)) = countLines bs := by
  have hcl : countLines bs = (partitionRange bs workers).foldl (fun acc c => acc + countLines c) 0#64 := by
    rw [← countLines_flatten, partitionRange_flatten bs workers hw]
  rw [hcl, partitionRange, List.foldl_map]
  have h0 := foldl_range_shift_bv (fun w => countLines (chunkSlice bs workers w)) 0 workers
  have hm : (List.range workers).map (· + 0) = List.range workers := by simp
  rw [hm] at h0; simpa [chunkSlice, chunkStart, chunkEnd, chunkLen] using h0.symm

public theorem sumFinBv_sumBytes_chunks (bs : List (BitVec 8)) {workers : Nat} (hw : 0 < workers) :
    sumFinBv workers (fun i => sumBytes (chunkSlice bs workers i.val)) = sumBytes bs := by
  have hsb : sumBytes bs = (partitionRange bs workers).foldl (fun acc c => acc + sumBytes c) 0#64 := by
    rw [← sumBytes_flatten, partitionRange_flatten bs workers hw]
  rw [hsb, partitionRange, List.foldl_map]
  have h0 := foldl_range_shift_bv (fun w => sumBytes (chunkSlice bs workers w)) 0 workers
  have hm : (List.range workers).map (· + 0) = List.range workers := by simp
  rw [hm] at h0; simpa [chunkSlice, chunkStart, chunkEnd, chunkLen] using h0.symm

public theorem sumFinNat_chunkLen (bs : List (BitVec 8)) {workers : Nat} (hw : 0 < workers) :
    sumFinNat workers (fun i => chunkLen bs.length workers i.val) = bs.length := by
  have hlen : bs.length = (partitionRange bs workers).foldl (fun acc c => acc + c.length) 0 := by
    rw [← length_flatten_foldl, partitionRange_flatten bs workers hw]
  have hcongr : ∀ (acc : Nat) (xs : List Nat), (∀ w ∈ xs, w < workers) →
      xs.foldl (fun a w => a + (chunkSlice bs workers w).length) acc =
      xs.foldl (fun a w => a + chunkLen bs.length workers w) acc := by
    intro acc xs hxs; induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons, chunkSlice_length bs (hxs x List.mem_cons_self)]
      exact ih _ (fun w hw' => hxs w (List.mem_cons_of_mem x hw'))
  have h0 := foldl_range_shift_nat (fun w => chunkLen bs.length workers w) 0 workers
  have hm : (List.range workers).map (· + 0) = List.range workers := by simp
  rw [hm] at h0
  have h1 := hcongr 0 (List.range workers) (fun w hw' => List.mem_range.mp hw')
  have h2 : sumFinNat workers (fun i => chunkLen bs.length workers i.val) =
      (List.range workers).foldl (fun acc w => acc + (chunkSlice bs workers w).length) 0 := by
    simpa [Nat.add_zero] using h0.symm.trans h1.symm
  exact h2.trans (by rw [partitionRange, List.foldl_map] at hlen; exact hlen.symm)

@[expose] public def clearBit {n : Nat} (rem : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  fun j => if j = i then false else rem j

@[expose] public def maskDoneCard (n : Nat) (rem : Fin n → Bool) : Nat :=
  sumFinNat n (fun i => if rem i then 0 else 1)

@[expose] public def maskDoneLines (bs : List (BitVec 8)) (n : Nat) (rem : Fin n → Bool) : BitVec 64 :=
  sumFinBv n (fun i => if rem i then 0#64 else countLines (chunkSlice bs n i.val))

@[expose] public def maskDoneSum (bs : List (BitVec 8)) (n : Nat) (rem : Fin n → Bool) : BitVec 64 :=
  sumFinBv n (fun i => if rem i then 0#64 else sumBytes (chunkSlice bs n i.val))

public theorem maskDoneCard_allTrue (n : Nat) : maskDoneCard n (fun _ => true) = 0 := by
  simpa [maskDoneCard] using sumFinNat_zero n

public theorem maskDoneLines_allTrue (bs : List (BitVec 8)) (n : Nat) :
    maskDoneLines bs n (fun _ => true) = 0#64 := by
  simpa [maskDoneLines] using sumFinBv_zero n

public theorem maskDoneSum_allTrue (bs : List (BitVec 8)) (n : Nat) :
    maskDoneSum bs n (fun _ => true) = 0#64 := by
  simpa [maskDoneSum] using sumFinBv_zero n

public theorem maskDoneCard_le (n : Nat) (rem : Fin n → Bool) : maskDoneCard n rem ≤ n := by
  induction n with
  | zero => simp [maskDoneCard, sumFinNat]
  | succ k ih =>
    simp only [maskDoneCard, sumFinNat]
    have h := ih (fun i => rem i.succ)
    simp only [maskDoneCard] at h
    cases rem 0 <;> simp <;> omega

public theorem maskDoneCard_lt_of_true {n : Nat} {rem : Fin n → Bool} {i : Fin n} (hi : rem i = true) :
    maskDoneCard n rem < n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [maskDoneCard, sumFinNat, hi, ↓reduceIte, Nat.zero_add]
      have h := maskDoneCard_le k (fun j => rem j.succ); simp only [maskDoneCard] at h; omega
    | succ i' =>
      simp only [maskDoneCard, sumFinNat]
      have h := ih (rem := fun j => rem j.succ) (i := i') hi
      simp only [maskDoneCard] at h
      cases rem 0 <;> simp <;> omega

public theorem maskDoneCard_eq_iff_allFalse (n : Nat) (rem : Fin n → Bool) :
    maskDoneCard n rem = n ↔ ∀ i : Fin n, rem i = false := by
  constructor
  · intro heq i
    cases h : rem i with
    | false => rfl
    | true => exact absurd heq (Nat.ne_of_lt (maskDoneCard_lt_of_true h))
  · intro hall
    have : (fun i : Fin n => if rem i then 0 else 1) = (fun _ => 1) :=
      funext fun i => by simp [hall i]
    rw [maskDoneCard, this, sumFinNat_ones]

public theorem maskDoneCard_clearBit {n : Nat} {rem : Fin n → Bool} {i : Fin n} (hi : rem i = true) :
    maskDoneCard n (clearBit rem i) = maskDoneCard n rem + 1 := by
  have heq : (fun j : Fin n => if clearBit rem i j then 0 else 1) =
      (fun j : Fin n => if j = i then (if rem j then 0 else 1) + 1 else if rem j then 0 else 1) := by
    funext j; by_cases hji : j = i
    · subst hji; simp [clearBit, hi]
    · simp [clearBit, hji]
  rw [maskDoneCard, heq, sumFinNat_update_add]; rfl

public theorem maskDoneLines_clearBit (bs : List (BitVec 8)) {n : Nat} {rem : Fin n → Bool} {i : Fin n}
    (hi : rem i = true) :
    maskDoneLines bs n (clearBit rem i) = maskDoneLines bs n rem + countLines (chunkSlice bs n i.val) := by
  have heq : (fun j : Fin n => if clearBit rem i j then 0#64 else countLines (chunkSlice bs n j.val)) =
      (fun j : Fin n => if j = i then (if rem j then 0#64 else countLines (chunkSlice bs n j.val)) +
        countLines (chunkSlice bs n i.val) else if rem j then 0#64 else countLines (chunkSlice bs n j.val)) := by
    funext j; by_cases hji : j = i
    · subst hji; simp [clearBit, hi]
    · simp [clearBit, hji]
  rw [maskDoneLines, heq, sumFinBv_update_add]; rfl

public theorem maskDoneSum_clearBit (bs : List (BitVec 8)) {n : Nat} {rem : Fin n → Bool} {i : Fin n}
    (hi : rem i = true) :
    maskDoneSum bs n (clearBit rem i) = maskDoneSum bs n rem + sumBytes (chunkSlice bs n i.val) := by
  have heq : (fun j : Fin n => if clearBit rem i j then 0#64 else sumBytes (chunkSlice bs n j.val)) =
      (fun j : Fin n => if j = i then (if rem j then 0#64 else sumBytes (chunkSlice bs n j.val)) +
        sumBytes (chunkSlice bs n i.val) else if rem j then 0#64 else sumBytes (chunkSlice bs n j.val)) := by
    funext j; by_cases hji : j = i
    · subst hji; simp [clearBit, hi]
    · simp [clearBit, hji]
  rw [maskDoneSum, heq, sumFinBv_update_add]; rfl

public theorem maskDoneLines_allFalse (bs : List (BitVec 8)) {n : Nat} (hn : 0 < n)
    {rem : Fin n → Bool} (hall : ∀ i, rem i = false) :
    maskDoneLines bs n rem = countLines bs := by
  have : (fun i : Fin n => if rem i then 0#64 else countLines (chunkSlice bs n i.val)) =
      (fun i : Fin n => countLines (chunkSlice bs n i.val)) := funext fun i => by simp [hall i]
  rw [maskDoneLines, this, sumFinBv_countLines_chunks bs hn]

public theorem maskDoneSum_allFalse (bs : List (BitVec 8)) {n : Nat} (hn : 0 < n)
    {rem : Fin n → Bool} (hall : ∀ i, rem i = false) :
    maskDoneSum bs n rem = sumBytes bs := by
  have : (fun i : Fin n => if rem i then 0#64 else sumBytes (chunkSlice bs n i.val)) =
      (fun i : Fin n => sumBytes (chunkSlice bs n i.val)) := funext fun i => by simp [hall i]
  rw [maskDoneSum, this, sumFinBv_sumBytes_chunks bs hn]

end PureAlgebra

/-! ## 2. Parametric Ghost Protocols (`ParAtomInv`, `parMuBody`, `ParDoneBoxInv`) -/

section Protocol

variable {Extra : Nat → Iris.GFunctor}

public theorem bigSepFin_natFrag_combine [InConstG Extra AuthNatUR]
    (γ : GName) (n : Nat) (f : Fin n → Nat) :
    bigSepFin (Extra := Extra) n (fun i => natFrag γ (f i)) ⊢ natFrag γ (sumFinNat n f) := by
  induction n with
  | zero => simp only [bigSepFin_zero, sumFinNat, natFrag_zero]; exact .rfl
  | succ k ih =>
    simp only [bigSepFin_succ, sumFinNat]
    exact (BI.sep_mono_right (ih (fun i => f i.succ))).trans (natFrag_combine γ _ _)

public theorem bigSepFin_natFrag_split [InConstG Extra AuthNatUR]
    (γ : GName) (n : Nat) (f : Fin n → Nat) :
    natFrag (Extra := Extra) γ (sumFinNat n f) ⊢ bigSepFin n (fun i => natFrag γ (f i)) := by
  induction n with
  | zero => simp only [bigSepFin_zero, sumFinNat, natFrag_zero]; exact .rfl
  | succ k ih =>
    simp only [bigSepFin_succ, sumFinNat]
    exact (natFrag_split γ _ _).trans (BI.sep_mono_right (ih (fun i => f i.succ)))

public theorem ptsToBytes_split_chunks (base : BitVec 64) (dq : DFrac) (bs : List (BitVec 8))
    {workers : Nat} (hw : 0 < workers) (hlen : bs.length ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) base dq bs ⊢
      bigSepFin workers (fun i =>
        ptsToBytes (base + BitVec.ofNat 64 (chunkStart bs.length workers i.val)) dq
          (chunkSlice bs workers i.val)) := by
  suffices h : ∀ (k : Nat) (hk : k ≤ workers),
      ptsToBytes (Extra := Extra) (base + BitVec.ofNat 64 (chunkStart bs.length workers (workers - k))) dq
        (bs.drop (chunkStart bs.length workers (workers - k))) ⊢
      bigSepFin k (fun i =>
        ptsToBytes (base + BitVec.ofNat 64 (chunkStart bs.length workers (workers - k + i.val))) dq
          (chunkSlice bs workers (workers - k + i.val))) by
    have h0 := h workers (Nat.le_refl workers)
    have hs0 : chunkStart bs.length workers (workers - workers) = 0 := by simp [chunkStart]
    rw [hs0] at h0
    simpa [Nat.sub_self, Nat.zero_add] using h0
  intro k hk
  induction k with
  | zero =>
    simp only [bigSepFin_zero, Nat.sub_zero]
    have hstart : chunkStart bs.length workers workers = bs.length := by
      simp [chunkStart, Nat.mul_div_cancel_left _ hw]
    rw [hstart, List.drop_length, ptsToBytes_nil]
  | succ m ih =>
    let w := workers - (m + 1)
    have hw_lt : w < workers := by omega
    have hw_succ : workers - m = w + 1 := by omega
    have hs_le : chunkStart bs.length workers w ≤ chunkEnd bs.length workers w :=
      chunkStart_le_end bs.length workers w
    have he_le : chunkEnd bs.length workers w ≤ bs.length := chunkEnd_le_len hw_lt
    have hlen_drop : (bs.drop (chunkStart bs.length workers w)).length ≤ 2 ^ 64 := by
      simp only [List.length_drop]; omega
    have hcl_le : chunkLen bs.length workers w ≤ (bs.drop (chunkStart bs.length workers w)).length := by
      simp only [chunkLen, List.length_drop]; omega
    simp only [bigSepFin_succ]
    rw [ptsToBytes_split_at _ dq _ (chunkLen bs.length workers w) hcl_le hlen_drop]
    have hstep_eq : chunkStart bs.length workers w + chunkLen bs.length workers w =
        chunkStart bs.length workers (w + 1) := by
      have hce : chunkEnd bs.length workers w = chunkStart bs.length workers (w + 1) := rfl
      dsimp only [chunkLen]; omega
    have hdrop2 : (bs.drop (chunkStart bs.length workers w)).drop (chunkLen bs.length workers w) =
        bs.drop (chunkStart bs.length workers (w + 1)) := by
      rw [List.drop_drop, hstep_eq]
    have haddr2 : base + BitVec.ofNat 64 (chunkStart bs.length workers w) +
        BitVec.ofNat 64 (chunkLen bs.length workers w) =
        base + BitVec.ofNat 64 (chunkStart bs.length workers (w + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, hstep_eq]
    rw [hdrop2, haddr2]
    refine BI.sep_mono ?_ ?_
    · change ptsToBytes (base + BitVec.ofNat 64 (chunkStart bs.length workers w)) dq (chunkSlice bs workers w) ⊢
        ptsToBytes (base + BitVec.ofNat 64 (chunkStart bs.length workers (w + 0))) dq (chunkSlice bs workers (w + 0))
      simp
    · have ih' := ih (by omega)
      rw [hw_succ] at ih'
      refine ih'.trans (bigSepFin_congr fun j => ?_).1
      have hj : w + 1 + j.val = w + (j.val + 1) := by omega
      simp only [Fin.val_succ, hj]; exact .rfl

/-! ### 2a. Parametric Additive-Sum Atomic Counter (`ParAtomInv` over `rt.AtomicI64`) -/

/-- Ghost handle for an additive-sum 64-bit atomic counter backed by two `AuthNatUR` cameras:
    `rem` tracks remaining contribution budget `total - done`, `done` tracks accumulated sum. -/
@[ext] public structure AtomicSumHandle where
  rem  : GName
  done : GName

/-- `Timeless` predicate for `ParAtomInv`: couples counter word `v` with `done ≤ total`. -/
public def parAtomPred [InConstG Extra AuthNatUR]
    (γ : AtomicSumHandle) (total : Nat) (v : BitVec 64) : MtIPropFor Extra :=
  iprop(∃ done : Nat, ⌜done ≤ total ∧ v = BitVec.ofNat 64 done⌝ ∗
        natAuth γ.rem (total - done) ∗ natAuth γ.done done)

public instance instTimelessParAtomPred [InConstG Extra AuthNatUR]
    (γ : AtomicSumHandle) (total : Nat) (v : BitVec 64) :
    Timeless (parAtomPred (Extra := Extra) γ total v) := by
  unfold parAtomPred; infer_instance

/-- Parametric additive-sum atomic counter invariant over any `rt : MiniThreadRTIface Extra addrs`. -/
@[expose] public def ParAtomInv [InConstG Extra AuthNatUR] {addrs : MtRuntimeAddrs}
    (rt : MiniThreadRTIface Extra addrs) (N : AtomSep.MtIris.Namespace) (a : BitVec 64)
    (γ : AtomicSumHandle) (total : Nat) : MtIPropFor Extra :=
  rt.AtomicI64 N a (parAtomPred γ total)

public instance instPersistentParAtomInv [InConstG Extra AuthNatUR] {addrs : MtRuntimeAddrs}
    (rt : MiniThreadRTIface Extra addrs) (N : AtomSep.MtIris.Namespace) (a : BitVec 64)
    (γ : AtomicSumHandle) (total : Nat) :
    Persistent (ParAtomInv (Extra := Extra) rt N a γ total) := by
  unfold ParAtomInv; infer_instance

/-- Allocate `ParAtomInv rt N a γ total` from zero-initialized `ptsTo64 a (.own 1) 0#64`,
    returning the full budget permit `natFrag γ.rem total`. -/
public theorem parAtom_alloc [InConstG Extra AuthNatUR] {addrs : MtRuntimeAddrs}
    (rt : MiniThreadRTIface Extra addrs) (N : AtomSep.MtIris.Namespace) (E : CoPset)
    {a : BitVec 64} (total : Nat) (ha : a.toNat % 8 = 0) :
    ptsTo64 (Extra := Extra) a (.own 1) 0#64 ⊢
      iprop(|={E}=> ∃ γ : AtomicSumHandle, ParAtomInv rt N a γ total ∗ natFrag γ.rem total) := by
  mt_start as hPt
  mt_apply (entails_cut (natAuth_alloc (Extra := Extra) total))
  mt_splitl []; (focus mt_frame); mt_intro hA1
  mt_apply (entails_cut (natAuth_alloc (Extra := Extra) 0))
  mt_splitl []; (focus mt_frame); mt_intro hA2
  mt_mod hA1 as hA1'; mt_cases hA1' as ⟨%γRem, ⟨hRemA, hRemF⟩⟩
  mt_mod hA2 as hA2'; mt_cases hA2' as ⟨%γDone, ⟨hDoneA, _⟩⟩
  let γ : AtomicSumHandle := ⟨γRem, γDone⟩
  have hPred0 : iprop(natAuth (Extra := Extra) γ.rem total ∗ natAuth γ.done 0) ⊢
      parAtomPred γ total 0#64 := by
    unfold parAtomPred
    mt_start as ⟨h1, h2⟩
    mt_exists 0
    have hp : (iprop(emp) : MtIPropFor Extra) ⊢ iprop(⌜0 ≤ total ∧ (0#64 : BitVec 64) = BitVec.ofNat 64 0⌝) :=
      BI.pure_intro ⟨Nat.zero_le total, rfl⟩
    mt_apply (entails_cut hp); mt_splitl []; (focus mt_frame); mt_intro hP
    rw [Nat.sub_zero]; mt_frame
  mt_apply (entails_cut hPred0); mt_splitl [hRemA, hDoneA]; (focus mt_frame); mt_intro hJ0
  mt_apply (entails_cut (rt.atomic_i64_alloc N E (parAtomPred γ total) ha))
  mt_splitl [hPt, hJ0]; (focus mt_frame); mt_intro hInv
  mt_mod hInv as hInv'; mt_modintro; mt_exists γ; mt_frame

/-- View shift for `mt_atomic_i64_add` on `ParAtomInv`: exchanges permit `natFrag γ.rem delta`
    for completion receipt `natFrag γ.done delta`. -/
public theorem parAtom_add_shift [InConstG Extra AuthNatUR]
    (E : CoPset) (γ : AtomicSumHandle) (total delta : Nat) (v : BitVec 64) :
    iprop(parAtomPred (Extra := Extra) γ total v ∗ natFrag γ.rem delta) ⊢
      iprop(|={E}=> parAtomPred γ total (v + BitVec.ofNat 64 delta) ∗ natFrag γ.done delta) := by
  unfold parAtomPred
  mt_start as ⟨⟨%done, ⟨%hPure, ⟨hRemA, hDoneA⟩⟩⟩, hRemF⟩
  rcases hPure with ⟨hle, hv⟩
  have hle' : iprop(natAuth (Extra := Extra) γ.rem (total - done) ∗ natFrag γ.rem delta) ⊢
      iprop(⌜delta ≤ total - done⌝ ∗ natAuth γ.rem (total - done) ∗ natFrag γ.rem delta) :=
    (BI.and_intro (natAuth_frag_le γ.rem (total - done) delta) .rfl).trans BI.persistent_and_sep_mp
  mt_apply (entails_cut hle'); mt_splitl [hRemA, hRemF]; (focus mt_frame)
  mt_intro ⟨%hdel, ⟨hRemA, hRemF⟩⟩
  have hsubEq : total - done = (total - (done + delta)) + delta := by omega
  mt_apply (entails_cut (entails_of_eq (show natAuth (Extra := Extra) γ.rem (total - done) =
    natAuth γ.rem ((total - (done + delta)) + delta) by rw [hsubEq])))
  mt_splitl [hRemA]; (focus mt_exact hRemA); mt_intro hRemA
  mt_apply (entails_cut (natAuth_sub (Extra := Extra) γ.rem (total - (done + delta)) delta))
  mt_splitl [hRemA, hRemF]; (focus mt_frame); mt_intro hRemA'
  mt_apply (entails_cut (natAuth_add (Extra := Extra) γ.done done delta))
  mt_splitl [hDoneA]; (focus mt_exact hDoneA); mt_intro hDoneA'
  mt_mod hRemA' as hRemA''; mt_mod hDoneA' as hDonePair; mt_cases hDonePair as ⟨hDoneA'', hDoneF⟩
  mt_modintro
  mt_splitr [hDoneF]
  · mt_exists (done + delta)
    have hbv : v + BitVec.ofNat 64 delta = BitVec.ofNat 64 (done + delta) := by
      rw [hv, BitVec.ofNat_add]
    have hp : (iprop(emp) : MtIPropFor Extra) ⊢
        iprop(⌜done + delta ≤ total ∧ v + BitVec.ofNat 64 delta = BitVec.ofNat 64 (done + delta)⌝) :=
      BI.pure_intro ⟨by omega, hbv⟩
    mt_apply (entails_cut hp); mt_splitl []; (focus mt_frame); mt_intro hP
    mt_frame
  · mt_exact hDoneF

/-- View shift for `mt_atomic_i64_load` on `ParAtomInv`: holding the full receipt
    `natFrag γ.done total` forces `v = BitVec.ofNat 64 total`. -/
public theorem parAtom_load_exact_shift [InConstG Extra AuthNatUR]
    (E : CoPset) (γ : AtomicSumHandle) (total : Nat) (v : BitVec 64) :
    iprop(parAtomPred (Extra := Extra) γ total v ∗ natFrag γ.done total) ⊢
      iprop(|={E}=> parAtomPred γ total v ∗ ⌜v = BitVec.ofNat 64 total⌝ ∗ natFrag γ.done total) := by
  unfold parAtomPred
  mt_start as ⟨⟨%done, ⟨%hPure, ⟨hRemA, hDoneA⟩⟩⟩, hDoneF⟩
  rcases hPure with ⟨hle, hv⟩
  have hle' : iprop(natAuth (Extra := Extra) γ.done done ∗ natFrag γ.done total) ⊢
      iprop(⌜total ≤ done⌝ ∗ natAuth γ.done done ∗ natFrag γ.done total) :=
    (BI.and_intro (natAuth_frag_le γ.done done total) .rfl).trans BI.persistent_and_sep_mp
  mt_apply (entails_cut hle'); mt_splitl [hDoneA, hDoneF]; (focus mt_frame)
  mt_intro ⟨%hge, ⟨hDoneA, hDoneF⟩⟩
  have heq : done = total := by omega
  have hvEq : v = BitVec.ofNat 64 total := by rw [hv, heq]
  mt_modintro
  mt_splitr [hDoneF]
  · mt_exists done
    have hp : (iprop(emp) : MtIPropFor Extra) ⊢ iprop(⌜done ≤ total ∧ v = BitVec.ofNat 64 done⌝) :=
      BI.pure_intro ⟨hle, hv⟩
    mt_apply (entails_cut hp); mt_splitl []; (focus mt_frame); mt_intro hP; mt_frame
  · have hp : (iprop(emp) : MtIPropFor Extra) ⊢ iprop(⌜v = BitVec.ofNat 64 total⌝) :=
      BI.pure_intro hvEq
    mt_apply (entails_cut hp); mt_splitl []; (focus mt_frame); mt_intro hP; mt_frame

/-! ### 2b. Mutex + `ParDoneBoxInv` Reclamation Protocol (over `rt.Mutex`) -/

@[ext] public structure ParCountMuHandle where
  remSet : GName -- AuthSetUR Nat
  step   : GName -- GhostVarUR Nat
  cnt    : GName -- AuthNatUR
  claim  : GName -- ExclTokUR

@[expose] public def maskSet (n : Nat) (rem : Fin n → Bool) : Nat → Prop :=
  fun k => ∃ h : k < n, rem ⟨k, h⟩ = true

public def parMuBody [InConstG Extra (AuthSetUR Nat)] [InConstG Extra (GhostVarUR Nat)]
    (gLines gSum : BitVec 64) (γ : ParCountMuHandle) (bs : List (BitVec 8)) (workers : Nat) :
    MtIPropFor Extra :=
  iprop(∃ rem : Fin workers → Bool,
    setAuth γ.remSet (maskSet workers rem) ∗
    ghostHalf γ.step (maskDoneCard workers rem) ∗
    (if maskDoneCard workers rem < workers then
      ptsTo64 gLines (.own 1) (maskDoneLines bs workers rem) ∗
      ptsTo64 gSum (.own 1) (maskDoneSum bs workers rem)
    else emp))

public def parDoneBoxPayload [InConstG Extra ExclTokUR]
    (gLines gSum : BitVec 64) (γ : ParCountMuHandle) (bs : List (BitVec 8))
    (workers k : Nat) : MtIPropFor Extra :=
  if k < workers then iprop(emp)
  else iprop((ptsTo64 gLines (.own 1) (countLines bs) ∗ ptsTo64 gSum (.own 1) (sumBytes bs)) ∨
             exclTok γ.claim)

public instance instTimelessParDoneBoxPayload [InConstG Extra ExclTokUR]
    (gLines gSum : BitVec 64) (γ : ParCountMuHandle) (bs : List (BitVec 8))
    (workers k : Nat) : Timeless (parDoneBoxPayload (Extra := Extra) gLines gSum γ bs workers k) := by
  unfold parDoneBoxPayload
  by_cases h : k < workers
  · simp only [h, ↓reduceIte]; infer_instance
  · simp only [h, ↓reduceIte]; infer_instance

public def parDoneBoxBody [InConstG Extra (GhostVarUR Nat)] [InConstG Extra AuthNatUR]
    [InConstG Extra ExclTokUR]
    (gLines gSum : BitVec 64) (γ : ParCountMuHandle) (bs : List (BitVec 8)) (workers : Nat) :
    MtIPropFor Extra :=
  iprop(∃ k : Nat, ghostHalf γ.step k ∗ natAuth γ.cnt k ∗
    parDoneBoxPayload gLines gSum γ bs workers k)

public instance instTimelessParDoneBoxBody [InConstG Extra (GhostVarUR Nat)]
    [InConstG Extra AuthNatUR] [InConstG Extra ExclTokUR]
    (gLines gSum : BitVec 64) (γ : ParCountMuHandle) (bs : List (BitVec 8)) (workers : Nat) :
    Timeless (parDoneBoxBody (Extra := Extra) gLines gSum γ bs workers) := by
  unfold parDoneBoxBody; infer_instance

public def ParDoneBoxInv [InConstG Extra (GhostVarUR Nat)] [InConstG Extra AuthNatUR]
    [InConstG Extra ExclTokUR]
    (N : AtomSep.MtIris.Namespace) (gLines gSum : BitVec 64) (γ : ParCountMuHandle)
    (bs : List (BitVec 8)) (workers : Nat) : MtIPropFor Extra :=
  inv N.mask (parDoneBoxBody gLines gSum γ bs workers)

public instance instPersistentParDoneBoxInv [InConstG Extra (GhostVarUR Nat)]
    [InConstG Extra AuthNatUR] [InConstG Extra ExclTokUR]
    (N : AtomSep.MtIris.Namespace) (gLines gSum : BitVec 64) (γ : ParCountMuHandle)
    (bs : List (BitVec 8)) (workers : Nat) :
    Persistent (ParDoneBoxInv (Extra := Extra) N gLines gSum γ bs workers) := by
  unfold ParDoneBoxInv; infer_instance

private theorem bigSepFin_snoc {n : Nat} (g : Nat → MtIPropFor Extra) :
    iprop(bigSepFin (Extra := Extra) n (fun i => g i.val) ∗ g n) ⊢
      bigSepFin (n + 1) (fun i => g i.val) := by
  induction n generalizing g with
  | zero =>
    simp only [bigSepFin_zero, bigSepFin_succ, Fin.val_zero]
    mt_start as ⟨_, h0⟩; mt_frame
  | succ j ihj =>
    rw [bigSepFin_succ (n := j), bigSepFin_succ (n := j + 1)]
    simp only [Fin.val_zero, Fin.val_succ]
    mt_start as ⟨⟨h0, hJ⟩, hLast⟩
    mt_splitl [h0]; (focus mt_exact h0)
    mt_apply (ihj (fun x => g (x + 1)))
    mt_frame

private theorem setAuth_insert_range [InConstG Extra (AuthSetUR Nat)] (γ : GName) (n : Nat) :
    setAuth (Extra := Extra) (α := Nat) γ (fun _ => False) ⊢
      |==> iprop(setAuth (α := Nat) γ (fun k => k < n) ∗ bigSepFin n (fun i => setElem γ i.val)) := by
  induction n with
  | zero =>
    mt_start as hA; mt_modintro; mt_splitl [hA]
    · have hcon0 : setAuth (Extra := Extra) γ (fun _ => False) = setAuth γ (fun k => k < 0) :=
        setAuth_congr (Extra := Extra) γ (fun x => by simp)
      mt_apply (entails_of_eq (Extra := Extra) hcon0); mt_exact hA
    · simp only [bigSepFin_zero]; mt_frame
  | succ m ih =>
    mt_start as hA
    mt_apply (entails_cut ih); mt_splitl [hA]; (focus mt_exact hA); mt_intro h1
    mt_mod h1 as h1'; mt_cases h1' as ⟨hAm, hFin⟩
    have hfresh : ¬ (m < m) := Nat.lt_irrefl m
    mt_apply (entails_cut (setAuth_insert γ (S := fun k => k < m) (k := m) hfresh))
    mt_splitl [hAm]; (focus mt_exact hAm); mt_intro h2
    mt_mod h2 as h2'; mt_cases h2' as ⟨hAm1, hElem⟩
    mt_modintro; mt_splitl [hAm1]
    · have hcon : setAuth (Extra := Extra) γ (fun x => x < m ∨ x = m) = setAuth γ (fun x => x < m + 1) :=
        setAuth_congr (Extra := Extra) γ (fun x => by constructor <;> intro h <;> omega)
      mt_apply (entails_of_eq (Extra := Extra) hcon); mt_exact hAm1
    · mt_apply (bigSepFin_snoc (fun k => setElem γ k)); mt_frame

/-- Allocate `rt.Mutex` + `ParDoneBoxInv` + `exclTok γ.claim` + per-worker set tokens
    parametrically over any `rt : MiniThreadRTIface Extra addrs`. -/
public theorem parCount_protocol_alloc [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra (GhostVarUR Nat)] [InConstG Extra AuthNatUR] [InConstG Extra ExclTokUR]
    {addrs : MtRuntimeAddrs} (rt : MiniThreadRTIface Extra addrs)
    (N_mu N_done : AtomSep.MtIris.Namespace) (E : CoPset)
    {gMu gLines gSum : BitVec 64} (bs : List (BitVec 8)) {workers : Nat}
    (hmu_align : gMu.toNat % 4 = 0) (hw : 0 < workers) :
    iprop(ptsTo32 (Extra := Extra) gMu (.own 1) 0#32 ∗
          ptsTo64 gLines (.own 1) 0#64 ∗ ptsTo64 gSum (.own 1) 0#64) ⊢
      |={E}=> iprop(∃ γ : ParCountMuHandle,
        rt.Mutex N_mu gMu (parMuBody gLines gSum γ bs workers) ∗
        ParDoneBoxInv N_done gLines gSum γ bs workers ∗
        exclTok γ.claim ∗
        bigSepFin workers (fun i => setElem γ.remSet i.val)) := by
  mt_start as ⟨hMu, ⟨hL, hS⟩⟩
  mt_apply (entails_cut (setAuth_alloc (Extra := Extra) (α := Nat) (fun _ => False)))
  mt_splitl []; (focus mt_frame); mt_intro hSet0
  mt_mod hSet0 as hSet0'; mt_cases hSet0' as ⟨%γRem, hSetAuth0⟩
  mt_apply (entails_cut (setAuth_insert_range (Extra := Extra) γRem workers))
  mt_splitl [hSetAuth0]; (focus mt_exact hSetAuth0); mt_intro hSet1
  mt_mod hSet1 as hSet1'; mt_cases hSet1' as ⟨hSetAuth, hElems⟩
  mt_apply (entails_cut (ghostVar_alloc (Extra := Extra) (α := Nat) 0))
  mt_splitl []; (focus mt_frame); mt_intro hStep0
  mt_mod hStep0 as hStep0'; mt_cases hStep0' as ⟨%γStep, hStepFull⟩
  mt_apply (entails_cut (ghostVar_split (Extra := Extra) γStep (.own (Qp.half 1)) (.own (Qp.half 1)) 0))
  mt_splitl [hStepFull]; (focus (rw [dfrac_half_op_half]; mt_exact hStepFull)); mt_intro ⟨hStep1, hStep2⟩
  mt_apply (entails_cut (natAuth_alloc (Extra := Extra) 0))
  mt_splitl []; (focus mt_frame); mt_intro hCnt0
  mt_mod hCnt0 as hCnt0'; mt_cases hCnt0' as ⟨%γCnt, ⟨hCntAuth, _⟩⟩
  mt_apply (entails_cut (exclTok_alloc (Extra := Extra)))
  mt_splitl []; (focus mt_frame); mt_intro hClaim0
  mt_mod hClaim0 as hClaim0'; mt_cases hClaim0' as ⟨%γClaim, hClaim⟩
  let γ : ParCountMuHandle := ⟨γRem, γStep, γCnt, γClaim⟩
  have hSetEq : setAuth (Extra := Extra) γ.remSet (fun k => k < workers) =
      setAuth γ.remSet (maskSet workers (fun _ => true)) :=
    setAuth_congr γ.remSet fun x => by simp [maskSet]
  mt_apply (entails_cut (entails_of_eq hSetEq)); mt_splitl [hSetAuth]; (focus mt_exact hSetAuth); mt_intro hSetAuth'
  have hMuBody : iprop(setAuth (Extra := Extra) γ.remSet (maskSet workers (fun _ => true)) ∗
      ghostHalf γ.step 0 ∗ ptsTo64 gLines (.own 1) 0#64 ∗ ptsTo64 gSum (.own 1) 0#64) ⊢
      parMuBody gLines gSum γ bs workers := by
    mt_start as ⟨hA, ⟨hSt, ⟨hPtL, hPtS⟩⟩⟩
    unfold parMuBody
    mt_exists (fun _ : Fin workers => true)
    simp only [maskDoneCard_allTrue, maskDoneLines_allTrue, maskDoneSum_allTrue, hw, ↓reduceIte]
    mt_frame
  mt_apply (entails_cut hMuBody); mt_splitl [hSetAuth', hStep1, hL, hS]; (focus mt_frame); mt_intro hMuB
  mt_apply (entails_cut (rt.mutex_alloc N_mu E (parMuBody gLines gSum γ bs workers) hmu_align))
  mt_splitl [hMu, hMuB]; (focus mt_frame); mt_intro hLock
  mt_mod hLock as hLockInv'; mt_cases hLockInv' as #hLockInv
  have hBoxBody : iprop(ghostHalf (Extra := Extra) γ.step 0 ∗ natAuth γ.cnt 0) ⊢
      parDoneBoxBody gLines gSum γ bs workers := by
    mt_start as ⟨hSt, hC⟩; unfold parDoneBoxBody; mt_exists 0
    simp only [parDoneBoxPayload, hw, ↓reduceIte]; mt_frame
  mt_apply (entails_cut hBoxBody); mt_splitl [hStep2, hCntAuth]; (focus mt_frame); mt_intro hBoxB
  have hAllocBox : parDoneBoxBody (Extra := Extra) gLines gSum γ bs workers ⊢
      iprop(|={E}=> ParDoneBoxInv N_done gLines gSum γ bs workers) :=
    inv_alloc_now N_done.mask N_done.infiniteMask E (parDoneBoxBody gLines gSum γ bs workers)
  mt_apply (entails_cut hAllocBox)
  mt_splitl [hBoxB]; (focus mt_exact hBoxB); mt_intro hBoxAlloc
  mt_mod hBoxAlloc as hBoxInv'; mt_cases hBoxInv' as #hBoxInv
  mt_modintro; mt_exists γ; mt_frame

/-- Inside the mutex critical section, worker `w` uses `setElem γ.remSet w.val` to extract
    `ptsTo64 gLines` and `ptsTo64 gSum` from `parMuBody`. -/
public theorem parMuBody_extract [InConstG Extra (AuthSetUR Nat)] [InConstG Extra (GhostVarUR Nat)]
    {gLines gSum : BitVec 64} {γ : ParCountMuHandle} {bs : List (BitVec 8)}
    {workers : Nat} (w : Fin workers) :
    iprop(parMuBody (Extra := Extra) gLines gSum γ bs workers ∗ setElem γ.remSet w.val) ⊢
      iprop(∃ rem : Fin workers → Bool, ⌜rem w = true⌝ ∗
        setAuth γ.remSet (maskSet workers rem) ∗ setElem γ.remSet w.val ∗
        ghostHalf γ.step (maskDoneCard workers rem) ∗
        ptsTo64 gLines (.own 1) (maskDoneLines bs workers rem) ∗
        ptsTo64 gSum (.own 1) (maskDoneSum bs workers rem)) := by
  unfold parMuBody
  mt_start as ⟨hBody, hElem⟩
  mt_cases hBody as ⟨%rem, ⟨hAuth, ⟨hStep, hMem⟩⟩⟩
  mt_apply (pure_observe_h (setAuth_elem_mem γ.remSet (maskSet workers rem) w.val))
  mt_splitl [hAuth, hElem]; (focus mt_frame); mt_intro %hwMem ⟨hAuth, hElem⟩
  have hwt : rem w = true := by obtain ⟨_, hr⟩ := hwMem; exact hr
  have hlt : maskDoneCard workers rem < workers := maskDoneCard_lt_of_true hwt
  have hMemEq : (if maskDoneCard workers rem < workers then
      iprop(ptsTo64 (Extra := Extra) gLines (.own 1) (maskDoneLines bs workers rem) ∗
            ptsTo64 gSum (.own 1) (maskDoneSum bs workers rem)) else iprop(emp)) =
      iprop(ptsTo64 (Extra := Extra) gLines (.own 1) (maskDoneLines bs workers rem) ∗
            ptsTo64 gSum (.own 1) (maskDoneSum bs workers rem)) := by simp [hlt]
  mt_apply (entails_cut (entails_of_eq hMemEq)); mt_splitl [hMem]; (focus mt_exact hMem); mt_intro ⟨hPtL, hPtS⟩
  mt_exists rem; mt_splitl []; (focus (mt_pure; exact hwt)); mt_frame

/-- Before unlocking `g_mu`, worker `w` commits its updated `(gLines, gSum)`, updates `ParDoneBoxInv`
    (transferring `ptsTo64 gLines ∗ ptsTo64 gSum` into the box if `w` is the final worker), and
    produces `parMuBody ∗ natFrag γ.cnt 1`. -/
public theorem parMuBody_commit [InConstG Extra (AuthSetUR Nat)] [InConstG Extra (GhostVarUR Nat)]
    [InConstG Extra AuthNatUR] [InConstG Extra ExclTokUR]
    {N_done : AtomSep.MtIris.Namespace} {E : CoPset} (hsub : N_done.mask ⊆ E)
    {gLines gSum : BitVec 64} {γ : ParCountMuHandle} {bs : List (BitVec 8)}
    {workers : Nat} {rem : Fin workers → Bool} (w : Fin workers) (hwt : rem w = true) :
    iprop(ParDoneBoxInv (Extra := Extra) N_done gLines gSum γ bs workers ∗
          setAuth γ.remSet (maskSet workers rem) ∗ setElem γ.remSet w.val ∗
          ghostHalf γ.step (maskDoneCard workers rem) ∗
          ptsTo64 gLines (.own 1) (maskDoneLines bs workers rem + countLines (chunkSlice bs workers w.val)) ∗
          ptsTo64 gSum (.own 1) (maskDoneSum bs workers rem + sumBytes (chunkSlice bs workers w.val))) ⊢
      |={E}=> iprop(parMuBody gLines gSum γ bs workers ∗ natFrag γ.cnt 1) := by
  have hw_pos : 0 < workers := Nat.lt_of_le_of_lt (Nat.zero_le w.val) w.isLt
  unfold ParDoneBoxInv
  mt_start as ⟨#hBoxInv, ⟨hAuth, ⟨hElem, ⟨hStep, ⟨hPtL, hPtS⟩⟩⟩⟩⟩
  mt_apply (entails_cut (setAuth_delete γ.remSet (maskSet workers rem) w.val))
  mt_splitl [hAuth, hElem]; (focus mt_frame); mt_intro hDel
  mt_mod hDel as hAuthDel
  let rem' := clearBit rem w
  have hDelEq : setAuth (Extra := Extra) γ.remSet (fun x => maskSet workers rem x ∧ x ≠ w.val) =
      setAuth γ.remSet (maskSet workers rem') :=
    setAuth_congr γ.remSet fun x => by
      simp only [maskSet, rem', clearBit]
      constructor
      · rintro ⟨⟨hx, hr⟩, hne⟩
        refine ⟨hx, ?_⟩
        have : (⟨x, hx⟩ : Fin workers) ≠ w := fun h => hne (congrArg Fin.val h)
        simp [this, hr]
      · rintro ⟨hx, hr⟩
        by_cases hxw : (⟨x, hx⟩ : Fin workers) = w
        · simp [hxw] at hr
        · simp only [hxw, ↓reduceIte] at hr
          exact ⟨⟨hx, hr⟩, fun h => hxw (Fin.ext h)⟩
  mt_apply (entails_cut (entails_of_eq hDelEq)); mt_splitl [hAuthDel]; (focus mt_exact hAuthDel); mt_intro hAuth'
  mt_inv hBoxInv as hBox, hClose
  have hUnfoldBox : parDoneBoxBody (Extra := Extra) gLines gSum γ bs workers ⊢
      iprop(∃ k : Nat, ghostHalf γ.step k ∗ natAuth γ.cnt k ∗ parDoneBoxPayload gLines gSum γ bs workers k) := .rfl
  mt_apply (entails_cut hUnfoldBox); mt_splitl [hBox]; (focus mt_exact hBox); mt_intro hBox
  mt_cases hBox as ⟨%k, ⟨hStepB, ⟨hCntB, hPayload⟩⟩⟩
  mt_apply (pure_observe_h (ghostHalf_agree γ.step (maskDoneCard workers rem) k))
  mt_splitl [hStep, hStepB]; (focus mt_frame); mt_intro %hkEq ⟨hStep, hStepB⟩
  subst hkEq
  have hcard' : maskDoneCard workers rem' = maskDoneCard workers rem + 1 := maskDoneCard_clearBit hwt
  have hlines' : maskDoneLines bs workers rem' =
      maskDoneLines bs workers rem + countLines (chunkSlice bs workers w.val) :=
    maskDoneLines_clearBit bs hwt
  have hsum' : maskDoneSum bs workers rem' =
      maskDoneSum bs workers rem + sumBytes (chunkSlice bs workers w.val) :=
    maskDoneSum_clearBit bs hwt
  mt_apply (entails_cut (entails_of_eq (show ptsTo64 (Extra := Extra) gLines (.own 1) _ =
    ptsTo64 gLines (.own 1) (maskDoneLines bs workers rem') by rw [hlines'])))
  mt_splitl [hPtL]; (focus mt_exact hPtL); mt_intro hPtL
  mt_apply (entails_cut (entails_of_eq (show ptsTo64 (Extra := Extra) gSum (.own 1) _ =
    ptsTo64 gSum (.own 1) (maskDoneSum bs workers rem') by rw [hsum'])))
  mt_splitl [hPtS]; (focus mt_exact hPtS); mt_intro hPtS
  mt_apply (entails_cut (ghostHalf_update γ.step (maskDoneCard workers rem) (maskDoneCard workers rem) (maskDoneCard workers rem')))
  mt_splitl [hStep, hStepB]; (focus mt_frame); mt_intro hUpdStep
  mt_mod hUpdStep as hUpdStep'; mt_cases hUpdStep' as ⟨hStep1, hStep2⟩
  mt_apply (entails_cut (natAuth_add γ.cnt (maskDoneCard workers rem) 1))
  mt_splitl [hCntB]; (focus mt_exact hCntB); mt_intro hUpdCnt
  mt_mod hUpdCnt as hUpdCnt'; mt_cases hUpdCnt' as ⟨hCntAuth', hCntFrag⟩
  mt_apply (entails_cut (entails_of_eq (show natAuth (Extra := Extra) γ.cnt (maskDoneCard workers rem + 1) =
    natAuth γ.cnt (maskDoneCard workers rem') by rw [hcard'])))
  mt_splitl [hCntAuth']; (focus mt_exact hCntAuth'); mt_intro hCntAuth'
  by_cases hlt' : maskDoneCard workers rem' < workers
  · have hCloseGoal : iprop(ghostHalf (Extra := Extra) γ.step (maskDoneCard workers rem') ∗
        natAuth γ.cnt (maskDoneCard workers rem')) ⊢ parDoneBoxBody gLines gSum γ bs workers := by
      mt_start as ⟨hS2, hC2⟩; unfold parDoneBoxBody; mt_exists (maskDoneCard workers rem')
      simp only [parDoneBoxPayload, hlt', ↓reduceIte]; mt_frame
    mt_apply (entails_cut hCloseGoal); mt_splitl [hStep2, hCntAuth']; (focus mt_frame); mt_intro hBoxNew
    mt_specialize hClose with hBoxNew
    mt_mod hClose as hClosed
    mt_modintro; mt_splitr [hCntFrag]
    · unfold parMuBody; mt_exists rem'; simp only [hlt', ↓reduceIte]; mt_frame
    · mt_exact hCntFrag
  · have hle' := maskDoneCard_le workers rem'
    have heqW : maskDoneCard workers rem' = workers := by omega
    have hallFalse : ∀ i, rem' i = false := (maskDoneCard_eq_iff_allFalse workers rem').mp heqW
    have hLfin := maskDoneLines_allFalse bs hw_pos hallFalse
    have hSfin := maskDoneSum_allFalse bs hw_pos hallFalse
    have hCloseGoal : iprop(ghostHalf (Extra := Extra) γ.step (maskDoneCard workers rem') ∗
        natAuth γ.cnt (maskDoneCard workers rem') ∗
        ptsTo64 gLines (.own 1) (maskDoneLines bs workers rem') ∗
        ptsTo64 gSum (.own 1) (maskDoneSum bs workers rem')) ⊢
        parDoneBoxBody gLines gSum γ bs workers := by
      rw [hLfin, hSfin]
      mt_start as ⟨hS2, ⟨hC2, ⟨hL2, hS2'⟩⟩⟩; unfold parDoneBoxBody
      mt_exists (maskDoneCard workers rem'); simp only [parDoneBoxPayload, hlt', ↓reduceIte]
      mt_splitl [hS2]; (focus mt_exact hS2)
      mt_splitl [hC2]; (focus mt_exact hC2)
      mt_apply BI.or_intro_l; mt_frame
    mt_apply (entails_cut hCloseGoal); mt_splitl [hStep2, hCntAuth', hPtL, hPtS]; (focus mt_frame); mt_intro hBoxNew
    mt_specialize hClose with hBoxNew
    mt_mod hClose as hClosed
    mt_modintro; mt_splitr [hCntFrag]
    · unfold parMuBody; mt_exists rem'; simp only [hlt', ↓reduceIte]; mt_frame
    · mt_exact hCntFrag

/-- After `mt_wg_wait` returns `bigSepFin workers (fun _ => natFrag γ.cnt 1)`, `c_main` opens
    `ParDoneBoxInv` once with `exclTok γ.claim` to reclaim exclusive `ptsTo64 gLines ∗ ptsTo64 gSum`. -/
public theorem parCount_main_reclaim [InConstG Extra (GhostVarUR Nat)]
    [InConstG Extra AuthNatUR] [InConstG Extra ExclTokUR]
    {N_done : AtomSep.MtIris.Namespace} {E : CoPset} (hsub : N_done.mask ⊆ E)
    {gLines gSum : BitVec 64} {γ : ParCountMuHandle} {bs : List (BitVec 8)} {workers : Nat} :
    iprop(ParDoneBoxInv (Extra := Extra) N_done gLines gSum γ bs workers ∗
          exclTok γ.claim ∗ bigSepFin workers (fun _ => natFrag γ.cnt 1)) ⊢
      |={E}=> iprop(ptsTo64 gLines (.own 1) (countLines bs) ∗ ptsTo64 gSum (.own 1) (sumBytes bs)) := by
  unfold ParDoneBoxInv
  mt_start as ⟨#hBoxInv, ⟨hClaim, hFrags⟩⟩
  mt_apply (entails_cut (bigSepFin_natFrag_combine γ.cnt workers (fun _ => 1)))
  mt_splitl [hFrags]; (focus mt_exact hFrags); mt_intro hComb
  mt_apply (entails_cut (entails_of_eq (show natFrag (Extra := Extra) γ.cnt (sumFinNat workers (fun _ => 1)) =
    natFrag γ.cnt workers by rw [sumFinNat_ones])))
  mt_splitl [hComb]; (focus mt_exact hComb); mt_intro hComb
  mt_inv hBoxInv as hBox, hClose
  have hUnfoldBox : parDoneBoxBody (Extra := Extra) gLines gSum γ bs workers ⊢
      iprop(∃ k : Nat, ghostHalf γ.step k ∗ natAuth γ.cnt k ∗ parDoneBoxPayload gLines gSum γ bs workers k) := .rfl
  mt_apply (entails_cut hUnfoldBox); mt_splitl [hBox]; (focus mt_exact hBox); mt_intro hBox
  mt_cases hBox as ⟨%k, ⟨hStepB, ⟨hCntB, hPayload⟩⟩⟩
  mt_apply (pure_observe_h (natAuth_frag_le γ.cnt k workers))
  mt_splitl [hCntB, hComb]; (focus mt_frame); mt_intro %hWleK ⟨hCntB, _⟩
  have hnotlt : ¬ k < workers := by omega
  have hPayEq : parDoneBoxPayload (Extra := Extra) gLines gSum γ bs workers k =
      iprop((ptsTo64 gLines (.own 1) (countLines bs) ∗ ptsTo64 gSum (.own 1) (sumBytes bs)) ∨
            exclTok γ.claim) := by simp [parDoneBoxPayload, hnotlt]
  mt_apply (entails_cut (entails_of_eq hPayEq)); mt_splitl [hPayload]; (focus mt_exact hPayload); mt_intro hPayload
  mt_cases hPayload as (hPts | hClaimDup)
  · have hCloseGoal : iprop(ghostHalf (Extra := Extra) γ.step k ∗ natAuth γ.cnt k ∗ exclTok γ.claim) ⊢
        parDoneBoxBody gLines gSum γ bs workers := by
      mt_start as ⟨hS2, ⟨hC2, hCl2⟩⟩; unfold parDoneBoxBody
      mt_exists k; simp only [parDoneBoxPayload, hnotlt, ↓reduceIte]
      mt_splitl [hS2]; (focus mt_exact hS2)
      mt_splitl [hC2]; (focus mt_exact hC2)
      mt_apply BI.or_intro_r; mt_exact hCl2
    mt_apply (entails_cut hCloseGoal); mt_splitl [hStepB, hCntB, hClaim]; (focus mt_frame); mt_intro hBoxNew
    mt_specialize hClose with hBoxNew
    mt_mod hClose as hClosed
    mt_modintro; mt_exact hPts
  · mt_apply (entails_cut (exclTok_exclusive γ.claim))
    mt_splitl [hClaim, hClaimDup]; (focus mt_frame); mt_intro hFalse
    mt_pure hFalse as hF; exact False.elim hF

end Protocol

/-! ## 3. Machine-Code Proof for `count_chunk` (15 instructions, arbitrary `dq`) -/

section CountChunk

@[expose] public def countChunkWords : List (BitVec 32) :=
  [ 0xb4000141#32, 0xaa1f03e9#32, 0xaa1f03e8#32, 0x3840140a#32,
    0xf100295f#32, 0x8b0a0108#32, 0x9a891529#32, 0xf1000421#32,
    0x54ffff61#32, 0x14000003#32, 0xaa1f03e8#32, 0xaa1f03e9#32,
    0xf9000049#32, 0xf9000068#32, 0xd65f03c0#32 ]

private theorem countLines_cons (b : BitVec 8) (bs : List (BitVec 8)) :
    countLines (b :: bs) = (if b == 0x0a#8 then 1#64 else 0#64) + countLines bs := by
  simpa [countLines] using countLines_append [b] bs

private theorem sumBytes_cons (b : BitVec 8) (bs : List (BitVec 8)) :
    sumBytes (b :: bs) = b.zeroExtend 64 + sumBytes bs := by
  simpa [sumBytes] using sumBytes_append [b] bs

private theorem eval_cmp_x10_10 {pc : BitVec 64} {rb : MachineRegs} {b : BitVec 8}
    (hx10 : rb.x10 = b.zeroExtend 64) :
    ∃ ps : PState, ps.z = (b == 0x0a#8) ∧
      evalPureWord? pc 0xf100295f#32 rb = some (pc + 4#64, { rb with pstate := ps }) := by
  have hz : (b.zeroExtend 64 == 0xa#64) = (b == 0x0a#8) := by
    by_cases h : b = 0x0a#8
    · subst h; decide
    · have h1 : (b == 0x0a#8) = false := beq_false_of_ne h
      have h2 : (b.zeroExtend 64 == 0xa#64) = false := beq_false_of_ne fun heq =>
        h (by simpa using congrArg (BitVec.truncate 8) heq)
      rw [h1, h2]
  have hdec : Arm64.decode 0xf100295f#32 = some (.addSubImm .W64 .SUBS .xzr .x10 0xa#12 false) := by decide
  refine ⟨AtomSep.subPState (b.zeroExtend 64) 0xa#64, ?_, ?_⟩
  · rw [AtomSep.subPState_z, hz]
  · dsimp only [evalPureWord?]; rw [hdec]
    simp only [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
      AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
      MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr, hx10,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.setPState]
    rfl

private theorem eval_cinc_x9_eq {pc : BitVec 64} {rb : MachineRegs} {c : Bool}
    (hz : rb.pstate.z = c) :
    evalPureWord? pc 0x9a891529#32 rb =
      some (pc + 4#64, { rb with x9 := rb.x9 + if c then 1#64 else 0#64 }) := by
  have hdec : Arm64.decode 0x9a891529#32 = some (.condSelect .W64 .CSINC .x9 .x9 .x9 .NE) := by decide
  dsimp only [evalPureWord?]; rw [hdec]
  cases c <;> simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalCondSelectPure,
    ConditionHolds, hz, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
    MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem eval_subs_x1_1 {pc : BitVec 64} {rb : MachineRegs} {n : Nat}
    (hx1 : rb.x1 = BitVec.ofNat 64 (n + 1)) (hn : n + 1 < 2 ^ 64) :
    ∃ ps : PState, ps.z = decide (n = 0) ∧
      evalPureWord? pc 0xf1000421#32 rb =
        some (pc + 4#64, { rb with x1 := BitVec.ofNat 64 n, pstate := ps }) := by
  have hsub : BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by bv_omega
  have hz : (BitVec.ofNat 64 (n + 1) == 1#64) = decide (n = 0) := by
    by_cases h0 : n = 0
    · subst h0; decide
    · have hne : BitVec.ofNat 64 (n + 1) ≠ 1#64 := fun heq => by
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this; omega
      simp [beq_false_of_ne hne, h0]
  have hdec : Arm64.decode 0xf1000421#32 = some (.addSubImm .W64 .SUBS .x1 .x1 1#12 false) := by decide
  refine ⟨AtomSep.subPState (BitVec.ofNat 64 (n + 1)) 1#64, ?_, ?_⟩
  · rw [AtomSep.subPState_z, hz]
  · dsimp only [evalPureWord?]; rw [hdec]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
      AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
      MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr, hx1, hsub,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, MachineRegs.setPState]

private theorem eval_bne_loop {pc : BitVec 64} {rb : MachineRegs} {isZero : Bool}
    (hz : rb.pstate.z = isZero) :
    evalPureWord? (pc + 32#64) 0x54ffff61#32 rb =
      some (if isZero then pc + 36#64 else pc + 12#64, rb) := by
  have hback : pc + 32#64 + 0xffffffffffffffec#64 = pc + 12#64 := by bv_omega
  have hfwd : pc + 32#64 + 4#64 = pc + 36#64 := by bv_omega
  dsimp only [evalPureWord?]
  rw [show Arm64.decode 0x54ffff61#32 = some (.bCond .NE 0xffffffffffffffec#64) by decide]
  cases isZero <;> simp [isPureRegInstr, AtomSep.evalPureInstr?, ConditionHolds, hz, hback, hfwd]

private theorem eval_cbz_x1 {pc : BitVec 64} {rb : MachineRegs} {n : Nat}
    (hx1 : rb.x1 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    evalPureWord? pc 0xb4000141#32 rb =
      some (if n = 0 then pc + 40#64 else pc + 4#64, rb) := by
  dsimp only [evalPureWord?]
  rw [show Arm64.decode 0xb4000141#32 = some (.cbz .W64 false .x1 0x28#64) by decide]
  by_cases h0 : n = 0
  · subst h0; simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg,
      MachineRegs.readReg64, MachineRegs.readGpr, hx1]
  · have hne : BitVec.ofNat 64 n ≠ 0#64 := fun heq => by
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this; exact h0 this
    simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg,
      MachineRegs.readReg64, MachineRegs.readGpr, hx1, beq_false_of_ne hne, h0]

private theorem pure_intro_emp {Extra : Nat → Iris.GFunctor} {φ : Prop} (h : φ) :
    iprop(emp : MtIPropFor Extra) ⊢ ⌜φ⌝ :=
  BI.pure_intro h

private theorem count_chunk_epilogue {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc outLines outSum oldL oldS : BitVec 64} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hx2 : rb.x2 = outLines) (hx3 : rb.x3 = outSum) :
    iprop(codeWords (Extra := Extra) pc countChunkWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsTo64 outLines (.own 1) oldL ∗ ptsTo64 outSum (.own 1) oldS ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            ptsTo64 outLines (.own 1) rb.x9 -∗ ptsTo64 outSum (.own 1) rb.x8 -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E (pc + 48#64) := by
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hL, ⟨hS, hK⟩⟩⟩⟩⟩⟩
  have ha12 : (pc + 48#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha13 : (pc + 52#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha14 : (pc + 56#64).toNat % 4 = 0 := mod4_add halign (by decide)
  mt_apply (entails_cut (codeWords_lookup (pc := pc) (addr := pc + 48#64) (ws := countChunkWords) 12 rfl (by bv_omega)))
  mt_splitl []; (focus mt_exact hCode); mt_intro #hC12
  mt_apply (entails_cut (codeWords_lookup (pc := pc) (addr := pc + 52#64) (ws := countChunkWords) 13 rfl (by bv_omega)))
  mt_splitl []; (focus mt_exact hCode); mt_intro #hC13
  mt_apply (entails_cut (codeWords_lookup (pc := pc) (addr := pc + 56#64) (ws := countChunkWords) 14 rfl (by bv_omega)))
  mt_splitl []; (focus mt_exact hCode); mt_intro #hC14
  mt_apply (wpStop_str64_off (Extra := Extra) (word := 0xf9000049#32) (ea := outLines) (off := 0#64) (rn := .x2) (rt := .x9) (old := oldL) (r := r)
    ha12 (by decide) (by decide) (by change rb.x2 + 0#64 = outLines; rw [hx2]; bv_omega))
  mt_frame; mt_intro hR hEx hL
  rw [show pc + 48#64 + 4#64 = pc + 52#64 by bv_omega]
  mt_apply (wpStop_str64_off (Extra := Extra) (word := 0xf9000068#32) (ea := outSum) (off := 0#64) (rn := .x3) (rt := .x8) (old := oldS) (r := none)
    ha13 (by decide) (by decide) (by change rb.x3 + 0#64 = outSum; rw [hx3]; bv_omega))
  mt_frame; mt_intro hR hEx hS
  rw [show pc + 52#64 + 4#64 = pc + 56#64 by bv_omega]
  have hret : evalPureWord? (pc + 56#64) 0xd65f03c0#32 rb = some (rb.x30, rb) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0xd65f03c0#32 = some (.ret .x30) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr]
  mt_step using hret
  mt_apply (entails_cut (pure_intro_emp (Extra := Extra) (PreservesCalleeRegs.refl rb)))
  mt_splitl []; (focus mt_frame); mt_intro hCal
  mt_specialize hK with %rb hCal hR hEx hL hS
  mt_exact hK

private theorem count_chunk_loop {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc outLines outSum oldL oldS : BitVec 64} {dq : DFrac}
    (bs : List (BitVec 8)) (hne : bs ≠ []) (hlen : bs.length < 2 ^ 64)
    {ptr : BitVec 64} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hx0 : rb.x0 = ptr) (hx1 : rb.x1 = BitVec.ofNat 64 bs.length)
    (hx2 : rb.x2 = outLines) (hx3 : rb.x3 = outSum) :
    iprop(codeWords (Extra := Extra) pc countChunkWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToBytes ptr dq bs ∗ ptsTo64 outLines (.own 1) oldL ∗ ptsTo64 outSum (.own 1) oldS ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            ptsToBytes ptr dq bs -∗
            ptsTo64 outLines (.own 1) (rb.x9 + countLines bs) -∗
            ptsTo64 outSum (.own 1) (rb.x8 + sumBytes bs) -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E (pc + 12#64) := by
  induction bs generalizing ptr rb with
  | nil => exact absurd rfl hne
  | cons b rest ih =>
    mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hBuf, ⟨hL, ⟨hS, hK⟩⟩⟩⟩⟩⟩⟩
    have hlen_cons : rest.length + 1 < 2 ^ 64 := by simpa using hlen
    have ha3 : (pc + 12#64).toNat % 4 = 0 := mod4_add halign (by decide)
    mt_apply (entails_cut (codeWords_lookup (pc := pc) (addr := pc + 12#64) (ws := countChunkWords) 3 rfl (by bv_omega)))
    mt_splitl []; (focus mt_exact hCode); mt_intro #hC3
    mt_apply (entails_cut (codeWords_lookup (pc := pc) (addr := pc + 16#64) (ws := countChunkWords) 4 rfl (by bv_omega)))
    mt_splitl []; (focus mt_exact hCode); mt_intro #hC4
    mt_apply (entails_cut (codeWords_lookup (pc := pc) (addr := pc + 20#64) (ws := countChunkWords) 5 rfl (by bv_omega)))
    mt_splitl []; (focus mt_exact hCode); mt_intro #hC5
    mt_apply (entails_cut (codeWords_lookup (pc := pc) (addr := pc + 24#64) (ws := countChunkWords) 6 rfl (by bv_omega)))
    mt_splitl []; (focus mt_exact hCode); mt_intro #hC6
    mt_apply (entails_cut (codeWords_lookup (pc := pc) (addr := pc + 28#64) (ws := countChunkWords) 7 rfl (by bv_omega)))
    mt_splitl []; (focus mt_exact hCode); mt_intro #hC7
    mt_apply (entails_cut (codeWords_lookup (pc := pc) (addr := pc + 32#64) (ws := countChunkWords) 8 rfl (by bv_omega)))
    mt_splitl []; (focus mt_exact hCode); mt_intro #hC8
    mt_apply (entails_cut (ptsToBytes_cons (addr := ptr) (dq := dq) (b := b) (bs := rest) (by omega)).1)
    mt_splitl [hBuf]; (focus mt_exact hBuf); mt_intro ⟨hB0, hRest⟩
    mt_apply (wpStop_ldrb_postIdx (Extra := Extra) (word := 0x3840140a#32) (ea := ptr) (off := 1#64) (rn := .x0) (rt := .x10) (dq := dq) (b := b)
      ha3 (by decide) (by decide) (by change rb.x0 = ptr; exact hx0))
    mt_frame; mt_intro hR hB0
    have hrb1_eq : (rb.writeReg64 .x0 (ptr + 1#64)).writeReg .W32 .x10 (b.zeroExtend 64) =
        { rb with x0 := ptr + 1#64, x10 := b.zeroExtend 64 } := by
      simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
    mt_apply (entails_cut (entails_of_eq (show regsOwnAt (Extra := Extra) tid
      ((rb.writeReg64 .x0 (ptr + 1#64)).writeReg .W32 .x10 (b.zeroExtend 64)) =
      regsOwnAt tid { rb with x0 := ptr + 1#64, x10 := b.zeroExtend 64 } by rw [hrb1_eq])))
    mt_splitl [hR]; (focus mt_exact hR); mt_intro hR
    rw [show pc + 12#64 + 4#64 = pc + 16#64 by bv_omega]
    let rb1 : MachineRegs := { rb with x0 := ptr + 1#64, x10 := b.zeroExtend 64 }
    obtain ⟨ps1, hps1, hev4⟩ := eval_cmp_x10_10 (pc := pc + 16#64) (rb := rb1) (b := b) rfl
    mt_step using hev4
    rw [show pc + 16#64 + 4#64 = pc + 20#64 by bv_omega]
    let rb2 : MachineRegs := { rb1 with pstate := ps1 }
    have hev5 : evalPureWord? (pc + 20#64) 0x8b0a0108#32 rb2 =
        some (pc + 24#64, { rb2 with x8 := rb.x8 + b.zeroExtend 64 }) := by
      have h24 : pc + 20#64 + 4#64 = pc + 24#64 := by bv_omega
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0x8b0a0108#32 = some (.addSubShift .W64 .ADD .x8 .x8 .x10 .LSL 0) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure,
        AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, h24, shiftVal, shift64,
        MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
        MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb2, rb1]
    mt_step using hev5
    let rb3 : MachineRegs := { rb2 with x8 := rb.x8 + b.zeroExtend 64 }
    have hev6 := eval_cinc_x9_eq (pc := pc + 24#64) (rb := rb3) (c := (b == 0x0a#8)) hps1
    mt_step using hev6
    rw [show pc + 24#64 + 4#64 = pc + 28#64 by bv_omega]
    let rb4 : MachineRegs := { rb3 with x9 := rb.x9 + if b == 0x0a#8 then 1#64 else 0#64 }
    have hx1_rb4 : rb4.x1 = BitVec.ofNat 64 (rest.length + 1) := by simpa [rb4, rb3, rb2, rb1] using hx1
    obtain ⟨ps2, hps2, hev7⟩ := eval_subs_x1_1 (pc := pc + 28#64) (rb := rb4) (n := rest.length) hx1_rb4 hlen_cons
    mt_step using hev7
    rw [show pc + 28#64 + 4#64 = pc + 32#64 by bv_omega]
    let rb5 : MachineRegs := { rb4 with x1 := BitVec.ofNat 64 rest.length, pstate := ps2 }
    have hev8 := eval_bne_loop (pc := pc) (rb := rb5) (isZero := decide (rest.length = 0)) hps2
    mt_step using hev8
    have hcal : PreservesCalleeRegs rb rb5 := by simp [PreservesCalleeRegs, rb5, rb4, rb3, rb2, rb1]
    cases rest with
    | nil =>
      simp only [List.length_nil, _root_.decide_true, ↓reduceIte]
      mt_apply (entails_cut (codeWords_lookup (pc := pc) (addr := pc + 36#64) (ws := countChunkWords) 9 rfl (by bv_omega)))
      mt_splitl []; (focus mt_exact hCode); mt_intro #hC9
      have hev9 : evalPureWord? (pc + 36#64) 0x14000003#32 rb5 = some (pc + 48#64, rb5) := by
        have h48 : pc + 36#64 + 12#64 = pc + 48#64 := by bv_omega
        dsimp only [evalPureWord?]
        rw [show Arm64.decode 0x14000003#32 = some (.b 12#64) by decide]
        simp [isPureRegInstr, AtomSep.evalPureInstr?, h48]
      mt_step using hev9
      mt_apply (count_chunk_epilogue (Extra := Extra) (pc := pc) (outLines := outLines) (outSum := outSum)
        (oldL := oldL) (oldS := oldS) (rb := rb5) (r := r) halign
        (by simpa [rb5, rb4, rb3, rb2, rb1] using hx2) (by simpa [rb5, rb4, rb3, rb2, rb1] using hx3))
      mt_frame; mt_intro %rb' %hcal' hR hEx hL hS
      mt_apply (entails_cut (ptsToBytes_cons (addr := ptr) (dq := dq) (b := b) (bs := []) (by decide)).2)
      mt_splitl [hB0, hRest]; (focus mt_frame); mt_intro hBuf'
      have hcl1 : rb5.x9 = rb.x9 + countLines [b] := by simp [rb5, rb4, countLines]
      have hsb1 : rb5.x8 = rb.x8 + sumBytes [b] := by simp [rb5, rb4, rb3, sumBytes]
      mt_apply (entails_cut (entails_of_eq (show ptsTo64 (Extra := Extra) outLines (.own 1) rb5.x9 =
        ptsTo64 outLines (.own 1) (rb.x9 + countLines [b]) by rw [hcl1])))
      mt_splitl [hL]; (focus mt_exact hL); mt_intro hL
      mt_apply (entails_cut (entails_of_eq (show ptsTo64 (Extra := Extra) outSum (.own 1) rb5.x8 =
        ptsTo64 outSum (.own 1) (rb.x8 + sumBytes [b]) by rw [hsb1])))
      mt_splitl [hS]; (focus mt_exact hS); mt_intro hS
      mt_apply (entails_cut (pure_intro_emp (Extra := Extra) (PreservesCalleeRegs.trans hcal hcal')))
      mt_splitl []; (focus mt_frame); mt_intro hCal
      mt_specialize hK with %rb' hCal hR hEx hBuf' hL hS
      mt_exact hK
    | cons b2 rest2 =>
      have hne0 : decide ((b2 :: rest2).length = 0) = false := by simp
      rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
      mt_apply (ih (List.cons_ne_nil b2 rest2) (by simp only [List.length_cons] at hlen_cons ⊢; omega)
        (ptr := ptr + 1#64) (rb := rb5)
        rfl rfl (by simpa [rb5, rb4, rb3, rb2, rb1] using hx2) (by simpa [rb5, rb4, rb3, rb2, rb1] using hx3))
      mt_frame; mt_intro %rb' %hcal' hR hEx hRest' hL hS
      mt_apply (entails_cut (ptsToBytes_cons (addr := ptr) (dq := dq) (b := b) (bs := b2 :: rest2) (by omega)).2)
      mt_splitl [hB0, hRest']; (focus mt_frame); mt_intro hBuf'
      have hcl_eq : rb5.x9 + countLines (b2 :: rest2) = rb.x9 + countLines (b :: b2 :: rest2) := by
        simp only [rb5, rb4, countLines_cons]; bv_omega
      have hsb_eq : rb5.x8 + sumBytes (b2 :: rest2) = rb.x8 + sumBytes (b :: b2 :: rest2) := by
        simp only [rb5, rb4, rb3, sumBytes_cons]; bv_omega
      mt_apply (entails_cut (entails_of_eq (show ptsTo64 (Extra := Extra) outLines (.own 1) (rb5.x9 + countLines (b2 :: rest2)) =
        ptsTo64 outLines (.own 1) (rb.x9 + countLines (b :: b2 :: rest2)) by rw [hcl_eq])))
      mt_splitl [hL]; (focus mt_exact hL); mt_intro hL
      mt_apply (entails_cut (entails_of_eq (show ptsTo64 (Extra := Extra) outSum (.own 1) (rb5.x8 + sumBytes (b2 :: rest2)) =
        ptsTo64 outSum (.own 1) (rb.x8 + sumBytes (b :: b2 :: rest2)) by rw [hsb_eq])))
      mt_splitl [hS]; (focus mt_exact hS); mt_intro hS
      mt_apply (entails_cut (pure_intro_emp (Extra := Extra) (PreservesCalleeRegs.trans hcal hcal')))
      mt_splitl []; (focus mt_frame); mt_intro hCal
      mt_specialize hK with %rb' hCal hR hEx hBuf' hL hS
      mt_exact hK

/-- Placement-generic, `{Extra}`-polymorphic specification for `count_chunk` (arbitrary `dq`). -/
public theorem count_chunk_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc ptr outLines outSum oldL oldS : BitVec 64} {dq : DFrac} {bs : List (BitVec 8)}
    {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hlen : bs.length < 2 ^ 64)
    (hx0 : rb.x0 = ptr) (hx1 : rb.x1 = BitVec.ofNat 64 bs.length)
    (hx2 : rb.x2 = outLines) (hx3 : rb.x3 = outSum) :
    iprop(codeWords (Extra := Extra) pc countChunkWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToBytes ptr dq bs ∗ ptsTo64 outLines (.own 1) oldL ∗ ptsTo64 outSum (.own 1) oldS ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            ptsToBytes ptr dq bs -∗
            ptsTo64 outLines (.own 1) (countLines bs) -∗
            ptsTo64 outSum (.own 1) (sumBytes bs) -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hBuf, ⟨hL, ⟨hS, hK⟩⟩⟩⟩⟩⟩⟩
  have hev0 := eval_cbz_x1 (pc := pc) (rb := rb) (n := bs.length) hx1 hlen
  mt_apply (entails_cut (codeWords_lookup (pc := pc) (addr := pc) (ws := countChunkWords) 0 rfl (by bv_omega)))
  mt_splitl []; (focus mt_exact hCode); mt_intro #hC0
  mt_apply (entails_cut (codeWords_lookup (pc := pc) (addr := pc + 4#64) (ws := countChunkWords) 1 rfl (by bv_omega)))
  mt_splitl []; (focus mt_exact hCode); mt_intro #hC1
  mt_apply (entails_cut (codeWords_lookup (pc := pc) (addr := pc + 8#64) (ws := countChunkWords) 2 rfl (by bv_omega)))
  mt_splitl []; (focus mt_exact hCode); mt_intro #hC2
  mt_apply (entails_cut (codeWords_lookup (pc := pc) (addr := pc + 40#64) (ws := countChunkWords) 10 rfl (by bv_omega)))
  mt_splitl []; (focus mt_exact hCode); mt_intro #hC10
  mt_apply (entails_cut (codeWords_lookup (pc := pc) (addr := pc + 44#64) (ws := countChunkWords) 11 rfl (by bv_omega)))
  mt_splitl []; (focus mt_exact hCode); mt_intro #hC11
  mt_step using hev0
  cases bs with
  | nil =>
    simp only [List.length_nil, ↓reduceIte]
    have hev10 : evalPureWord? (pc + 40#64) 0xaa1f03e8#32 rb = some (pc + 44#64, { rb with x8 := 0#64 }) := by
      have h44 : pc + 40#64 + 4#64 = pc + 44#64 := by bv_omega
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0xaa1f03e8#32 = some (.logicalShift .W64 .ORR .x8 .xzr .xzr .LSL 0) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
        AtomSep.evalLogicalPure, AtomSep.applyOptPState, h44, shiftVal, shift64,
        MachineRegs.readReg, MachineRegs.readReg64,
        MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
    mt_step using hev10
    let rb0a : MachineRegs := { rb with x8 := 0#64 }
    let rb0 : MachineRegs := { rb with x8 := 0#64, x9 := 0#64 }
    have hev11 : evalPureWord? (pc + 44#64) 0xaa1f03e9#32 rb0a = some (pc + 48#64, rb0) := by
      have h48 : pc + 44#64 + 4#64 = pc + 48#64 := by bv_omega
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0xaa1f03e9#32 = some (.logicalShift .W64 .ORR .x9 .xzr .xzr .LSL 0) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
        AtomSep.evalLogicalPure, AtomSep.applyOptPState, h48, shiftVal, shift64, rb0a, rb0,
        MachineRegs.readReg, MachineRegs.readReg64,
        MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
    mt_step using hev11
    mt_apply (count_chunk_epilogue (Extra := Extra) (pc := pc) (outLines := outLines) (outSum := outSum)
      (oldL := oldL) (oldS := oldS) (rb := rb0) (r := r) halign
      (by simpa [rb0] using hx2) (by simpa [rb0] using hx3))
    mt_frame; mt_intro %rb' %hcal' hR hEx hL hS
    have hcal0 : PreservesCalleeRegs rb rb0 := by simp [PreservesCalleeRegs, rb0]
    mt_apply (entails_cut (pure_intro_emp (Extra := Extra) (PreservesCalleeRegs.trans hcal0 hcal')))
    mt_splitl []; (focus mt_frame); mt_intro hCal
    mt_specialize hK with %rb' hCal hR hEx hBuf hL hS
    mt_exact hK
  | cons b rest =>
    have hne0 : (b :: rest).length ≠ 0 := by simp
    simp only [hne0, ↓reduceIte]
    have hev1 : evalPureWord? (pc + 4#64) 0xaa1f03e9#32 rb = some (pc + 8#64, { rb with x9 := 0#64 }) := by
      have h8 : pc + 4#64 + 4#64 = pc + 8#64 := by bv_omega
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0xaa1f03e9#32 = some (.logicalShift .W64 .ORR .x9 .xzr .xzr .LSL 0) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
        AtomSep.evalLogicalPure, AtomSep.applyOptPState, h8, shiftVal, shift64,
        MachineRegs.readReg, MachineRegs.readReg64,
        MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
    mt_step using hev1
    let rb0a : MachineRegs := { rb with x9 := 0#64 }
    let rb0 : MachineRegs := { rb with x9 := 0#64, x8 := 0#64 }
    have hev2 : evalPureWord? (pc + 8#64) 0xaa1f03e8#32 rb0a = some (pc + 12#64, rb0) := by
      have h12 : pc + 8#64 + 4#64 = pc + 12#64 := by bv_omega
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0xaa1f03e8#32 = some (.logicalShift .W64 .ORR .x8 .xzr .xzr .LSL 0) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
        AtomSep.evalLogicalPure, AtomSep.applyOptPState, h12, shiftVal, shift64, rb0a, rb0,
        MachineRegs.readReg, MachineRegs.readReg64,
        MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
    mt_step using hev2
    mt_apply (count_chunk_loop (Extra := Extra) (pc := pc) (outLines := outLines) (outSum := outSum)
      (oldL := oldL) (oldS := oldS) (dq := dq) (b :: rest) (List.cons_ne_nil b rest) hlen
      (ptr := ptr) (rb := rb0) (r := r) halign
      (by simpa [rb0] using hx0) (by simpa [rb0] using hx1)
      (by simpa [rb0] using hx2) (by simpa [rb0] using hx3))
    mt_frame; mt_intro %rb' %hcal' hR hEx hBuf' hL hS
    have hcal0 : PreservesCalleeRegs rb rb0 := by simp [PreservesCalleeRegs, rb0]
    mt_apply (entails_cut (entails_of_eq (show ptsTo64 (Extra := Extra) outLines (.own 1) (rb0.x9 + countLines (b :: rest)) =
      ptsTo64 outLines (.own 1) (countLines (b :: rest)) by simp [rb0])))
    mt_splitl [hL]; (focus mt_exact hL); mt_intro hL
    mt_apply (entails_cut (entails_of_eq (show ptsTo64 (Extra := Extra) outSum (.own 1) (rb0.x8 + sumBytes (b :: rest)) =
      ptsTo64 outSum (.own 1) (sumBytes (b :: rest)) by simp [rb0])))
    mt_splitl [hS]; (focus mt_exact hS); mt_intro hS
    mt_apply (entails_cut (pure_intro_emp (Extra := Extra) (PreservesCalleeRegs.trans hcal0 hcal')))
    mt_splitl []; (focus mt_frame); mt_intro hCal
    mt_specialize hK with %rb' hCal hR hEx hBuf' hL hS
    mt_exact hK

end CountChunk

end CaseStudies.MiniThreadRT.Proofs.Programs.ParallelCountHelpers
