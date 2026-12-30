/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Syntax -- proof-setup: allow-public-import

/-!
# Uniform Heap Representation and Frame Relation (`WordRAMVM.FunVM.Repr`)

Defines the uniform tagged heap layout `ReprFVal` mapping `FunVM` values (`FVal`) into `WordRAMVM`
memory `[lo, hp)` and the frame correspondence `FrameRel` mapping local variable environments
`FEnv` into frame slots `[fp, fp + nLocals)`:

* Nil `FVal.list []` is represented directly as null pointer `0` (`0` heap words).
* Heap-allocated values begin at `[lo, hp)` with a 1-word tag (`0 = unit`, `1 = bool`, `2 = nat`,
  `3 = bytes`, `4 = tuple`, `5 = tagged`, `6 = cons`).
* Proves memory agreement (`ReprFVal.agree`), heap monotonicity (`ReprFVal.mono_hp`), word-fit
  extraction (`ReprFVal.fitsW`, `ReprFVal.ptr_fits`), pointer bounds (`ReprFVal.ptr_lt_hp`,
  `ReprFVal.ptr_eq_zero_iff`), constructor inversion and allocation helpers, and frame update /
  disjointness lemmas (`FrameRel.update`, `FrameRel.mono_heap`, `FrameRel.frame_disjoint`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Repr

open MainSecurity (Fits)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FVal FEnv mkCalleeEnv)

/-! ## 1. Uniform Heap Representation (`ReprFVal`) -/

/-- Uniform tagged heap representation of an `FVal` at pointer `ptr` inside memory region
`[lo, hp)` at word width `w`. -/
inductive ReprFVal (w : Nat) (mem : Nat → Nat) (lo hp : Nat) : Nat → FVal → Prop where
  | unit {ptr : Nat}
      (hlo : lo ≤ ptr) (hhi : ptr + 1 ≤ hp) (htag : mem ptr = 0) :
      ReprFVal w mem lo hp ptr .unit
  | bool {ptr : Nat} {b : Bool}
      (hlo : lo ≤ ptr) (hhi : ptr + 2 ≤ hp) (htag : mem ptr = 1)
      (hval : mem (ptr + 1) = if b then 1 else 0) :
      ReprFVal w mem lo hp ptr (.bool b)
  | nat {ptr n : Nat}
      (hlo : lo ≤ ptr) (hhi : ptr + 2 ≤ hp) (htag : mem ptr = 2)
      (hval : mem (ptr + 1) = n) (hfit : Fits w n) :
      ReprFVal w mem lo hp ptr (.nat n)
  | bytes {ptr : Nat} {bs : List UInt8}
      (hlo : lo ≤ ptr) (hhi : ptr + 2 + bs.length ≤ hp) (htag : mem ptr = 3)
      (hlen : mem (ptr + 1) = bs.length) (hfit : Fits w bs.length)
      (hdata : ∀ i (hi : i < bs.length), mem (ptr + 2 + i) = bs[i].toNat) :
      ReprFVal w mem lo hp ptr (.bytes bs)
  | tuple {ptr : Nat} {vs : List FVal}
      (hlo : lo ≤ ptr) (hhi : ptr + 2 + vs.length ≤ hp) (htag : mem ptr = 4)
      (hlen : mem (ptr + 1) = vs.length) (hfit : Fits w vs.length)
      (helems : ∀ i (hi : i < vs.length), ReprFVal w mem lo hp (mem (ptr + 2 + i)) vs[i]) :
      ReprFVal w mem lo hp ptr (.tuple vs)
  | tagged {ptr t : Nat} {v : FVal}
      (hlo : lo ≤ ptr) (hhi : ptr + 3 ≤ hp) (htag : mem ptr = 5)
      (ht : mem (ptr + 1) = t) (hfit : Fits w t)
      (hpay : ReprFVal w mem lo hp (mem (ptr + 2)) v) :
      ReprFVal w mem lo hp ptr (.tagged t v)
  | nil :
      ReprFVal w mem lo hp 0 (.list [])
  | cons {ptr : Nat} {x : FVal} {xs : List FVal}
      (hlo : lo ≤ ptr) (hhi : ptr + 3 ≤ hp) (htag : mem ptr = 6)
      (hhd : ReprFVal w mem lo hp (mem (ptr + 1)) x)
      (htl : ReprFVal w mem lo hp (mem (ptr + 2)) (.list xs)) :
      ReprFVal w mem lo hp ptr (.list (x :: xs))

/-! ## 2. Memory Agreement, Monotonicity, and Bounds -/

/-- If `mem2` agrees with `mem1` on `[lo, hp1)` and `hp1 ≤ hp2`, then any heap value represented
in `mem1` remains identically represented in `mem2` at `[lo, hp2)`. -/
theorem ReprFVal.agree {w lo hp1 hp2 ptr : Nat} {mem1 mem2 : Nat → Nat} {v : FVal}
    (h : ReprFVal w mem1 lo hp1 ptr v)
    (hAgree : ∀ a, lo ≤ a → a < hp1 → mem2 a = mem1 a)
    (hHp : hp1 ≤ hp2) :
    ReprFVal w mem2 lo hp2 ptr v := by
  induction h with
  | unit hlo hhi htag =>
      exact .unit hlo (by omega) (by rw [hAgree _ hlo (by omega), htag])
  | bool hlo hhi htag hval =>
      exact .bool hlo (by omega)
        (by rw [hAgree _ hlo (by omega), htag])
        (by rw [hAgree _ (by omega) (by omega), hval])
  | nat hlo hhi htag hval hfit =>
      exact .nat hlo (by omega)
        (by rw [hAgree _ hlo (by omega), htag])
        (by rw [hAgree _ (by omega) (by omega), hval]) hfit
  | bytes hlo hhi htag hlen hfit hdata =>
      exact .bytes hlo (by omega)
        (by rw [hAgree _ hlo (by omega), htag])
        (by rw [hAgree _ (by omega) (by omega), hlen]) hfit
        (fun i hi => by rw [hAgree _ (by omega) (by omega), hdata i hi])
  | tuple hlo hhi htag hlen hfit _ ih =>
      exact .tuple hlo (by omega)
        (by rw [hAgree _ hlo (by omega), htag])
        (by rw [hAgree _ (by omega) (by omega), hlen]) hfit
        (fun i hi => by rw [hAgree _ (by omega) (by omega)]; exact ih i hi)
  | tagged hlo hhi htag ht hfit _ ih =>
      exact .tagged hlo (by omega)
        (by rw [hAgree _ hlo (by omega), htag])
        (by rw [hAgree _ (by omega) (by omega), ht]) hfit
        (by rw [hAgree _ (by omega) (by omega)]; exact ih)
  | nil => exact .nil
  | cons hlo hhi htag _ _ ihHd ihTl =>
      exact .cons hlo (by omega)
        (by rw [hAgree _ hlo (by omega), htag])
        (by rw [hAgree _ (by omega) (by omega)]; exact ihHd)
        (by rw [hAgree _ (by omega) (by omega)]; exact ihTl)

/-- Monotonicity of `ReprFVal` when growing the heap pointer `hp1 ≤ hp2` with memory unchanged on
`[lo, hp1)`. -/
theorem ReprFVal.mono_hp {w lo hp1 hp2 ptr : Nat} {mem1 mem2 : Nat → Nat} {v : FVal}
    (h : ReprFVal w mem1 lo hp1 ptr v)
    (hHp : hp1 ≤ hp2)
    (hPres : ∀ a, lo ≤ a → a < hp1 → mem2 a = mem1 a) :
    ReprFVal w mem2 lo hp2 ptr v :=
  h.agree hPres hHp

/-- Monotonicity of `ReprFVal` in `hp` on the same memory. -/
theorem ReprFVal.mono_hp_same {w lo hp1 hp2 ptr : Nat} {mem : Nat → Nat} {v : FVal}
    (h : ReprFVal w mem lo hp1 ptr v) (hHp : hp1 ≤ hp2) :
    ReprFVal w mem lo hp2 ptr v :=
  h.agree (fun _ _ _ => rfl) hHp

/-- Monotonicity of `ReprFVal` when lowering the heap base `lo2 ≤ lo1`. -/
theorem ReprFVal.mono_lo {w lo1 lo2 hp ptr : Nat} {mem : Nat → Nat} {v : FVal}
    (h : ReprFVal w mem lo1 hp ptr v) (hLo : lo2 ≤ lo1) :
    ReprFVal w mem lo2 hp ptr v := by
  induction h with
  | unit hlo hhi htag => exact .unit (by omega) hhi htag
  | bool hlo hhi htag hval => exact .bool (by omega) hhi htag hval
  | nat hlo hhi htag hval hfit => exact .nat (by omega) hhi htag hval hfit
  | bytes hlo hhi htag hlen hfit hdata => exact .bytes (by omega) hhi htag hlen hfit hdata
  | tuple hlo hhi htag hlen hfit _ ih => exact .tuple (by omega) hhi htag hlen hfit ih
  | tagged hlo hhi htag ht hfit _ ih => exact .tagged (by omega) hhi htag ht hfit ih
  | nil => exact .nil
  | cons hlo hhi htag _ _ ihHd ihTl => exact .cons (by omega) hhi htag ihHd ihTl

/-- Updating memory outside `[lo, hp)` preserves every `ReprFVal`. -/
theorem ReprFVal.update_outside {w lo hp ptr a val : Nat} {mem : Nat → Nat} {v : FVal}
    (h : ReprFVal w mem lo hp ptr v) (hout : a < lo ∨ hp ≤ a) :
    ReprFVal w (Function.update mem a val) lo hp ptr v :=
  h.agree (fun _ h1 h2 => Function.update_of_ne (by omega) val mem) (Nat.le_refl hp)

/-- Every heap-represented value satisfies `FVal.fitsW w`. -/
theorem ReprFVal.fitsW {w lo hp ptr : Nat} {mem : Nat → Nat} {v : FVal}
    (h : ReprFVal w mem lo hp ptr v) : v.fitsW w := by
  induction h with
  | unit => trivial
  | bool => trivial
  | nat _ _ _ _ hfit => exact hfit
  | bytes _ _ _ _ hfit _ => exact hfit
  | tuple _ _ _ _ hfit _ ih =>
      exact ⟨hfit, (FVal.fitsWList_iff_getElem w _).mpr ih⟩
  | tagged _ _ _ _ hfit _ ih =>
      exact ⟨hfit, ih⟩
  | nil => trivial
  | cons _ _ _ _ _ ihHd ihTl =>
      exact ⟨ihHd, ihTl⟩

/-- Every non-nil heap value has its pointer strictly within `[lo, hp)`. -/
theorem ReprFVal.ptr_lt_hp {w lo hp ptr : Nat} {mem : Nat → Nat} {v : FVal}
    (h : ReprFVal w mem lo hp ptr v) (hne : v ≠ .list []) :
    lo ≤ ptr ∧ ptr < hp := by
  cases h with
  | unit hlo hhi => exact ⟨hlo, by omega⟩
  | bool hlo hhi => exact ⟨hlo, by omega⟩
  | nat hlo hhi => exact ⟨hlo, by omega⟩
  | bytes hlo hhi => exact ⟨hlo, by omega⟩
  | tuple hlo hhi => exact ⟨hlo, by omega⟩
  | tagged hlo hhi => exact ⟨hlo, by omega⟩
  | nil => exact absurd rfl hne
  | cons hlo hhi => exact ⟨hlo, by omega⟩

/-- Whenever `hp` fits in `w` bits, every represented pointer `ptr` (including null `0`) fits in
`w` bits. -/
theorem ReprFVal.ptr_fits {w lo hp ptr : Nat} {mem : Nat → Nat} {v : FVal}
    (h : ReprFVal w mem lo hp ptr v) (hHp : Fits w hp) :
    Fits w ptr := by
  cases h with
  | nil =>
      change 0 < 2 ^ w
      exact Nat.two_pow_pos w
  | unit _ hhi => exact Nat.lt_of_lt_of_le (by omega) (Nat.le_of_lt hHp)
  | bool _ hhi => exact Nat.lt_of_lt_of_le (by omega) (Nat.le_of_lt hHp)
  | nat _ hhi => exact Nat.lt_of_lt_of_le (by omega) (Nat.le_of_lt hHp)
  | bytes _ hhi => exact Nat.lt_of_lt_of_le (by omega) (Nat.le_of_lt hHp)
  | tuple _ hhi => exact Nat.lt_of_lt_of_le (by omega) (Nat.le_of_lt hHp)
  | tagged _ hhi => exact Nat.lt_of_lt_of_le (by omega) (Nat.le_of_lt hHp)
  | cons _ hhi => exact Nat.lt_of_lt_of_le (by omega) (Nat.le_of_lt hHp)

/-- When `1 ≤ lo`, pointer `0` uniquely identifies the empty list `.list []`. -/
theorem ReprFVal.ptr_eq_zero_iff {w lo hp ptr : Nat} {mem : Nat → Nat} {v : FVal}
    (h : ReprFVal w mem lo hp ptr v) (hLo : 1 ≤ lo) :
    ptr = 0 ↔ v = .list [] := by
  cases h with
  | nil => simp
  | unit hlo => constructor <;> intro h0 <;> [omega; cases h0]
  | bool hlo => constructor <;> intro h0 <;> [omega; cases h0]
  | nat hlo => constructor <;> intro h0 <;> [omega; cases h0]
  | bytes hlo => constructor <;> intro h0 <;> [omega; cases h0]
  | tuple hlo => constructor <;> intro h0 <;> [omega; cases h0]
  | tagged hlo => constructor <;> intro h0 <;> [omega; cases h0]
  | cons hlo => constructor <;> intro h0 <;> [omega; cases h0]

/-! ## 3. Constructor Inversion Lemmas -/

theorem ReprFVal.unit_iff {w lo hp ptr : Nat} {mem : Nat → Nat} :
    ReprFVal w mem lo hp ptr .unit ↔ lo ≤ ptr ∧ ptr + 1 ≤ hp ∧ mem ptr = 0 := by
  constructor
  · intro h; cases h with | unit hlo hhi htag => exact ⟨hlo, hhi, htag⟩
  · rintro ⟨hlo, hhi, htag⟩; exact .unit hlo hhi htag

theorem ReprFVal.bool_iff {w lo hp ptr : Nat} {mem : Nat → Nat} {b : Bool} :
    ReprFVal w mem lo hp ptr (.bool b) ↔
      lo ≤ ptr ∧ ptr + 2 ≤ hp ∧ mem ptr = 1 ∧ mem (ptr + 1) = (if b then 1 else 0) := by
  constructor
  · intro h; cases h with | bool hlo hhi htag hval => exact ⟨hlo, hhi, htag, hval⟩
  · rintro ⟨hlo, hhi, htag, hval⟩; exact .bool hlo hhi htag hval

theorem ReprFVal.nat_iff {w lo hp ptr n : Nat} {mem : Nat → Nat} :
    ReprFVal w mem lo hp ptr (.nat n) ↔
      lo ≤ ptr ∧ ptr + 2 ≤ hp ∧ mem ptr = 2 ∧ mem (ptr + 1) = n ∧ Fits w n := by
  constructor
  · intro h; cases h with | nat hlo hhi htag hval hfit => exact ⟨hlo, hhi, htag, hval, hfit⟩
  · rintro ⟨hlo, hhi, htag, hval, hfit⟩; exact .nat hlo hhi htag hval hfit

theorem ReprFVal.bytes_iff {w lo hp ptr : Nat} {mem : Nat → Nat} {bs : List UInt8} :
    ReprFVal w mem lo hp ptr (.bytes bs) ↔
      lo ≤ ptr ∧ ptr + 2 + bs.length ≤ hp ∧ mem ptr = 3 ∧ mem (ptr + 1) = bs.length ∧
        Fits w bs.length ∧ ∀ i (hi : i < bs.length), mem (ptr + 2 + i) = bs[i].toNat := by
  constructor
  · intro h
    cases h with
    | bytes hlo hhi htag hlen hfit hdata => exact ⟨hlo, hhi, htag, hlen, hfit, hdata⟩
  · rintro ⟨hlo, hhi, htag, hlen, hfit, hdata⟩
    exact .bytes hlo hhi htag hlen hfit hdata

theorem ReprFVal.tuple_iff {w lo hp ptr : Nat} {mem : Nat → Nat} {vs : List FVal} :
    ReprFVal w mem lo hp ptr (.tuple vs) ↔
      lo ≤ ptr ∧ ptr + 2 + vs.length ≤ hp ∧ mem ptr = 4 ∧ mem (ptr + 1) = vs.length ∧
        Fits w vs.length ∧
        ∀ i (hi : i < vs.length), ReprFVal w mem lo hp (mem (ptr + 2 + i)) vs[i] := by
  constructor
  · intro h
    cases h with
    | tuple hlo hhi htag hlen hfit helems => exact ⟨hlo, hhi, htag, hlen, hfit, helems⟩
  · rintro ⟨hlo, hhi, htag, hlen, hfit, helems⟩
    exact .tuple hlo hhi htag hlen hfit helems

theorem ReprFVal.tagged_iff {w lo hp ptr t : Nat} {mem : Nat → Nat} {v : FVal} :
    ReprFVal w mem lo hp ptr (.tagged t v) ↔
      lo ≤ ptr ∧ ptr + 3 ≤ hp ∧ mem ptr = 5 ∧ mem (ptr + 1) = t ∧ Fits w t ∧
        ReprFVal w mem lo hp (mem (ptr + 2)) v := by
  constructor
  · intro h
    cases h with
    | tagged hlo hhi htag ht hfit hpay => exact ⟨hlo, hhi, htag, ht, hfit, hpay⟩
  · rintro ⟨hlo, hhi, htag, ht, hfit, hpay⟩
    exact .tagged hlo hhi htag ht hfit hpay

theorem ReprFVal.nil_iff {w lo hp ptr : Nat} {mem : Nat → Nat} :
    ReprFVal w mem lo hp ptr (.list []) ↔ ptr = 0 := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil

theorem ReprFVal.cons_iff {w lo hp ptr : Nat} {mem : Nat → Nat} {x : FVal} {xs : List FVal} :
    ReprFVal w mem lo hp ptr (.list (x :: xs)) ↔
      lo ≤ ptr ∧ ptr + 3 ≤ hp ∧ mem ptr = 6 ∧
        ReprFVal w mem lo hp (mem (ptr + 1)) x ∧
        ReprFVal w mem lo hp (mem (ptr + 2)) (.list xs) := by
  constructor
  · intro h
    cases h with
    | cons hlo hhi htag hhd htl => exact ⟨hlo, hhi, htag, hhd, htl⟩
  · rintro ⟨hlo, hhi, htag, hhd, htl⟩
    exact .cons hlo hhi htag hhd htl

theorem ReprFVal.getField {w lo hp ptr idx : Nat} {mem : Nat → Nat} {vs : List FVal}
    (h : ReprFVal w mem lo hp ptr (.tuple vs)) (hi : idx < vs.length) :
    ReprFVal w mem lo hp (mem (ptr + 2 + idx)) vs[idx] := by
  cases h with
  | tuple _ _ _ _ _ helems => exact helems idx hi

theorem ReprFVal.getPay {w lo hp ptr t : Nat} {mem : Nat → Nat} {v : FVal}
    (h : ReprFVal w mem lo hp ptr (.tagged t v)) :
    ReprFVal w mem lo hp (mem (ptr + 2)) v := by
  cases h with
  | tagged _ _ _ _ _ hpay => exact hpay

theorem ReprFVal.head_repr {w lo hp ptr : Nat} {mem : Nat → Nat} {x : FVal} {xs : List FVal}
    (h : ReprFVal w mem lo hp ptr (.list (x :: xs))) :
    ReprFVal w mem lo hp (mem (ptr + 1)) x := by
  cases h with
  | cons _ _ _ hhd _ => exact hhd

theorem ReprFVal.tail_repr {w lo hp ptr : Nat} {mem : Nat → Nat} {x : FVal} {xs : List FVal}
    (h : ReprFVal w mem lo hp ptr (.list (x :: xs))) :
    ReprFVal w mem lo hp (mem (ptr + 2)) (.list xs) := by
  cases h with
  | cons _ _ _ _ htl => exact htl

/-! ## 4. Frame Relation (`FrameRel`) and Disjointness Lemmas -/

/-- Frame invariant stating that every local variable `i < nLocals` of `env` is represented at
frame slot `mem (fp + i)` inside heap region `[lo, hp)`. -/
@[expose] def FrameRel (w : Nat) (mem : Nat → Nat) (fp lo hp nLocals : Nat) (env : FEnv) : Prop :=
  ∀ i < nLocals, ReprFVal w mem lo hp (mem (fp + i)) (env i)

/-- Writing only to addresses outside `[lo, hp1)` and outside `[fp, fp + nLocals)` (in particular,
allocating fresh heap words at `≥ hp1` or touching scratch slots) preserves `FrameRel`. -/
theorem FrameRel.mono_heap {w fp lo hp1 hp2 nLocals : Nat} {mem1 mem2 : Nat → Nat} {env : FEnv}
    (h : FrameRel w mem1 fp lo hp1 nLocals env)
    (hHp : hp1 ≤ hp2)
    (hHeap : ∀ a, lo ≤ a → a < hp1 → mem2 a = mem1 a)
    (hFrame : ∀ i < nLocals, mem2 (fp + i) = mem1 (fp + i)) :
    FrameRel w mem2 fp lo hp2 nLocals env := by
  intro i hi
  rw [hFrame i hi]
  exact (h i hi).agree hHeap hHp

/-- Updating local variable `dst < nLocals` in a disjoint frame (`fp + nLocals ≤ lo`) updates
`FrameRel` to `Function.update env dst v` while keeping all other locals intact. -/
theorem FrameRel.update {w fp lo hp nLocals dst ptr : Nat} {mem : Nat → Nat} {env : FEnv} {v : FVal}
    (h : FrameRel w mem fp lo hp nLocals env)
    (hdst : dst < nLocals)
    (hDisj : fp + nLocals ≤ lo)
    (hv : ReprFVal w mem lo hp ptr v) :
    FrameRel w (Function.update mem (fp + dst) ptr) fp lo hp nLocals (Function.update env dst v) := by
  intro i hi
  by_cases hEq : i = dst
  · subst hEq
    simp only [Function.update_self]
    exact hv.update_outside (Or.inl (by omega))
  · have hNe : fp + i ≠ fp + dst := by omega
    rw [Function.update_of_ne hNe, Function.update_of_ne hEq]
    exact (h i hi).update_outside (Or.inl (by omega))

/-- Combined heap-allocation + local-slot update rule: if `mem2` agrees with `mem1` on `[lo, hp1)`
and on all frame slots `fp + i` (`i < nLocals, i ≠ dst`), and `mem2 (fp + dst) = ptr` represents
`v` at `[lo, hp2)`, then `FrameRel` holds for `Function.update env dst v` at `hp2`. -/
theorem FrameRel.update_with_heap {w fp lo hp1 hp2 nLocals dst ptr : Nat}
    {mem1 mem2 : Nat → Nat} {env : FEnv} {v : FVal}
    (h : FrameRel w mem1 fp lo hp1 nLocals env)
    (hHp : hp1 ≤ hp2)
    (hHeap : ∀ a, lo ≤ a → a < hp1 → mem2 a = mem1 a)
    (hOther : ∀ i < nLocals, i ≠ dst → mem2 (fp + i) = mem1 (fp + i))
    (hDstMem : mem2 (fp + dst) = ptr)
    (hv : ReprFVal w mem2 lo hp2 ptr v) :
    FrameRel w mem2 fp lo hp2 nLocals (Function.update env dst v) := by
  intro i hi
  by_cases hEq : i = dst
  · subst hEq
    rw [Function.update_self, hDstMem]
    exact hv
  · rw [Function.update_of_ne hEq, hOther i hi hEq]
    exact (h i hi).agree hHeap hHp

/-- Frame-heap disjointness: when `fp + nLocals + 8 ≤ lo`, writing any local or compiler scratch
register `fp + r` (`r < nLocals + 8`) never touches heap region `[lo, hp)`. -/
theorem FrameRel.frame_disjoint {w fp lo hp nLocals r val ptr : Nat} {mem : Nat → Nat} {v : FVal}
    (hDisj : fp + nLocals + 8 ≤ lo)
    (hr : r < nLocals + 8)
    (h : ReprFVal w mem lo hp ptr v) :
    ReprFVal w (Function.update mem (fp + r) val) lo hp ptr v :=
  h.update_outside (Or.inl (by omega))

/-- Writing any compiler scratch register `fp + r` (`nLocals ≤ r < nLocals + 8`) in a disjoint
frame (`fp + nLocals + 8 ≤ lo`) preserves `FrameRel` unchanged. -/
theorem FrameRel.write_scratch {w fp lo hp nLocals r val : Nat} {mem : Nat → Nat} {env : FEnv}
    (h : FrameRel w mem fp lo hp nLocals env)
    (hDisj : fp + nLocals + 8 ≤ lo)
    (hrLo : nLocals ≤ r) (hrHi : r < nLocals + 8) :
    FrameRel w (Function.update mem (fp + r) val) fp lo hp nLocals env := by
  refine h.mono_heap (Nat.le_refl hp) ?_ ?_
  · intro a hlo _
    rw [Function.update_of_ne (by omega)]
  · intro i hi
    rw [Function.update_of_ne (by omega)]

/-- Writing to a single heap address `a ≥ hp1` preserves `FrameRel` whenever the frame is disjoint
from `[lo, hp1)` and `fp + nLocals ≤ a`. -/
theorem FrameRel.write_above_hp {w fp lo hp1 hp2 nLocals a val : Nat} {mem : Nat → Nat} {env : FEnv}
    (h : FrameRel w mem fp lo hp1 nLocals env)
    (hHp : hp1 ≤ hp2)
    (haHp : hp1 ≤ a)
    (haFrame : fp + nLocals ≤ a) :
    FrameRel w (Function.update mem a val) fp lo hp2 nLocals env := by
  refine h.mono_heap hHp ?_ ?_
  · intro b _ hlt
    rw [Function.update_of_ne (by omega)]
  · intro i hi
    rw [Function.update_of_ne (by omega)]

/-- Callee frame initialization: if argument slots `0 .. args.length - 1` hold representations of
`args.map callerEnv` and remaining local slots `args.length .. calleeLocals - 1` hold
representations of `.unit`, then `FrameRel` holds for `mkCalleeEnv (args.map callerEnv)`. -/
theorem FrameRel.callee_entry {w calleeFP lo hp calleeLocals : Nat} {mem : Nat → Nat}
    {callerEnv : FEnv} {args : List Nat}
    (hArgs : ∀ i (hi : i < args.length),
      ReprFVal w mem lo hp (mem (calleeFP + i)) (callerEnv args[i]))
    (hRest : ∀ i, args.length ≤ i → i < calleeLocals →
      ReprFVal w mem lo hp (mem (calleeFP + i)) .unit) :
    FrameRel w mem calleeFP lo hp calleeLocals (mkCalleeEnv (args.map callerEnv)) := by
  intro i hi
  unfold mkCalleeEnv
  by_cases hlt : i < args.length
  · have hLen : i < (args.map callerEnv).length := by simp [hlt]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLen, Option.getD_some,
      List.getElem_map]
    exact hArgs i hlt
  · have hGe : (args.map callerEnv).length ≤ i := by simp; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hGe, Option.getD_none]
    exact hRest i (by omega) hi

/-- Every local pointer in a `FrameRel` fits in `w` bits whenever `Fits w hp`. -/
theorem FrameRel.local_ptr_fits {w fp lo hp nLocals i : Nat} {mem : Nat → Nat} {env : FEnv}
    (h : FrameRel w mem fp lo hp nLocals env) (hi : i < nLocals) (hHp : Fits w hp) :
    Fits w (mem (fp + i)) :=
  (h i hi).ptr_fits hHp

end Computational.Proofs.WordRAMVM.FunVM.Repr
