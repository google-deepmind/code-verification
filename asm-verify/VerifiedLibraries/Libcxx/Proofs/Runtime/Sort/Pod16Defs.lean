/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Libcxx.Proofs.Pure.Introsort
public import VerifiedLibraries.Libcxx.Proofs.Containers.ElemRep

/-!
# Shared 16-Byte POD Element & Lexicographical Slice Models for `libc++` Sort Templates

Provides the shared 16-byte `(BitVec 64 × BitVec 64)` representation (`Pod16`), little-endian
array byte encoding (`pod16Bytes`, `pod16ListBytes`, `pod16ToU128`), separation-logic element
focus and range-splitting lemmas (`pod16Array_focus_elem`, `pod16Array_split_at`,
`pod16Array_split3`, `ptsTo_pod16List_va_bound`), pure unsigned byte-list lexicographical order
(`bytesLt`, `strictWeakOrder_bytesLt`), and the abstract read-only `SliceBytesReader` interface
used by both 16-byte `libc++` `<__algorithm/sort.h>` template families.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Sort

open AtomSep
open AtomSep.ABI.V2
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx

/-! ## 1. 16-Byte `(lo, hi)` POD Element & Array Byte Encoding -/

/-- A 16-byte POD struct laid out as two little-endian 64-bit words `(lo, hi)`. -/
abbrev Pod16 := BitVec 64 × BitVec 64

/-- Little-endian 16-byte encoding of a `Pod16` value. -/
@[expose] def pod16Bytes (x : Pod16) : List (BitVec 8) :=
  Arm64.leBytes64 x.1 ++ Arm64.leBytes64 x.2

/-- Pack a `Pod16` `(lo, hi)` into a 128-bit little-endian lane value matching `ldr q` / `str q`. -/
@[expose] def pod16ToU128 (x : Pod16) : BitVec 128 :=
  x.2 ++ x.1

/-- Unpack a 128-bit little-endian value into a `Pod16` `(lo, hi)`. -/
@[expose] def u128ToPod16 (v : BitVec 128) : Pod16 :=
  (v.truncate 64, (v >>> 64).truncate 64)

theorem pod16Bytes_length (x : Pod16) : (pod16Bytes x).length = 16 := by
  simp [pod16Bytes, Arm64.leBytes64]

theorem leBytes128_pod16ToU128 (x : Pod16) :
    Arm64.leBytes128 (pod16ToU128 x) = pod16Bytes x := by
  simp [pod16ToU128, pod16Bytes]

theorem u128ToPod16_pod16ToU128 (x : Pod16) :
    u128ToPod16 (pod16ToU128 x) = x := by
  rcases x with ⟨lo, hi⟩
  simp only [u128ToPod16, pod16ToU128, Prod.mk.injEq]
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hiLt
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hiLt]
    simp
  · apply BitVec.eq_of_getLsbD_eq; intro i hiLt
    have hnot : ¬ (64 + i < 64) := by omega
    have hsub : 64 + i - 64 = i := by omega
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append, hiLt, hnot, hsub]
    simp

theorem pod16ToU128_u128ToPod16 (v : BitVec 128) :
    pod16ToU128 (u128ToPod16 v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hiLt
  simp only [pod16ToU128, u128ToPod16, BitVec.getLsbD_append, BitVec.truncate_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases h : i < 64
  · simp [h]
  · have hlt : i - 64 < 64 := by omega
    have hadd : 64 + (i - 64) = i := by omega
    simp [h, hlt, hadd]

/-- Little-endian byte encoding of a contiguous array of `Pod16` elements. -/
@[expose] def pod16ListBytes (xs : List Pod16) : List (BitVec 8) :=
  xs.flatMap pod16Bytes

theorem pod16ListBytes_nil : pod16ListBytes [] = [] := rfl

theorem pod16ListBytes_cons (x : Pod16) (xs : List Pod16) :
    pod16ListBytes (x :: xs) = pod16Bytes x ++ pod16ListBytes xs := rfl

theorem pod16ListBytes_append (xs ys : List Pod16) :
    pod16ListBytes (xs ++ ys) = pod16ListBytes xs ++ pod16ListBytes ys := by
  simp [pod16ListBytes, List.flatMap_append]

theorem pod16ListBytes_length (xs : List Pod16) :
    (pod16ListBytes xs).length = 16 * xs.length := by
  induction xs with
  | nil => simp [pod16ListBytes]
  | cons x xs ih =>
      simp only [pod16ListBytes_cons, List.length_append, pod16Bytes_length, ih, List.length_cons]
      omega

theorem pod16List_decompose (xs : List Pod16) (i : Nat) (hi : i < xs.length) :
    xs = xs.take i ++ [xs[i]] ++ xs.drop (i + 1) := by
  have h1 : xs.take i ++ xs.drop i = xs := List.take_append_drop i xs
  have h2 : xs.drop i = xs[i] :: xs.drop (i + 1) := List.drop_eq_getElem_cons hi
  rw [h2] at h1
  exact h1.symm.trans (by simp)

theorem pod16List_set_decompose (xs : List Pod16) (i : Nat) (v : Pod16) (hi : i < xs.length) :
    xs.set i v = xs.take i ++ [v] ++ xs.drop (i + 1) := by
  refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
  by_cases hlt : j < i
  · rw [List.getElem_set_ne (by omega)]
    have htake : j < (xs.take i).length := by simp; omega
    have htake1 : j < (xs.take i ++ [v]).length := by simp; omega
    rw [List.getElem_append_left htake1, List.getElem_append_left htake, List.getElem_take]
  · by_cases heq : j = i
    · subst heq
      rw [List.getElem_set_self]
      have hlen : (xs.take j).length = j := by simp; omega
      have htake1 : j < (xs.take j ++ [v]).length := by simp; omega
      rw [List.getElem_append_left htake1, List.getElem_append_right (by omega)]
      simp [hlen]
    · have hgt : i < j := by omega
      rw [List.getElem_set_ne (by omega)]
      have hlen1 : (xs.take i ++ [v]).length = i + 1 := by simp; omega
      rw [List.getElem_append_right (by omega), List.getElem_drop]
      congr 1; omega

/-! ## 2. Separation-Logic Array & Element Helpers -/

/-- Ownership of a single 16-byte `Pod16` value at `p`. -/
@[expose] def ptsToPod16 (p : BitVec 64) (dq : Dfrac) (x : Pod16) : SepProp :=
  ptsTo p dq (pod16Bytes x)

theorem ptsToPod16_eq_pair64 (p : BitVec 64) (dq : Dfrac) (x : Pod16) :
    ptsTo p dq (pod16Bytes x) =
      ptsToU64 p dq x.1 ∗ ptsToU64 (p + 8#64) dq x.2 :=
  ptsTo_pair64_split p dq x.1 x.2

/-- Focus element `i` inside `ptsTo base dq (pod16ListBytes xs)` for reading or in-place update. -/
theorem pod16Array_focus_elem (base : BitVec 64) (dq : Dfrac) (xs : List Pod16)
    (i : Nat) (hi : i < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64) :
    ptsTo base dq (pod16ListBytes xs) ⊢
      ptsTo (base + BitVec.ofNat 64 (16 * i)) dq (pod16Bytes xs[i]) ∗
      (∀ₛ v : Pod16,
        ptsTo (base + BitVec.ofNat 64 (16 * i)) dq (pod16Bytes v) -∗
          ptsTo base dq (pod16ListBytes (xs.set i v))) := by
  have hdec := pod16List_decompose xs i hi
  have hbytes : pod16ListBytes xs =
      pod16ListBytes (xs.take i) ++ pod16Bytes xs[i] ++ pod16ListBytes (xs.drop (i + 1)) := by
    calc pod16ListBytes xs
        = pod16ListBytes (xs.take i ++ [xs[i]] ++ xs.drop (i + 1)) := congrArg pod16ListBytes hdec
      _ = pod16ListBytes (xs.take i) ++ pod16Bytes xs[i] ++ pod16ListBytes (xs.drop (i + 1)) := by
          rw [pod16ListBytes_append, pod16ListBytes_append, pod16ListBytes_cons, pod16ListBytes_nil,
            List.append_nil]
  have hlen1 : (pod16ListBytes (xs.take i)).length = 16 * i := by
    rw [pod16ListBytes_length, List.length_take]; omega
  have hlen3 : (pod16ListBytes (xs.drop (i + 1))).length = 16 * (xs.length - (i + 1)) := by
    rw [pod16ListBytes_length, List.length_drop]
  have hSplit :
      ptsTo base dq (pod16ListBytes xs) =
        ptsTo base dq (pod16ListBytes (xs.take i)) ∗
        ptsTo (base + BitVec.ofNat 64 (16 * i)) dq (pod16Bytes xs[i]) ∗
        ptsTo (base + BitVec.ofNat 64 (16 * i + 16)) dq (pod16ListBytes (xs.drop (i + 1))) := by
    rw [hbytes, ptsTo_split3 (by rw [hlen1, pod16Bytes_length, hlen3]; omega), hlen1, pod16Bytes_length]
  rw [hSplit]
  refine Entails.trans (Entails.of_eq (sepConj_left_comm _ _ _))
    (sepConj_mono_right _ (sepForall_intro fun v => sepImp_intro ?_))
  have hset := pod16List_set_decompose xs i v hi
  have hsetBytes : pod16ListBytes (xs.set i v) =
      pod16ListBytes (xs.take i) ++ pod16Bytes v ++ pod16ListBytes (xs.drop (i + 1)) := by
    rw [hset, pod16ListBytes_append, pod16ListBytes_append, pod16ListBytes_cons, pod16ListBytes_nil,
      List.append_nil]
  have hSplitSet :
      ptsTo base dq (pod16ListBytes (xs.set i v)) =
        ptsTo base dq (pod16ListBytes (xs.take i)) ∗
        ptsTo (base + BitVec.ofNat 64 (16 * i)) dq (pod16Bytes v) ∗
        ptsTo (base + BitVec.ofNat 64 (16 * i + 16)) dq (pod16ListBytes (xs.drop (i + 1))) := by
    rw [hsetBytes, ptsTo_split3 (by rw [hlen1, pod16Bytes_length, hlen3]; omega),
      hlen1, pod16Bytes_length]
  rw [hSplitSet]
  exact Entails.of_eq (by rw [sepConj_right_comm, sepConj_assoc])

/-- Split a `Pod16` array at index `k ≤ xs.length`. -/
theorem pod16Array_split_at (base : BitVec 64) (dq : Dfrac) (xs : List Pod16)
    (k : Nat) (hk : k ≤ xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64) :
    ptsTo base dq (pod16ListBytes xs) =
      ptsTo base dq (pod16ListBytes (xs.take k)) ∗
      ptsTo (base + BitVec.ofNat 64 (16 * k)) dq (pod16ListBytes (xs.drop k)) := by
  have h1 : pod16ListBytes xs = pod16ListBytes (xs.take k) ++ pod16ListBytes (xs.drop k) := by
    rw [← pod16ListBytes_append, List.take_append_drop]
  have hlen1 : (pod16ListBytes (xs.take k)).length = 16 * k := by
    rw [pod16ListBytes_length, List.length_take]; omega
  have hlen2 : (pod16ListBytes (xs.drop k)).length = 16 * (xs.length - k) := by
    rw [pod16ListBytes_length, List.length_drop]
  rw [h1, ptsTo_append (by rw [hlen1, hlen2]; omega), hlen1]

/-- Split a `Pod16` array into prefix `[0, k)`, element `k`, and suffix `[k+1, n)`. -/
theorem pod16Array_split3 (base : BitVec 64) (dq : Dfrac) (xs : List Pod16)
    (k : Nat) (hk : k < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64) :
    ptsTo base dq (pod16ListBytes xs) =
      ptsTo base dq (pod16ListBytes (xs.take k)) ∗
      ptsTo (base + BitVec.ofNat 64 (16 * k)) dq (pod16Bytes xs[k]) ∗
      ptsTo (base + BitVec.ofNat 64 (16 * (k + 1))) dq (pod16ListBytes (xs.drop (k + 1))) := by
  rw [pod16Array_split_at base dq xs k (Nat.le_of_lt hk) hBound]
  have hdrop : xs.drop k = xs[k] :: xs.drop (k + 1) := List.drop_eq_getElem_cons hk
  have hlen2 : (pod16ListBytes (xs.drop (k + 1))).length = 16 * (xs.length - (k + 1)) := by
    rw [pod16ListBytes_length, List.length_drop]
  rw [hdrop, pod16ListBytes_cons, ptsTo_append (by rw [pod16Bytes_length, hlen2]; omega),
    pod16Bytes_length]
  have haddr : base + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 16 =
      base + BitVec.ofNat 64 (16 * (k + 1)) := by
    rw [BitVec.add_assoc]; congr 1; bv_omega
  rw [haddr]

/-- Extract the 48-bit user-VA length bound `16 * xs.length ≤ 2^48` from `ptsTo`. -/
theorem ptsTo_pod16List_va_bound (base : BitVec 64) (dq : Dfrac) (xs : List Pod16) :
    ptsTo base dq (pod16ListBytes xs) ⊢ ⌜16 * xs.length ≤ 2 ^ 48⌝ := by
  by_cases hne : xs = []
  · subst hne
    exact pure_intro (by simp)
  · have hpos : (pod16ListBytes xs).length > 0 := by
      rw [pod16ListBytes_length]
      have : xs.length > 0 := List.length_pos_iff.mpr hne
      omega
    have hneBs : pod16ListBytes xs ≠ [] := by intro h; rw [h] at hpos; simp at hpos
    exact (ptsTo_va_bound hneBs).trans (pure_elim fun hBnd => pure_intro (by
      rw [pod16ListBytes_length] at hBnd
      dsimp only [Arm64.USER_VA_LIMIT] at hBnd
      omega))

/-- Extract `base.toNat + 16 * xs.length ≤ 2^48` when `xs ≠ []`. -/
theorem ptsTo_pod16List_va_bound_ne (base : BitVec 64) (dq : Dfrac) (xs : List Pod16)
    (hne : xs ≠ []) :
    ptsTo base dq (pod16ListBytes xs) ⊢ ⌜base.toNat + 16 * xs.length ≤ 2 ^ 48⌝ := by
  have hpos : (pod16ListBytes xs).length > 0 := by
    rw [pod16ListBytes_length]
    have : xs.length > 0 := List.length_pos_iff.mpr hne
    omega
  have hneBs : pod16ListBytes xs ≠ [] := by intro h; rw [h] at hpos; simp at hpos
  exact (ptsTo_va_bound hneBs).trans (pure_elim fun hBnd => pure_intro (by
    rw [pod16ListBytes_length] at hBnd
    dsimp only [Arm64.USER_VA_LIMIT] at hBnd
    exact hBnd))

/-- Equivalence between `CxxElemsAt 16 (fun p x => ptsTo p .full (pod16Bytes x))` and
    `ptsTo base .full (pod16ListBytes xs)` under `16 * xs.length ≤ 2^64`. -/
theorem cxxElemsAt_pod16_eq_ptsTo (base : BitVec 64) (xs : List Pod16)
    (hBound : 16 * xs.length ≤ 2 ^ 64) :
    CxxElemsAt 16 (fun p x => ptsTo p .full (pod16Bytes x)) base xs =
      ptsTo base .full (pod16ListBytes xs) := by
  induction xs generalizing base with
  | nil =>
      simp [CxxElemsAt, pod16ListBytes, ptsTo_nil]
  | cons x xs ih =>
      simp only [List.length_cons] at hBound
      simp only [CxxElemsAt, pod16ListBytes_cons]
      rw [ptsTo_append (by rw [pod16Bytes_length, pod16ListBytes_length]; omega),
        pod16Bytes_length, ih (base + BitVec.ofNat 64 16) (by omega)]

/-! ## 3. Unsigned Byte-List Lexicographical Order (`bytesLt`) -/

/-- Standard unsigned lexicographical comparison `<` on byte lists (`std::lexicographical_compare`). -/
@[expose] def bytesLt : List (BitVec 8) → List (BitVec 8) → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys =>
      if a < b then true
      else if b < a then false
      else bytesLt xs ys

theorem bytesLt_irrefl (xs : List (BitVec 8)) : bytesLt xs xs = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [bytesLt, ih]

theorem bytesLt_asymm (xs ys : List (BitVec 8)) (h : bytesLt xs ys = true) :
    bytesLt ys xs = false := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => simp [bytesLt] at h
      | cons _ _ => rfl
  | cons x xs ih =>
      cases ys with
      | nil => simp [bytesLt] at h
      | cons y ys =>
          simp only [bytesLt] at h ⊢
          by_cases hxy : x < y
          · have hyx : ¬ y < x := by bv_omega
            simp [hxy, hyx]
          · by_cases hyx : y < x
            · simp [hxy, hyx] at h
            · simp [hxy, hyx] at h ⊢
              exact ih ys h

theorem bytesLt_trans (xs ys zs : List (BitVec 8))
    (h1 : bytesLt xs ys = true) (h2 : bytesLt ys zs = true) :
    bytesLt xs zs = true := by
  induction xs generalizing ys zs with
  | nil =>
      cases ys with
      | nil => simp [bytesLt] at h1
      | cons _ _ =>
          cases zs with
          | nil => simp [bytesLt] at h2
          | cons _ _ => rfl
  | cons x xs ih =>
      cases ys with
      | nil => simp [bytesLt] at h1
      | cons y ys =>
          cases zs with
          | nil => simp [bytesLt] at h2
          | cons z zs =>
              simp only [bytesLt] at h1 h2 ⊢
              by_cases hxy : x < y
              · by_cases hyz : y < z
                · have hxz : x < z := by bv_omega
                  simp [hxz]
                · by_cases hzy : z < y
                  · simp [hyz, hzy] at h2
                  · have hyz_eq : y = z := by bv_omega
                    subst hyz_eq; simp [hxy]
              · by_cases hyx : y < x
                · simp [hxy, hyx] at h1
                · have hxy_eq : x = y := by bv_omega
                  subst hxy_eq
                  simp [hxy] at h1
                  by_cases hxz : x < z
                  · simp [hxz]
                  · by_cases hzx : z < x
                    · simp [hxz, hzx] at h2
                    · simp [hxz, hzx] at h2 ⊢
                      exact ih ys zs h1 h2

theorem bytesLt_eq_of_incomp (xs ys : List (BitVec 8))
    (hxy : bytesLt xs ys = false) (hyx : bytesLt ys xs = false) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => simp [bytesLt] at hxy
  | cons x xs ih =>
      cases ys with
      | nil => simp [bytesLt] at hyx
      | cons y ys =>
          simp only [bytesLt] at hxy hyx
          by_cases h1 : x < y
          · simp [h1] at hxy
          · by_cases h2 : y < x
            · simp [h2] at hyx
            · have hxe : x = y := by bv_omega
              subst hxe
              simp [h1] at hxy hyx
              exact congrArg (x :: ·) (ih ys hxy hyx)

theorem strictWeakOrder_bytesLt : StrictWeakOrder bytesLt where
  irrefl := bytesLt_irrefl
  asymm := fun _ _ h => bytesLt_asymm _ _ h
  trans := fun _ _ _ h1 h2 => bytesLt_trans _ _ _ h1 h2
  trans_incomp := fun _ _ _ h1 h2 h3 h4 => by
    have heq := bytesLt_eq_of_incomp _ _ h1 h2
    subst heq
    exact ⟨h3, h4⟩

/-- Loop-step lemma matching LLVM's inlined `ldrb` byte-comparison loop. -/
theorem bytesLt_drop_succ (xs ys : List (BitVec 8)) (i : Nat)
    (hx : i < xs.length) (hy : i < ys.length) :
    bytesLt (xs.drop i) (ys.drop i) =
      if xs[i] < ys[i] then true
      else if ys[i] < xs[i] then false
      else bytesLt (xs.drop (i + 1)) (ys.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hx, List.drop_eq_getElem_cons hy]
  rfl

theorem bytesLt_drop_eq_left_done (xs ys : List (BitVec 8)) (i : Nat)
    (hx : xs.length ≤ i) :
    bytesLt (xs.drop i) (ys.drop i) = decide (i < ys.length) := by
  rw [List.drop_eq_nil_of_le hx]
  cases h : ys.drop i with
  | nil =>
      have : ys.length ≤ i := List.drop_eq_nil_iff.mp h
      have hnot : ¬ i < ys.length := by omega
      simp [bytesLt, hnot]
  | cons _ _ =>
      have hlen : 0 < (ys.drop i).length := by rw [h]; simp
      rw [List.length_drop] at hlen
      have hlt : i < ys.length := by omega
      simp [bytesLt, hlt]

theorem bytesLt_drop_eq_right_done (xs ys : List (BitVec 8)) (i : Nat)
    (hy : ys.length ≤ i) :
    bytesLt (xs.drop i) (ys.drop i) = false := by
  rw [List.drop_eq_nil_of_le hy]
  cases xs.drop i <;> rfl

/-! ## 4. Abstract Read-Only Byte-Slice Reader (`SliceBytesReader`) -/

/-- Abstract read-only backing memory for 16-byte `(data, len)` slices (`Slice16`),
    supporting arbitrary fractional ownership (`Dfrac`) and overlapping/aliased slices
    inside a shared buffer via ramified single-byte focus. -/
structure SliceBytesReader where
  /-- Separation-logic assertion owning all backing byte buffers. -/
  mem : SepProp
  /-- Validity predicate on 16-byte `(data, len)` descriptors. -/
  valid : Pod16 → Prop
  /-- Mathematical byte sequence denoted by each valid descriptor. -/
  bytesOf : Pod16 → List (BitVec 8)
  /-- Descriptor length field matches the mathematical byte sequence length. -/
  len_eq : ∀ s, valid s → (bytesOf s).length = s.2.toNat
  /-- Single-byte ramified read access at offset `i < s.2.toNat` (never called when `len = 0`). -/
  byte_read : ∀ s i (hi : i < s.2.toNat) (hv : valid s),
    ∃ dq : Dfrac,
      mem ⊢
        ptsTo (s.1 + BitVec.ofNat 64 i) dq [(bytesOf s)[i]'(by rw [len_eq s hv]; exact hi)] ∗
        (ptsTo (s.1 + BitVec.ofNat 64 i) dq [(bytesOf s)[i]'(by rw [len_eq s hv]; exact hi)] -∗ mem)

/-- Unsigned lexicographical `<` induced by a `SliceBytesReader`. -/
@[expose] def SliceBytesReader.lexLt (r : SliceBytesReader) (a b : Pod16) : Bool :=
  bytesLt (r.bytesOf a) (r.bytesOf b)

theorem strictWeakOrder_lexLt (r : SliceBytesReader) : StrictWeakOrder r.lexLt :=
  strictWeakOrder_comap strictWeakOrder_bytesLt r.bytesOf

/-- Construct a `SliceBytesReader` from a single contiguous read-only backing buffer
    `ptsTo bufBase dq bufBytes` where valid slices are arbitrary (possibly overlapping)
    subranges `[off, off + len)` of `bufBytes`. Empty slices (`len = 0`) need not point
    inside `bufBase`. -/
@[expose] def SliceBytesReader.ofPtsTo (bufBase : BitVec 64) (dq : Dfrac)
    (bufBytes : List (BitVec 8)) (hBound : bufBytes.length ≤ 2 ^ 64) : SliceBytesReader where
  mem := ptsTo bufBase dq bufBytes
  valid := fun s =>
    s.2.toNat = 0 ∨
      ∃ off : Nat, s.1 = bufBase + BitVec.ofNat 64 off ∧ off + s.2.toNat ≤ bufBytes.length
  bytesOf := fun s =>
    if s.2.toNat = 0 then []
    else (bufBytes.drop (s.1 - bufBase).toNat).take s.2.toNat
  len_eq := fun s hv => by
    rcases hv with h0 | ⟨off, hptr, hle⟩
    · simp [h0]
    · by_cases h0 : s.2.toNat = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte, List.length_take, List.length_drop]
        have hoff : off < 2 ^ 64 := by omega
        have hsub : (s.1 - bufBase).toNat = off := by
          rw [hptr]
          have : bufBase + BitVec.ofNat 64 off - bufBase = BitVec.ofNat 64 off := by bv_omega
          rw [this, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt hoff
        omega
  byte_read := fun s i hi hv => by
    refine ⟨dq, ?_⟩
    rcases hv with h0 | ⟨off, hptr, hle⟩
    · omega
    · have h0 : s.2.toNat ≠ 0 := by omega
      have hoff : off < 2 ^ 64 := by omega
      have hsub : (s.1 - bufBase).toNat = off := by
        rw [hptr]
        have : bufBase + BitVec.ofNat 64 off - bufBase = BitVec.ofNat 64 off := by bv_omega
        rw [this, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt hoff
      have hidx : off + i < bufBytes.length := by omega
      have hbyte :
          ((if s.2.toNat = 0 then [] else (bufBytes.drop (s.1 - bufBase).toNat).take s.2.toNat)[i]'(by
            simp only [h0, ↓reduceIte, List.length_take, List.length_drop, hsub]; omega)) =
          bufBytes[off + i]'hidx := by
        simp [h0, hsub, List.getElem_take, List.getElem_drop]
      have haddr : s.1 + BitVec.ofNat 64 i = bufBase + BitVec.ofNat 64 (off + i) := by
        rw [hptr, BitVec.add_assoc]; congr 1; bv_omega
      rw [hbyte, haddr]
      have hdec : bufBytes =
          bufBytes.take (off + i) ++ [bufBytes[off + i]'hidx] ++ bufBytes.drop (off + i + 1) := by
        have h1 : bufBytes.take (off + i) ++ bufBytes.drop (off + i) = bufBytes :=
          List.take_append_drop (off + i) bufBytes
        have h2 : bufBytes.drop (off + i) = bufBytes[off + i]'hidx :: bufBytes.drop (off + i + 1) :=
          List.drop_eq_getElem_cons hidx
        rw [h2] at h1
        exact h1.symm.trans (by simp)
      have hlen1 : (bufBytes.take (off + i)).length = off + i := by
        rw [List.length_take]; omega
      have hlen3 : (bufBytes.drop (off + i + 1)).length = bufBytes.length - (off + i + 1) :=
        List.length_drop
      have hSplit : ptsTo bufBase dq bufBytes =
          ptsTo bufBase dq (bufBytes.take (off + i)) ∗
          ptsTo (bufBase + BitVec.ofNat 64 (off + i)) dq [bufBytes[off + i]'hidx] ∗
          ptsTo (bufBase + BitVec.ofNat 64 (off + i + 1)) dq
            (bufBytes.drop (off + i + 1)) := by
        calc ptsTo bufBase dq bufBytes
            = ptsTo bufBase dq (bufBytes.take (off + i) ++ [bufBytes[off + i]'hidx] ++
                bufBytes.drop (off + i + 1)) := congrArg (ptsTo bufBase dq) hdec
          _ = ptsTo bufBase dq (bufBytes.take (off + i)) ∗
              ptsTo (bufBase + BitVec.ofNat 64 (off + i)) dq [bufBytes[off + i]'hidx] ∗
              ptsTo (bufBase + BitVec.ofNat 64 (off + i + 1)) dq
                (bufBytes.drop (off + i + 1)) := by
              rw [ptsTo_split3 (by rw [hlen1, hlen3]; simp; omega), hlen1]
              rfl
      rw [hSplit]
      refine Entails.trans (Entails.of_eq (sepConj_left_comm _ _ _))
        (sepConj_mono_right _ (sepImp_intro (Entails.of_eq ?_)))
      rw [sepConj_right_comm, sepConj_assoc]

end VerifiedLibraries.Libcxx.Sort

end
