/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Logic.SepProp
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
import ProofLib.X86.Sep.Tactics

set_option autoImplicit false

/-!
# LLVM `libc++` ABI v1 `std::__1::basic_string<char>` Representation (`VerifiedLibraries.LibcxxX86.Proofs.Containers.StringAt`)

Separation-logic representation of LLVM `libc++` ABI v1 24-byte `std::__1::basic_string<char>` on
little-endian x86-64 (`sizeof == 24`, `alignof == 8`):
- **Short (SSO) mode** (`bs.length ≤ 22`): byte 0 = `(bs.length * 2)` (bit 0 = 0), bytes
  `1 .. bs.length` = `bs`, byte `1 + bs.length` = `0#8`, bytes `2 + bs.length .. 23` = slack.
- **Long (heap) mode** (`cap % 2 = 0`, `24 ≤ cap`, `bs.length < cap`): word 0 = `cap ||| 1`,
  word 1 = `bs.length`, word 2 = `dataPtr`, owning `bs ++ [0#8]` + slack + `block dataPtr cap`.
- Includes owning (`LibcxxStringAt`, `LibcxxStringCapLeAt`) and read-only fractional/persistent
  (`LibcxxStringRoAt`) views, tag-bit discrimination, empty construction, in-place `push_back` and
  `clear`, and destruction splitting lemmas.
-/

public section

namespace VerifiedLibraries.LibcxxX86

open AtomSep (Dfrac)
open X86
open VerifiedLibraries.Libcxx.Pure
open scoped X86.SepNotation

/-! ## 1. Internal Arithmetic & Memory-Merging Helpers -/

private theorem bv64_add_ofNat_assoc (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv64_add_1_comm (a : BitVec 64) (n : Nat) :
    a + 1#64 + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (n + 1) := by
  have h := bv64_add_ofNat_assoc a 1 n
  rwa [Nat.add_comm 1 n] at h

private theorem user_va_lt_two_pow_64 {n : Nat} (h : n ≤ X86.X86_USER_VA_LIMIT.toNat) :
    n < 2 ^ 64 := by
  have hlim : X86.X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl
  omega

private theorem ptsTo_merge_uninit {a b : BitVec 64} {xs : List (BitVec 8)} {m outCap : Nat}
    (haddr : a + BitVec.ofNat 64 xs.length = b) (hsum : xs.length + m = outCap)
    (h64 : outCap ≤ 2 ^ 64) :
    (X86.ptsTo a .full xs ∗ X86.ptsToUninit b m) ⊢ |==> X86.ptsToUninit a outCap := by
  subst haddr hsum
  refine X86.Entails.trans (X86.sepConj_mono (X86.ptsTo_to_uninit a xs) X86.Entails.rfl) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
  rw [← X86.ptsToUninit_add h64]
  exact X86.Entails.rfl

private theorem ptsToU64_triple_to_uninit24 (addr w0 w1 w2 : BitVec 64) :
    (X86.ptsToU64 addr .full w0 ∗ X86.ptsToU64 (addr + 8#64) .full w1 ∗
      X86.ptsToU64 (addr + 16#64) .full w2) ⊢ |==> X86.ptsToUninit addr 24 := by
  unfold X86.ptsToU64
  refine X86.Entails.trans
    (X86.sepConj_mono (X86.ptsTo_to_uninit addr _)
      (X86.sepConj_mono (X86.ptsTo_to_uninit (addr + 8#64) _)
        (X86.ptsTo_to_uninit (addr + 16#64) _))) ?_
  simp only [AsmCore.leBytes64, List.length_cons, List.length_nil]
  refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.bupd_sepConj _ _)) ?_
  refine X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono ?_)
  have h16 : addr + 8#64 + 8#64 = addr + 16#64 := bv64_add_ofNat_assoc addr 8 8
  rw [← h16, ← X86.ptsToUninit_add (by omega), ← X86.ptsToUninit_add (by omega)]
  exact X86.Entails.rfl

/-! ## 2. LLVM `libc++` ABI v1 `std::string` Predicates -/

/-- Owning short-string (SSO) representation of `std::__1::basic_string<char>` at `strPtr`
    (`bs.length ≤ 22`). Unused SSO slack bytes `[2 + bs.length, 24)` are `ptsToUninit`. -/
@[expose] def LibcxxStringSsoAt (strPtr : BitVec 64) (bs : List (BitVec 8)) : X86.SepProp :=
  ⌜bs.length ≤ 22⌝ ∗
  X86.ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
  X86.ptsTo (strPtr + 1#64) .full bs ∗
  X86.ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
  X86.ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)

/-- Owning long (heap-allocated) representation of `std::__1::basic_string<char>` at `strPtr`. -/
@[expose] def LibcxxStringLongAt (block : BitVec 64 → Nat → X86.SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) (dataPtr : BitVec 64) : X86.SepProp :=
  ⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧ dataPtr ≠ 0#64 ∧
    dataPtr.toNat + cap ≤ X86.X86_USER_VA_LIMIT.toNat⌝ ∗
  X86.ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
  X86.ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
  X86.ptsToU64 (strPtr + 16#64) .full dataPtr ∗
  X86.ptsTo dataPtr .full (bs ++ [0#8]) ∗
  X86.ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
  block dataPtr cap

/-- Owning representation of `std::__1::basic_string<char>` at `strPtr`, hiding SSO vs. Long. -/
@[expose] def LibcxxStringAt (block : BitVec 64 → Nat → X86.SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) : X86.SepProp :=
  LibcxxStringSsoAt strPtr bs ∨ₛ
  (∃ₛ (cap : Nat) (dataPtr : BitVec 64), LibcxxStringLongAt block strPtr bs cap dataPtr)

/-- Owning `std::__1::basic_string<char>` whose allocated capacity is bounded above by `capBound`
    (SSO counts as capacity `23`). -/
@[expose] def LibcxxStringCapLeAt (block : BitVec 64 → Nat → X86.SepProp)
    (capBound : Nat) (strPtr : BitVec 64) (bs : List (BitVec 8)) : X86.SepProp :=
  LibcxxStringSsoAt strPtr bs ∨ₛ
  (∃ₛ (cap : Nat) (dataPtr : BitVec 64),
    ⌜cap ≤ capBound⌝ ∗ LibcxxStringLongAt block strPtr bs cap dataPtr)

/-- Read-only fractional or persistent SSO view of `std::__1::basic_string<char>`. -/
@[expose] def LibcxxStringSsoRoAt (strPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : X86.SepProp :=
  ⌜bs.length ≤ 22⌝ ∗
  X86.ptsToU8 strPtr dq (BitVec.ofNat 8 (bs.length * 2)) ∗
  X86.ptsTo (strPtr + 1#64) dq bs ∗
  X86.ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) dq 0#8

/-- Read-only fractional or persistent Long view of `std::__1::basic_string<char>`. -/
@[expose] def LibcxxStringLongRoAt (strPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (cap : Nat) (dataPtr : BitVec 64) : X86.SepProp :=
  ⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧ dataPtr ≠ 0#64 ∧
    dataPtr.toNat + cap ≤ X86.X86_USER_VA_LIMIT.toNat⌝ ∗
  X86.ptsToU64 strPtr dq (BitVec.ofNat 64 cap ||| 1#64) ∗
  X86.ptsToU64 (strPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
  X86.ptsToU64 (strPtr + 16#64) dq dataPtr ∗
  X86.ptsTo dataPtr dq (bs ++ [0#8])

/-- Read-only fractional or persistent view of `std::__1::basic_string<char>`. -/
@[expose] def LibcxxStringRoAt (strPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : X86.SepProp :=
  LibcxxStringSsoRoAt strPtr dq bs ∨ₛ
  (∃ₛ (cap : Nat) (dataPtr : BitVec 64), LibcxxStringLongRoAt strPtr dq bs cap dataPtr)

instance sepPersistent_libcxxStringSsoRoAt (strPtr : BitVec 64) (bs : List (BitVec 8)) :
    X86.SepPersistent (LibcxxStringSsoRoAt strPtr .discarded bs) := by
  unfold LibcxxStringSsoRoAt X86.ptsToU8; infer_instance

instance sepPersistent_libcxxStringLongRoAt (strPtr : BitVec 64) (bs : List (BitVec 8))
    (cap : Nat) (dataPtr : BitVec 64) :
    X86.SepPersistent (LibcxxStringLongRoAt strPtr .discarded bs cap dataPtr) := by
  unfold LibcxxStringLongRoAt X86.ptsToU64; infer_instance

instance sepPersistent_libcxxStringRoAt (strPtr : BitVec 64) (bs : List (BitVec 8)) :
    X86.SepPersistent (LibcxxStringRoAt strPtr .discarded bs) := by
  unfold LibcxxStringRoAt; infer_instance

/-! ## 3. Introduction, Elimination, Covariance, & Read-Only Splitting -/

theorem libcxxStringAt_of_sso (block : BitVec 64 → Nat → X86.SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) :
    LibcxxStringSsoAt strPtr bs ⊢ LibcxxStringAt block strPtr bs :=
  X86.sepOr_intro_left _ _

theorem libcxxStringAt_of_long (block : BitVec 64 → Nat → X86.SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) (dataPtr : BitVec 64) :
    LibcxxStringLongAt block strPtr bs cap dataPtr ⊢ LibcxxStringAt block strPtr bs :=
  X86.Entails.trans
    (X86.Entails.trans (X86.sepExists_intro (fun d => LibcxxStringLongAt block strPtr bs cap d) dataPtr)
      (X86.sepExists_intro (fun c => ∃ₛ d, LibcxxStringLongAt block strPtr bs c d) cap))
    (X86.sepOr_intro_right _ _)

theorem libcxxStringCapLeAt_to_stringAt {block : BitVec 64 → Nat → X86.SepProp}
    {capBound : Nat} {strPtr : BitVec 64} {bs : List (BitVec 8)} :
    LibcxxStringCapLeAt block capBound strPtr bs ⊢ LibcxxStringAt block strPtr bs := by
  refine X86.sepOr_elim (X86.sepOr_intro_left _ _) ?_
  refine X86.sepExists_elim fun cap => X86.sepExists_elim fun dataPtr => ?_
  exact X86.pure_sepConj_elim_left fun _ => libcxxStringAt_of_long block strPtr bs cap dataPtr

theorem libcxxStringCapLeAt_mono {block : BitVec 64 → Nat → X86.SepProp}
    {b1 b2 : Nat} (hle : b1 ≤ b2) {strPtr : BitVec 64} {bs : List (BitVec 8)} :
    LibcxxStringCapLeAt block b1 strPtr bs ⊢ LibcxxStringCapLeAt block b2 strPtr bs := by
  refine X86.sepOr_elim (X86.sepOr_intro_left _ _) ?_
  refine X86.sepExists_elim fun cap => X86.sepExists_elim fun dataPtr => ?_
  refine X86.pure_sepConj_elim_left fun hc => ?_
  refine X86.Entails.trans ?_ (X86.sepOr_intro_right _ _)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ cap)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ dataPtr)
  exact X86.pure_sepConj_intro_left (Nat.le_trans hc hle) X86.Entails.rfl

theorem libcxxStringAt_cases {block : BitVec 64 → Nat → X86.SepProp}
    {strPtr : BitVec 64} {bs : List (BitVec 8)} {Q : X86.SepProp}
    (hSso : LibcxxStringSsoAt strPtr bs ⊢ Q)
    (hLong : ∀ cap dataPtr, LibcxxStringLongAt block strPtr bs cap dataPtr ⊢ Q) :
    LibcxxStringAt block strPtr bs ⊢ Q :=
  X86.sepOr_elim hSso (X86.sepExists_elim fun cap => X86.sepExists_elim fun d => hLong cap d)

theorem libcxxStringAt_mono_block {b1 b2 : BitVec 64 → Nat → X86.SepProp}
    (h : ∀ p n, b1 p n ⊢ b2 p n) (strPtr : BitVec 64) (bs : List (BitVec 8)) :
    LibcxxStringAt b1 strPtr bs ⊢ LibcxxStringAt b2 strPtr bs := by
  refine libcxxStringAt_cases (libcxxStringAt_of_sso b2 strPtr bs) fun cap d => ?_
  refine X86.Entails.trans ?_ (libcxxStringAt_of_long b2 strPtr bs cap d)
  unfold LibcxxStringLongAt
  exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (h d cap))))))

theorem libcxxStringSsoAt_eq_ro_sep (strPtr : BitVec 64) (bs : List (BitVec 8)) :
    LibcxxStringSsoAt strPtr bs =
      (LibcxxStringSsoRoAt strPtr .full bs ∗
        X86.ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) := by
  unfold LibcxxStringSsoAt LibcxxStringSsoRoAt; sep_perm

theorem libcxxStringLongAt_eq_ro_sep (block : BitVec 64 → Nat → X86.SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) (dataPtr : BitVec 64) :
    LibcxxStringLongAt block strPtr bs cap dataPtr =
      (LibcxxStringLongRoAt strPtr .full bs cap dataPtr ∗
        X86.ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
        block dataPtr cap) := by
  unfold LibcxxStringLongAt LibcxxStringLongRoAt; sep_perm

theorem libcxxStringAt_to_ro {block : BitVec 64 → Nat → X86.SepProp}
    (strPtr : BitVec 64) (bs : List (BitVec 8)) :
    LibcxxStringAt block strPtr bs ⊢ LibcxxStringRoAt strPtr .full bs := by
  refine libcxxStringAt_cases ?_ fun cap d => ?_
  · rw [libcxxStringSsoAt_eq_ro_sep]
    exact X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.sepOr_intro_left _ _)
  · rw [libcxxStringLongAt_eq_ro_sep]
    exact X86.Entails.trans (X86.sepConj_elim_left _ _)
      (X86.Entails.trans
        (X86.Entails.trans (X86.sepExists_intro (fun d' => LibcxxStringLongRoAt strPtr .full bs cap d') d)
          (X86.sepExists_intro (fun c => ∃ₛ d', LibcxxStringLongRoAt strPtr .full bs c d') cap))
        (X86.sepOr_intro_right _ _))

/-! ## 4. Tag-Bit Arithmetic & Discrimination Lemmas -/

theorem sso_tag_byte_lsb {n : Nat} : BitVec.ofNat 8 (n * 2) &&& 1#8 = 0#8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  have h1 : (1 : Nat) % 2 ^ 8 = 1 := by decide
  have h0 : (0 : Nat) % 2 ^ 8 = 0 := by decide
  rw [h1, h0, Nat.and_one_is_mod]
  omega

theorem sso_tag_byte_size {n : Nat} (hn : n ≤ 22) :
    (BitVec.ofNat 8 (n * 2) >>> 1).toNat = n := by
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  omega

theorem long_capWord_lsb (cap : Nat) :
    (BitVec.ofNat 64 cap ||| 1#64) &&& 1#64 = 1#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases i with
  | zero => simp
  | succ k => simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]

theorem long_capWord_byte0_lsb (cap : Nat) :
    ((BitVec.ofNat 64 cap ||| 1#64).truncate 8) &&& 1#8 = 1#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.truncate, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, hi, decide_true, Bool.true_and]
  cases i with
  | zero => simp
  | succ k => simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]

theorem long_capWord_mask {cap : Nat} (heven : cap % 2 = 0) :
    (BitVec.ofNat 64 cap ||| 1#64) &&& 0xfffffffffffffffe#64 = BitVec.ofNat 64 cap := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases i with
  | zero =>
    have h0 : (BitVec.ofNat 64 cap).getLsbD 0 = false := by
      rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero, heven]
    have hm0 : (0xfffffffffffffffe#64 : BitVec 64).getLsbD 0 = false := by decide
    rw [h0, hm0]; rfl
  | succ k =>
    have hone : (1#64 : BitVec 64).getLsbD (k + 1) = false := by
      simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
    have hmask : (0xfffffffffffffffe#64 : BitVec 64).getLsbD (k + 1) = true := by
      rw [BitVec.getLsbD_ofNat]
      simp only [show k + 1 < 64 by omega, decide_true, Bool.true_and]
      have hdiv : (0xfffffffffffffffe : Nat) / 2 = 2 ^ 63 - 1 := by decide
      rw [Nat.testBit_succ, hdiv, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (by omega)
    simp [hone, hmask]

theorem ptsToU64_split_byte0 (addr : BitVec 64) (dq : Dfrac) (w : BitVec 64) :
    X86.ptsToU64 addr dq w =
      (X86.ptsToU8 addr dq (w.truncate 8) ∗
        X86.ptsTo (addr + 1#64) dq (AsmCore.leBytes64 w).tail) := by
  unfold X86.ptsToU64 X86.ptsToU8
  have hcons : AsmCore.leBytes64 w = [w.truncate 8] ++ (AsmCore.leBytes64 w).tail := rfl
  rw [hcons, X86.ptsTo_append (by simp [AsmCore.leBytes64])]
  rfl

/-! ## 5. Empty Construction, In-Place `push_back` / `clear`, & Destruction Splitting -/

theorem libcxxStringSsoAt_empty_of_uninit22 (strPtr : BitVec 64) :
    (X86.ptsToU8 strPtr .full 0#8 ∗ X86.ptsToU8 (strPtr + 1#64) .full 0#8 ∗
      X86.ptsToUninit (strPtr + 2#64) 22) ⊢ LibcxxStringSsoAt strPtr [] := by
  unfold LibcxxStringSsoAt
  simp only [List.length_nil, Nat.zero_mul, Nat.zero_add, Nat.sub_zero, X86.ptsTo_nil]
  refine X86.pure_sepConj_intro_left (by omega) ?_
  sep_perm

theorem libcxxStringSsoAt_empty_of_zero24 (strPtr : BitVec 64) :
    X86.ptsTo strPtr .full (List.replicate 24 0#8) ⊢ |==> LibcxxStringSsoAt strPtr [] := by
  have hrep : List.replicate 24 (0#8 : BitVec 8) = [0#8] ++ ([0#8] ++ List.replicate 22 0#8) := rfl
  rw [hrep, X86.ptsTo_append (by decide), X86.ptsTo_append (by decide)]
  simp only [List.length_cons, List.length_nil, Nat.zero_add]
  rw [show strPtr + 1#64 + 1#64 = strPtr + 2#64 from bv64_add_ofNat_assoc strPtr 1 1]
  refine X86.Entails.trans
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.ptsTo_to_uninit (strPtr + 2#64) _))) ?_
  simp only [List.length_replicate]
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_frame_l _ _)) ?_
  refine X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono ?_)
  exact libcxxStringSsoAt_empty_of_uninit22 strPtr

theorem libcxxStringAt_empty_sso (block : BitVec 64 → Nat → X86.SepProp) (strPtr : BitVec 64) :
    (X86.ptsToU8 strPtr .full 0#8 ∗ X86.ptsToU8 (strPtr + 1#64) .full 0#8 ∗
      X86.ptsToUninit (strPtr + 2#64) 22) ⊢ LibcxxStringAt block strPtr [] :=
  X86.Entails.trans (libcxxStringSsoAt_empty_of_uninit22 strPtr)
    (libcxxStringAt_of_sso block strPtr [])

theorem libcxxStringSsoAt_push_back {strPtr : BitVec 64} {bs : List (BitVec 8)} {ch : BitVec 8}
    (hlt : bs.length < 22) :
    (X86.ptsToU8 strPtr .full (BitVec.ofNat 8 ((bs.length + 1) * 2)) ∗
      X86.ptsTo (strPtr + 1#64) .full bs ∗
      X86.ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full ch ∗
      X86.ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full 0#8 ∗
      X86.ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 3)) (21 - bs.length)) ⊢
      LibcxxStringSsoAt strPtr (bs ++ [ch]) := by
  unfold LibcxxStringSsoAt
  have hlen : (bs ++ [ch]).length = bs.length + 1 := by simp
  have hApp : (X86.ptsTo (strPtr + 1#64) .full bs ∗
      X86.ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full ch) =
      X86.ptsTo (strPtr + 1#64) .full (bs ++ [ch]) := by
    unfold X86.ptsToU8
    rw [X86.ptsTo_append (by simp; omega), bv64_add_1_comm]
  rw [hlen, show 22 - (bs.length + 1) = 21 - bs.length by omega,
    show bs.length + 1 + 1 = bs.length + 2 by omega,
    show bs.length + 1 + 2 = bs.length + 3 by omega]
  refine X86.pure_sepConj_intro_left (by omega) ?_
  rw [← hApp]; sep_perm

theorem libcxxStringLongAt_push_back {block : BitVec 64 → Nat → X86.SepProp}
    {strPtr dataPtr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat} {ch : BitVec 8}
    (heven : cap % 2 = 0) (hcap : 24 ≤ cap) (hlt : bs.length + 1 < cap)
    (hne : dataPtr ≠ 0#64) (hva : dataPtr.toNat + cap ≤ X86.X86_USER_VA_LIMIT.toNat) :
    (X86.ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
      X86.ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
      X86.ptsToU64 (strPtr + 16#64) .full dataPtr ∗
      X86.ptsTo dataPtr .full bs ∗
      X86.ptsToU8 (dataPtr + BitVec.ofNat 64 bs.length) .full ch ∗
      X86.ptsToU8 (dataPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
      X86.ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 2)) (cap - (bs.length + 2)) ∗
      block dataPtr cap) ⊢
      LibcxxStringLongAt block strPtr (bs ++ [ch]) cap dataPtr := by
  unfold LibcxxStringLongAt
  have hlen : (bs ++ [ch]).length = bs.length + 1 := by simp
  have h64 := user_va_lt_two_pow_64 hva
  have hApp1 : (X86.ptsTo dataPtr .full bs ∗
      X86.ptsToU8 (dataPtr + BitVec.ofNat 64 bs.length) .full ch) =
      X86.ptsTo dataPtr .full (bs ++ [ch]) := by
    unfold X86.ptsToU8; rw [X86.ptsTo_append (by simp; omega)]
  have hApp2 : (X86.ptsTo dataPtr .full (bs ++ [ch]) ∗
      X86.ptsToU8 (dataPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8) =
      X86.ptsTo dataPtr .full ((bs ++ [ch]) ++ [0#8]) := by
    unfold X86.ptsToU8
    conv => rhs; rw [X86.ptsTo_append (by simp; omega), hlen]
  rw [hlen, show bs.length + 1 + 1 = bs.length + 2 by omega]
  refine X86.pure_sepConj_intro_left ⟨heven, hcap, hlt, hne, hva⟩ ?_
  rw [← hApp2, ← hApp1]; sep_perm

theorem libcxxStringAt_sso_to_uninit24 {strPtr : BitVec 64} {bs : List (BitVec 8)} :
    LibcxxStringSsoAt strPtr bs ⊢ |==> X86.ptsToUninit strPtr 24 := by
  unfold LibcxxStringSsoAt
  refine X86.pure_sepConj_elim_left fun hle => ?_
  unfold X86.ptsToU8
  have hm1 : (X86.ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full [0#8] ∗
      X86.ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ⊢
      |==> X86.ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 1)) (23 - bs.length) :=
    ptsTo_merge_uninit (by simp [bv64_add_ofNat_assoc]) (by simp; omega) (by omega)
  have hm2 : (X86.ptsTo (strPtr + 1#64) .full bs ∗
      X86.ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 1)) (23 - bs.length)) ⊢
      |==> X86.ptsToUninit (strPtr + 1#64) 23 :=
    ptsTo_merge_uninit (bv64_add_1_comm strPtr bs.length) (by omega) (by omega)
  have hm3 : (X86.ptsTo strPtr .full [BitVec.ofNat 8 (bs.length * 2)] ∗
      X86.ptsToUninit (strPtr + 1#64) 23) ⊢ |==> X86.ptsToUninit strPtr 24 :=
    ptsTo_merge_uninit (by simp) (by simp) (by omega)
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hm1)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_frame_l _ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_bind hm2)) ?_
  refine X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_bind hm3)

theorem libcxxStringAt_long_to_free_parts_keep_hdr {block : BitVec 64 → Nat → X86.SepProp}
    {strPtr dataPtr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat} :
    LibcxxStringLongAt block strPtr bs cap dataPtr ⊢
      |==> (⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧ dataPtr ≠ 0#64 ∧
              dataPtr.toNat + cap ≤ X86.X86_USER_VA_LIMIT.toNat⌝ ∗
            X86.ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
            X86.ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
            X86.ptsToU64 (strPtr + 16#64) .full dataPtr ∗
            X86.ptsToUninit dataPtr cap ∗ block dataPtr cap) := by
  unfold LibcxxStringLongAt
  refine X86.pure_sepConj_elim_left fun ⟨heven, hcap, hlt, hne, hva⟩ => ?_
  have h64 := user_va_lt_two_pow_64 hva
  have hm : (X86.ptsTo dataPtr .full (bs ++ [0#8]) ∗
      X86.ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
      |==> X86.ptsToUninit dataPtr cap :=
    ptsTo_merge_uninit (by simp) (by simp; omega) (by omega)
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo dataPtr .full (bs ++ [0#8]) ∗
            X86.ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ∗
          (X86.ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
           X86.ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
           X86.ptsToU64 (strPtr + 16#64) .full dataPtr ∗ block dataPtr cap))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hm) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
  exact X86.pure_sepConj_intro_left ⟨heven, hcap, hlt, hne, hva⟩ (by sep_perm)

theorem libcxxStringAt_long_to_free_parts {block : BitVec 64 → Nat → X86.SepProp}
    {strPtr dataPtr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat} :
    LibcxxStringLongAt block strPtr bs cap dataPtr ⊢
      |==> (⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧ dataPtr ≠ 0#64 ∧
              dataPtr.toNat + cap ≤ X86.X86_USER_VA_LIMIT.toNat⌝ ∗
            X86.ptsToUninit strPtr 24 ∗ X86.ptsToUninit dataPtr cap ∗ block dataPtr cap) := by
  refine X86.Entails.trans libcxxStringAt_long_to_free_parts_keep_hdr (X86.bupd_bind ?_)
  refine X86.pure_sepConj_elim_left fun hpure => ?_
  have h24 := ptsToU64_triple_to_uninit24 strPtr (BitVec.ofNat 64 cap ||| 1#64)
    (BitVec.ofNat 64 bs.length) dataPtr
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
            X86.ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
            X86.ptsToU64 (strPtr + 16#64) .full dataPtr) ∗
          (X86.ptsToUninit dataPtr cap ∗ block dataPtr cap))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ h24) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
  exact X86.pure_sepConj_intro_left hpure (by sep_perm)

theorem libcxxStringLongAt_of_alloc {block : BitVec 64 → Nat → X86.SepProp}
    {strPtr dataPtr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat}
    (heven : cap % 2 = 0) (hcap : 24 ≤ cap) (hlt : bs.length < cap)
    (hne : dataPtr ≠ 0#64) (hva : dataPtr.toNat + cap ≤ X86.X86_USER_VA_LIMIT.toNat) :
    (X86.ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
      X86.ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      X86.ptsToU64 (strPtr + 16#64) .full dataPtr ∗
      X86.ptsTo dataPtr .full (bs ++ [0#8]) ∗
      X86.ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
      block dataPtr cap) ⊢
      LibcxxStringLongAt block strPtr bs cap dataPtr :=
  X86.pure_sepConj_intro_left ⟨heven, hcap, hlt, hne, hva⟩ X86.Entails.rfl

end VerifiedLibraries.LibcxxX86

end
