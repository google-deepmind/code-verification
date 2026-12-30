/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.AlignedIface
public import VerifiedLibraries.Mallocng.Proofs.AlignedAlloc
import VerifiedLibraries.Mallocng.Proofs.V5Helpers
import VerifiedLibraries.Mallocng.Generated.MallocImplDecomp
import VerifiedLibraries.Mallocng.Generated.AlignedAllocFailDecomp
import VerifiedLibraries.Mallocng.Generated.PosixMemalignFullDecomp
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics

/-!
# Full-Range, `ENOMEM`, & Large-OOM `aligned_alloc` / `posix_memalign` (`AlignedAllocMmap`)

Closes the remaining `aligned_alloc` and `posix_memalign` library gaps in `VerifiedLibraries.Mallocng`
for Rust `core::alloc::Layout` (`layout.size() > 0` and arbitrary power-of-two `layout.align()`):
1. **Immediate `ENOMEM` (`NULL` / `12`) fast path**: `align > 0x7ffffffff` (`2 ^ 35 ≤ align < 2 ^ 64`)
   or `req > 2 ^ 64 - 1 - align` returns `0#64` with `*errno = 12#32` (`posix_memalign` returns
   `12#64` leaving `*memptr` unmodified).
2. **`__libc_malloc_impl` `ENOMEM` path**: `alignedAllocEffReq align req > Pure.mallocMaxReq`
   (`0x7fffffffffffeffe`) sets `*errno = 12#32` and returns `0#64` (`posix_memalign` returns `12#64`
   leaving `*memptr` unmodified).
3. **Large-request `.oomAllowed` divergence path**: `USER_VA_LIMIT ≤ alignedAllocEffReq align req ≤
   Pure.mallocMaxReq` hits `SYS_mmap` and exits via `.OutOfMemory` (no `2 ^ 62` gap!).
4. **Page-aligned `MMAP_SC` (`sc = 63`) path** (from `AlignedAlloc`): all power-of-two `1 ≤ align ≤ 4096`
   and `MMAP_THRESHOLD ≤ req' ≤ 2 ^ 62` preserve `Pure.GroupWf` verbatim (zero changes to `Pure/Model`,
   `Inv`, `Free`, or `Realloc`).
5. **Full 6-block `posix_memalign` V4 lifter**: covers success (`0#64`, writes `*memptr := ptr`),
   `NULL` (`*errno` -> `12#64`, preserves `*memptr` untouched), and `align ≤ 7` (`22#64` `EINVAL`).
6. **Existential `MallocngUnitOomAlignedFullIface`**: additive nullable & non-nullable `Unit`-mode
   interface projecting back to `MallocngUnitOomAlignedIface` with zero breakage.
-/

set_option autoImplicit false

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.ObjLink VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Mallocng.V5Helpers
open VerifiedLibraries.Mallocng.Generated.MallocImplDecomp
open VerifiedLibraries.Mallocng.Generated.AlignedAllocFailDecomp
open VerifiedLibraries.Mallocng.Generated.PosixMemalignFullDecomp

namespace VerifiedLibraries.Mallocng

public section

/-! ## 1. Arbitrary 64-Bit Power-of-Two Alignments & Coverage Predicates -/

/-- Arbitrary 64-bit power-of-two alignment (`a ∈ {2 ^ 0, 2 ^ 1, ..., 2 ^ 63}`). -/
@[expose] def IsPow2AlignAny (a : Nat) : Prop :=
  1 ≤ a ∧ a < 2 ^ 64 ∧ ∃ k : Nat, a = 2 ^ k

theorem IsPow2AlignAny.of_pow2 {k : Nat} (hk : k < 64) : IsPow2AlignAny (2 ^ k) :=
  ⟨Nat.one_le_two_pow, Nat.pow_lt_pow_right (by decide : 1 < 2) hk, k, rfl⟩

theorem IsPow2AlignAny.exists_exp_lt64 {a : Nat} (h : IsPow2AlignAny a) :
    ∃ k : Nat, k < 64 ∧ a = 2 ^ k := by
  obtain ⟨_, hlt, k, rfl⟩ := h
  refine ⟨k, Classical.byContradiction fun hge => ?_, rfl⟩
  have hpow : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  omega

theorem IsPow2AlignAny.of_and_sub_one {a : Nat} (h1 : 1 ≤ a) (hlt : a < 2 ^ 64)
    (hand : a &&& (a - 1) = 0) : IsPow2AlignAny a := by
  refine ⟨h1, hlt, ?_⟩
  suffices ∀ n : Nat, 1 ≤ n → n &&& (n - 1) = 0 → ∃ k : Nat, n = 2 ^ k from this a h1 hand
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn1 hland
    by_cases hne1 : n = 1
    · exact ⟨0, hne1⟩
    · by_cases heven : n % 2 = 0
      · have hm_pos : 1 ≤ n / 2 := by omega
        have hm_lt : n / 2 < n := by omega
        have hsub_div : (n - 1) / 2 = n / 2 - 1 := by omega
        have hland_div : (n / 2) &&& (n / 2 - 1) = 0 := by
          have h := congrArg (· / 2) hland
          rw [Nat.and_div_two_pow (n := 1)] at h
          simp only [Nat.pow_one, Nat.zero_div, hsub_div] at h
          exact h
        obtain ⟨k, hk⟩ := ih (n / 2) hm_lt hm_pos hland_div
        exact ⟨k + 1, by rw [Nat.pow_succ, ← hk]; omega⟩
      · exfalso
        have hm_pos : 1 ≤ n / 2 := by omega
        have hsub_div : (n - 1) / 2 = n / 2 := by omega
        have h := congrArg (· / 2) hland
        rw [Nat.and_div_two_pow (n := 1)] at h
        simp only [Nat.pow_one, Nat.zero_div, hsub_div, Nat.and_self] at h
        omega

theorem IsPow2Align.toAny {a : Nat} (h : IsPow2Align a) : IsPow2AlignAny a :=
  ⟨h.1, by have := h.2.1; omega, h.2.2⟩

theorem IsPow2AlignPage.toAny {a : Nat} (h : IsPow2AlignPage a) : IsPow2AlignAny a :=
  h.toPow2.toAny

/-- Exact pure condition under which `aligned_alloc(align, req)` deterministically fails with
    `ENOMEM` (`0#64` / `errno = 12`) rather than succeeding or invoking `SYS_mmap`. -/
@[expose] def AlignedAllocMustFail (align req : Nat) : Prop :=
  0x7ffffffff < align ∨
  2 ^ 64 - 1 - align < req ∨
  Pure.mallocMaxReq.toNat < alignedAllocEffReq align req

/-- Non-failing success domain for `aligned_alloc(align, req)` with ceiling `maxReq`:
    either page-aligned (`align ≤ 4096`) up to `maxReq` (slotted + `MMAP_SC`), or arbitrary
    slotted (`align ≤ 65536`, `req' < MMAP_THRESHOLD`). -/
@[expose] def AlignedAllocNonOomDomain (maxReq align req : Nat) : Prop :=
  (IsPow2AlignPage align ∧ alignedAllocEffReq align req ≤ maxReq) ∨
  (IsPow2Align align ∧ alignedAllocEffReq align req < Pure.MMAP_THRESHOLD ∧
    alignedAllocEffReq align req ≤ maxReq)

/-- Full verified `(align, req)` domain for nullable `.oomAllowed` `aligned_alloc` / `posix_memalign`
    with single-request ceiling `maxReq`:
    - **100% total over all `1 ≤ req < 2 ^ 64`** for `align ∈ {2^0, ..., 2^12}` (`≤ 4096`) when
      `USER_VA_LIMIT ≤ maxReq` (e.g. `maxReq = 2 ^ 62`);
    - **100% total over all `1 ≤ req < 2 ^ 64`** for `align ∈ {2^35, ..., 2^63}` (`> 0x7ffffffff`);
    - All slotted `align ∈ {2^13, ..., 2^16}` (`req' < 131052`), plus all overflow and
      `USER_VA_LIMIT ≤ req'` requests for EVERY `align ∈ {2^0, ..., 2^63}`. -/
@[expose] def AlignedAllocSupportedAt (maxReq align req : Nat) : Prop :=
  IsPow2AlignAny align ∧
  1 ≤ req ∧
  req < 2 ^ 64 ∧
  (0x7ffffffff < align ∨
   2 ^ 64 - 1 - align < req ∨
   USER_VA_LIMIT ≤ alignedAllocEffReq align req ∨
   AlignedAllocNonOomDomain maxReq align req)

/-- Default full verified domain at `maxReq = 2 ^ 62`. -/
abbrev AlignedAllocSupported (align req : Nat) : Prop :=
  AlignedAllocSupportedAt (2 ^ 62) align req

theorem AlignedAllocSupported.of_page {align req : Nat}
    (ha : IsPow2AlignPage align) (h1 : 1 ≤ req) (hlt : req < 2 ^ 64) :
    AlignedAllocSupported align req := by
  refine ⟨ha.toAny, h1, hlt, ?_⟩
  by_cases hva : USER_VA_LIMIT ≤ alignedAllocEffReq align req
  · exact Or.inr (Or.inr (Or.inl hva))
  · have hle : alignedAllocEffReq align req ≤ 2 ^ 62 := by
      have : USER_VA_LIMIT = 2 ^ 48 := rfl; omega
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hle⟩)))

theorem AlignedAllocSupported.of_gt_maxAlign {maxReq align req : Nat}
    (ha : IsPow2AlignAny align) (hgt : 0x7ffffffff < align) (h1 : 1 ≤ req) (hlt : req < 2 ^ 64) :
    AlignedAllocSupportedAt maxReq align req :=
  ⟨ha, h1, hlt, Or.inl hgt⟩

theorem AlignedAllocSupported.of_slotted {align req : Nat}
    (ha : IsPow2Align align) (h1 : 1 ≤ req) (hlt : alignedAllocEffReq align req < Pure.MMAP_THRESHOLD) :
    AlignedAllocSupported align req := by
  have hle : alignedAllocEffReq align req ≤ 2 ^ 62 := by
    have : Pure.MMAP_THRESHOLD = 131052 := rfl; omega
  have hreq_lt : req < 2 ^ 64 := by
    have := @alignedAllocEffReq_ge align req; omega
  exact ⟨ha.toAny, h1, hreq_lt, Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hlt, hle⟩)))⟩

theorem AlignedAllocSupported.of_overflow_or_ge_va {maxReq align req : Nat}
    (ha : IsPow2AlignAny align) (h1 : 1 ≤ req) (hlt : req < 2 ^ 64)
    (hor : 2 ^ 64 - 1 - align < req ∨ USER_VA_LIMIT ≤ alignedAllocEffReq align req) :
    AlignedAllocSupportedAt maxReq align req := by
  refine ⟨ha, h1, hlt, ?_⟩
  rcases hor with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

theorem AlignedAllocNonOomDomain.not_mustFail {maxReq align req : Nat}
    (hMax : maxReq ≤ 2 ^ 62) (h : AlignedAllocNonOomDomain maxReq align req) :
    ¬ AlignedAllocMustFail align req := by
  intro hf
  have hmax_val : Pure.mallocMaxReq.toNat = 0x7fffffffffffeffe := rfl
  have hreq_le : req ≤ alignedAllocEffReq align req := alignedAllocEffReq_ge
  rcases h with ⟨hap, hle⟩ | ⟨ha, _, hle⟩
  · have ha_le : align ≤ 4096 := hap.2.1
    rcases hf with h1 | h2 | h3 <;> omega
  · have ha_le : align ≤ 65536 := ha.2.1
    rcases hf with h1 | h2 | h3 <;> omega

end

/-! ## 2. Private 64-Bit BitVec Lemmas for `aligned_alloc` Blocks 0, 1, & 4 -/

private theorem aa_any_align_pow2_bv (k : Fin 64) :
    let a : BitVec 64 := BitVec.ofNat 64 (2 ^ k.val)
    (a &&& ~~~(0#64 - a)) = 0#64 ∧ ((0#64 - a) &&& a) = a := by
  revert k; decide

private theorem aa_any_align_pow2 {a : BitVec 64} (ha : IsPow2AlignAny a.toNat) :
    (a &&& ~~~(0#64 - a)) = 0#64 ∧ ((0#64 - a) &&& a) = a := by
  obtain ⟨k, hk, hka⟩ := ha.exists_exp_lt64
  have ha_eq : a = BitVec.ofNat 64 (2 ^ k) := BitVec.eq_of_toNat_eq (by
    rw [hka, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hk)])
  rw [ha_eq]
  exact aa_any_align_pow2_bv ⟨k, hk⟩

private theorem aa_not_toNat (a : BitVec 64) : (~~~a).toNat = 2 ^ 64 - 1 - a.toNat := by
  have h := a.toNat_not; omega

private theorem aa_blk1_ule_not_iff (a req : BitVec 64) :
    req.ule (~~~a) = decide (req.toNat ≤ 2 ^ 64 - 1 - a.toNat) := by
  rw [BitVec.ule_eq_decide, aa_not_toNat]

private theorem aa_blk1_fail_cond {a req : BitVec 64}
    (hfail : 0x7ffffffff < a.toNat ∨ 2 ^ 64 - 1 - a.toNat < req.toNat) :
    ((if req.ule (~~~a) = true then (34359738367#64 : BitVec 64).ule a else true) &&
     !(if req.ule (~~~a) = true then a == 34359738367#64 else false)) = true := by
  rw [aa_blk1_ule_not_iff]
  by_cases hle : req.toNat ≤ 2 ^ 64 - 1 - a.toNat
  · have hgt : 0x7ffffffff < a.toNat := by rcases hfail with h | h <;> omega
    have hdec : decide (req.toNat ≤ 2 ^ 64 - 1 - a.toNat) = true := decide_eq_true hle
    have hule : (34359738367#64 : BitVec 64).ule a = true := by
      rw [BitVec.ule_eq_decide, decide_eq_true_eq]; change 34359738367 ≤ a.toNat; omega
    have hne : (a == 34359738367#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro h0
      have := congrArg BitVec.toNat h0; simp at this; omega
    simp only [hdec, ↓reduceIte, hule, hne, Bool.not_false, Bool.and_self]
  · have hdec : decide (req.toNat ≤ 2 ^ 64 - 1 - a.toNat) = false := decide_eq_false hle
    simp only [hdec, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_self]

private theorem aa_blk1_pass_cond {a req : BitVec 64}
    (ha_le : a.toNat ≤ 0x7ffffffff) (hreq_le : req.toNat ≤ 2 ^ 64 - 1 - a.toNat) :
    ((if req.ule (~~~a) = true then (34359738367#64 : BitVec 64).ule a else true) &&
     !(if req.ule (~~~a) = true then a == 34359738367#64 else false)) = false := by
  rw [aa_blk1_ule_not_iff, decide_eq_true hreq_le]
  simp only [↓reduceIte]
  by_cases heq : a.toNat = 0x7ffffffff
  · have ha_eq : a = 34359738367#64 := BitVec.eq_of_toNat_eq heq
    rw [ha_eq]; decide
  · have hule : (34359738367#64 : BitVec 64).ule a = false := by
      rw [BitVec.ule_eq_decide, decide_eq_false_iff_not]; change ¬(34359738367 ≤ a.toNat); omega
    rw [hule]; rfl

private theorem aa_blk4_align_eff_any {a : BitVec 64} :
    (if (16#64 : BitVec 64).ule a = true then a else 16#64) =
      BitVec.ofNat 64 (Nat.max a.toNat 16) := by
  by_cases h16 : 16 ≤ a.toNat
  · have hule : (16#64 : BitVec 64).ule a = true := by
      rw [BitVec.ule_eq_decide, decide_eq_true_eq]; exact h16
    have hmax : Nat.max a.toNat 16 = a.toNat := by unfold Nat.max; omega
    rw [hule, hmax]; simp [BitVec.ofNat_toNat]
  · have hule : (16#64 : BitVec 64).ule a = false := by
      rw [BitVec.ule_eq_decide, decide_eq_false_iff_not]; exact h16
    have hmax : Nat.max a.toNat 16 = 16 := by unfold Nat.max; omega
    rw [hule, hmax]; rfl

private theorem aa_blk4_eff_req_any {a req : BitVec 64}
    (ha_le : a.toNat ≤ 0x7ffffffff) (hreq_le : req.toNat ≤ 2 ^ 64 - 1 - a.toNat) :
    alignedAllocEffReq a.toNat req.toNat < 2 ^ 64 ∧
    req - 16#64 + BitVec.ofNat 64 (Nat.max a.toNat 16) =
      BitVec.ofNat 64 (alignedAllocEffReq a.toNat req.toNat) := by
  have hmax_ge : 16 ≤ Nat.max a.toNat 16 := by unfold Nat.max; omega
  have hmax_le : Nat.max a.toNat 16 ≤ 0x7ffffffff := by unfold Nat.max; omega
  have heff_lt : alignedAllocEffReq a.toNat req.toNat < 2 ^ 64 := by
    unfold alignedAllocEffReq
    by_cases h16 : a.toNat ≤ 16
    · have : Nat.max a.toNat 16 = 16 := by unfold Nat.max; omega
      omega
    · have : Nat.max a.toNat 16 = a.toNat := by unfold Nat.max; omega
      omega
  refine ⟨heff_lt, ?_⟩
  have hrew : req - 16#64 + BitVec.ofNat 64 (Nat.max a.toNat 16) =
      req + (BitVec.ofNat 64 (Nat.max a.toNat 16) - 16#64) := by bv_omega
  rw [hrew]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : Nat.max a.toNat 16 < 2 ^ 64)]; omega))]
  unfold alignedAllocEffReq at heff_lt ⊢
  simp [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : Nat.max a.toNat 16 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : req.toNat + (Nat.max a.toNat 16 - 16) < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : req.toNat + Nat.max a.toNat 16 - 16 < 2 ^ 64)]
  omega

/-! ## 3. `__libc_malloc_impl` `ENOMEM` (`req > Pure.mallocMaxReq`) & Large-OOM (`USER_VA_LIMIT ≤ req`) -/

public section

/-- AAPCS64 contract for `__libc_malloc_impl(req)` when `req > Pure.mallocMaxReq` (`0x7fffffffffffeffe`):
    sets `*errno = ENOMEM (12)` and returns `0#64` (`stackNeed := 80`). -/
@[expose] def mallocImplEnomemSpec (tp : BitVec 64) (oldErrno : BitVec 32)
    (stackNeed : Nat := 80) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜Pure.mallocMaxReq.toNat < rb.x0.toNat⌝ ∗
    tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32

#derive_abi_frames mallocImplEnomemSpec

/-- `.oomAllowed` diverging contract for `__libc_malloc_impl(req)` when
    `USER_VA_LIMIT ≤ req ≤ Pure.mallocMaxReq`: `SYS_mmap` cannot fit within `USER_VA_LIMIT`, so
    execution exits cleanly via `.OutOfMemory` (postcondition `⌜False⌝`, `stackNeed := 144`). -/
@[expose] def mallocImplOomGeVaSpec (stackNeed : Nat := 144) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜USER_VA_LIMIT ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ Pure.mallocMaxReq.toNat⌝ ∗
    vaSlots 1
  post := fun _ _ => ⌜False⌝

#derive_abi_frames mallocImplOomGeVaSpec

end

private def errnoLocV4Spec (ccId : CallConvId) (tp : BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 0 1
    (fun _ => tpidrOwn .discarded tp)
    (fun _ rs => match rs with | [p] => tpidrOwn .discarded tp ∗ ⌜p = tp - 0xa4#64⌝ | _ => ⌜False⌝)

private def mmapOomRawV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 3 6 1
    (fun xs => match xs with
      | [x0, x1, x2, x3, x4, x5] =>
        ⌜x0 = 0#64 ∧ 0 < x1.toNat ∧ x1.toNat ≤ 0x7ffffffffffffffe ∧
          x2.truncate 32 = 3#32 ∧ (x3.truncate 32 = 0x22#32 ∨ x3.truncate 32 = 0x20022#32) ∧
          x4.truncate 32 = 0xffffffff#32 ∧ x5 = 0#64⌝ ∗
        oomAllowed ∗ vaSlots 1
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [_, x1, _, _, _, _], [ptr] =>
        let pgLen := Arm64.pageAlignUp x1.toNat
        ⌜MMAP_MIN_ADDR ≤ ptr.toNat ∧ ptr.toNat % PAGE_SIZE = 0 ∧
          ptr.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
        oomAllowed ∗ vaSlots 1 ∗ ptsTo ptr .full (List.replicate pgLen 0#8) ∗
        anonRange ptr pgLen ∗
        mappedPageRange (ptr.toNat / PAGE_SIZE) (pgLen / PAGE_SIZE) ∗
        vmaToken ptr pgLen
      | _, _ => ⌜False⌝)

private def miV5Prog : MidProg :=
  MidProg.add MidProg.empty 12
    { fn := mallocImpl_l2
      cc := 0
      abPred := FrameChunksAbLayout mallocImpl_hints.frameSize mallocImpl_hints.chunks }

private theorem am_matchGprList1_elim {P : SepProp} {f : List (BitVec 64) → SepProp}
    {Q : List Val → SepProp} {args : List Val}
    (h : ∀ a : BitVec 64, (P ∗ f [a]) ⊢ Q [.int .w64 a]) :
    (P ∗ matchGprList 1 args f) ⊢ Q args := by
  have hF : ∀ R : SepProp, (P ∗ ⌜False⌝) ⊢ R := fun _ =>
    Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left fun hf => False.elim hf)
  rcases args with _ | ⟨v0, _ | _⟩
  · exact hF _
  · cases v0 with
    | int w0 a =>
      cases w0 <;> try exact hF _
      exact h a
    | _ => exact hF _
  · cases v0 with
    | int w0 _ => cases w0 <;> exact hF _
    | _ => exact hF _

private theorem am_matchGprList1_elim_noctx {f : List (BitVec 64) → SepProp}
    {Q : List Val → SepProp} {args : List Val}
    (h : ∀ a : BitVec 64, f [a] ⊢ Q [.int .w64 a]) :
    matchGprList 1 args f ⊢ Q args :=
  Entails.trans (Entails.of_eq (emp_sepConj _).symm)
    (am_matchGprList1_elim fun a => Entails.trans (Entails.of_eq (emp_sepConj _)) (h a))

private theorem am_matchGprList2_elim_noctx {f : List (BitVec 64) → SepProp}
    {Q : List Val → SepProp} {args : List Val}
    (h : ∀ a b : BitVec 64, f [a, b] ⊢ Q [.int .w64 a, .int .w64 b]) :
    matchGprList 2 args f ⊢ Q args := by
  have hF : ∀ R : SepProp, (⌜False⌝ : SepProp) ⊢ R := fun _ =>
    Entails.trans (Entails.of_eq (sepConj_emp _).symm) (pure_sepConj_elim_left fun hf => False.elim hf)
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
  · exact hF _
  · cases v0 with | int w0 _ => cases w0 <;> exact hF _ | _ => exact hF _
  · cases v0 with
    | int w0 a =>
      cases w0 <;> try exact hF _
      cases v1 with
      | int w1 b =>
        cases w1 <;> try exact hF _
        exact h a b
      | _ => exact hF _
    | _ => exact hF _
  · cases v0 with
    | int w0 _ =>
      cases w0 <;> try exact hF _
      cases v1 with | int w1 _ => cases w1 <;> exact hF _ | _ => exact hF _
    | _ => exact hF _

private theorem am_matchGprList3_elim_noctx {f : List (BitVec 64) → SepProp}
    {Q : List Val → SepProp} {args : List Val}
    (h : ∀ a b c : BitVec 64, f [a, b, c] ⊢ Q [.int .w64 a, .int .w64 b, .int .w64 c]) :
    matchGprList 3 args f ⊢ Q args := by
  have hF : ∀ R : SepProp, (⌜False⌝ : SepProp) ⊢ R := fun _ =>
    Entails.trans (Entails.of_eq (sepConj_emp _).symm) (pure_sepConj_elim_left fun hf => False.elim hf)
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩
  · exact hF _
  · cases v0 with | int w0 _ => cases w0 <;> exact hF _ | _ => exact hF _
  · cases v0 with
    | int w0 _ => cases w0 <;> try exact hF _
                  cases v1 with | int w1 _ => cases w1 <;> exact hF _ | _ => exact hF _
    | _ => exact hF _
  · cases v0 with
    | int w0 a =>
      cases w0 <;> try exact hF _
      cases v1 with
      | int w1 b =>
        cases w1 <;> try exact hF _
        cases v2 with
        | int w2 c =>
          cases w2 <;> try exact hF _
          exact h a b c
        | _ => exact hF _
      | _ => exact hF _
    | _ => exact hF _
  · cases v0 with
    | int w0 _ =>
      cases w0 <;> try exact hF _
      cases v1 with
      | int w1 _ =>
        cases w1 <;> try exact hF _
        cases v2 with | int w2 _ => cases w2 <;> exact hF _ | _ => exact hF _
      | _ => exact hF _
    | _ => exact hF _

private def miV5BaseEnv (pl : LinkPlacement) : Arm64EnvCtx :=
  Arm64EnvCtx.empty (fun s =>
    match s with
    | 0 => pl.atomAddr debruijn32_4681AtomId
    | 1 => pl.atomAddr malloc_size_classesAtomId
    | 2 => pl.symAddr "__libc"
    | 3 => pl.symAddr "__malloc_lock"
    | 4 => pl.atomAddr malloc_contextAtomId
    | 5 => pl.symAddr "__unlock"
    | 6 => pl.symAddr "___errno_location"
    | 7 => pl.symAddr "__mmap"
    | 8 => pl.symAddr "__malloc_alloc_meta"
    | 9 => pl.symAddr "__lock"
    | 10 => pl.symAddr "munmap"
    | 11 => pl.atomAddr alloc_slotAtomId
    | 12 => pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id
    | _ => 0#64) mallocImpl_ccTable

private theorem miV5_veneers_loaded {pl : LinkPlacement} (hpl : MallocngPlacement pl) :
    emp ⊢ AtomVeneersLoaded mallocng_malloc_libc_malloc_implAtom pl := by
  refine atomVeneersLoaded_of_relocs fun r hr hk => ?_
  have hoff : ∀ r ∈ mallocng_malloc_libc_malloc_implAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset ∈ ([0x1a0, 0x1c8, 0x1fc, 0x240, 0x290, 0x2c0, 0x2cc, 0x2ec, 0x2fc, 0x324] : List Nat) := by
    decide
  have hmem := hoff r hr hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h <;> rw [h]
  · exact hpl.ven_mi_unlock1
  · exact hpl.ven_mi_errno
  · exact hpl.ven_mi_mmap
  · exact hpl.ven_mi_am
  · exact hpl.ven_mi_lock1
  · exact hpl.ven_mi_unlock2
  · exact hpl.ven_mi_munmap
  · exact hpl.ven_mi_lock2
  · exact hpl.ven_mi_as
  · exact hpl.ven_mi_unlock3

private theorem miV5_linked {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {maxCalleeStack : Nat}
    (hpl : MallocngPlacement pl)
    (hCode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hExt : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hSym : ext.symAddr = (miV5BaseEnv pl).symAddr)
    (hConv : ext.callConvs = mallocImpl_ccTable)
    (hStackEntry : stackOf 12 = 80 + maxCalleeStack)
    (hStackLe : ∀ d ∈ mallocImpl_hints.callees, stackOf d.sym ≤ maxCalleeStack) :
    Arm64ProgLinked onExit ctx miV5Prog ext stackOf .sysv := by
  unfold miV5Prog
  refine (arm64ProgLinked_empty hExt).add (cc := mallocImpl_cc)
    (by rw [hConv]; decide) fun envCtx hSym' _ _ hCalls => ?_
  rw [hSym, hStackEntry]
  change Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id)
    ctx envCtx mallocImpl_cc (80 + maxCalleeStack) .sysv
    (FrameChunksAbLayout mallocImpl_hints.frameSize mallocImpl_hints.chunks) mallocImpl_l2
  refine mallocImpl_lowerSoundWith onExit pl ctx envCtx maxCalleeStack (fun d => stackOf d.sym)
    hCode (Entails.trans (by sep_frame) (miV5_veneers_loaded hpl)) hStackLe ?_ ?_ ?_
  · intro desc calleeCc sig spec hd hlu hsig hcall
    simp only [mallocImpl_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hFn := hCalls 5 1 calleeCc sig spec (by rw [hConv]; exact hlu) hsig hcall
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSym, miV5BaseEnv, Arm64EnvCtx.empty] using hFn
    · have hFn := hCalls 6 2 calleeCc sig spec (by rw [hConv]; exact hlu) hsig hcall
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSym, miV5BaseEnv, Arm64EnvCtx.empty,
        hpl.sym_errno_alias] using hFn
    · have hFn := hCalls 7 3 calleeCc sig spec (by rw [hConv]; exact hlu) hsig hcall
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSym, miV5BaseEnv, Arm64EnvCtx.empty,
        hpl.sym_mmap_alias] using hFn
    · have hFn := hCalls 8 2 calleeCc sig spec (by rw [hConv]; exact hlu) hsig hcall
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSym, miV5BaseEnv, Arm64EnvCtx.empty] using hFn
    · have hFn := hCalls 9 1 calleeCc sig spec (by rw [hConv]; exact hlu) hsig hcall
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSym, miV5BaseEnv, Arm64EnvCtx.empty] using hFn
    · have hFn := hCalls 10 4 calleeCc sig spec (by rw [hConv]; exact hlu) hsig hcall
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSym, miV5BaseEnv, Arm64EnvCtx.empty] using hFn
    · have hFn := hCalls 11 4 calleeCc sig spec (by rw [hConv]; exact hlu) hsig hcall
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSym, miV5BaseEnv, Arm64EnvCtx.empty] using hFn
  · intro desc hd
    simp only [mallocImpl_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;>
      (rw [hSym', hSym]; simp [miV5BaseEnv, Arm64EnvCtx.empty, LinkPlacement.resolveTarget, LinkPlacement.targetBase])
  · intro desc hd
    simp only [mallocImpl_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;>
      (rw [hSym', hSym]; simp [miV5BaseEnv, Arm64EnvCtx.empty, LinkPlacement.resolveTarget, LinkPlacement.targetBase])

public section

/-- Symbol-level `AbiCallOk` for `__libc_malloc_impl(req)` when `Pure.mallocMaxReq < req`:
    sets `*errno = 12#32` and returns `0#64` (`stackNeed ≥ 80`). -/
theorem libc_malloc_impl_enomem_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hdeps : ctx ⊢ deps.Ctx) (tp : BitVec 64) (oldErrno : BitVec 32)
    (stackNeed : Nat := 80) (hsp_need : 80 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplEnomemSpec tp oldErrno stackNeed) := by
  rw [hpl.sym_libc_malloc_impl]
  let stackOf : SymId → Nat := fun s => if s == 12 then 80 else 0
  let ext := ProofLib.Arm64.V5.Arm64EnvCtx.withCall (miV5BaseEnv pl) 6 2 (errnoLocV4Spec 2 tp)
  have hErrnoFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "___errno_location")
      (V4CallSpec.toCallSpec (CallSig.c 0 1 0 .sysv) (errnoLocV4Spec 2 tp)) := by
    rw [hpl.sym_errno_alias]
    exact FnSpecAt.ofAbiCallOk (Nat.le_refl 0)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (AbiCallOk.mono_ctx hdeps (deps.errno_location_ok tp))
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall (cc := aapcs64CallConv 0 1 0 0 false) (sig := CallSig.c 0 1 0 .sysv)
      (arm64ExtSound_empty _ _ stackOf)
      (by change mallocImpl_ccTable.lookup 2 = some _; decide) rfl hErrnoFn
  have hLinked := miV5_linked (maxCalleeStack := 0) hpl hcode hExt rfl rfl rfl (by
    intro d hd; simp only [mallocImpl_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [stackOf])
  let miSpec : V4CallSpec SepProp := mkV4GprSpec 0 1 1
    (fun xs => match xs with
      | [reqBv] => ⌜Pure.mallocMaxReq.toNat < reqBv.toNat⌝ ∗
          tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [ptr] => ⌜ptr = 0#64⌝ ∗ tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32
      | _ => ⌜False⌝)
  have hRaw := abiCallOk_of_wpProgCall hLinked (tp := 0#64) (sym := 12) (ccId := 0) (cc := mallocImpl_cc)
    (sig := CallSig.c 1 1 80 .sysv) (spec := miSpec)
    (by change mallocImpl_ccTable.lookup 0 = some mallocImpl_cc; decide) rfl fun args => by
      dsimp only [miSpec, mkV4GprSpec]
      refine am_matchGprList1_elim_noctx (Q := fun a =>
        wpProgCall arm64V4Arch .erased miV5Prog ext { tlsBase := 0#64 } (fun o _ => onExit o) 12 0 a (miSpec.post a))
        fun reqBv => ?_
      refine pure_sepConj_elim_left fun hgt => ?_
      have hmax : Pure.mallocMaxReq.toNat = 0x7fffffffffffeffe := rfl
      prog_inline; intro ab _
      prog_steps_block
      prog_branch_true by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
      prog_enter
      prog_ext_call! => p
      refine Entails.trans (by sep_perm :
          (tpidrOwn .discarded tp ∗ ⌜p = tp - 0xa4#64⌝) ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ⊢
          ⌜p = tp - 0xa4#64⌝ ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ tpidrOwn .discarded tp) ?_
      refine pure_sepConj_elim_left fun hp => ?_
      subst hp
      prog_steps_block
      prog_steps_block
      exact pure_sepConj_intro_left rfl (by
        change (ptsToU32 (tp - 0xa4#64) .full 12#32 ∗ tpidrOwn .discarded tp) ⊢
          (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32)
        sep_perm)
  change AbiCallOk onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id) ctx
    (V4CallSpec.toAbiSpec mallocImpl_cc 80 miSpec) at hRaw
  exact AbiCallOk.conseq (spec := V4CallSpec.toAbiSpec mallocImpl_cc 80 miSpec) hsp_need
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hRaw

/-- `.oomAllowed` symbol-level `AbiCallOk` for `__libc_malloc_impl(req)` when
    `USER_VA_LIMIT ≤ req ≤ Pure.mallocMaxReq`: hits `SYS_mmap`, which cannot map within
    `USER_VA_LIMIT`, exiting cleanly via `.OutOfMemory` (`stackNeed ≥ 144`). -/
theorem libc_malloc_impl_oom_ge_va_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hdeps : ctx ⊢ deps.Ctx) (hoom : ctx ⊢ oomAllowed)
    (stackNeed : Nat := 144) (hsp_need : 144 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplOomGeVaSpec stackNeed) := by
  rw [hpl.sym_libc_malloc_impl]
  let stackOf : SymId → Nat := fun s => if s == 12 then 144 else 64
  let ext := ProofLib.Arm64.V5.Arm64EnvCtx.withCall (miV5BaseEnv pl) 7 3 mmapOomRawV4Spec
  have hMmapFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "__mmap")
      (V4CallSpec.toCallSpec (CallSig.c 6 1 64 .sysv) mmapOomRawV4Spec) := by
    rw [hpl.sym_mmap_alias]
    exact FnSpecAt.ofAbiCallOk (Nat.le_refl 64)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (AbiCallOk.mono_ctx hdeps deps.mmap_anon_rw_zero_vma_oom_ok)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall (cc := aapcs64CallConv 6 1 0 0 false) (sig := CallSig.c 6 1 64 .sysv)
      (arm64ExtSound_empty _ _ stackOf)
      (by change mallocImpl_ccTable.lookup 3 = some _; decide) rfl hMmapFn
  have hLinked := miV5_linked (maxCalleeStack := 64) hpl hcode hExt rfl rfl rfl (by
    intro d hd; simp only [mallocImpl_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [stackOf])
  let miSpec : V4CallSpec SepProp := mkV4GprSpec 0 1 1
    (fun xs => match xs with
      | [reqBv] => ⌜USER_VA_LIMIT ≤ reqBv.toNat ∧ reqBv.toNat ≤ Pure.mallocMaxReq.toNat⌝ ∗ vaSlots 1
      | _ => ⌜False⌝)
    (fun _ _ => ⌜False⌝)
  have hRaw := abiCallOk_of_wpProgCall_ctx hLinked (tp := 0#64) (sym := 12) (ccId := 0) (cc := mallocImpl_cc)
    (sig := CallSig.c 1 1 144 .sysv) (spec := miSpec)
    (by change mallocImpl_ccTable.lookup 0 = some mallocImpl_cc; decide) rfl fun args => by
      dsimp only [miSpec, mkV4GprSpec]
      refine am_matchGprList1_elim (Q := fun a =>
        wpProgCall arm64V4Arch .erased miV5Prog ext { tlsBase := 0#64 } (fun o _ => onExit o) 12 0 a (miSpec.post a))
        fun reqBv => ?_
      refine Entails.trans (by sep_perm :
          ctx ∗ (⌜USER_VA_LIMIT ≤ reqBv.toNat ∧ reqBv.toNat ≤ Pure.mallocMaxReq.toNat⌝ ∗ vaSlots 1) ⊢
          ⌜USER_VA_LIMIT ≤ reqBv.toNat ∧ reqBv.toNat ≤ Pure.mallocMaxReq.toNat⌝ ∗ (ctx ∗ vaSlots 1)) ?_
      refine pure_sepConj_elim_left fun ⟨hge_va, hle_max⟩ => ?_
      have hva_val : USER_VA_LIMIT = 2 ^ 48 := rfl
      have hmax_val : Pure.mallocMaxReq.toNat = 0x7fffffffffffeffe := rfl
      have hthr_val : Pure.MMAP_THRESHOLD = 131052 := rfl
      refine Entails.trans (sepConj_mono_left _ hoom) ?_
      prog_inline; intro ab _
      prog_steps_block
      prog_branch_false by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
      prog_steps_block
      prog_branch_true by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
      prog_steps_block
      have hlen_eq : (reqBv + 20#64).toNat = reqBv.toNat + 20 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have : reqBv.toNat + 20 < 2 ^ 64 := by omega
        omega
      prog_ext_call! => ptr
      · rw [hlen_eq]
        refine ⟨rfl, by omega, by omega, by decide, Or.inl (by decide), by decide, rfl⟩
      refine Entails.trans (by sep_perm :
          (⌜MMAP_MIN_ADDR ≤ ptr.toNat ∧ ptr.toNat % PAGE_SIZE = 0 ∧
              ptr.toNat + Arm64.pageAlignUp (reqBv + 20#64).toNat ≤ USER_VA_LIMIT⌝ ∗
            oomAllowed ∗ vaSlots 1 ∗ ptsTo ptr .full (List.replicate (Arm64.pageAlignUp (reqBv + 20#64).toNat) 0#8) ∗
            anonRange ptr (Arm64.pageAlignUp (reqBv + 20#64).toNat) ∗
            mappedPageRange (ptr.toNat / PAGE_SIZE) (Arm64.pageAlignUp (reqBv + 20#64).toNat / PAGE_SIZE) ∗
            vmaToken ptr (Arm64.pageAlignUp (reqBv + 20#64).toNat)) ∗ emp ⊢
          ⌜MMAP_MIN_ADDR ≤ ptr.toNat ∧ ptr.toNat % PAGE_SIZE = 0 ∧
              ptr.toNat + Arm64.pageAlignUp (reqBv + 20#64).toNat ≤ USER_VA_LIMIT⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun ⟨_, _, hlim⟩ => False.elim ?_
      rw [hlen_eq] at hlim
      have hpg_ge : reqBv.toNat + 20 ≤ Arm64.pageAlignUp (reqBv.toNat + 20) := by
        unfold Arm64.pageAlignUp PAGE_SIZE; omega
      omega
  change AbiCallOk onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id) ctx
    (V4CallSpec.toAbiSpec mallocImpl_cc 144 miSpec) at hRaw
  exact AbiCallOk.conseq (spec := V4CallSpec.toAbiSpec mallocImpl_cc 144 miSpec) hsp_need
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hRaw

end

/-! ## 4. Self-Contained `aligned_alloc` Failure / Large-OOM V5 Certificate (`alignedAllocFail`) -/

private def alignedAllocFailProg : MidProg :=
  MidProg.add MidProg.empty 3
    { fn := alignedAllocFail_l2
      cc := 0
      abPred := FrameChunksAbLayout alignedAllocFail_hints.frameSize alignedAllocFail_hints.chunks }

private def alignedAllocFailBaseEnv (pl : LinkPlacement) : Arm64EnvCtx :=
  Arm64EnvCtx.empty (fun sid =>
    match sid with
    | 0 => pl.symAddr "__malloc_replaced"
    | 1 => pl.symAddr "__libc_malloc_impl"
    | 2 => pl.symAddr "___errno_location"
    | 3 => pl.atomAddr aligned_allocAtom.id
    | _ => 0#64) alignedAllocFail_ccTable

private theorem alignedAllocFail_liveVeneers (pl : LinkPlacement)
    (hven60 : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hvenAc : pl.veneerAt aligned_allocAtom.id 0xac = none) :
    emp ⊢ AtomLiveVeneersLoaded aligned_allocAtom alignedAllocFail_hints pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hMem hKind hLive => ?_
  have hAll : ∀ r ∈ aligned_allocAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset = 0x60 ∨ r.offset = 0x90 ∨ r.offset = 0xac := by decide
  rcases hAll r hMem hKind with h | h | h
  · rw [h]; exact hven60
  · exfalso
    rw [h] at hLive
    rcases hLive with ⟨b, hb, hdead, hlo, hhi⟩
    have hnot : ∀ b ∈ alignedAllocFail_hints.blocks, b.dead = false →
        ¬ (b.off ≤ 0x90 ∧ 0x90 < b.off + b.insnsLen * 4) := by decide
    exact hnot b hb hdead ⟨hlo, hhi⟩
  · rw [h]; exact hvenAc

private theorem alignedAllocFail_linked {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {maxCalleeStack : Nat}
    (hCode : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hVen60 : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hVenAc : pl.veneerAt aligned_allocAtom.id 0xac = none)
    (hExt : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hSym : ext.symAddr = (alignedAllocFailBaseEnv pl).symAddr)
    (hConv : ext.callConvs = alignedAllocFail_ccTable)
    (hStackEntry : stackOf 3 = 32 + maxCalleeStack)
    (hStackLe : ∀ d ∈ alignedAllocFail_hints.callees, stackOf d.sym ≤ maxCalleeStack) :
    Arm64ProgLinked onExit ctx alignedAllocFailProg ext stackOf .sysv := by
  unfold alignedAllocFailProg
  refine (arm64ProgLinked_empty hExt).add (cc := alignedAllocFail_cc)
    (by rw [hConv]; decide) fun envCtx hSym' _ _ hCalls => ?_
  rw [hSym, hStackEntry]
  change Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr aligned_allocAtom.id) ctx envCtx
    alignedAllocFail_cc (32 + maxCalleeStack) .sysv
    (FrameChunksAbLayout alignedAllocFail_hints.frameSize alignedAllocFail_hints.chunks) alignedAllocFail_l2
  refine alignedAllocFail_lowerSoundWith_liveVeneers onExit pl ctx envCtx maxCalleeStack
    (fun d => stackOf d.sym) hCode
    (Entails.trans (by sep_frame) (alignedAllocFail_liveVeneers pl hVen60 hVenAc)) hStackLe ?_ ?_
  · intro desc calleeCc sig spec hMem hCc hSig hCall
    simp only [alignedAllocFail_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · have hFn := hCalls 1 1 calleeCc sig spec (by rw [hConv]; exact hCc) hSig hCall
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSym, alignedAllocFailBaseEnv,
        Arm64EnvCtx.empty] using hFn
    · have hFn := hCalls 2 2 calleeCc sig spec (by rw [hConv]; exact hCc) hSig hCall
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSym, alignedAllocFailBaseEnv,
        Arm64EnvCtx.empty] using hFn
  · intro desc hMem
    simp only [alignedAllocFail_hints, List.mem_singleton] at hMem
    subst hMem
    rw [hSym', hSym]
    simp [alignedAllocFailBaseEnv, Arm64EnvCtx.empty, LinkPlacement.resolveTarget, LinkPlacement.targetBase]

public section

/-- Immediate `ENOMEM` fast-path contract for `aligned_alloc(align, req)` when
    `align > 0x7ffffffff` or `req > 2 ^ 64 - 1 - align` (`stackNeed := 32`, touches only `errno`). -/
@[expose] def alignedAllocEnomemFastSpec (tp : BitVec 64) (oldErrno : BitVec 32)
    (stackNeed : Nat := 32) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜IsPow2AlignAny rb.x0.toNat ∧
      (0x7ffffffff < rb.x0.toNat ∨ 2 ^ 64 - 1 - rb.x0.toNat < rb.x1.toNat)⌝ ∗
    tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32

#derive_abi_frames alignedAllocEnomemFastSpec

/-- `__libc_malloc_impl` `ENOMEM` contract for `aligned_alloc(align, req)` when
    `Pure.mallocMaxReq < alignedAllocEffReq align req` (`stackNeed := 112`). -/
@[expose] def alignedAllocEnomemMallocSpec (pl : LinkPlacement) (tp : BitVec 64)
    (oldErrno : BitVec 32) (stackNeed : Nat := 112) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜IsPow2AlignAny rb.x0.toNat ∧ rb.x0.toNat ≤ 0x7ffffffff ∧
      rb.x1.toNat ≤ 2 ^ 64 - 1 - rb.x0.toNat ∧
      Pure.mallocMaxReq.toNat < alignedAllocEffReq rb.x0.toNat rb.x1.toNat⌝ ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32

#derive_abi_frames alignedAllocEnomemMallocSpec

/-- `.oomAllowed` diverging contract for `aligned_alloc(align, req)` when
    `USER_VA_LIMIT ≤ alignedAllocEffReq align req ≤ Pure.mallocMaxReq` (`stackNeed := 176`). -/
@[expose] def alignedAllocOomGeVaSpec (pl : LinkPlacement)
    (stackNeed : Nat := 176) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜IsPow2AlignAny rb.x0.toNat ∧ rb.x0.toNat ≤ 0x7ffffffff ∧
      rb.x1.toNat ≤ 2 ^ 64 - 1 - rb.x0.toNat ∧
      USER_VA_LIMIT ≤ alignedAllocEffReq rb.x0.toNat rb.x1.toNat ∧
      alignedAllocEffReq rb.x0.toNat rb.x1.toNat ≤ Pure.mallocMaxReq.toNat⌝ ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    vaSlots 1
  post := fun _ _ => ⌜False⌝

#derive_abi_frames alignedAllocOomGeVaSpec

/-- Symbol-level `AbiCallOk` for `aligned_alloc(align, req)` on the immediate `ENOMEM` fast path
    (`align > 0x7ffffffff ∨ req > 2 ^ 64 - 1 - align`). -/
theorem aligned_alloc_enomem_fast_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    (hdeps : ctx ⊢ deps.Ctx)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hven_aa_errno : pl.veneerAt aligned_allocAtom.id 0xac = none)
    (tp : BitVec 64) (oldErrno : BitVec 32)
    (stackNeed : Nat := 32) (hsp_need : 32 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocEnomemFastSpec tp oldErrno stackNeed) := by
  rw [hsym_aa]
  let stackOf : SymId → Nat := fun s => if s == 3 then 32 else 0
  let ext := ProofLib.Arm64.V5.Arm64EnvCtx.withCall (alignedAllocFailBaseEnv pl) 2 2 (errnoLocV4Spec 2 tp)
  have hErrnoFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "___errno_location")
      (V4CallSpec.toCallSpec (CallSig.c 0 1 0 .sysv) (errnoLocV4Spec 2 tp)) := by
    rw [hpl.sym_errno_alias]
    exact FnSpecAt.ofAbiCallOk (Nat.le_refl 0)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (AbiCallOk.mono_ctx hdeps (deps.errno_location_ok tp))
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall (cc := aapcs64CallConv 0 1 0 0 false) (sig := CallSig.c 0 1 0 .sysv)
      (arm64ExtSound_empty _ _ stackOf)
      (by change alignedAllocFail_ccTable.lookup 2 = some _; decide) rfl hErrnoFn
  have hLinked := alignedAllocFail_linked (maxCalleeStack := 0) hcode_aa hven_aa_malloc hven_aa_errno
    hExt rfl rfl rfl (by
      intro d hd; simp only [alignedAllocFail_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> simp [stackOf])
  let aaSpec : V4CallSpec SepProp := mkV4GprSpec 0 2 1
    (fun xs => match xs with
      | [a, r] => ⌜IsPow2AlignAny a.toNat ∧ (0x7ffffffff < a.toNat ∨ 2 ^ 64 - 1 - a.toNat < r.toNat)⌝ ∗
          tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [ptr] => ⌜ptr = 0#64⌝ ∗ tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32
      | _ => ⌜False⌝)
  have hRaw := abiCallOk_of_wpProgCall hLinked (tp := 0#64) (sym := 3) (ccId := 0) (cc := alignedAllocFail_cc)
    (sig := CallSig.c 2 1 32 .sysv) (spec := aaSpec)
    (by change alignedAllocFail_ccTable.lookup 0 = some alignedAllocFail_cc; decide) rfl fun args => by
      dsimp only [aaSpec, mkV4GprSpec]
      refine am_matchGprList2_elim_noctx (Q := fun a =>
        wpProgCall arm64V4Arch .erased alignedAllocFailProg ext { tlsBase := 0#64 } (fun o _ => onExit o) 3 0 a (aaSpec.post a))
        fun alignBv reqBv => ?_
      refine pure_sepConj_elim_left fun ⟨ha, hfail⟩ => ?_
      have ⟨hand0, hneg_and⟩ := aa_any_align_pow2 ha
      prog_inline; intro ab _
      prog_steps_block
      prog_branch_false by rw [hand0]; rfl
      prog_steps_block
      prog_branch_true by rw [hneg_and]; exact aa_blk1_fail_cond hfail
      prog_enter
      prog_ext_call! => p
      refine Entails.trans (by sep_perm :
          (tpidrOwn .discarded tp ∗ ⌜p = tp - 0xa4#64⌝) ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ⊢
          ⌜p = tp - 0xa4#64⌝ ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ tpidrOwn .discarded tp) ?_
      refine pure_sepConj_elim_left fun hp => ?_
      subst hp
      prog_steps_block
      prog_steps_block
      exact pure_sepConj_intro_left rfl (by
        change (ptsToU32 (tp - 0xa4#64) .full 12#32 ∗ tpidrOwn .discarded tp) ⊢
          (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32)
        sep_perm)
  change AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
    (V4CallSpec.toAbiSpec alignedAllocFail_cc 32 aaSpec) at hRaw
  exact AbiCallOk.conseq (spec := V4CallSpec.toAbiSpec alignedAllocFail_cc 32 aaSpec) hsp_need
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hRaw

/-- Symbol-level `AbiCallOk` for `aligned_alloc(align, req)` when
    `Pure.mallocMaxReq < alignedAllocEffReq align req` (`__libc_malloc_impl` returns `NULL` with
    `*errno = 12#32`, `stackNeed ≥ 112`). -/
theorem aligned_alloc_enomem_malloc_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    (hcode_mi : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hdeps : ctx ⊢ deps.Ctx)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hven_aa_errno : pl.veneerAt aligned_allocAtom.id 0xac = none)
    (tp : BitVec 64) (oldErrno : BitVec 32)
    (stackNeed : Nat := 112) (hsp_need : 112 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocEnomemMallocSpec pl tp oldErrno stackNeed) := by
  rw [hsym_aa]
  let mSpec : V4CallSpec SepProp := mkV4GprSpec 1 1 1
    (fun xs => match xs with
      | [reqBv] => ⌜Pure.mallocMaxReq.toNat < reqBv.toNat⌝ ∗
          tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [ptr] => ⌜ptr = 0#64⌝ ∗ tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32
      | _ => ⌜False⌝)
  let stackOf : SymId → Nat := fun s => if s == 3 then 112 else 80
  let ext := ProofLib.Arm64.V5.Arm64EnvCtx.withCall (alignedAllocFailBaseEnv pl) 1 1 mSpec
  have hmalloc := libc_malloc_impl_enomem_sym_ok hpl deps hcode_mi hdeps tp oldErrno 80 (Nat.le_refl _)
  have hMallocFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "__libc_malloc_impl")
      (V4CallSpec.toCallSpec (CallSig.c 1 1 80 .sysv) mSpec) :=
    FnSpecAt.ofAbiCallOk (Nat.le_refl 80) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hmalloc
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall (cc := aapcs64CallConv 1 1 0 0 false) (sig := CallSig.c 1 1 80 .sysv)
      (arm64ExtSound_empty _ _ stackOf)
      (by change alignedAllocFail_ccTable.lookup 1 = some _; decide) rfl hMallocFn
  have hLinked := alignedAllocFail_linked (maxCalleeStack := 80) hcode_aa hven_aa_malloc hven_aa_errno
    hExt rfl rfl rfl (by
      intro d hd; simp only [alignedAllocFail_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> simp [stackOf])
  let aaSpec : V4CallSpec SepProp := mkV4GprSpec 0 2 1
    (fun xs => match xs with
      | [a, r] =>
        ⌜IsPow2AlignAny a.toNat ∧ a.toNat ≤ 0x7ffffffff ∧ r.toNat ≤ 2 ^ 64 - 1 - a.toNat ∧
          Pure.mallocMaxReq.toNat < alignedAllocEffReq a.toNat r.toNat⌝ ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [ptr] =>
        ⌜ptr = 0#64⌝ ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32
      | _ => ⌜False⌝)
  have hRaw := abiCallOk_of_wpProgCall hLinked (tp := 0#64) (sym := 3) (ccId := 0) (cc := alignedAllocFail_cc)
    (sig := CallSig.c 2 1 112 .sysv) (spec := aaSpec)
    (by change alignedAllocFail_ccTable.lookup 0 = some alignedAllocFail_cc; decide) rfl fun args => by
      dsimp only [aaSpec, mkV4GprSpec]
      refine am_matchGprList2_elim_noctx (Q := fun a =>
        wpProgCall arm64V4Arch .erased alignedAllocFailProg ext { tlsBase := 0#64 } (fun o _ => onExit o) 3 0 a (aaSpec.post a))
        fun alignBv reqBv => ?_
      refine pure_sepConj_elim_left fun ⟨ha, ha_le, hreq_le, hgt_max⟩ => ?_
      have ⟨hand0, hneg_and⟩ := aa_any_align_pow2 ha
      have ⟨heff_lt64, heff_bv⟩ := aa_blk4_eff_req_any ha_le hreq_le
      prog_inline; intro ab _
      prog_steps_block
      prog_branch_false by rw [hand0]; rfl
      prog_steps_block
      prog_branch_false by rw [hneg_and]; exact aa_blk1_pass_cond ha_le hreq_le
      prog_enter; prog_pure_n 64
      rw [show (progArch arm64V4Arch .erased alignedAllocFailProg ext { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr ext 0 =
          pl.symAddr "__malloc_replaced" from rfl, hpl.sym_malloc_replaced]
      prog_steps_block
      prog_enter; prog_pure_n 64
      rw [aa_blk4_align_eff_any, heff_bv]
      prog_ext_call! => ptr
      · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt heff_lt64]; exact hgt_max
      refine Entails.trans (by sep_perm :
          (⌜ptr = 0#64⌝ ∗ tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32) ∗
            ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ⊢
          ⌜ptr = 0#64⌝ ∗ ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
            tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32) ?_
      refine pure_sepConj_elim_left fun hptr => ?_
      subst hptr
      prog_steps_block
      prog_steps_block
      prog_steps_block
      exact pure_sepConj_intro_left rfl Entails.rfl
  change AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
    (V4CallSpec.toAbiSpec alignedAllocFail_cc 112 aaSpec) at hRaw
  exact AbiCallOk.conseq (spec := V4CallSpec.toAbiSpec alignedAllocFail_cc 112 aaSpec) hsp_need
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hRaw

/-- `.oomAllowed` symbol-level `AbiCallOk` for `aligned_alloc(align, req)` when
    `USER_VA_LIMIT ≤ alignedAllocEffReq align req ≤ Pure.mallocMaxReq`: delegates to
    `__libc_malloc_impl`, which exits cleanly via `.OutOfMemory` (`stackNeed ≥ 176`). -/
theorem aligned_alloc_oom_ge_va_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    (hcode_mi : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hdeps : ctx ⊢ deps.Ctx) (hoom : ctx ⊢ oomAllowed)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hven_aa_errno : pl.veneerAt aligned_allocAtom.id 0xac = none)
    (stackNeed : Nat := 176) (hsp_need : 176 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocOomGeVaSpec pl stackNeed) := by
  rw [hsym_aa]
  let mSpec : V4CallSpec SepProp := mkV4GprSpec 1 1 1
    (fun xs => match xs with
      | [reqBv] => ⌜USER_VA_LIMIT ≤ reqBv.toNat ∧ reqBv.toNat ≤ Pure.mallocMaxReq.toNat⌝ ∗ vaSlots 1
      | _ => ⌜False⌝)
    (fun _ _ => ⌜False⌝)
  let stackOf : SymId → Nat := fun s => if s == 3 then 176 else 144
  let ext := ProofLib.Arm64.V5.Arm64EnvCtx.withCall (alignedAllocFailBaseEnv pl) 1 1 mSpec
  have hmalloc := libc_malloc_impl_oom_ge_va_sym_ok hpl deps hcode_mi hdeps hoom 144 (Nat.le_refl _)
  have hMallocFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "__libc_malloc_impl")
      (V4CallSpec.toCallSpec (CallSig.c 1 1 144 .sysv) mSpec) :=
    FnSpecAt.ofAbiCallOk (Nat.le_refl 144) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hmalloc
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall (cc := aapcs64CallConv 1 1 0 0 false) (sig := CallSig.c 1 1 144 .sysv)
      (arm64ExtSound_empty _ _ stackOf)
      (by change alignedAllocFail_ccTable.lookup 1 = some _; decide) rfl hMallocFn
  have hLinked := alignedAllocFail_linked (maxCalleeStack := 144) hcode_aa hven_aa_malloc hven_aa_errno
    hExt rfl rfl rfl (by
      intro d hd; simp only [alignedAllocFail_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> simp [stackOf])
  let aaSpec : V4CallSpec SepProp := mkV4GprSpec 0 2 1
    (fun xs => match xs with
      | [a, r] =>
        ⌜IsPow2AlignAny a.toNat ∧ a.toNat ≤ 0x7ffffffff ∧ r.toNat ≤ 2 ^ 64 - 1 - a.toNat ∧
          USER_VA_LIMIT ≤ alignedAllocEffReq a.toNat r.toNat ∧
          alignedAllocEffReq a.toNat r.toNat ≤ Pure.mallocMaxReq.toNat⌝ ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ vaSlots 1
      | _ => ⌜False⌝)
    (fun _ _ => ⌜False⌝)
  have hRaw := abiCallOk_of_wpProgCall hLinked (tp := 0#64) (sym := 3) (ccId := 0) (cc := alignedAllocFail_cc)
    (sig := CallSig.c 2 1 176 .sysv) (spec := aaSpec)
    (by change alignedAllocFail_ccTable.lookup 0 = some alignedAllocFail_cc; decide) rfl fun args => by
      dsimp only [aaSpec, mkV4GprSpec]
      refine am_matchGprList2_elim_noctx (Q := fun a =>
        wpProgCall arm64V4Arch .erased alignedAllocFailProg ext { tlsBase := 0#64 } (fun o _ => onExit o) 3 0 a (aaSpec.post a))
        fun alignBv reqBv => ?_
      refine pure_sepConj_elim_left fun ⟨ha, ha_le, hreq_le, hge_va, hle_max⟩ => ?_
      have ⟨hand0, hneg_and⟩ := aa_any_align_pow2 ha
      have ⟨heff_lt64, heff_bv⟩ := aa_blk4_eff_req_any ha_le hreq_le
      prog_inline; intro ab _
      prog_steps_block
      prog_branch_false by rw [hand0]; rfl
      prog_steps_block
      prog_branch_false by rw [hneg_and]; exact aa_blk1_pass_cond ha_le hreq_le
      prog_enter; prog_pure_n 64
      rw [show (progArch arm64V4Arch .erased alignedAllocFailProg ext { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr ext 0 =
          pl.symAddr "__malloc_replaced" from rfl, hpl.sym_malloc_replaced]
      prog_steps_block
      prog_enter; prog_pure_n 64
      rw [aa_blk4_align_eff_any, heff_bv]
      prog_ext_call! => ptr
      · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt heff_lt64]; exact ⟨hge_va, hle_max⟩
      exact pure_sepConj_elim_left fun hf => False.elim hf
  change AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
    (V4CallSpec.toAbiSpec alignedAllocFail_cc 176 aaSpec) at hRaw
  exact AbiCallOk.conseq (spec := V4CallSpec.toAbiSpec alignedAllocFail_cc 176 aaSpec) hsp_need
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hRaw

end

/-! ## 5. Full 6-Block `posix_memalign` V5 Certificate (Success + `ENOMEM` + `EINVAL`) -/

private def posixMemalignFullProg : MidProg :=
  MidProg.add MidProg.empty 2
    { fn := posixMemalignFull_l2
      cc := 0
      abPred := FrameChunksAbLayout posixMemalignFull_hints.frameSize posixMemalignFull_hints.chunks }

private def posixMemalignFullBaseEnv (pl : LinkPlacement) : Arm64EnvCtx :=
  Arm64EnvCtx.empty (fun sid =>
    match sid with
    | 0 => pl.symAddr "aligned_alloc"
    | 1 => pl.symAddr "___errno_location"
    | 2 => pl.atomAddr posix_memalignAtom.id
    | _ => 0#64) posixMemalignFull_ccTable

private theorem posixMemalignFull_veneers (pl : LinkPlacement)
    (hven24 : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (hven44 : pl.veneerAt posix_memalignAtom.id 0x44 = none) :
    emp ⊢ AtomVeneersLoaded posix_memalignAtom pl := by
  refine atomVeneersLoaded_of_relocs fun r hMem hKind => ?_
  have hAll : ∀ r ∈ posix_memalignAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset = 0x24 ∨ r.offset = 0x44 := by decide
  rcases hAll r hMem hKind with h | h
  · rw [h]; exact hven24
  · rw [h]; exact hven44

private theorem posixMemalignFull_linked {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {maxCalleeStack : Nat}
    (hCode : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hVen24 : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (hVen44 : pl.veneerAt posix_memalignAtom.id 0x44 = none)
    (hExt : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hSym : ext.symAddr = (posixMemalignFullBaseEnv pl).symAddr)
    (hConv : ext.callConvs = posixMemalignFull_ccTable)
    (hStackEntry : stackOf 2 = 32 + maxCalleeStack)
    (hStackLe : ∀ d ∈ posixMemalignFull_hints.callees, stackOf d.sym ≤ maxCalleeStack) :
    Arm64ProgLinked onExit ctx posixMemalignFullProg ext stackOf .sysv := by
  unfold posixMemalignFullProg
  refine (arm64ProgLinked_empty hExt).add (cc := posixMemalignFull_cc)
    (by rw [hConv]; decide) fun envCtx _ _ _ hCalls => ?_
  rw [hSym, hStackEntry]
  change Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr posix_memalignAtom.id) ctx envCtx
    posixMemalignFull_cc (32 + maxCalleeStack) .sysv
    (FrameChunksAbLayout posixMemalignFull_hints.frameSize posixMemalignFull_hints.chunks)
    posixMemalignFull_l2
  refine posixMemalignFull_lowerSoundWith onExit pl ctx envCtx maxCalleeStack
    (fun d => stackOf d.sym) hCode
    (Entails.trans (by sep_frame) (posixMemalignFull_veneers pl hVen24 hVen44)) hStackLe ?_
  intro desc calleeCc sig spec hMem hCc hSig hCall
  simp only [posixMemalignFull_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl
  · have hFn := hCalls 0 1 calleeCc sig spec (by rw [hConv]; exact hCc) hSig hCall
    refine ⟨rfl, ?_⟩
    simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSym, posixMemalignFullBaseEnv,
      Arm64EnvCtx.empty] using hFn
  · have hFn := hCalls 1 2 calleeCc sig spec (by rw [hConv]; exact hCc) hSig hCall
    refine ⟨rfl, ?_⟩
    simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSym, posixMemalignFullBaseEnv,
      Arm64EnvCtx.empty] using hFn

private theorem wpProgOps_store_uninit_u64_bupd
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {Pre F : SepProp} {a v : BitVec 64}
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : Val.encodeLE .w64 (envGet env valVar) = leBytes64 v)
    (hUpd : Pre ⊢ |==> (ptsToUninit a 8 ∗ F))
    (hCont : (ptsToU64 a .full v ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit rest env k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
      (.store .w64 addrVar valVar :: rest) env k := by
  have h1 := wpOp_store_bupd_intro (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
    .w64 addrVar valVar env
    (fun env' => wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit rest env' k)
    (P := Pre) (by
      rw [hAddr]
      refine Entails.trans hUpd (bupd_mono ?_)
      refine sepConj_mono (sepOr_intro_left _ _) (sepImp_intro ?_)
      rw [hVal]
      change (F ∗ ptsToU64 a .full v) ⊢ _
      exact Entails.trans (by sep_perm) hCont)
  change (emp ∗ Pre) ⊢ _ at h1
  exact Entails.trans (by sep_perm) h1

public section

/-- AAPCS64 contract for `posix_memalign(memptr, align, req)` when `align ≤ 7`: returns `22#64`
    (`EINVAL`) immediately without touching `memptr`, `errno`, or the heap (`stackNeed := 32`). -/
@[expose] def posixMemalignEinvalLt8Spec (stackNeed : Nat := 32) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x1.toNat ≤ 7⌝
  post := fun _ rb' => ⌜rb'.x0 = 22#64⌝

#derive_abi_frames posixMemalignEinvalLt8Spec

/-- Symbol-level `AbiCallOk` for `posix_memalign(memptr, align, req)` when `align ≤ 7` (`EINVAL`). -/
theorem posix_memalign_einval_lt8_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (hven_pm_errno : pl.veneerAt posix_memalignAtom.id 0x44 = none)
    (stackNeed : Nat := 32) (hsp_need : 32 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignEinvalLt8Spec stackNeed) := by
  rw [hsym_pm]
  let stackOf : SymId → Nat := fun s => if s == 2 then 32 else 0
  let ext := posixMemalignFullBaseEnv pl
  have hLinked := posixMemalignFull_linked (onExit := onExit) (maxCalleeStack := 0) hcode_pm hven_pm hven_pm_errno
    (arm64ExtSound_empty _ _ stackOf) rfl rfl rfl (by
      intro d hd; simp only [posixMemalignFull_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> simp [stackOf])
  let pmSpec : V4CallSpec SepProp := mkV4GprSpec 0 3 1
    (fun xs => match xs with | [_, a, _] => ⌜a.toNat ≤ 7⌝ | _ => ⌜False⌝)
    (fun _ rs => match rs with | [r] => ⌜r = 22#64⌝ | _ => ⌜False⌝)
  have hRaw := abiCallOk_of_wpProgCall hLinked (tp := 0#64) (sym := 2) (ccId := 0) (cc := posixMemalignFull_cc)
    (sig := CallSig.c 3 1 32 .sysv) (spec := pmSpec)
    (by change posixMemalignFull_ccTable.lookup 0 = some posixMemalignFull_cc; decide) rfl fun args => by
      dsimp only [pmSpec, mkV4GprSpec]
      refine am_matchGprList3_elim_noctx (Q := fun a =>
        wpProgCall arm64V4Arch .erased posixMemalignFullProg ext { tlsBase := 0#64 } (fun o _ => onExit o) 2 0 a (pmSpec.post a))
        fun _ alignBv _ => ?_
      refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) (pure_sepConj_elim_left fun hle7 => ?_)
      prog_inline; intro ab _
      prog_steps_block
      prog_branch_true by
        rw [BitVec.ule_eq_decide, decide_eq_true_eq]; change alignBv.toNat ≤ 7; omega
      prog_steps_block
      exact pure_intro rfl
  change AbiCallOk onExit (pl.atomAddr posix_memalignAtom.id) ctx
    (V4CallSpec.toAbiSpec posixMemalignFull_cc 32 pmSpec) at hRaw
  exact AbiCallOk.conseq (spec := V4CallSpec.toAbiSpec posixMemalignFull_cc 32 pmSpec) hsp_need
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hRaw

end

/-! ## 6. Generic Nullable `posix_memalign` Lifter (POSIX `*memptr` Preservation on `ENOMEM`) -/

/-- Errno-explicit nullable `aligned_alloc(align, req)` contract over `heap` / `heapCore`:
    on `0#64` (`ENOMEM`), exposes `∃ₛ tp, tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32`
    alongside `heapCore` so `posix_memalign` can read `*errno = 12#32` via `___errno_location()`. -/
private def alignedAllocNullableErrnoSpec (heap heapCore : SepProp)
    (block : BitVec 64 → Nat → SepProp) (stackNeed : Nat) (maxReq : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜AlignedAllocSupportedAt maxReq rb.x0.toNat rb.x1.toNat⌝ ∗ heap
  post := fun rb rb' =>
    let align := rb.x0.toNat; let req := rb.x1.toNat; let ptr := rb'.x0
    ((⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr req ∗ block ptr req ∗ heap) ∨ₛ
     (⌜ptr = 0#64 ∧ AlignedAllocMustFail align req⌝ ∗
      (∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32) ∗
      heapCore))

private def aaNullableErrnoV4Spec (heap heapCore : SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 2 1
    (fun xs => match xs with
      | [alignBv, reqBv] => ⌜AlignedAllocSupportedAt maxReq alignBv.toNat reqBv.toNat⌝ ∗ heap
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [alignBv, reqBv], [ptr] =>
        let align := alignBv.toNat; let req := reqBv.toNat
        ((⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
            ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr req ∗ block ptr req ∗ heap) ∨ₛ
         (⌜ptr = 0#64 ∧ AlignedAllocMustFail align req⌝ ∗
          (∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32) ∗
          heapCore))
      | _, _ => ⌜False⌝)

private def posixMemalignGenericNullableSpec (heap : SepProp) (block : BitVec 64 → Nat → SepProp)
    (P_memptr : BitVec 64 → SepProp) (stackNeed : Nat) (maxReq : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜AlignedAllocSupportedAt maxReq rb.x1.toNat rb.x2.toNat ∧ 8 ≤ rb.x1.toNat ∧
      rb.x0 ≠ 0#64 ∧ rb.x0.toNat + 8 ≤ USER_VA_LIMIT⌝ ∗
    P_memptr rb.x0 ∗ heap
  post := fun rb rb' =>
    let memptr := rb.x0; let align := rb.x1.toNat; let req := rb.x2.toNat
    ((⌜rb'.x0 = 0#64⌝ ∗ ∃ₛ (ptr : BitVec 64),
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
          ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
        ptsToU64 memptr .full ptr ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap) ∨ₛ
     (⌜rb'.x0 = 12#64 ∧ AlignedAllocMustFail align req⌝ ∗
      P_memptr memptr ∗ heap))

private theorem posix_memalign_generic_nullable_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    (hdeps : ctx ⊢ deps.Ctx)
    {heap heapCore : SepProp} {block : BitVec 64 → Nat → SepProp}
    {P_memptr : BitVec 64 → SepProp} {maxReq alignedAllocStack : Nat}
    (hheap_eq : heap = (ErrnoOwn ∗ heapCore))
    (hUninit : ∀ memptr : BitVec 64, P_memptr memptr ⊢ |==> ptsToUninit memptr 8)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (hven_pm_errno : pl.veneerAt posix_memalignAtom.id 0x44 = none)
    (haa : AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNullableErrnoSpec heap heapCore block alignedAllocStack maxReq)) :
    AbiCallOk onExit (pl.atomAddr posix_memalignAtom.id) ctx
      (posixMemalignGenericNullableSpec heap block P_memptr (alignedAllocStack + 32) maxReq) := by
  let aaSpec := aaNullableErrnoV4Spec heap heapCore block maxReq
  let stackOf : SymId → Nat := fun s =>
    match s with | 0 => alignedAllocStack | 1 => 0 | 2 => 32 + alignedAllocStack | _ => 0
  let ext := ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam
    (ProofLib.Arm64.V5.Arm64EnvCtx.withCall (posixMemalignFullBaseEnv pl) 0 1 aaSpec) 1 2 (errnoLocV4Spec 2)
  have hAAFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "aligned_alloc")
      (V4CallSpec.toCallSpec (CallSig.c 2 1 alignedAllocStack .sysv) aaSpec) :=
    FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) haa
  have hErrnoFn : ∀ tp : BitVec 64, ctx ⊢ FnSpecAt onExit (pl.symAddr "___errno_location")
      (V4CallSpec.toCallSpec (CallSig.c 0 1 0 .sysv) (errnoLocV4Spec 2 tp)) := fun tp => by
    rw [hpl.sym_errno_alias]
    exact FnSpecAt.ofAbiCallOk (Nat.le_refl 0) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (AbiCallOk.mono_ctx hdeps (deps.errno_location_ok tp))
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCallFam (cc := aapcs64CallConv 0 1 0 0 false) (sig := CallSig.c 0 1 0 .sysv)
      (arm64ExtSound_withCall (cc := aapcs64CallConv 2 1 0 0 false)
        (sig := CallSig.c 2 1 alignedAllocStack .sysv)
        (arm64ExtSound_empty _ _ stackOf)
        (by change posixMemalignFull_ccTable.lookup 1 = some _; decide) rfl hAAFn)
      (by change posixMemalignFull_ccTable.lookup 2 = some _; decide) rfl hErrnoFn
  have hLinked := posixMemalignFull_linked (maxCalleeStack := alignedAllocStack)
    hcode_pm hven_pm hven_pm_errno hExt rfl rfl rfl (by
      intro d hd; simp only [posixMemalignFull_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> simp [stackOf])
  let pmSpec : V4CallSpec SepProp := mkV4GprSpec 0 3 1
    (fun xs => match xs with
      | [memptr, alignBv, reqBv] =>
        ⌜AlignedAllocSupportedAt maxReq alignBv.toNat reqBv.toNat ∧ 8 ≤ alignBv.toNat ∧
          memptr ≠ 0#64 ∧ memptr.toNat + 8 ≤ USER_VA_LIMIT⌝ ∗ P_memptr memptr ∗ heap
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [memptr, alignBv, reqBv], [ret0] =>
        let align := alignBv.toNat; let req := reqBv.toNat
        ((⌜ret0 = 0#64⌝ ∗ ∃ₛ (ptr : BitVec 64),
            ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
              ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
            ptsToU64 memptr .full ptr ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap) ∨ₛ
         (⌜ret0 = 12#64 ∧ AlignedAllocMustFail align req⌝ ∗ P_memptr memptr ∗ heap))
      | _, _ => ⌜False⌝)
  have hRaw := abiCallOk_of_wpProgCall hLinked (tp := 0#64) (sym := 2) (ccId := 0) (cc := posixMemalignFull_cc)
    (sig := CallSig.c 3 1 (32 + alignedAllocStack) .sysv) (spec := pmSpec)
    (by change posixMemalignFull_ccTable.lookup 0 = some posixMemalignFull_cc; decide) rfl fun args => by
      dsimp only [pmSpec, mkV4GprSpec]
      refine am_matchGprList3_elim_noctx (Q := fun a =>
        wpProgCall arm64V4Arch .erased posixMemalignFullProg ext { tlsBase := 0#64 } (fun o _ => onExit o) 2 0 a (pmSpec.post a))
        fun memptr alignBv reqBv => ?_
      refine pure_sepConj_elim_left fun ⟨hsup, ha8, hmnz, hmva⟩ => ?_
      prog_inline; intro ab _
      prog_steps_block
      prog_branch_false by
        rw [BitVec.ule_eq_decide, decide_eq_false_iff_not]; change ¬(alignBv.toNat ≤ 7); omega
      prog_steps_block
      prog_ext_call! (show ext.calls 0 1 aaSpec from Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) => ptr
      rw [sepOr_sepConj_left]
      refine sepOr_elim ?_ ?_
      · -- Success branch (`ptr ≠ 0#64`): convert `P_memptr` to `ptsToUninit` and store `ptr`
        refine Entails.trans (by sep_perm :
            (⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % alignBv.toNat = 0 ∧
                ptr.toNat + reqBv.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + reqBv.toNat ≤ 2 ^ 64⌝ ∗
              ptsToUninit ptr reqBv.toNat ∗ block ptr reqBv.toNat ∗ heap) ∗ P_memptr memptr ⊢
            ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % alignBv.toNat = 0 ∧
                ptr.toNat + reqBv.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + reqBv.toNat ≤ 2 ^ 64⌝ ∗
              P_memptr memptr ∗ ptsToUninit ptr reqBv.toNat ∗ block ptr reqBv.toNat ∗ heap)
          (pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_al, hptr_va, hptr_64⟩ => ?_)
        prog_steps_block
        prog_branch_false by exact beq_false_of_ne hptr_nz
        prog_enter; prog_pure_n 64
        refine wpProgOps_store_uninit_u64_bupd (a := memptr) (v := ptr) rfl
          (by simp [envGet, List.getD, Val.encodeLE])
          (Entails.trans (sepConj_mono_left _ (hUninit memptr)) (bupd_frame_r _ _)) ?_
        prog_steps_block
        refine Entails.trans ?_ (sepOr_intro_left _ _)
        refine pure_sepConj_intro_left rfl ?_
        refine Entails.trans ?_ (sepExists_intro _ ptr)
        exact pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_al, hptr_va, hptr_64⟩ (by sep_perm)
      · -- Failure branch (`ptr = 0#64`): read `*errno = 12#32`, preserve `P_memptr` untouched!
        refine Entails.trans (by sep_perm :
            (⌜ptr = 0#64 ∧ AlignedAllocMustFail alignBv.toNat reqBv.toNat⌝ ∗
              (∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32) ∗
              heapCore) ∗ P_memptr memptr ⊢
            ⌜ptr = 0#64 ∧ AlignedAllocMustFail alignBv.toNat reqBv.toNat⌝ ∗
              (∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32) ∗
              (P_memptr memptr ∗ heapCore))
          (pure_sepConj_elim_left fun ⟨hptr0, hfail⟩ => ?_)
        subst hptr0
        rw [sepExists_sepConj_left]
        refine sepExists_elim fun tp => ?_
        prog_steps_block
        prog_enter
        prog_ext_call! (show ext.calls 1 2 (errnoLocV4Spec 2 tp) from Or.inl ⟨rfl, rfl, tp, rfl⟩) => p2
        refine Entails.trans (by sep_perm :
            (tpidrOwn .discarded tp ∗ ⌜p2 = tp - 0xa4#64⌝) ∗
              ptsToU32 (tp - 0xa4#64) .full 12#32 ∗ P_memptr memptr ∗ heapCore ⊢
            ⌜p2 = tp - 0xa4#64⌝ ∗ ptsToU32 (tp - 0xa4#64) .full 12#32 ∗
              tpidrOwn .discarded tp ∗ P_memptr memptr ∗ heapCore) ?_
        refine pure_sepConj_elim_left fun hp2 => ?_
        subst hp2
        prog_steps_block
        prog_steps_block
        refine Entails.trans ?_ (sepOr_intro_right _ _)
        refine pure_sepConj_intro_left ⟨rfl, hfail⟩ ?_
        have hpack : (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32) ⊢ ErrnoOwn := by
          unfold ErrnoOwn
          exact Entails.trans
            (sepExists_intro (fun e => tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full e) 12#32)
            (sepExists_intro (fun t => ∃ₛ e, tpidrOwn .discarded t ∗ ptsToU32 (t - 0xa4#64) .full e) tp)
        rw [hheap_eq]
        refine Entails.trans (by sep_perm :
            ptsToU32 (tp - 0xa4#64) .full 12#32 ∗ tpidrOwn .discarded tp ∗ P_memptr memptr ∗ heapCore ⊢
            P_memptr memptr ∗ (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32) ∗ heapCore) ?_
        exact sepConj_mono_right _ (sepConj_mono_left _ hpack)
  change AbiCallOk onExit (pl.atomAddr posix_memalignAtom.id) ctx
    (V4CallSpec.toAbiSpec posixMemalignFull_cc (32 + alignedAllocStack) pmSpec) at hRaw
  exact AbiCallOk.conseq (spec := V4CallSpec.toAbiSpec posixMemalignFull_cc (32 + alignedAllocStack) pmSpec)
    (by dsimp only [V4CallSpec.toAbiSpec, posixMemalignGenericNullableSpec]; omega)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hRaw

/-! ## 7. Unified Nullable & Full-Range `Unit`-Mode Specs and `MallocngUnitOomAlignedFullIface` -/

public section

/-- Budget-free OOM-mode nullable AAPCS64 `aligned_alloc(align, req)` contract over
    `AlignedAllocSupportedAt maxReq align req`: returns either an aligned non-null block
    `(ptsToUninit ptr req ∗ block ptr req)` or `0#64` (`ENOMEM`) preserving `heap`. -/
@[expose] def alignedAllocNullableUnitSpec (heap : SepProp) (block : BitVec 64 → Nat → SepProp)
    (stackNeed : Nat := 0) (maxReq : Nat := 2 ^ 62) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜AlignedAllocSupportedAt maxReq rb.x0.toNat rb.x1.toNat⌝ ∗ heap
  post := fun rb rb' =>
    let align := rb.x0.toNat; let req := rb.x1.toNat; let ptr := rb'.x0
    ((⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr req ∗ block ptr req ∗ heap) ∨ₛ
     (⌜ptr = 0#64 ∧ AlignedAllocMustFail align req⌝ ∗ heap))

#derive_abi_frames alignedAllocNullableUnitSpec

/-- Budget-free OOM-mode nullable AAPCS64 `posix_memalign(memptr, align, req)` over
    `ptsToUninit memptr 8`: on `0#64` stores the aligned block pointer into `*memptr`; on `12#64`
    (`ENOMEM`) preserves `ptsToUninit memptr 8` and `heap` untouched. -/
@[expose] def posixMemalignUninitNullableUnitSpec (heap : SepProp) (block : BitVec 64 → Nat → SepProp)
    (stackNeed : Nat := 0) (maxReq : Nat := 2 ^ 62) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜AlignedAllocSupportedAt maxReq rb.x1.toNat rb.x2.toNat ∧ 8 ≤ rb.x1.toNat ∧
      rb.x0 ≠ 0#64 ∧ rb.x0.toNat + 8 ≤ USER_VA_LIMIT⌝ ∗
    ptsToUninit rb.x0 8 ∗ heap
  post := fun rb rb' =>
    let memptr := rb.x0; let align := rb.x1.toNat; let req := rb.x2.toNat
    ((⌜rb'.x0 = 0#64⌝ ∗ ∃ₛ (ptr : BitVec 64),
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
          ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
        ptsToU64 memptr .full ptr ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap) ∨ₛ
     (⌜rb'.x0 = 12#64 ∧ AlignedAllocMustFail align req⌝ ∗
      ptsToUninit memptr 8 ∗ heap))

#derive_abi_frames posixMemalignUninitNullableUnitSpec

/-- Budget-free OOM-mode nullable AAPCS64 `posix_memalign(memptr, align, req)` over
    `ptsToU64 memptr .full oldVal`: on `0#64` overwrites `*memptr := ptr`; on `12#64` (`ENOMEM`)
    preserves `ptsToU64 memptr .full oldVal` UNMODIFIED (POSIX.1-2008) together with `heap`. -/
@[expose] def posixMemalignNullableUnitSpec (heap : SepProp) (block : BitVec 64 → Nat → SepProp)
    (oldVal : BitVec 64) (stackNeed : Nat := 0) (maxReq : Nat := 2 ^ 62) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜AlignedAllocSupportedAt maxReq rb.x1.toNat rb.x2.toNat ∧ 8 ≤ rb.x1.toNat ∧
      rb.x0 ≠ 0#64 ∧ rb.x0.toNat + 8 ≤ USER_VA_LIMIT⌝ ∗
    ptsToU64 rb.x0 .full oldVal ∗ heap
  post := fun rb rb' =>
    let memptr := rb.x0; let align := rb.x1.toNat; let req := rb.x2.toNat
    ((⌜rb'.x0 = 0#64⌝ ∗ ∃ₛ (ptr : BitVec 64),
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
          ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
        ptsToU64 memptr .full ptr ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap) ∨ₛ
     (⌜rb'.x0 = 12#64 ∧ AlignedAllocMustFail align req⌝ ∗
      ptsToU64 memptr .full oldVal ∗ heap))

#derive_abi_frames posixMemalignNullableUnitSpec

/-- Non-nullable `Unit`-mode `aligned_alloc(align, req)` contract over `AlignedAllocNonOomDomain`
    (both page-aligned `align ≤ 4096` up to `maxReq` including `MMAP_SC`, and slotted `align ≤ 65536`). -/
@[expose] def alignedAllocFullUnitSpec (heap : SepProp) (block : BitVec 64 → Nat → SepProp)
    (stackNeed : Nat := 0) (maxReq : Nat := 2 ^ 62) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜1 ≤ rb.x1.toNat ∧ AlignedAllocNonOomDomain maxReq rb.x0.toNat rb.x1.toNat⌝ ∗ heap
  post := fun rb rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧ rb'.x0.toNat % rb.x0.toNat = 0 ∧
      rb'.x0.toNat + rb.x1.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x1.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb'.x0 rb.x1.toNat ∗ block rb'.x0 rb.x1.toNat ∗ heap

#derive_abi_frames alignedAllocFullUnitSpec

/-- Non-nullable `Unit`-mode `posix_memalign(memptr, align, req)` over `ptsToUninit memptr 8`
    for `AlignedAllocNonOomDomain` (page-aligned `MMAP_SC` + slotted `align ≤ 65536`). -/
@[expose] def posixMemalignUninitFullUnitSpec (heap : SepProp) (block : BitVec 64 → Nat → SepProp)
    (stackNeed : Nat := 0) (maxReq : Nat := 2 ^ 62) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜AlignedAllocNonOomDomain maxReq rb.x1.toNat rb.x2.toNat ∧ 8 ≤ rb.x1.toNat ∧
      rb.x0 ≠ 0#64 ∧ rb.x0.toNat + 8 ≤ USER_VA_LIMIT ∧ 1 ≤ rb.x2.toNat⌝ ∗
    ptsToUninit rb.x0 8 ∗ heap
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗ ∃ₛ (ptr : BitVec 64),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % rb.x1.toNat = 0 ∧
        ptr.toNat + rb.x2.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
      ptsToU64 rb.x0 .full ptr ∗ ptsToUninit ptr rb.x2.toNat ∗ block ptr rb.x2.toNat ∗ heap

#derive_abi_frames posixMemalignUninitFullUnitSpec

/-- Non-nullable `Unit`-mode `posix_memalign(memptr, align, req)` over `ptsToU64 memptr .full oldVal`
    for `AlignedAllocNonOomDomain`. -/
@[expose] def posixMemalignFullUnitSpec (heap : SepProp) (block : BitVec 64 → Nat → SepProp)
    (oldVal : BitVec 64) (stackNeed : Nat := 0) (maxReq : Nat := 2 ^ 62) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜AlignedAllocNonOomDomain maxReq rb.x1.toNat rb.x2.toNat ∧ 8 ≤ rb.x1.toNat ∧
      rb.x0 ≠ 0#64 ∧ rb.x0.toNat + 8 ≤ USER_VA_LIMIT ∧ 1 ≤ rb.x2.toNat⌝ ∗
    ptsToU64 rb.x0 .full oldVal ∗ heap
  post := (posixMemalignUninitFullUnitSpec heap block stackNeed maxReq).post

#derive_abi_frames posixMemalignFullUnitSpec

/-- Existential full-coverage `Unit`-mode OOM-tolerant over-aligned `mallocng` interface wrapping
    `base : MallocngUnitOomIface` with nullable, `MMAP_SC`, `ENOMEM`, large-OOM, and `EINVAL`
    contracts for `aligned_alloc` and `posix_memalign`. -/
structure MallocngUnitOomAlignedFullIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (maxSingleReq : Nat := 2 ^ 62) where
  base : MallocngUnitOomIface onExit pl maxSingleReq
  maxSingleReq_le : maxSingleReq ≤ 2 ^ 62
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  ctx_to_base : Ctx ⊢ base.Ctx
  alignedAllocStackNeed : Nat := 4912
  posixMemalignStackNeed : Nat := 4944
  alignedAllocStackNeed_le : alignedAllocStackNeed ≤ 8192
  posixMemalignStackNeed_le : posixMemalignStackNeed ≤ 8192
  aligned_alloc_nullable_ok : AbiCallOk onExit (pl.symAddr "aligned_alloc") Ctx
    (alignedAllocNullableUnitSpec (base.Heap ()) base.Block alignedAllocStackNeed maxSingleReq)
  posix_memalign_uninit_nullable_ok : AbiCallOk onExit (pl.symAddr "posix_memalign") Ctx
    (posixMemalignUninitNullableUnitSpec (base.Heap ()) base.Block posixMemalignStackNeed maxSingleReq)
  posix_memalign_nullable_ok : ∀ (oldVal : BitVec 64), AbiCallOk onExit (pl.symAddr "posix_memalign") Ctx
    (posixMemalignNullableUnitSpec (base.Heap ()) base.Block oldVal posixMemalignStackNeed maxSingleReq)
  posix_memalign_einval_lt8_ok : AbiCallOk onExit (pl.symAddr "posix_memalign") Ctx
    (posixMemalignEinvalLt8Spec 32)

attribute [instance] MallocngUnitOomAlignedFullIface.isPers

namespace MallocngUnitOomAlignedFullIface
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {maxSingleReq : Nat}

theorem aligned_alloc_nullable_ok_in_ctx (a : MallocngUnitOomAlignedFullIface onExit pl maxSingleReq)
    {ctx : SepProp} (hctx : ctx ⊢ a.Ctx) :
    AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNullableUnitSpec (a.base.Heap ()) a.base.Block a.alignedAllocStackNeed maxSingleReq) :=
  AbiCallOk.mono_ctx hctx a.aligned_alloc_nullable_ok

theorem posix_memalign_uninit_nullable_ok_in_ctx (a : MallocngUnitOomAlignedFullIface onExit pl maxSingleReq)
    {ctx : SepProp} (hctx : ctx ⊢ a.Ctx) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignUninitNullableUnitSpec (a.base.Heap ()) a.base.Block a.posixMemalignStackNeed maxSingleReq) :=
  AbiCallOk.mono_ctx hctx a.posix_memalign_uninit_nullable_ok

theorem posix_memalign_nullable_ok_in_ctx (a : MallocngUnitOomAlignedFullIface onExit pl maxSingleReq)
    {ctx : SepProp} (hctx : ctx ⊢ a.Ctx) (oldVal : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignNullableUnitSpec (a.base.Heap ()) a.base.Block oldVal a.posixMemalignStackNeed maxSingleReq) :=
  AbiCallOk.mono_ctx hctx (a.posix_memalign_nullable_ok oldVal)

theorem posix_memalign_einval_lt8_ok_in_ctx (a : MallocngUnitOomAlignedFullIface onExit pl maxSingleReq)
    {ctx : SepProp} (hctx : ctx ⊢ a.Ctx) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignEinvalLt8Spec 32) :=
  AbiCallOk.mono_ctx hctx a.posix_memalign_einval_lt8_ok

/-- Non-nullable `aligned_alloc` over `AlignedAllocNonOomDomain` (page-aligned `MMAP_SC` + slotted). -/
theorem aligned_alloc_full_ok (a : MallocngUnitOomAlignedFullIface onExit pl maxSingleReq) :
    AbiCallOk onExit (pl.symAddr "aligned_alloc") a.Ctx
      (alignedAllocFullUnitSpec (a.base.Heap ()) a.base.Block a.alignedAllocStackNeed maxSingleReq) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [alignedAllocFullUnitSpec]
  refine Reaches.assert_pure
    (φ := 1 ≤ rb0.x1.toNat ∧ AlignedAllocNonOomDomain maxSingleReq rb0.x0.toNat rb0.x1.toNat)
    (by sep_frame) fun ⟨hreq1, hdom⟩ => ?_
  have hnf := hdom.not_mustFail a.maxSingleReq_le
  have hsup : AlignedAllocSupportedAt maxSingleReq rb0.x0.toNat rb0.x1.toNat := by
    have ha_any : IsPow2AlignAny rb0.x0.toNat := by
      rcases hdom with ⟨hap, _⟩ | ⟨ha, _, _⟩
      · exact hap.toAny
      · exact ha.toAny
    exact ⟨ha_any, hreq1, rb0.x1.isLt, Or.inr (Or.inr (Or.inr hdom))⟩
  refine Reaches.conseq ?_ (fun _ => ?_)
    (a.aligned_alloc_nullable_ok rb0 a.alignedAllocStackNeed hsp0 (Nat.le_refl _))
  · dsimp only [alignedAllocNullableUnitSpec]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_elim_left fun _ => pure_sepConj_intro_left hsup Entails.rfl)))
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [alignedAllocNullableUnitSpec]
    exact sepOr_elim Entails.rfl (pure_sepConj_elim_left fun ⟨_, hf⟩ => False.elim (hnf hf))

theorem aligned_alloc_full_ok_in_ctx (a : MallocngUnitOomAlignedFullIface onExit pl maxSingleReq)
    {ctx : SepProp} (hctx : ctx ⊢ a.Ctx) :
    AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocFullUnitSpec (a.base.Heap ()) a.base.Block a.alignedAllocStackNeed maxSingleReq) :=
  AbiCallOk.mono_ctx hctx a.aligned_alloc_full_ok

/-- Non-nullable `posix_memalign` (uninit `*memptr`) over `AlignedAllocNonOomDomain`. -/
theorem posix_memalign_uninit_full_ok (a : MallocngUnitOomAlignedFullIface onExit pl maxSingleReq) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") a.Ctx
      (posixMemalignUninitFullUnitSpec (a.base.Heap ()) a.base.Block a.posixMemalignStackNeed maxSingleReq) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [posixMemalignUninitFullUnitSpec]
  refine Reaches.assert_pure
    (φ := AlignedAllocNonOomDomain maxSingleReq rb0.x1.toNat rb0.x2.toNat ∧ 8 ≤ rb0.x1.toNat ∧
      rb0.x0 ≠ 0#64 ∧ rb0.x0.toNat + 8 ≤ USER_VA_LIMIT ∧ 1 ≤ rb0.x2.toNat)
    (by sep_frame) fun ⟨hdom, ha8, hmnz, hmva, hreq1⟩ => ?_
  have hnf := hdom.not_mustFail a.maxSingleReq_le
  have hsup : AlignedAllocSupportedAt maxSingleReq rb0.x1.toNat rb0.x2.toNat := by
    have ha_any : IsPow2AlignAny rb0.x1.toNat := by
      rcases hdom with ⟨hap, _⟩ | ⟨ha, _, _⟩
      · exact hap.toAny
      · exact ha.toAny
    exact ⟨ha_any, hreq1, rb0.x2.isLt, Or.inr (Or.inr (Or.inr hdom))⟩
  refine Reaches.conseq ?_ (fun _ => ?_)
    (a.posix_memalign_uninit_nullable_ok rb0 a.posixMemalignStackNeed hsp0 (Nat.le_refl _))
  · dsimp only [posixMemalignUninitNullableUnitSpec]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_elim_left fun _ =>
        pure_sepConj_intro_left ⟨hsup, ha8, hmnz, hmva⟩ Entails.rfl)))
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [posixMemalignUninitNullableUnitSpec]
    exact sepOr_elim Entails.rfl (pure_sepConj_elim_left fun ⟨_, hf⟩ => False.elim (hnf hf))

theorem posix_memalign_uninit_full_ok_in_ctx (a : MallocngUnitOomAlignedFullIface onExit pl maxSingleReq)
    {ctx : SepProp} (hctx : ctx ⊢ a.Ctx) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignUninitFullUnitSpec (a.base.Heap ()) a.base.Block a.posixMemalignStackNeed maxSingleReq) :=
  AbiCallOk.mono_ctx hctx a.posix_memalign_uninit_full_ok

/-- Non-nullable `posix_memalign` (initialized `*memptr`) over `AlignedAllocNonOomDomain`. -/
theorem posix_memalign_full_ok (a : MallocngUnitOomAlignedFullIface onExit pl maxSingleReq)
    (oldVal : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") a.Ctx
      (posixMemalignFullUnitSpec (a.base.Heap ()) a.base.Block oldVal a.posixMemalignStackNeed maxSingleReq) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [posixMemalignFullUnitSpec, posixMemalignUninitFullUnitSpec]
  refine Reaches.assert_pure
    (φ := AlignedAllocNonOomDomain maxSingleReq rb0.x1.toNat rb0.x2.toNat ∧ 8 ≤ rb0.x1.toNat ∧
      rb0.x0 ≠ 0#64 ∧ rb0.x0.toNat + 8 ≤ USER_VA_LIMIT ∧ 1 ≤ rb0.x2.toNat)
    (by sep_frame) fun ⟨hdom, ha8, hmnz, hmva, hreq1⟩ => ?_
  have hnf := hdom.not_mustFail a.maxSingleReq_le
  have hsup : AlignedAllocSupportedAt maxSingleReq rb0.x1.toNat rb0.x2.toNat := by
    have ha_any : IsPow2AlignAny rb0.x1.toNat := by
      rcases hdom with ⟨hap, _⟩ | ⟨ha, _, _⟩
      · exact hap.toAny
      · exact ha.toAny
    exact ⟨ha_any, hreq1, rb0.x2.isLt, Or.inr (Or.inr (Or.inr hdom))⟩
  refine Reaches.conseq ?_ (fun _ => ?_)
    (a.posix_memalign_nullable_ok oldVal rb0 a.posixMemalignStackNeed hsp0 (Nat.le_refl _))
  · dsimp only [posixMemalignNullableUnitSpec]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_elim_left fun _ =>
        pure_sepConj_intro_left ⟨hsup, ha8, hmnz, hmva⟩ Entails.rfl)))
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [posixMemalignNullableUnitSpec]
    exact sepOr_elim Entails.rfl (pure_sepConj_elim_left fun ⟨_, hf⟩ => False.elim (hnf hf))

theorem posix_memalign_full_ok_in_ctx (a : MallocngUnitOomAlignedFullIface onExit pl maxSingleReq)
    {ctx : SepProp} (hctx : ctx ⊢ a.Ctx) (oldVal : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignFullUnitSpec (a.base.Heap ()) a.base.Block oldVal a.posixMemalignStackNeed maxSingleReq) :=
  AbiCallOk.mono_ctx hctx (a.posix_memalign_full_ok oldVal)

/-- Zero-cost projection back to the legacy slotted `MallocngUnitOomAlignedIface`. -/
def toAlignedIface (a : MallocngUnitOomAlignedFullIface onExit pl maxSingleReq) :
    MallocngUnitOomAlignedIface onExit pl maxSingleReq where
  base := a.base
  Ctx := a.Ctx
  isPers := a.isPers
  ctx_to_base := a.ctx_to_base
  alignedAllocStackNeed := a.alignedAllocStackNeed
  posixMemalignStackNeed := a.posixMemalignStackNeed
  alignedAllocStackNeed_le := a.alignedAllocStackNeed_le
  posixMemalignStackNeed_le := a.posixMemalignStackNeed_le
  aligned_alloc_ok :=
    AbiCallOk.conseq
      (spec := alignedAllocFullUnitSpec (a.base.Heap ()) a.base.Block a.alignedAllocStackNeed maxSingleReq)
      (Nat.le_refl _)
      (fun _ => by
        dsimp only [alignedAllocPow2UnitSpec, alignedAllocFullUnitSpec]
        exact pure_sepConj_elim_left fun ⟨ha, h1, hle⟩ =>
          pure_sepConj_intro_left ⟨h1, Or.inr ⟨ha,
            Nat.lt_of_le_of_lt (Nat.le_trans hle (Nat.min_le_right _ _)) (by decide),
            Nat.le_trans hle (Nat.min_le_left _ _)⟩⟩ Entails.rfl)
      (fun _ _ => Entails.rfl) a.aligned_alloc_full_ok
  posix_memalign_uninit_ok :=
    AbiCallOk.conseq
      (spec := posixMemalignUninitFullUnitSpec (a.base.Heap ()) a.base.Block a.posixMemalignStackNeed maxSingleReq)
      (Nat.le_refl _)
      (fun _ => by
        dsimp only [posixMemalignUninitPow2UnitSpec, posixMemalignUninitFullUnitSpec]
        exact pure_sepConj_elim_left fun ⟨ha, ha8, hmnz, hmva, h1, hle⟩ =>
          pure_sepConj_intro_left ⟨Or.inr ⟨ha,
            Nat.lt_of_le_of_lt (Nat.le_trans hle (Nat.min_le_right _ _)) (by decide),
            Nat.le_trans hle (Nat.min_le_left _ _)⟩, ha8, hmnz, hmva, h1⟩ Entails.rfl)
      (fun _ _ => Entails.rfl) a.posix_memalign_uninit_full_ok
  posix_memalign_ok := fun oldVal =>
    AbiCallOk.conseq
      (spec := posixMemalignFullUnitSpec (a.base.Heap ()) a.base.Block oldVal a.posixMemalignStackNeed maxSingleReq)
      (Nat.le_refl _)
      (fun _ => by
        dsimp only [posixMemalignPow2UnitSpec, posixMemalignFullUnitSpec]
        exact pure_sepConj_elim_left fun ⟨ha, ha8, hmnz, hmva, h1, hle⟩ =>
          pure_sepConj_intro_left ⟨Or.inr ⟨ha,
            Nat.lt_of_le_of_lt (Nat.le_trans hle (Nat.min_le_right _ _)) (by decide),
            Nat.le_trans hle (Nat.min_le_left _ _)⟩, ha8, hmnz, hmva, h1⟩ Entails.rfl)
      (fun _ _ => Entails.rfl) (a.posix_memalign_full_ok oldVal)

@[simp] theorem toAlignedIface_base (a : MallocngUnitOomAlignedFullIface onExit pl maxSingleReq) :
    a.toAlignedIface.base = a.base := by rfl

@[simp] theorem toAlignedIface_ctx (a : MallocngUnitOomAlignedFullIface onExit pl maxSingleReq) :
    a.toAlignedIface.Ctx = a.Ctx := by rfl

end MallocngUnitOomAlignedFullIface

end

/-! ## 8. Concrete Constructor: `mkMallocngUnitOomAlignedFullIface` -/

private theorem mallocngHeapCore_extract_replaced_and_vaSlot (γ : GName) (pl : LinkPlacement)
    (pa sa : Nat) (hsa : 1 ≤ sa) :
    MallocngHeapCore γ pl pa sa ⊢
      ∃ₛ (R : SepProp),
        (ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ vaSlots 1 ∗ R) ∗
        ((ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ vaSlots 1 ∗ R) -∗
          MallocngHeapCore γ pl pa sa) := by
  unfold MallocngHeapCore
  refine sepExists_elim fun st => sepExists_elim fun pe =>
    sepExists_elim fun se => sepExists_elim fun retiredIds => ?_
  let R : SepProp :=
    ⌜Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        pa + pe ≤ Pure.MAX_HEAP_PHYS_INIT⌝ ∗
    ghostNatMapAuth γ st.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    brkOwn st.brkStart st.brkCur ∗
    protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
    sepList (metaAreaSep st.secret) st.metaAreas ∗
    sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
    sepList groupSep st.groups ∗
    physMem (pa + pe) ∗
    vaSlots (sa + se - 1)
  have hva_split : vaSlots (sa + se) = (vaSlots 1 ∗ vaSlots (sa + se - 1)) := by
    rw [← vaSlots_add, show 1 + (sa + se - 1) = sa + se by omega]
  refine Entails.trans ?_ (sepExists_intro _ R)
  refine Entails.trans (by rw [hva_split]; dsimp only [R]; sep_perm :
      _ ⊢ (ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ vaSlots 1 ∗ R) ∗ emp) ?_
  refine sepConj_mono_right _ (sepImp_intro ?_)
  rw [emp_sepConj]
  refine Entails.trans ?_ (sepExists_intro _ st)
  refine Entails.trans ?_ (sepExists_intro _ pe)
  refine Entails.trans ?_ (sepExists_intro _ se)
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  rw [hva_split]; dsimp only [R]; sep_perm

private theorem oom_post_lift_full {rb0 : MachineRegs} {sn : Nat} {P1 P2 : MachineRegs → SepProp}
    (hpost : ∀ rb', (oomAllowed ∗ P1 rb') ⊢ P2 rb') (pc : BitVec 64) :
    ((⌜pc = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb0.sp sn ∗ P1 rb') ∗ oomAllowed) ⊢
    (⌜pc = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb0.sp sn ∗ P2 rb') := by
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_)
  rw [sepExists_sepConj_left]; refine sepExists_mono fun rb' => ?_
  refine Entails.trans (Entails.of_eq (by sep_perm :
      ((⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp sn ∗ P1 rb') ∗ oomAllowed) =
      (⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp sn ∗ (oomAllowed ∗ P1 rb')))) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb')))

/-- Internal unified errno-explicit `aligned_alloc` theorem covering ALL 5 branches:
    1. Fast `ENOMEM` (`align > 0x7ffffffff ∨ req > 2^64 - 1 - align`),
    2. `__libc_malloc_impl` `ENOMEM` (`req' > Pure.mallocMaxReq`),
    3. Large-VA `.oomAllowed` divergence (`USER_VA_LIMIT ≤ req' ≤ Pure.mallocMaxReq`),
    4. Page-aligned `MMAP_SC` + slotted (`IsPow2AlignPage align ∧ req' ≤ maxSingleReq`),
    5. Over-page slotted (`IsPow2Align align ∧ req' < Pure.MMAP_THRESHOLD ∧ req' ≤ maxSingleReq`). -/
private theorem aligned_alloc_nullable_errno_unit_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxSingleReq : Nat}
    (u : MallocngUnitOomIface onExit pl maxSingleReq)
    (hMaxReq : maxSingleReq ≤ 2 ^ 62)
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)} {randPtr : BitVec 64}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} (γ : GName)
    (hctx_u : u.Ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hheap_open : ∀ pa' sa' : Nat, pa' ≤ 2 ^ 95 →
      u.Heap () ⊢ |==> (oomAllowed ∗ MallocngHeap γ pl pa' sa'))
    (hheap_enter : ∀ pa sa : Nat, 1 ≤ sa →
      (oomAllowed ∗ MallocngHeap γ pl pa sa) ⊢ u.Heap ())
    (hheapCore_enter : ∀ pa sa : Nat, 1 ≤ sa →
      (oomAllowed ∗ MallocngHeapCore γ pl pa sa) ⊢ u.HeapCore ())
    (hblock_intro : ∀ (ptr : BitVec 64) (req : Nat), ptr ≠ 0#64 → ptr.toNat % 16 = 0 →
      1 ≤ req → req ≤ maxSingleReq → ptr.toNat + req ≤ USER_VA_LIMIT → ptr.toNat + req ≤ 2 ^ 64 →
      MallocngBlock γ ptr req ⊢ u.Block ptr req)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hven_aa_errno : pl.veneerAt aligned_allocAtom.id 0xac = none)
    {ctx : SepProp} [SepPersistent ctx]
    (hctx_base : ctx ⊢ u.Ctx)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl) :
    AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNullableErrnoSpec (u.Heap ()) (u.HeapCore ()) u.Block 4912 maxSingleReq) := by
  have hctx_m : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte :=
    Entails.trans hctx_base hctx_u
  have hcode_mi : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl :=
    Entails.trans hctx_m (by unfold MallocngCodeRodataCtx; sep_frame)
  have hdeps : ctx ⊢ deps.Ctx :=
    Entails.trans hctx_m (by unfold MallocngCodeRodataCtx; sep_frame)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [alignedAllocNullableErrnoSpec]
  let align := rb0.x0.toNat; let req := rb0.x1.toNat; let req' := alignedAllocEffReq align req
  refine Reaches.assert_pure
    (φ := AlignedAllocSupportedAt maxSingleReq align req)
    (by sep_frame) fun hsup => ?_
  obtain ⟨ha_any, hreq1, hreq_lt64, hcases⟩ := hsup
  -- Branch 1: Immediate ENOMEM fast path (`align > 0x7ffffffff ∨ req > 2^64 - 1 - align`)
  by_cases hfast : 0x7ffffffff < align ∨ 2 ^ 64 - 1 - align < req
  · have hpre1 :
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4912 ∗
          ⌜AlignedAllocSupportedAt maxSingleReq align req⌝ ∗ u.Heap ()) ⊢
        (∃ₛ tp oldErrno,
          (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno) ∗
          (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4912 ∗ u.HeapCore ())) := by
      rw [u.heap_eq_errno_sep ()]
      unfold ErrnoOwn
      refine Entails.trans (by sep_perm :
          _ ⊢ (∃ₛ tp oldErrno, tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno) ∗
            (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4912 ∗ u.HeapCore ())) ?_
      simp only [sepExists_sepConj_left]; exact Entails.rfl
    refine Reaches.mono_pre hpre1 ?_
    refine Reaches.exists_left fun tp => Reaches.exists_left fun oldErrno => ?_
    have hok := aligned_alloc_enomem_fast_sym_ok hpl deps hdeps hsym_aa hcode_aa
      hven_aa_malloc hven_aa_errno tp oldErrno 4912 (by decide)
    have hfr := Reaches.frame (u.HeapCore ()) (hok rb0 4912 hsp0 (Nat.le_refl _))
    refine Reaches.conseq ?_ (fun _ => ?_) hfr
    · dsimp only [alignedAllocEnomemFastSpec]
      have hp : IsPow2AlignAny align ∧ (0x7ffffffff < align ∨ 2 ^ 64 - 1 - align < req) :=
        ⟨ha_any, hfast⟩
      sep_frame
    · refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_)
      rw [sepExists_sepConj_left]; refine sepExists_mono fun rb' => ?_
      refine Entails.trans (by sep_perm :
          (⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 4912 ∗
            (alignedAllocEnomemFastSpec tp oldErrno 4912).post rb0 rb') ∗ u.HeapCore () ⊢
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 4912 ∗
            ((alignedAllocEnomemFastSpec tp oldErrno 4912).post rb0 rb' ∗ u.HeapCore ())) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      dsimp only [alignedAllocEnomemFastSpec]
      refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
        (pure_sepConj_elim_left fun hret0 => Entails.trans ?_ (sepOr_intro_right _ _))
      have hfail : AlignedAllocMustFail align req := by
        rcases hfast with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      refine pure_sepConj_intro_left ⟨hret0, hfail⟩ ?_
      exact sepConj_mono_left _
        (sepExists_intro (fun t => tpidrOwn .discarded t ∗ ptsToU32 (t - 0xa4#64) .full 12#32) tp)
  · have ha_le : align ≤ 0x7ffffffff := by omega
    have hreq_le : req ≤ 2 ^ 64 - 1 - align := by omega
    -- Branch 2: `__libc_malloc_impl` ENOMEM (`req' > Pure.mallocMaxReq`)
    by_cases hgt_max : Pure.mallocMaxReq.toNat < req'
    · have hbupd2 :
          (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4912 ∗
            ⌜AlignedAllocSupportedAt maxSingleReq align req⌝ ∗ u.Heap ()) ⊢
          |==> (oomAllowed ∗ ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4912 ∗
            ErrnoOwn ∗ MallocngHeapCore γ pl 0 1) := by
        refine Entails.trans (show _ ⊢ u.Heap () ∗
            (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4912) by sep_frame) ?_
        refine Entails.trans (sepConj_mono_left _ (hheap_open 0 1 (by decide)))
          (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
        rw [MallocngHeap_eq_errno_sep]; sep_frame
      refine Reaches.bupd_left hbupd2 ?_
      have hpre2_e :
          (oomAllowed ∗ ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4912 ∗
            ErrnoOwn ∗ MallocngHeapCore γ pl 0 1) ⊢
          (∃ₛ tp oldErrno,
            (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno) ∗
            (oomAllowed ∗ ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4912 ∗
              MallocngHeapCore γ pl 0 1)) := by
        unfold ErrnoOwn
        refine Entails.trans (by sep_perm :
            _ ⊢ (∃ₛ tp oldErrno, tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno) ∗
              (oomAllowed ∗ ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4912 ∗
                MallocngHeapCore γ pl 0 1)) ?_
        simp only [sepExists_sepConj_left]; exact Entails.rfl
      refine Reaches.mono_pre hpre2_e ?_
      refine Reaches.exists_left fun tp => Reaches.exists_left fun oldErrno => ?_
      have hpre2 :
          ((tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno) ∗
            oomAllowed ∗ ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4912 ∗
            MallocngHeapCore γ pl 0 1) ⊢
          (∃ₛ R : SepProp,
            ((ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ vaSlots 1 ∗ R) ∗
              ((ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ vaSlots 1 ∗ R) -∗
                MallocngHeapCore γ pl 0 1)) ∗
            (oomAllowed ∗ ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4912 ∗
              tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno)) := by
        refine Entails.trans (show _ ⊢ MallocngHeapCore γ pl 0 1 ∗
            (oomAllowed ∗ ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4912 ∗
              tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno) by sep_frame) ?_
        refine Entails.trans (sepConj_mono_left _
            (mallocngHeapCore_extract_replaced_and_vaSlot γ pl 0 1 (Nat.le_refl 1))) ?_
        rw [sepExists_sepConj_left]; exact Entails.rfl
      refine Reaches.mono_pre hpre2 ?_
      refine Reaches.exists_left fun R => ?_
      let F : SepProp :=
        oomAllowed ∗ vaSlots 1 ∗ R ∗
        ((ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ vaSlots 1 ∗ R) -∗
          MallocngHeapCore γ pl 0 1)
      have hok := aligned_alloc_enomem_malloc_sym_ok hpl deps hcode_mi hdeps hsym_aa hcode_aa
        hven_aa_malloc hven_aa_errno tp oldErrno 4912 (by decide)
      have hfr := Reaches.frame F (hok rb0 4912 hsp0 (Nat.le_refl _))
      refine Reaches.conseq ?_ (fun _ => ?_) hfr
      · dsimp only [alignedAllocEnomemMallocSpec, F]
        have hp : IsPow2AlignAny align ∧ align ≤ 0x7ffffffff ∧ req ≤ 2 ^ 64 - 1 - align ∧
            Pure.mallocMaxReq.toNat < req' := ⟨ha_any, ha_le, hreq_le, hgt_max⟩
        sep_frame
      · refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_)
        rw [sepExists_sepConj_left]; refine sepExists_mono fun rb' => ?_
        refine Entails.trans (by sep_perm :
            (⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 4912 ∗
              (alignedAllocEnomemMallocSpec pl tp oldErrno 4912).post rb0 rb') ∗ F ⊢
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 4912 ∗
              ((alignedAllocEnomemMallocSpec pl tp oldErrno 4912).post rb0 rb' ∗ F)) ?_
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        dsimp only [alignedAllocEnomemMallocSpec, F]
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
          (pure_sepConj_elim_left fun hret0 => Entails.trans ?_ (sepOr_intro_right _ _))
        have hfail : AlignedAllocMustFail align req := Or.inr (Or.inr hgt_max)
        refine pure_sepConj_intro_left ⟨hret0, hfail⟩ ?_
        refine Entails.trans (by sep_perm :
            (ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
              tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32) ∗
              oomAllowed ∗ vaSlots 1 ∗ R ∗
              ((ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ vaSlots 1 ∗ R) -∗
                MallocngHeapCore γ pl 0 1) ⊢
            (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32) ∗
              (oomAllowed ∗
                (((ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ vaSlots 1 ∗ R) -∗
                    MallocngHeapCore γ pl 0 1) ∗
                  (ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ vaSlots 1 ∗ R)))) ?_
        exact sepConj_mono
          (sepExists_intro (fun t => tpidrOwn .discarded t ∗ ptsToU32 (t - 0xa4#64) .full 12#32) tp)
          (Entails.trans (sepConj_mono_right _ (sepImp_mp _ _)) (hheapCore_enter 0 1 (Nat.le_refl 1)))
    · have hle_max : req' ≤ Pure.mallocMaxReq.toNat := Nat.not_lt.mp hgt_max
      -- Branch 3: Large-VA `.oomAllowed` divergence (`USER_VA_LIMIT ≤ req' ≤ Pure.mallocMaxReq`)
      by_cases hge_va : USER_VA_LIMIT ≤ req'
      · have hbupd3 :
            (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4912 ∗
              ⌜AlignedAllocSupportedAt maxSingleReq align req⌝ ∗ u.Heap ()) ⊢
            |==> (oomAllowed ∗ ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4912 ∗
              MallocngHeapCore γ pl 0 1) := by
          refine Entails.trans (show _ ⊢ u.Heap () ∗
              (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4912) by sep_frame) ?_
          refine Entails.trans (sepConj_mono_left _ (hheap_open 0 1 (by decide)))
            (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
          rw [MallocngHeap_eq_errno_sep]; sep_frame
        refine Reaches.bupd_left hbupd3 ?_
        have hpre3 :
            (oomAllowed ∗ ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4912 ∗
              MallocngHeapCore γ pl 0 1) ⊢
            (∃ₛ R : SepProp,
              ((ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ vaSlots 1 ∗ R) ∗
                ((ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ vaSlots 1 ∗ R) -∗
                  MallocngHeapCore γ pl 0 1)) ∗
              (oomAllowed ∗ ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4912)) := by
          refine Entails.trans (show _ ⊢ MallocngHeapCore γ pl 0 1 ∗
              (oomAllowed ∗ ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4912) by sep_frame) ?_
          refine Entails.trans (sepConj_mono_left _
              (mallocngHeapCore_extract_replaced_and_vaSlot γ pl 0 1 (Nat.le_refl 1))) ?_
          rw [sepExists_sepConj_left]; exact Entails.rfl
        refine Reaches.mono_pre hpre3 ?_
        refine Reaches.exists_left fun R => ?_
        have hok := aligned_alloc_oom_ge_va_sym_ok (ctx := oomAllowed ∗ ctx) hpl deps
          (Entails.trans (by sep_frame) hcode_mi) (Entails.trans (by sep_frame) hdeps)
          (by sep_frame) hsym_aa (Entails.trans (by sep_frame) hcode_aa)
          hven_aa_malloc hven_aa_errno 4912 (by decide)
        refine Reaches.conseq ?_ (fun _ => ?_) (hok rb0 4912 hsp0 (Nat.le_refl _))
        · dsimp only [alignedAllocOomGeVaSpec]
          have hp : IsPow2AlignAny align ∧ align ≤ 0x7ffffffff ∧ req ≤ 2 ^ 64 - 1 - align ∧
              USER_VA_LIMIT ≤ req' ∧ req' ≤ Pure.mallocMaxReq.toNat :=
            ⟨ha_any, ha_le, hreq_le, hge_va, hle_max⟩
          sep_frame
        · refine sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _
            (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
          dsimp only [alignedAllocOomGeVaSpec]
          exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) (pure_sepConj_elim_left False.elim)
      · -- Branches 4 & 5: Non-OOM domain (page-aligned `MMAP_SC`+slotted, or over-page slotted)
        have hdom : AlignedAllocNonOomDomain maxSingleReq align req := by
          rcases hcases with h1 | h2 | h3 | h4
          · exact False.elim (hfast (Or.inl h1))
          · exact False.elim (hfast (Or.inr h2))
          · exact False.elim (hge_va h3)
          · exact h4
        have hreq'_le_max : req' ≤ maxSingleReq := by
          rcases hdom with ⟨_, h⟩ | ⟨_, _, h⟩ <;> exact h
        have hreq'_le_2p62 : req' ≤ 2 ^ 62 := Nat.le_trans hreq'_le_max hMaxReq
        have hreq_le_max : req ≤ maxSingleReq := Nat.le_trans alignedAllocEffReq_ge hreq'_le_max
        let pa' := Pure.mallocPhysCost req'
        let sa' := Pure.mallocSlotsCost req' + 1
        have hpa'_le95 : pa' ≤ 2 ^ 95 := mallocPhysCost_le_pow95_of_le_2p62 hreq'_le_2p62
        have hheap_close : (oomAllowed ∗ MallocngHeap γ pl (pa' - Pure.mallocPhysCost req')
            (sa' - Pure.mallocSlotsCost req')) ⊢ u.Heap () :=
          hheap_enter _ _ (by dsimp only [sa']; omega)
        rcases hdom with ⟨hap, _⟩ | ⟨ha, hlt_thr, _⟩
        · -- Branch 4: `IsPow2AlignPage align`, `req' ≤ 2 ^ 62` (slotted + `MMAP_SC`)
          have hok := aligned_alloc_page_oom_2p62_sym_ok (ctx := oomAllowed ∗ ctx) (γ := γ)
            hpl deps (Entails.trans (by sep_frame) hctx_m) (by sep_frame)
            hsym_aa (Entails.trans (by sep_frame) hcode_aa) hven_aa_malloc pa' sa'
          refine Reaches.bupd_left ?_
            (Reaches.mono_post (oom_post_lift_full fun rb' => ?_)
              (Reaches.frame oomAllowed (hok rb0 4912 hsp0 (Nat.le_refl _))))
          · refine Entails.trans (show _ ⊢
                u.Heap () ∗ (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4912) by sep_frame) ?_
            refine Entails.trans (sepConj_mono_left _ (hheap_open pa' sa' hpa'_le95))
              (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
            refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (Entails.of_eq (pers_dup oomAllowed)))) ?_
            dsimp only [alignedAllocPageNonOomSpec]
            have hp : IsPow2AlignPage align ∧ 1 ≤ req ∧ req' ≤ 2 ^ 62 ∧
                Pure.mallocPhysCost req' ≤ pa' ∧ Pure.mallocSlotsCost req' ≤ sa' :=
              ⟨hap, hreq1, hreq'_le_2p62, Nat.le_refl _, by dsimp only [sa']; omega⟩
            sep_frame
          · dsimp only [alignedAllocPageNonOomSpec]
            refine Entails.trans (Entails.of_eq (sepConj_left_comm _ _ _))
              (pure_sepConj_elim_left fun ⟨hnz, h16, hal, hva, h64⟩ => ?_)
            refine Entails.trans ?_ (sepOr_intro_left _ _)
            refine pure_sepConj_intro_left ⟨hnz, h16, hal, hva, h64⟩ ?_
            refine Entails.trans (by sep_perm :
                oomAllowed ∗ ptsToUninit rb'.x0 req ∗ MallocngBlock γ rb'.x0 req ∗
                  MallocngHeap γ pl (pa' - Pure.mallocPhysCost req') (sa' - Pure.mallocSlotsCost req') ⊢
                ptsToUninit rb'.x0 req ∗ MallocngBlock γ rb'.x0 req ∗
                  (oomAllowed ∗
                    MallocngHeap γ pl (pa' - Pure.mallocPhysCost req') (sa' - Pure.mallocSlotsCost req'))) ?_
            exact sepConj_mono_right _ (sepConj_mono
              (hblock_intro rb'.x0 req hnz h16 hreq1 hreq_le_max hva h64) hheap_close)
        · -- Branch 5: `IsPow2Align align`, `req' < MMAP_THRESHOLD` (slotted)
          have hok := aligned_alloc_pow2_sym_ok (ctx := ctx) (γ := γ)
            hpl deps hctx_m hsym_aa hcode_aa hven_aa_malloc pa' sa'
          refine Reaches.bupd_left ?_
            (Reaches.mono_post (oom_post_lift_full fun rb' => ?_)
              (Reaches.frame oomAllowed (hok rb0 4912 hsp0 (Nat.le_refl _))))
          · refine Entails.trans (show _ ⊢
                u.Heap () ∗ (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4912) by sep_frame) ?_
            refine Entails.trans (sepConj_mono_left _ (hheap_open pa' sa' hpa'_le95))
              (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
            dsimp only [alignedAllocPow2NonOomSpec]
            have hp : IsPow2Align align ∧ 1 ≤ req ∧ req' ≤ Pure.MMAP_THRESHOLD - 1 ∧
                Pure.mallocPhysCost req' ≤ pa' ∧ Pure.mallocSlotsCost req' ≤ sa' :=
              ⟨ha, hreq1, Nat.le_sub_one_of_lt hlt_thr, Nat.le_refl _, by dsimp only [sa']; omega⟩
            sep_frame
          · dsimp only [alignedAllocPow2NonOomSpec]
            refine Entails.trans (Entails.of_eq (sepConj_left_comm _ _ _))
              (pure_sepConj_elim_left fun ⟨hnz, h16, hal, hva, h64⟩ => ?_)
            refine Entails.trans ?_ (sepOr_intro_left _ _)
            refine pure_sepConj_intro_left ⟨hnz, h16, hal, hva, h64⟩ ?_
            refine Entails.trans (by sep_perm :
                oomAllowed ∗ ptsToUninit rb'.x0 req ∗ MallocngBlock γ rb'.x0 req ∗
                  MallocngHeap γ pl (pa' - Pure.mallocPhysCost req') (sa' - Pure.mallocSlotsCost req') ⊢
                ptsToUninit rb'.x0 req ∗ MallocngBlock γ rb'.x0 req ∗
                  (oomAllowed ∗
                    MallocngHeap γ pl (pa' - Pure.mallocPhysCost req') (sa' - Pure.mallocSlotsCost req'))) ?_
            exact sepConj_mono_right _ (sepConj_mono
              (hblock_intro rb'.x0 req hnz h16 hreq1 hreq_le_max hva h64) hheap_close)

public section

/-- Build a full-coverage `MallocngUnitOomAlignedFullIface` wrapping an existing
    `u : MallocngUnitOomIface` backed by `MallocngHeap γ pl` / `MallocngBlock γ` and
    `aligned_allocAtom` / `posix_memalignAtom` (keeping `oomAllowed` out of `Ctx`!). -/
def mkMallocngUnitOomAlignedFullIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat}
    (u : MallocngUnitOomIface onExit pl maxSingleReq) (hMaxReq : maxSingleReq ≤ 2 ^ 62)
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)} {randPtr : BitVec 64}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} (γ : GName)
    (hctx_u : u.Ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hheap_open : ∀ pa' sa' : Nat, pa' ≤ 2 ^ 95 →
      u.Heap () ⊢ |==> (oomAllowed ∗ MallocngHeap γ pl pa' sa'))
    (hheap_enter : ∀ pa sa : Nat, 1 ≤ sa →
      (oomAllowed ∗ MallocngHeap γ pl pa sa) ⊢ u.Heap ())
    (hheapCore_enter : ∀ pa sa : Nat, 1 ≤ sa →
      (oomAllowed ∗ MallocngHeapCore γ pl pa sa) ⊢ u.HeapCore ())
    (hblock_intro : ∀ (ptr : BitVec 64) (req : Nat), ptr ≠ 0#64 → ptr.toNat % 16 = 0 →
      1 ≤ req → req ≤ maxSingleReq → ptr.toNat + req ≤ USER_VA_LIMIT → ptr.toNat + req ≤ 2 ^ 64 →
      MallocngBlock γ ptr req ⊢ u.Block ptr req)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hven_aa_errno : pl.veneerAt aligned_allocAtom.id 0xac = none)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (hven_pm_errno : pl.veneerAt posix_memalignAtom.id 0x44 = none) :
    MallocngUnitOomAlignedFullIface onExit pl maxSingleReq :=
  let fullCtx : SepProp :=
    u.Ctx ∗ CodeAtomLoaded aligned_allocAtom pl ∗ CodeAtomLoaded posix_memalignAtom pl
  have hPers : SepPersistent fullCtx := inferInstance
  have hdeps_full : fullCtx ⊢ deps.Ctx :=
    Entails.trans (Entails.trans (by dsimp only [fullCtx]; sep_frame) hctx_u)
      (by unfold MallocngCodeRodataCtx; sep_frame)
  have haa_errno :
      AbiCallOk onExit (pl.symAddr "aligned_alloc") fullCtx
        (alignedAllocNullableErrnoSpec (u.Heap ()) (u.HeapCore ()) u.Block 4912 maxSingleReq) :=
    aligned_alloc_nullable_errno_unit_ok u hMaxReq hpl deps γ hctx_u
      hheap_open hheap_enter hheapCore_enter hblock_intro hsym_aa hven_aa_malloc hven_aa_errno
      (by dsimp only [fullCtx]; sep_frame) (by dsimp only [fullCtx]; sep_frame)
  { base := u
    maxSingleReq_le := hMaxReq
    Ctx := fullCtx
    isPers := hPers
    ctx_to_base := by dsimp only [fullCtx]; sep_frame
    alignedAllocStackNeed := 4912
    posixMemalignStackNeed := 4944
    alignedAllocStackNeed_le := by decide
    posixMemalignStackNeed_le := by decide
    aligned_alloc_nullable_ok :=
      AbiCallOk.conseq
        (spec := alignedAllocNullableErrnoSpec (u.Heap ()) (u.HeapCore ()) u.Block 4912 maxSingleReq)
        (Nat.le_refl _) (fun _ => Entails.rfl)
        (fun _ _ => by
          dsimp only [alignedAllocNullableErrnoSpec, alignedAllocNullableUnitSpec]
          refine sepOr_elim (sepOr_intro_left _ _) (Entails.trans ?_ (sepOr_intro_right _ _))
          refine pure_sepConj_elim_left fun hp => pure_sepConj_intro_left hp ?_
          rw [u.heap_eq_errno_sep ()]
          refine sepConj_mono_left _ (sepExists_elim fun tp => ?_)
          unfold ErrnoOwn
          exact Entails.trans
            (sepExists_intro (fun e => tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full e) 12#32)
            (sepExists_intro (fun t => ∃ₛ e, tpidrOwn .discarded t ∗ ptsToU32 (t - 0xa4#64) .full e) tp))
        haa_errno
    posix_memalign_uninit_nullable_ok := by
      rw [hsym_pm]
      exact posix_memalign_generic_nullable_atom_ok hpl deps hdeps_full
        (u.heap_eq_errno_sep ()) (fun _ => bupd_intro _)
        (by dsimp only [fullCtx]; sep_frame) hven_pm hven_pm_errno haa_errno
    posix_memalign_nullable_ok := fun oldVal => by
      rw [hsym_pm]
      exact posix_memalign_generic_nullable_atom_ok hpl deps hdeps_full
        (u.heap_eq_errno_sep ()) (fun m => ptsTo_uninit_of_full m (leBytes64 oldVal))
        (by dsimp only [fullCtx]; sep_frame) hven_pm hven_pm_errno haa_errno
    posix_memalign_einval_lt8_ok :=
      posix_memalign_einval_lt8_sym_ok hsym_pm (by dsimp only [fullCtx]; sep_frame)
        hven_pm hven_pm_errno 32 (Nat.le_refl 32) }

@[simp] theorem mkMallocngUnitOomAlignedFullIface_base {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxSingleReq : Nat}
    (u : MallocngUnitOomIface onExit pl maxSingleReq) (hMaxReq : maxSingleReq ≤ 2 ^ 62)
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)} {randPtr : BitVec 64}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} (γ : GName)
    (hctx_u : u.Ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hheap_open : ∀ pa' sa' : Nat, pa' ≤ 2 ^ 95 →
      u.Heap () ⊢ |==> (oomAllowed ∗ MallocngHeap γ pl pa' sa'))
    (hheap_enter : ∀ pa sa : Nat, 1 ≤ sa →
      (oomAllowed ∗ MallocngHeap γ pl pa sa) ⊢ u.Heap ())
    (hheapCore_enter : ∀ pa sa : Nat, 1 ≤ sa →
      (oomAllowed ∗ MallocngHeapCore γ pl pa sa) ⊢ u.HeapCore ())
    (hblock_intro : ∀ (ptr : BitVec 64) (req : Nat), ptr ≠ 0#64 → ptr.toNat % 16 = 0 →
      1 ≤ req → req ≤ maxSingleReq → ptr.toNat + req ≤ USER_VA_LIMIT → ptr.toNat + req ≤ 2 ^ 64 →
      MallocngBlock γ ptr req ⊢ u.Block ptr req)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hven_aa_errno : pl.veneerAt aligned_allocAtom.id 0xac = none)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (hven_pm_errno : pl.veneerAt posix_memalignAtom.id 0x44 = none) :
    (mkMallocngUnitOomAlignedFullIface u hMaxReq hpl deps γ hctx_u hheap_open hheap_enter
      hheapCore_enter hblock_intro hsym_aa hven_aa_malloc hven_aa_errno
      hsym_pm hven_pm hven_pm_errno).base = u := by rfl

@[simp] theorem mkMallocngUnitOomAlignedFullIface_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxSingleReq : Nat}
    (u : MallocngUnitOomIface onExit pl maxSingleReq) (hMaxReq : maxSingleReq ≤ 2 ^ 62)
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)} {randPtr : BitVec 64}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} (γ : GName)
    (hctx_u : u.Ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hheap_open : ∀ pa' sa' : Nat, pa' ≤ 2 ^ 95 →
      u.Heap () ⊢ |==> (oomAllowed ∗ MallocngHeap γ pl pa' sa'))
    (hheap_enter : ∀ pa sa : Nat, 1 ≤ sa →
      (oomAllowed ∗ MallocngHeap γ pl pa sa) ⊢ u.Heap ())
    (hheapCore_enter : ∀ pa sa : Nat, 1 ≤ sa →
      (oomAllowed ∗ MallocngHeapCore γ pl pa sa) ⊢ u.HeapCore ())
    (hblock_intro : ∀ (ptr : BitVec 64) (req : Nat), ptr ≠ 0#64 → ptr.toNat % 16 = 0 →
      1 ≤ req → req ≤ maxSingleReq → ptr.toNat + req ≤ USER_VA_LIMIT → ptr.toNat + req ≤ 2 ^ 64 →
      MallocngBlock γ ptr req ⊢ u.Block ptr req)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hven_aa_errno : pl.veneerAt aligned_allocAtom.id 0xac = none)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (hven_pm_errno : pl.veneerAt posix_memalignAtom.id 0x44 = none) :
    (mkMallocngUnitOomAlignedFullIface u hMaxReq hpl deps γ hctx_u hheap_open hheap_enter
      hheapCore_enter hblock_intro hsym_aa hven_aa_malloc hven_aa_errno
      hsym_pm hven_pm hven_pm_errno).Ctx =
      (u.Ctx ∗ CodeAtomLoaded aligned_allocAtom pl ∗ CodeAtomLoaded posix_memalignAtom pl) := by rfl

@[simp] theorem mkMallocngUnitOomAlignedFullIface_alignedAllocStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxSingleReq : Nat}
    (u : MallocngUnitOomIface onExit pl maxSingleReq) (hMaxReq : maxSingleReq ≤ 2 ^ 62)
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)} {randPtr : BitVec 64}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} (γ : GName)
    (hctx_u : u.Ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hheap_open : ∀ pa' sa' : Nat, pa' ≤ 2 ^ 95 →
      u.Heap () ⊢ |==> (oomAllowed ∗ MallocngHeap γ pl pa' sa'))
    (hheap_enter : ∀ pa sa : Nat, 1 ≤ sa →
      (oomAllowed ∗ MallocngHeap γ pl pa sa) ⊢ u.Heap ())
    (hheapCore_enter : ∀ pa sa : Nat, 1 ≤ sa →
      (oomAllowed ∗ MallocngHeapCore γ pl pa sa) ⊢ u.HeapCore ())
    (hblock_intro : ∀ (ptr : BitVec 64) (req : Nat), ptr ≠ 0#64 → ptr.toNat % 16 = 0 →
      1 ≤ req → req ≤ maxSingleReq → ptr.toNat + req ≤ USER_VA_LIMIT → ptr.toNat + req ≤ 2 ^ 64 →
      MallocngBlock γ ptr req ⊢ u.Block ptr req)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hven_aa_errno : pl.veneerAt aligned_allocAtom.id 0xac = none)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (hven_pm_errno : pl.veneerAt posix_memalignAtom.id 0x44 = none) :
    (mkMallocngUnitOomAlignedFullIface u hMaxReq hpl deps γ hctx_u hheap_open hheap_enter
      hheapCore_enter hblock_intro hsym_aa hven_aa_malloc hven_aa_errno
      hsym_pm hven_pm hven_pm_errno).alignedAllocStackNeed = 4912 := by rfl

@[simp] theorem mkMallocngUnitOomAlignedFullIface_posixMemalignStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxSingleReq : Nat}
    (u : MallocngUnitOomIface onExit pl maxSingleReq) (hMaxReq : maxSingleReq ≤ 2 ^ 62)
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)} {randPtr : BitVec 64}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} (γ : GName)
    (hctx_u : u.Ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hheap_open : ∀ pa' sa' : Nat, pa' ≤ 2 ^ 95 →
      u.Heap () ⊢ |==> (oomAllowed ∗ MallocngHeap γ pl pa' sa'))
    (hheap_enter : ∀ pa sa : Nat, 1 ≤ sa →
      (oomAllowed ∗ MallocngHeap γ pl pa sa) ⊢ u.Heap ())
    (hheapCore_enter : ∀ pa sa : Nat, 1 ≤ sa →
      (oomAllowed ∗ MallocngHeapCore γ pl pa sa) ⊢ u.HeapCore ())
    (hblock_intro : ∀ (ptr : BitVec 64) (req : Nat), ptr ≠ 0#64 → ptr.toNat % 16 = 0 →
      1 ≤ req → req ≤ maxSingleReq → ptr.toNat + req ≤ USER_VA_LIMIT → ptr.toNat + req ≤ 2 ^ 64 →
      MallocngBlock γ ptr req ⊢ u.Block ptr req)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hven_aa_errno : pl.veneerAt aligned_allocAtom.id 0xac = none)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (hven_pm_errno : pl.veneerAt posix_memalignAtom.id 0x44 = none) :
    (mkMallocngUnitOomAlignedFullIface u hMaxReq hpl deps γ hctx_u hheap_open hheap_enter
      hheapCore_enter hblock_intro hsym_aa hven_aa_malloc hven_aa_errno
      hsym_pm hven_pm hven_pm_errno).posixMemalignStackNeed = 4944 := by rfl

end

end VerifiedLibraries.Mallocng
