/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.AlignedIface
public import VerifiedLibraries.Mallocng.Proofs.AlignedAlloc
import VerifiedLibraries.Mallocng.Proofs.CcTable
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import VerifiedLibraries.Mallocng.Proofs.MallocImplFast
import VerifiedLibraries.Mallocng.Proofs.MallocImplMmap
import VerifiedLibraries.Mallocng.Generated.MallocImplDecomp
import VerifiedLibraries.Mallocng.Generated.AlignedAllocDecomp
import VerifiedLibraries.Mallocng.Generated.AlignedAllocFailDecomp
import VerifiedLibraries.Mallocng.Generated.PosixMemalignDecomp
import VerifiedLibraries.Mallocng.Generated.PosixMemalignFullDecomp
import ProofLib.Core.V4.Tactics.ErasedStep
import ProofLib.Arm64.V4.Arm64ErasedBridges
import ProofLib.Core.V4.L2.Raise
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
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4
open VerifiedLibraries.Mallocng.CcTable VerifiedLibraries.Mallocng.ShallowHelpers
open VerifiedLibraries.Mallocng.Generated.MallocImplDecomp
open VerifiedLibraries.Mallocng.Generated.AlignedAllocDecomp
open VerifiedLibraries.Mallocng.Generated.AlignedAllocFailDecomp
open VerifiedLibraries.Mallocng.Generated.PosixMemalignDecomp
open VerifiedLibraries.Mallocng.Generated.PosixMemalignFullDecomp

namespace VerifiedLibraries.Mallocng

private theorem wpOps_cons_call_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sym : SymId) (cc : CallConvId) (argVars : List VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (spec : V4CallSpec SepProp) (P : SepProp)
    (hCall : envCtx.calls sym cc spec)
    (hRest : ∀ retVals : List Val,
      (P ∗ spec.post (envGetList env argVars) retVals) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (retVals.reverse ++ env) k) :
    (spec.pre (envGetList env argVars) ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.call sym cc argVars :: rest) env k :=
  wpOp_call_intro arm64V4Arch .erased envCtx cfg ab onExit sym cc argVars env
    (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) spec hCall hRest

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

private def errnoLocV4Spec (tp : BitVec 64) : V4CallSpec SepProp where
  cc := ccId0_1
  pre := fun args => match args with | [] => tpidrOwn .discarded tp | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [], [.int .w64 p] => tpidrOwn .discarded tp ∗ ⌜p = tp - 0xa4#64⌝
    | _, _ => ⌜False⌝

private def mmapOomRawV4Spec : V4CallSpec SepProp where
  cc := ccId6_1
  pre := fun args =>
    match args with
    | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4, .int .w64 x5] =>
      ⌜x0 = 0#64 ∧ 0 < x1.toNat ∧ x1.toNat ≤ 0x7ffffffffffffffe ∧
        x2.truncate 32 = 3#32 ∧ (x3.truncate 32 = 0x22#32 ∨ x3.truncate 32 = 0x20022#32) ∧
        x4.truncate 32 = 0xffffffff#32 ∧ x5 = 0#64⌝ ∗
      oomAllowed ∗ vaSlots 1
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [_, .int .w64 x1, _, _, _, _], [.int .w64 ptr] =>
      let pgLen := Arm64.pageAlignUp x1.toNat
      ⌜MMAP_MIN_ADDR ≤ ptr.toNat ∧ ptr.toNat % PAGE_SIZE = 0 ∧
        ptr.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
      oomAllowed ∗ vaSlots 1 ∗ ptsTo ptr .full (List.replicate pgLen 0#8) ∗
      anonRange ptr pgLen ∗ vmaToken ptr pgLen
    | _, _ => ⌜False⌝

private def miSymAddrDefault (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  if s == miSymDebruijn4681 then pl.atomAddr debruijn32_4681AtomId
  else if s == miSymSizeClasses then pl.atomAddr malloc_size_classesAtomId
  else if s == miSymLibc then pl.symAddr "__libc"
  else if s == miSymMallocLock then pl.symAddr "__malloc_lock"
  else if s == miSymMallocContext then pl.atomAddr malloc_contextAtomId
  else 0#64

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
  let envCtx : Arm64EnvCtx :=
    { symAddr := miSymAddrDefault pl
      callConvs := mallocImpl_ccTable
      calls := fun sym ccId sp => sym = 6 ∧ ccId = 2 ∧ sp = errnoLocV4Spec tp
      callsInd := fun _ _ _ => False }
  have hLower :
      Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id)
        ctx envCtx cc1_1 80 .sysv (FrameChunksAbLayout 80 mallocImplV4Chunks) mallocImplV4L2 := by
    exact mallocImplV4_lower_l2_noTpidr onExit pl ctx envCtx 0 (fun _ => 0) hpl hcode
      (fun _ _ => Nat.le_refl 0)
      (by
        intro desc calleeCc sig spec hd hlu hsig hcall
        simp only [mallocImplV4Callees, Generated.MallocImplDecomp.mallocImpl_hints,
          List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases hcall with ⟨h, _⟩; nomatch h
        · rcases hcall with ⟨_, _, rfl⟩
          have hcc : calleeCc = cc0_1 := Option.some.inj (hlu.symm.trans rfl)
          subst hcc
          have hsig_eq : sig = CallSig.c 0 1 0 .sysv := by
            rw [callConvToCallSig?_cc0_1] at hsig; exact Option.some.inj hsig.symm
          subst hsig_eq
          refine ⟨rfl, ?_⟩
          dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
          rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hpl.sym_errno_alias]
          exact fnSpecAt_of_abiCallOk_v4_cc (cc := cc0_1) (stackNeed := 0)
            (callConvToCallSig?_cc0_1 0) rfl (Nat.le_refl 0)
            (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
            (AbiCallOk.mono_ctx hdeps (deps.errno_location_ok tp))
        · rcases hcall with ⟨h, _⟩; nomatch h
        · rcases hcall with ⟨h, _⟩; nomatch h
        · rcases hcall with ⟨h, _⟩; nomatch h
        · rcases hcall with ⟨h, _⟩; nomatch h
        · rcases hcall with ⟨h, _⟩; nomatch h)
      rfl rfl rfl rfl rfl
  refine abiCallOk_of_v4_noTpidrWith_rb
    (post := fun _ rets =>
      match rets with
      | [.int .w64 ptr] =>
        ⌜ptr = 0#64⌝ ∗ tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32
      | _ => ⌜False⌝)
    hsp_need (fun _ _ _ => Entails.rfl) hLower fun rb0 ab _ => ?_
  dsimp only [mallocImplEnomemSpec, allocaRes, wpFnTerm]
  have halloca_emp : allocaResAux 0 mallocImplV4L2.allocas ab = emp := rfl
  simp only [halloca_emp, emp_sepConj, sepConj_emp]
  refine pure_sepConj_elim_left fun hgt => ?_
  have hmax : Pure.mallocMaxReq.toNat = 0x7fffffffffffeffe := rfl
  have hargs : readCallConvArgs cc1_1 rb0 = [.int .w64 rb0.x0] := rfl
  rw [hargs]
  -- Block 0 (`cmp x0, #0x7fffffffffffeffe; b.hi 0x1c8`)
  wp_erased_enter_l2
  mi_v4_pures
  apply wpOps_nil_erased
  apply wpTerm_condBr_erased
  v4_term_simp
  have hlim : bvInsertBits 48 16 0xffffffffffffeffe#64 0x0000000000007fff#64 =
      0x7fffffffffffeffe#64 := by decide
  have hcmp : (0x7fffffffffffeffe#64 : BitVec 64).ult rb0.x0 = true := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
  rw [hlim, hcmp]; simp only [↓reduceIte]
  -- Block 23 (`0x1c8`: `bl ___errno_location; *x0 = 12; br 53 [0#64]`)
  wp_erased_enter_l2
  refine Entails.trans
    (show (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno) ⊢
        (errnoLocV4Spec tp).pre (envGetList [] []) ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno from Entails.rfl)
    (wpOps_cons_call_erased envCtx _ _ _ _ _ _ _ _ _ (errnoLocV4Spec tp)
      (ptsToU32 (tp - 0xa4#64) .full oldErrno) ⟨rfl, rfl, rfl⟩ fun rets => ?_)
  cases rets with
  | nil => dsimp only [errnoLocV4Spec, envGetList, List.map]; exact pure_sepConj_elim_right False.elim
  | cons r rs =>
    cases rs with
    | cons _ _ => simp only [errnoLocV4Spec, envGetList, List.map]; exact pure_sepConj_elim_right False.elim
    | nil =>
      cases r with
      | v128 _ | bool _ => dsimp only [errnoLocV4Spec, envGetList, List.map]; exact pure_sepConj_elim_right False.elim
      | int w p =>
        cases w with
        | w8 | w16 | w32 => dsimp only [errnoLocV4Spec, envGetList, List.map]; exact pure_sepConj_elim_right False.elim
        | w64 =>
          dsimp only [errnoLocV4Spec, envGetList, List.map]
          refine Entails.trans (by sep_perm :
              ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ (tpidrOwn .discarded tp ∗ ⌜p = tp - 0xa4#64⌝) ⊢
              ⌜p = tp - 0xa4#64⌝ ∗ tpidrOwn .discarded tp ∗
                ptsToU32 (tp - 0xa4#64) .full oldErrno) ?_
          refine pure_sepConj_elim_left fun hp => ?_
          subst hp
          mi_v4_pures
          refine Entails.trans (by sep_perm :
              tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ⊢
              ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ tpidrOwn .discarded tp) ?_
          refine wpOps_store_u32_erased (addr := tp - 0xa4#64) (newV := 12#32)
            (by simp [envGet, List.getD, BitVec.zero_or]) rfl ?_
          apply wpOps_nil_erased
          apply wpTerm_br_erased
          v4_term_simp
          -- Block 53 (`ret [0#64]`)
          wp_erased_enter_l2
          apply wpOps_nil_erased
          apply wpTerm_ret_erased
          v4_term_simp
          refine Entails.trans ?_ (bupd_intro _)
          exact pure_sepConj_intro_left trivial (by sep_frame)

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
  let envCtx : Arm64EnvCtx :=
    { symAddr := miSymAddrDefault pl
      callConvs := mallocImpl_ccTable
      calls := fun sym ccId sp => sym = 7 ∧ ccId = 3 ∧ sp = mmapOomRawV4Spec
      callsInd := fun _ _ _ => False }
  have hLower :
      Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id)
        ctx envCtx cc1_1 144 .sysv (FrameChunksAbLayout 80 mallocImplV4Chunks) mallocImplV4L2 := by
    exact mallocImplV4_lower_l2_noTpidr onExit pl ctx envCtx 64 (fun _ => 64) hpl hcode
      (fun _ _ => Nat.le_refl 64)
      (by
        intro desc calleeCc sig spec hd hlu hsig hcall
        simp only [mallocImplV4Callees, Generated.MallocImplDecomp.mallocImpl_hints,
          List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases hcall with ⟨h, _⟩; nomatch h
        · rcases hcall with ⟨h, _⟩; nomatch h
        · rcases hcall with ⟨_, _, rfl⟩
          have hcc : calleeCc = cc6_1 := Option.some.inj (hlu.symm.trans rfl)
          subst hcc
          have hsig_eq : sig = CallSig.c 6 1 64 .sysv := by
            rw [callConvToCallSig?_cc6_1] at hsig; exact Option.some.inj hsig.symm
          subst hsig_eq
          refine ⟨rfl, ?_⟩
          dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
          rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hpl.sym_mmap_alias]
          exact fnSpecAt_of_abiCallOk_v4_cc (cc := cc6_1) (stackNeed := 64)
            (callConvToCallSig?_cc6_1 64) rfl (Nat.le_refl 64)
            (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
            (AbiCallOk.mono_ctx hdeps deps.mmap_anon_rw_zero_vma_oom_ok)
        · rcases hcall with ⟨h, _⟩; nomatch h
        · rcases hcall with ⟨h, _⟩; nomatch h
        · rcases hcall with ⟨h, _⟩; nomatch h
        · rcases hcall with ⟨h, _⟩; nomatch h)
      rfl rfl rfl rfl rfl
  refine abiCallOk_of_ctx_in_pre ?_
  refine abiCallOk_of_v4_noTpidrWith_rb
    (post := fun _ _ => ⌜False⌝)
    hsp_need (fun _ _ _ => Entails.rfl) hLower fun rb0 ab _ => ?_
  dsimp only [mallocImplOomGeVaSpec, allocaRes, wpFnTerm]
  have halloca_emp : allocaResAux 0 mallocImplV4L2.allocas ab = emp := rfl
  simp only [halloca_emp, emp_sepConj, sepConj_emp]
  refine Entails.trans (by sep_perm :
      ctx ∗ ⌜USER_VA_LIMIT ≤ rb0.x0.toNat ∧ rb0.x0.toNat ≤ Pure.mallocMaxReq.toNat⌝ ∗ vaSlots 1 ⊢
      ⌜USER_VA_LIMIT ≤ rb0.x0.toNat ∧ rb0.x0.toNat ≤ Pure.mallocMaxReq.toNat⌝ ∗ (ctx ∗ vaSlots 1)) ?_
  refine pure_sepConj_elim_left fun ⟨hge_va, hle_max⟩ => ?_
  have hva_val : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hmax_val : Pure.mallocMaxReq.toNat = 0x7fffffffffffeffe := rfl
  have hthr_val : Pure.MMAP_THRESHOLD = 131052 := rfl
  have hreq1 : 1 ≤ rb0.x0.toNat := by omega
  have hbx0 : BitVec.ofNat 64 rb0.x0.toNat = rb0.x0 := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hargs : readCallConvArgs cc1_1 rb0 = [.int .w64 (BitVec.ofNat 64 rb0.x0.toNat)] := by
    rw [hbx0]; rfl
  rw [hargs]
  refine step_prologue_blk0_of_le (req := rb0.x0.toNat) hreq1 hle_max
    (fun _ => ?_) (fun hlt => by omega)
  -- Block 24 (`0x1e0`: `bl __mmap(0, req + 20, 3, 0x22, 0xffffffff, 0)`)
  wp_erased_enter_l2
  mi_v4_pures
  have hlen_eq : (BitVec.ofNat 64 rb0.x0.toNat + 20#64).toNat = rb0.x0.toNat + 20 := by
    rw [hbx0, BitVec.toNat_add, BitVec.toNat_ofNat]
    have : rb0.x0.toNat + 20 < 2 ^ 64 := by omega
    omega
  refine Entails.trans ?_
    (wpOps_cons_call_erased envCtx _ _ _ _ _ _ _ _ _ mmapOomRawV4Spec emp ⟨rfl, rfl, rfl⟩ fun rets => ?_)
  · dsimp only [mmapOomRawV4Spec, envGetList, List.map, mi_envGet_zero, mi_envGet_succ]
    rw [hlen_eq]
    have hp : (0#64 : BitVec 64) = 0#64 ∧ 0 < rb0.x0.toNat + 20 ∧
        rb0.x0.toNat + 20 ≤ 0x7ffffffffffffffe ∧
        (BitVec.zeroExtend 64 3#32).truncate 32 = 3#32 ∧
        ((BitVec.zeroExtend 64 34#32).truncate 32 = 0x22#32 ∨
          (BitVec.zeroExtend 64 34#32).truncate 32 = 0x20022#32) ∧
        (BitVec.zeroExtend 64 4294967295#32).truncate 32 = 0xffffffff#32 ∧
        (0#64 : BitVec 64) ||| 0#64 = 0#64 :=
      ⟨rfl, by omega, by omega, by decide, Or.inl (by decide), by decide, rfl⟩
    refine Entails.trans (sepConj_mono_left _ hoom) ?_
    exact Entails.trans (Entails.of_eq (sepConj_emp _).symm)
      (sepConj_mono_left _ (pure_sepConj_intro_left hp Entails.rfl))
  · cases rets with
    | nil => dsimp only [mmapOomRawV4Spec, envGetList, List.map, mi_envGet_zero, mi_envGet_succ]; exact pure_sepConj_elim_right False.elim
    | cons r rs =>
      cases rs with
      | cons _ _ => simp only [mmapOomRawV4Spec, envGetList, List.map, mi_envGet_zero, mi_envGet_succ]; exact pure_sepConj_elim_right False.elim
      | nil =>
        cases r with
        | v128 _ | bool _ => dsimp only [mmapOomRawV4Spec, envGetList, List.map, mi_envGet_zero, mi_envGet_succ]; exact pure_sepConj_elim_right False.elim
        | int w ptr =>
          cases w with
          | w8 | w16 | w32 => dsimp only [mmapOomRawV4Spec, envGetList, List.map, mi_envGet_zero, mi_envGet_succ]; exact pure_sepConj_elim_right False.elim
          | w64 =>
            dsimp only [mmapOomRawV4Spec, envGetList, List.map, mi_envGet_zero, mi_envGet_succ]
            refine Entails.trans (by sep_frame : _ ⊢
                ⌜MMAP_MIN_ADDR ≤ ptr.toNat ∧ ptr.toNat % PAGE_SIZE = 0 ∧
                  ptr.toNat + Arm64.pageAlignUp (BitVec.ofNat 64 rb0.x0.toNat + 20#64).toNat ≤ USER_VA_LIMIT⌝ ∗
                emp) ?_
            refine pure_sepConj_elim_left fun ⟨_, _, hlim⟩ => False.elim ?_
            rw [hlen_eq] at hlim
            have hpg_ge : rb0.x0.toNat + 20 ≤ Arm64.pageAlignUp (rb0.x0.toNat + 20) := by
              unfold Arm64.pageAlignUp PAGE_SIZE; omega
            omega

end

/-! ## 4. Self-Contained `aligned_alloc` Failure / Large-OOM V4 Certificate (`alignedAllocFail`) -/

private theorem alignedAllocFail_l2_allocas : alignedAllocFail_l2.allocas = [] := rfl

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
    have hnot : ¬ isLiveAtomOffset alignedAllocFail_hints 0x90 := by
      unfold isLiveAtomOffset alignedAllocFail_hints
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro ⟨b, hb, hdead, hlo, hhi⟩
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp_all <;> omega
    exact hnot hLive
  · rw [h]; exact hvenAc

private theorem aligned_alloc_fail_lower_l2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hCode : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hVen60 : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hVenAc : pl.veneerAt aligned_allocAtom.id 0xac = none)
    (hStackLe : ∀ d ∈ alignedAllocFail_hints.callees, calleeStack d ≤ maxCalleeStack)
    (hSymRep : envCtx.symAddr 0 = pl.symAddr "__malloc_replaced")
    (hCallMalloc : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 1 1 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__libc_malloc_impl")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 (calleeStack { sym := 1, target := .sym "__libc_malloc_impl" false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv }) .sysv) spec))
    (hCallErrno : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 2 2 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "___errno_location")
        (V4CallSpec.toCallSpec (CallSig.c 0 1 (calleeStack { sym := 2, target := .sym "___errno_location" false, addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv }) .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr aligned_allocAtom.id) ctx envCtx
      alignedAlloc_cc (32 + maxCalleeStack) .sysv
      (FrameChunksAbLayout alignedAllocFail_hints.frameSize alignedAllocFail_hints.chunks)
      alignedAllocFail_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded aligned_allocAtom alignedAllocFail_hints pl :=
    Entails.trans (by sep_frame) (alignedAllocFail_liveVeneers pl hVen60 hVenAc)
  refine Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := alignedAllocFail_l2)
    (fnLo := alignedAllocFail_l1) (hPers := hPers) rfl (Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers alignedAllocFail_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit aligned_allocAtom pl ctx
      alignedAllocFail_ccTable alignedAlloc_cc alignedAllocFail_hints alignedAllocFail_l1 envCtx
      maxCalleeStack calleeStack rfl (fun _ hl => hl) (by decide +kernel) hCode hVen
      alignedAllocFail_atom_ok hStackLe ?_ (hDataRefs := ?_))
  · intro desc calleeCc sig spec hMem hCc hSig hCall
    simp only [alignedAllocFail_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · have hCcEq : calleeCc = cc1_1 := Option.some.inj (hCc.symm.trans rfl)
      subst hCcEq
      have hSigEq : sig = CallSig.c 1 1 _ .sysv := Option.some.inj (hSig.symm.trans rfl)
      subst hSigEq
      refine ⟨rfl, ?_⟩
      dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hCallMalloc spec hCall
    · have hCcEq : calleeCc = cc0_1 := Option.some.inj (hCc.symm.trans rfl)
      subst hCcEq
      have hSigEq : sig = CallSig.c 0 1 _ .sysv := Option.some.inj (hSig.symm.trans rfl)
      subst hSigEq
      refine ⟨rfl, ?_⟩
      dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hCallErrno spec hCall
  · intro desc hMem
    simp only [alignedAllocFail_hints, List.mem_singleton] at hMem
    subst hMem
    dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]
    exact hSymRep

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
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun sid => match sid with | 0 => pl.symAddr "__malloc_replaced" | _ => 0#64
      callConvs := alignedAllocFail_ccTable
      calls := fun sym ccId sp => sym = 2 ∧ ccId = 2 ∧ sp = errnoLocV4Spec tp
      callsInd := fun _ _ _ => False }
  have hLower := aligned_alloc_fail_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx)
    envCtx 0 (fun _ => 0) hcode_aa hven_aa_malloc hven_aa_errno (fun _ _ => Nat.le_refl 0) rfl
    (fun _ ⟨h, _⟩ => nomatch h)
    (fun spec ⟨_, _, hEq⟩ => by
      subst hEq
      rw [hpl.sym_errno_alias]
      exact fnSpecAt_of_abiCallOk_v4_cc (cc := cc0_1) (stackNeed := 0)
        (callConvToCallSig?_cc0_1 0) rfl (Nat.le_refl 0)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (AbiCallOk.mono_ctx hdeps (deps.errno_location_ok tp)))
  refine abiCallOk_of_v4_noTpidrWith_rb
    (post := fun _ rets =>
      match rets with
      | [.int .w64 ptr] =>
        ⌜ptr = 0#64⌝ ∗ tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32
      | _ => ⌜False⌝)
    hsp_need (fun _ _ _ => Entails.rfl) hLower fun rb0 ab _ => ?_
  rw [alignedAllocFail_l2_allocas]
  have hargs : readCallConvArgs alignedAlloc_cc rb0 = [.int .w64 rb0.x0, .int .w64 rb0.x1] := rfl
  dsimp only [alignedAllocEnomemFastSpec, allocaRes, allocaResAux, wpFnTerm]
  rw [hargs]
  simp only [emp_sepConj, sepConj_emp]
  refine pure_sepConj_elim_left fun ⟨ha, hfail⟩ => ?_
  have ⟨hand0, hneg_and⟩ := aa_any_align_pow2 ha
  -- Block 0
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  rw [hand0, hneg_and]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- Block 1
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  simp only [BitVec.zero_or]
  rw [aa_blk1_fail_cond hfail]; simp only [↓reduceIte]
  -- Block 8 (`0xac`: `bl ___errno_location; *x0 = 12; br 7 [0#64]`)
  wp_erased_enter_l2
  refine Entails.trans
    (show (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno) ⊢
        (errnoLocV4Spec tp).pre (envGetList [] []) ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno from Entails.rfl)
    (wpOps_cons_call_erased envCtx _ _ _ _ _ _ _ _ _ (errnoLocV4Spec tp)
      (ptsToU32 (tp - 0xa4#64) .full oldErrno) ⟨rfl, rfl, rfl⟩ fun rets => ?_)
  cases rets with
  | nil => dsimp only [errnoLocV4Spec, envGetList, List.map]; exact pure_sepConj_elim_right False.elim
  | cons r rs =>
    cases rs with
    | cons _ _ => simp only [errnoLocV4Spec, envGetList, List.map]; exact pure_sepConj_elim_right False.elim
    | nil =>
      cases r with
      | v128 _ | bool _ => dsimp only [errnoLocV4Spec, envGetList, List.map]; exact pure_sepConj_elim_right False.elim
      | int w p =>
        cases w with
        | w8 | w16 | w32 => dsimp only [errnoLocV4Spec, envGetList, List.map]; exact pure_sepConj_elim_right False.elim
        | w64 =>
          dsimp only [errnoLocV4Spec, envGetList, List.map]
          refine Entails.trans (by sep_perm :
              ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ (tpidrOwn .discarded tp ∗ ⌜p = tp - 0xa4#64⌝) ⊢
              ⌜p = tp - 0xa4#64⌝ ∗ tpidrOwn .discarded tp ∗
                ptsToU32 (tp - 0xa4#64) .full oldErrno) ?_
          refine pure_sepConj_elim_left fun hp => ?_
          subst hp
          wp_erased_pure
          refine Entails.trans (by sep_perm :
              tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ⊢
              ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ tpidrOwn .discarded tp) ?_
          refine wpOps_store_u32_erased (addr := tp - 0xa4#64) (newV := 12#32)
            (by simp only [evalCorePureOp, evalBinOp]; simp [BitVec.zero_or]) rfl ?_
          wp_erased_term
          -- Block 7 (`0xa4`: `ret [0#64]`)
          wp_erased_enter_l2
          wp_erased_term
          refine Entails.trans ?_ (bupd_intro _)
          exact pure_sepConj_intro_left rfl (by sep_frame)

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
  let mSpec : V4CallSpec SepProp :=
    { cc := ccId1_1
      pre := fun args =>
        match args with
        | [.int .w64 reqBv] =>
          ⌜Pure.mallocMaxReq.toNat < reqBv.toNat⌝ ∗
          tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 ptr] =>
          ⌜ptr = 0#64⌝ ∗ tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32
        | _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun sid => match sid with | 0 => pl.symAddr "__malloc_replaced" | _ => 0#64
      callConvs := alignedAllocFail_ccTable
      calls := fun sym ccId sp => sym = 1 ∧ ccId = 1 ∧ sp = mSpec
      callsInd := fun _ _ _ => False }
  have hmalloc := libc_malloc_impl_enomem_sym_ok hpl deps hcode_mi hdeps tp oldErrno 80 (Nat.le_refl _)
  have hLower := aligned_alloc_fail_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx)
    envCtx 80 (fun _ => 80) hcode_aa hven_aa_malloc hven_aa_errno (fun _ _ => Nat.le_refl 80) rfl
    (fun spec ⟨_, _, hEq⟩ => by
      subst hEq
      exact fnSpecAt_of_abiCallOk_v4_cc (cc := cc1_1) (stackNeed := 80)
        (callConvToCallSig?_cc1_1 80) rfl (Nat.le_refl 80)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hmalloc)
    (fun _ ⟨h, _⟩ => nomatch h)
  refine abiCallOk_of_v4_noTpidrWith_rb
    (post := fun _ rets =>
      match rets with
      | [.int .w64 ptr] =>
        ⌜ptr = 0#64⌝ ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32
      | _ => ⌜False⌝)
    hsp_need (fun _ _ _ => Entails.rfl) hLower fun rb0 ab _ => ?_
  rw [alignedAllocFail_l2_allocas]
  have hargs : readCallConvArgs alignedAlloc_cc rb0 = [.int .w64 rb0.x0, .int .w64 rb0.x1] := rfl
  dsimp only [alignedAllocEnomemMallocSpec, allocaRes, allocaResAux, wpFnTerm]
  rw [hargs]
  simp only [emp_sepConj, sepConj_emp]
  refine pure_sepConj_elim_left fun ⟨ha, ha_le, hreq_le, hgt_max⟩ => ?_
  have ⟨hand0, hneg_and⟩ := aa_any_align_pow2 ha
  have ⟨heff_lt64, heff_bv⟩ := aa_blk4_eff_req_any ha_le hreq_le
  -- Block 0
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  rw [hand0, hneg_and]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- Block 1
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  simp only [BitVec.zero_or]
  rw [aa_blk1_pass_cond ha_le hreq_le]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- Block 2 (`__malloc_replaced == 0`)
  wp_erased_enter_l2
  wp_erased_pure
  refine wpOps_load_u32_erased (addr := pl.atomAddr malloc_replacedAtom.id)
    (by change (pl.symAddr "__malloc_replaced" &&& 0xfffffffffffff000#64) +
            (pl.symAddr "__malloc_replaced" &&& 0xfff#64) = _
        rw [hpl.sym_malloc_replaced]; exact bv64_add_page_lo12 _) ?_
  wp_erased_pure
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  -- Block 4 (`bl __libc_malloc_impl(req'); cbz x0, 0x2e8`)
  wp_erased_enter_l2
  wp_erased_pure
  refine Entails.trans ?_
    (wpOps_cons_call_erased envCtx _ _ _ _ _ _ _ _ _ mSpec
      (ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32) ⟨rfl, rfl, rfl⟩ fun rets => ?_)
  · dsimp only [mSpec, envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, Option.getD]
    rw [aa_blk4_align_eff_any, heff_bv]
    have hto : (BitVec.ofNat 64 (alignedAllocEffReq rb0.x0.toNat rb0.x1.toNat)).toNat =
        alignedAllocEffReq rb0.x0.toNat rb0.x1.toNat := by
      simp [Nat.mod_eq_of_lt heff_lt64]
    rw [hto]
    refine Entails.trans (by sep_perm :
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ⊢
        (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno) ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32) ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left hgt_max Entails.rfl)
  · cases rets with
    | nil => dsimp only [mSpec]; exact pure_sepConj_elim_right False.elim
    | cons r rs =>
      cases rs with
      | cons _ _ => simp only [mSpec]; exact pure_sepConj_elim_right False.elim
      | nil =>
        cases r with
        | v128 _ | bool _ => dsimp only [mSpec]; exact pure_sepConj_elim_right False.elim
        | int w ptr =>
          cases w with
          | w8 | w16 | w32 => dsimp only [mSpec]; exact pure_sepConj_elim_right False.elim
          | w64 =>
            dsimp only [mSpec]
            refine Entails.trans (by sep_perm :
                ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
                  (⌜ptr = 0#64⌝ ∗ tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32) ⊢
                ⌜ptr = 0#64⌝ ∗
                  ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
                  tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32) ?_
            refine pure_sepConj_elim_left fun hptr => ?_
            subst hptr
            wp_erased_pure
            wp_erased_term
            simp only [beq_self_eq_true, ↓reduceIte]
            -- Block 9 (`0x2e8`) -> Block 7 (`0xa4`)
            wp_erased_enter_l2
            wp_erased_term
            wp_erased_enter_l2
            wp_erased_term
            refine Entails.trans ?_ (bupd_intro _)
            exact pure_sepConj_intro_left rfl Entails.rfl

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
  let mSpec : V4CallSpec SepProp :=
    { cc := ccId1_1
      pre := fun args =>
        match args with
        | [.int .w64 reqBv] =>
          ⌜USER_VA_LIMIT ≤ reqBv.toNat ∧ reqBv.toNat ≤ Pure.mallocMaxReq.toNat⌝ ∗ vaSlots 1
        | _ => ⌜False⌝
      post := fun _ _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun sid => match sid with | 0 => pl.symAddr "__malloc_replaced" | _ => 0#64
      callConvs := alignedAllocFail_ccTable
      calls := fun sym ccId sp => sym = 1 ∧ ccId = 1 ∧ sp = mSpec
      callsInd := fun _ _ _ => False }
  have hmalloc := libc_malloc_impl_oom_ge_va_sym_ok hpl deps hcode_mi hdeps hoom 144 (Nat.le_refl _)
  have hLower := aligned_alloc_fail_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx)
    envCtx 144 (fun _ => 144) hcode_aa hven_aa_malloc hven_aa_errno (fun _ _ => Nat.le_refl 144) rfl
    (fun spec ⟨_, _, hEq⟩ => by
      subst hEq
      exact fnSpecAt_of_abiCallOk_v4_cc (cc := cc1_1) (stackNeed := 144)
        (callConvToCallSig?_cc1_1 144) rfl (Nat.le_refl 144)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hmalloc)
    (fun _ ⟨h, _⟩ => nomatch h)
  refine abiCallOk_of_v4_noTpidrWith_rb
    (post := fun _ _ => ⌜False⌝)
    hsp_need (fun _ _ _ => Entails.rfl) hLower fun rb0 ab _ => ?_
  rw [alignedAllocFail_l2_allocas]
  have hargs : readCallConvArgs alignedAlloc_cc rb0 = [.int .w64 rb0.x0, .int .w64 rb0.x1] := rfl
  dsimp only [alignedAllocOomGeVaSpec, allocaRes, allocaResAux, wpFnTerm]
  rw [hargs]
  simp only [emp_sepConj, sepConj_emp]
  refine pure_sepConj_elim_left fun ⟨ha, ha_le, hreq_le, hge_va, hle_max⟩ => ?_
  have ⟨hand0, hneg_and⟩ := aa_any_align_pow2 ha
  have ⟨heff_lt64, heff_bv⟩ := aa_blk4_eff_req_any ha_le hreq_le
  -- Block 0
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  rw [hand0, hneg_and]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- Block 1
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  simp only [BitVec.zero_or]
  rw [aa_blk1_pass_cond ha_le hreq_le]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- Block 2 (`__malloc_replaced == 0`)
  wp_erased_enter_l2
  wp_erased_pure
  refine wpOps_load_u32_erased (addr := pl.atomAddr malloc_replacedAtom.id)
    (by change (pl.symAddr "__malloc_replaced" &&& 0xfffffffffffff000#64) +
            (pl.symAddr "__malloc_replaced" &&& 0xfff#64) = _
        rw [hpl.sym_malloc_replaced]; exact bv64_add_page_lo12 _) ?_
  wp_erased_pure
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  -- Block 4 (`bl __libc_malloc_impl(req')` diverges into `.OutOfMemory`)
  wp_erased_enter_l2
  wp_erased_pure
  refine Entails.trans ?_
    (wpOps_cons_call_erased envCtx _ _ _ _ _ _ _ _ _ mSpec
      (ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32) ⟨rfl, rfl, rfl⟩ fun _ => ?_)
  · dsimp only [mSpec, envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, Option.getD]
    rw [aa_blk4_align_eff_any, heff_bv]
    have hto : (BitVec.ofNat 64 (alignedAllocEffReq rb0.x0.toNat rb0.x1.toNat)).toNat =
        alignedAllocEffReq rb0.x0.toNat rb0.x1.toNat := by
      simp [Nat.mod_eq_of_lt heff_lt64]
    rw [hto]
    refine Entails.trans (by sep_perm :
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ vaSlots 1 ⊢
        vaSlots 1 ∗ ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32) ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hge_va, hle_max⟩ Entails.rfl)
  · dsimp only [mSpec]
    exact pure_sepConj_elim_right False.elim

end

/-! ## 5. Full 6-Block `posix_memalign` V4 Certificate (Success + `ENOMEM` + `EINVAL`) -/

private theorem posixMemalignFull_l2_allocas : posixMemalignFull_l2.allocas = [] := rfl

private theorem posixMemalignFull_liveVeneers (pl : LinkPlacement)
    (hven24 : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (hven44 : pl.veneerAt posix_memalignAtom.id 0x44 = none) :
    emp ⊢ AtomLiveVeneersLoaded posix_memalignAtom posixMemalignFull_hints pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hMem hKind _ => ?_
  have hAll : ∀ r ∈ posix_memalignAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset = 0x24 ∨ r.offset = 0x44 := by decide
  rcases hAll r hMem hKind with h | h
  · rw [h]; exact hven24
  · rw [h]; exact hven44

private theorem posix_memalign_full_lower_l2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hCode : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hVen24 : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (hVen44 : pl.veneerAt posix_memalignAtom.id 0x44 = none)
    (hStackLe : ∀ d ∈ posixMemalignFull_hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCallAA : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 0 1 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "aligned_alloc")
        (V4CallSpec.toCallSpec (CallSig.c 2 1 (calleeStack { sym := 0, target := .sym "aligned_alloc" false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv }) .sysv) spec))
    (hCallErrno : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 1 2 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "___errno_location")
        (V4CallSpec.toCallSpec (CallSig.c 0 1 (calleeStack { sym := 1, target := .sym "___errno_location" false, addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv }) .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr posix_memalignAtom.id) ctx envCtx
      posixMemalign_cc (32 + maxCalleeStack) .sysv
      (FrameChunksAbLayout posixMemalignFull_hints.frameSize posixMemalignFull_hints.chunks)
      posixMemalignFull_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded posix_memalignAtom posixMemalignFull_hints pl :=
    Entails.trans (by sep_frame) (posixMemalignFull_liveVeneers pl hVen24 hVen44)
  refine Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := posixMemalignFull_l2)
    (fnLo := posixMemalignFull_l1) (hPers := hPers) rfl (Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers posixMemalignFull_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit posix_memalignAtom pl ctx
      posixMemalignFull_ccTable posixMemalign_cc posixMemalignFull_hints posixMemalignFull_l1 envCtx
      maxCalleeStack calleeStack rfl (fun _ hl => hl) (by decide +kernel) hCode hVen
      posixMemalignFull_atom_ok hStackLe ?_)
  intro desc calleeCc sig spec hMem hCc hSig hCall
  simp only [posixMemalignFull_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl
  · have hCcEq : calleeCc = cc2_1 := Option.some.inj (hCc.symm.trans rfl)
    subst hCcEq
    have hSigEq : sig = CallSig.c 2 1 _ .sysv := Option.some.inj (hSig.symm.trans rfl)
    subst hSigEq
    refine ⟨rfl, ?_⟩
    dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hCallAA spec hCall
  · have hCcEq : calleeCc = cc0_1 := Option.some.inj (hCc.symm.trans rfl)
    subst hCcEq
    have hSigEq : sig = CallSig.c 0 1 _ .sysv := Option.some.inj (hSig.symm.trans rfl)
    subst hSigEq
    refine ⟨rfl, ?_⟩
    dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hCallErrno spec hCall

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
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      callConvs := posixMemalignFull_ccTable
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False }
  have hLower := posix_memalign_full_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx)
    envCtx 0 (fun _ => 0) hcode_pm hven_pm hven_pm_errno (fun _ _ => Nat.le_refl 0)
    (fun _ h => False.elim h) (fun _ h => False.elim h)
  refine abiCallOk_of_v4_noTpidrWith_rb
    (post := fun _ rets => match rets with | [.int .w64 r] => ⌜r = 22#64⌝ | _ => ⌜False⌝)
    hsp_need (fun _ _ _ => Entails.rfl) hLower fun rb0 ab _ => ?_
  rw [posixMemalignFull_l2_allocas]
  have hargs : readCallConvArgs posixMemalign_cc rb0 =
      [.int .w64 rb0.x0, .int .w64 rb0.x1, .int .w64 rb0.x2] := rfl
  dsimp only [posixMemalignEinvalLt8Spec, allocaRes, allocaResAux, wpFnTerm]
  rw [hargs]
  simp only [emp_sepConj, sepConj_emp]
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) (pure_sepConj_elim_left fun hle7 => ?_)
  -- Block 0 (`cmp x1, #7; b.ls 0x50`)
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  have hbranch : rb0.x1.ule 7#64 = true := by
    rw [BitVec.ule_eq_decide, decide_eq_true_eq]; change rb0.x1.toNat ≤ 7; omega
  rw [hbranch]; simp only [↓reduceIte]
  -- Block 5 (`0x50`: `mov w0, #22; ret`)
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  refine Entails.trans ?_ (bupd_intro _)
  exact pure_intro rfl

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
    (maxReq : Nat) : V4CallSpec SepProp where
  cc := ccId2_1
  pre := fun args =>
    match args with
    | [.int .w64 alignBv, .int .w64 reqBv] =>
      ⌜AlignedAllocSupportedAt maxReq alignBv.toNat reqBv.toNat⌝ ∗ heap
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 alignBv, .int .w64 reqBv], [.int .w64 ptr] =>
      let align := alignBv.toNat; let req := reqBv.toNat
      ((⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
          ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
        ptsToUninit ptr req ∗ block ptr req ∗ heap) ∨ₛ
       (⌜ptr = 0#64 ∧ AlignedAllocMustFail align req⌝ ∗
        (∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32) ∗
        heapCore))
    | _, _ => ⌜False⌝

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
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      callConvs := posixMemalignFull_ccTable
      calls := fun sym ccId sp =>
        (sym = 0 ∧ ccId = 1 ∧ sp = aaSpec) ∨ (sym = 1 ∧ ccId = 2 ∧ ∃ tp : BitVec 64, sp = errnoLocV4Spec tp)
      callsInd := fun _ _ _ => False }
  have hLower := posix_memalign_full_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx)
    envCtx alignedAllocStack
    (fun d => if d.sym == 0 then alignedAllocStack else 0)
    hcode_pm hven_pm hven_pm_errno
    (fun d hd => by
      simp only [posixMemalignFull_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> simp)
    (fun spec hcall => by
      rcases hcall with ⟨_, _, rfl⟩ | ⟨h, _⟩
      · exact fnSpecAt_of_abiCallOk_v4_cc (cc := cc2_1) (stackNeed := alignedAllocStack)
          (callConvToCallSig?_cc2_1 alignedAllocStack) rfl (Nat.le_refl _)
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) haa
      · nomatch h)
    (fun spec hcall => by
      rcases hcall with ⟨h, _⟩ | ⟨_, _, tp, rfl⟩
      · nomatch h
      · rw [hpl.sym_errno_alias]
        exact fnSpecAt_of_abiCallOk_v4_cc (cc := cc0_1) (stackNeed := 0)
          (callConvToCallSig?_cc0_1 0) rfl (Nat.le_refl 0)
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (AbiCallOk.mono_ctx hdeps (deps.errno_location_ok tp)))
  refine abiCallOk_of_v4_noTpidrWith_rb
    (post := fun rb rets =>
      match rets with
      | [.int .w64 r] =>
        (posixMemalignGenericNullableSpec heap block P_memptr (alignedAllocStack + 32) maxReq).post
          rb { rb with x0 := r }
      | _ => ⌜False⌝)
    (by dsimp only [posixMemalignGenericNullableSpec]; omega)
    (fun _ _ _ => Entails.rfl) hLower fun rb ab _ => ?_
  rw [posixMemalignFull_l2_allocas]
  have hargs : readCallConvArgs posixMemalign_cc rb =
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl
  dsimp only [posixMemalignGenericNullableSpec, allocaRes, allocaResAux, wpFnTerm]
  rw [hargs]
  simp only [emp_sepConj, sepConj_emp]
  refine pure_sepConj_elim_left fun ⟨hsup, ha8, hmnz, hmva⟩ => ?_
  let memptr := rb.x0; let alignBv := rb.x1; let reqBv := rb.x2
  -- Block 0 (`cmp align, #7; b.ls 0x50` -> false since `8 ≤ align`)
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  have hgt7 : alignBv.ule 7#64 = false := by
    rw [BitVec.ule_eq_decide, decide_eq_false_iff_not]; change ¬(alignBv.toNat ≤ 7); dsimp only [alignBv]; omega
  rw [hgt7]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- Block 1 (`bl aligned_alloc(align, req); cbz x0, 0x44`)
  wp_erased_enter_l2
  wp_erased_pure
  refine Entails.trans ?_
    (wpOps_cons_call_erased envCtx _ _ _ _ _ _ _ _ _ aaSpec (P_memptr memptr)
      (Or.inl ⟨rfl, rfl, rfl⟩) fun rets => ?_)
  · simp only [aaSpec, aaNullableErrnoV4Spec, envGetList, List.map, envGet,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, BitVec.zero_or]
    refine Entails.trans (by sep_perm : P_memptr memptr ∗ heap ⊢ heap ∗ P_memptr memptr) ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left hsup Entails.rfl)
  · cases rets with
    | nil =>
      simp only [aaSpec, aaNullableErrnoV4Spec, envGetList, List.map, envGet,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, BitVec.zero_or]
      exact pure_sepConj_elim_right False.elim
    | cons r rs =>
      cases rs with
      | cons _ _ =>
        simp only [aaSpec, aaNullableErrnoV4Spec, envGetList, List.map, envGet,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, BitVec.zero_or]
        exact pure_sepConj_elim_right False.elim
      | nil =>
        cases r with
        | v128 _ | bool _ =>
          simp only [aaSpec, aaNullableErrnoV4Spec, envGetList, List.map, envGet,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, BitVec.zero_or]
          exact pure_sepConj_elim_right False.elim
        | int w ptr =>
          cases w with
          | w8 | w16 | w32 =>
            simp only [aaSpec, aaNullableErrnoV4Spec, envGetList, List.map, envGet,
              List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, BitVec.zero_or]
            exact pure_sepConj_elim_right False.elim
          | w64 =>
            simp only [aaSpec, aaNullableErrnoV4Spec, envGetList, List.map, envGet,
              List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, BitVec.zero_or]
            rw [sepOr_sepConj_right]
            refine sepOr_elim ?_ ?_
            · -- Success branch (`ptr ≠ 0#64`): convert `P_memptr` to `ptsToUninit` and store `ptr`
              refine Entails.trans (by sep_perm :
                  P_memptr memptr ∗
                    (⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % alignBv.toNat = 0 ∧
                        ptr.toNat + reqBv.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + reqBv.toNat ≤ 2 ^ 64⌝ ∗
                      ptsToUninit ptr reqBv.toNat ∗ block ptr reqBv.toNat ∗ heap) ⊢
                  ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % alignBv.toNat = 0 ∧
                      ptr.toNat + reqBv.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + reqBv.toNat ≤ 2 ^ 64⌝ ∗
                    P_memptr memptr ∗ ptsToUninit ptr reqBv.toNat ∗ block ptr reqBv.toNat ∗ heap)
                (pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_al, hptr_va, hptr_64⟩ => ?_)
              wp_erased_pure
              wp_erased_term
              rw [beq_false_of_ne hptr_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
              -- Block 2 (`0x30`: `mov w0, #0; str ptr, [memptr]`)
              wp_erased_enter_l2
              wp_erased_pure
              refine ProofLib.V4.Tactics.wpOps_store_bupd_erased (A := arm64V4Arch) (a := memptr)
                rfl
                (Entails.trans (sepConj_mono_left _ (hUninit memptr)) (bupd_frame_r _ _)) ?_
              have hval_eq : Val.encodeLE MemW.w64
                  (envGet [Val.int W.w64 0#64, Val.int W.w64 rb.x0, Val.int W.w64 (0#64 ||| ptr)] 2) =
                  leBytes64 ptr := by
                simp [envGet, List.getD, BitVec.zero_or, Val.encodeLE]
              rw [hval_eq]
              wp_erased_term
              -- Block 3 (`0x38`: `ret [0#64]`)
              wp_erased_enter_l2
              wp_erased_term
              refine Entails.trans ?_ (bupd_intro _)
              refine Entails.trans ?_ (sepOr_intro_left _ _)
              refine pure_sepConj_intro_left rfl ?_
              refine Entails.trans ?_ (sepExists_intro _ ptr)
              refine pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_al, hptr_va, hptr_64⟩ ?_
              unfold ptsToU64; sep_frame
            · -- Failure branch (`ptr = 0#64`): read `*errno = 12#32`, preserve `P_memptr` untouched!
              refine Entails.trans (by sep_perm :
                  P_memptr memptr ∗
                    (⌜ptr = 0#64 ∧ AlignedAllocMustFail alignBv.toNat reqBv.toNat⌝ ∗
                      (∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32) ∗
                      heapCore) ⊢
                  ⌜ptr = 0#64 ∧ AlignedAllocMustFail alignBv.toNat reqBv.toNat⌝ ∗
                    (∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32) ∗
                    (P_memptr memptr ∗ heapCore))
                (pure_sepConj_elim_left fun ⟨hptr0, hfail⟩ => ?_)
              subst hptr0
              rw [sepExists_sepConj_left]
              refine sepExists_elim fun tp => ?_
              wp_erased_pure
              wp_erased_term
              simp only [beq_self_eq_true, ↓reduceIte]
              -- Block 4 (`0x44`: `bl ___errno_location; ldr w0, [x0]; b 0x38`)
              wp_erased_enter_l2
              refine Entails.trans (by
                  dsimp only [errnoLocV4Spec, envGetList, List.map]
                  sep_perm :
                  (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 12#32) ∗
                    (P_memptr memptr ∗ heapCore) ⊢
                  (errnoLocV4Spec tp).pre (envGetList [] []) ∗
                    (ptsToU32 (tp - 0xa4#64) .full 12#32 ∗ P_memptr memptr ∗ heapCore))
                (wpOps_cons_call_erased envCtx _ _ _ _ _ _ _ _ _ (errnoLocV4Spec tp)
                  (ptsToU32 (tp - 0xa4#64) .full 12#32 ∗ P_memptr memptr ∗ heapCore)
                  (Or.inr ⟨rfl, rfl, tp, rfl⟩) fun rets2 => ?_)
              cases rets2 with
              | nil => dsimp only [errnoLocV4Spec, envGetList, List.map]; exact pure_sepConj_elim_right False.elim
              | cons r2 rs2 =>
                cases rs2 with
                | cons _ _ => simp only [errnoLocV4Spec, envGetList, List.map]; exact pure_sepConj_elim_right False.elim
                | nil =>
                  cases r2 with
                  | v128 _ | bool _ => dsimp only [errnoLocV4Spec, envGetList, List.map]; exact pure_sepConj_elim_right False.elim
                  | int w2 p2 =>
                    cases w2 with
                    | w8 | w16 | w32 => dsimp only [errnoLocV4Spec, envGetList, List.map]; exact pure_sepConj_elim_right False.elim
                    | w64 =>
                      dsimp only [errnoLocV4Spec, envGetList, List.map]
                      refine Entails.trans (by sep_perm :
                          (ptsToU32 (tp - 0xa4#64) .full 12#32 ∗ P_memptr memptr ∗ heapCore) ∗
                            (tpidrOwn .discarded tp ∗ ⌜p2 = tp - 0xa4#64⌝) ⊢
                          ⌜p2 = tp - 0xa4#64⌝ ∗
                            ptsToU32 (tp - 0xa4#64) .full 12#32 ∗
                            (tpidrOwn .discarded tp ∗ P_memptr memptr ∗ heapCore)) ?_
                      refine pure_sepConj_elim_left fun hp2 => ?_
                      subst hp2
                      refine wpOps_load_u32_erased (addr := tp - 0xa4#64) rfl ?_
                      wp_erased_pure
                      wp_erased_term
                      -- Block 3 (`0x38`: `ret [12#64]`)
                      wp_erased_enter_l2
                      wp_erased_term
                      refine Entails.trans ?_ (bupd_intro _)
                      refine Entails.trans ?_ (sepOr_intro_right _ _)
                      have h12 : BitVec.zeroExtend 64 (12#32 : BitVec 32) = 12#64 := rfl
                      refine pure_sepConj_intro_left ⟨h12, hfail⟩ ?_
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
