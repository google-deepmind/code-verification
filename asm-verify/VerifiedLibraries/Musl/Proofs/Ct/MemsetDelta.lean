/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Ct.Defs

/-!
# Deterministic CT Effect Trace Deltas for Musl `memset` (`VerifiedLibraries.Musl.Proofs.Ct.MemsetDelta`)

Position-independent deterministic `List Effect` trace deltas for musl 1.2.5 AArch64 `memset`
(`memsetWords`, 65 words = 260 B) parameterized over arbitrary `(base dstPtr : BitVec 64)`:
- `memsetZvaLoopDelta`, `memsetStpLoopDelta`
- `memsetZeroGe160PreRetDelta` (pre-`ret` slice stopping before `base + 0xd8#64`)
- `memsetCtDelta` (general `isZero : Bool`) and `memsetZeroCtDelta` (`isZero = true`)
- Alignment (`IsPcAligned`), zero-syscall (`noSvcEffects`), table-membership (`∃ i < 65`),
  small-table (`n ≤ 96 → ∃ i < 32`), PC-range bounds, and `ne_ret` / `ne_of_outside` lemmas.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Ct

open Arm64 Arm64.Process AtomSep AtomSep.Effects

/-- `DC ZVA` loop trace for musl `memset` (`idx 48..51`, offsets `0xc0..0xcc`). -/
@[expose] public def memsetZvaLoopDelta (base curAddr : BitVec 64) : Nat → List Effect
  | 0 => []
  | k + 1 =>
    let nextAddr := curAddr + 0x40#64
    [Effect.pc (base + 0xc0#64),
     Effect.pc (base + 0xc4#64), Effect.memWrite nextAddr 64, Effect.nonDit [nextAddr],
     Effect.pc (base + 0xc8#64),
     Effect.pc (base + 0xcc#64), Effect.branch (decide (k ≠ 0))] ++
    memsetZvaLoopDelta base nextAddr k

/-- `STP Q0, Q0` loop trace for musl `memset` (`idx 58..61`, offsets `0xe8..0xf4`). -/
@[expose] public def memsetStpLoopDelta (base curAddr : BitVec 64) : Nat → List Effect
  | 0 => []
  | k + 1 =>
    [Effect.pc (base + 0xe8#64), Effect.memWrite (curAddr + 0x20#64) 16, Effect.memWrite (curAddr + 0x30#64) 16,
     Effect.pc (base + 0xec#64), Effect.memWrite (curAddr + 0x40#64) 16, Effect.memWrite (curAddr + 0x50#64) 16,
     Effect.pc (base + 0xf0#64),
     Effect.pc (base + 0xf4#64), Effect.branch (decide (k ≠ 0))] ++
    memsetStpLoopDelta base (curAddr + 0x40#64) k

/-- Exact secret-independent pre-`ret` CT trace of `memset(dstPtr, 0, n)` on the `DC ZVA` path
    (`n ≥ 160`), stopping immediately before `base + 0xd8#64` (word `54`). -/
@[expose] public def memsetZeroGe160PreRetDelta (base dstPtr : BitVec 64) (n : Nat) : List Effect :=
  let endPtr := dstPtr + BitVec.ofNat 64 n
  let a16 := dstPtr &&& 0xfffffffffffffff0#64
  let a64 := a16 &&& 0xffffffffffffffc0#64
  let rem0 := (endPtr - a64).toNat - 128
  let iters := (rem0 + 63) / 64
  [Effect.pc base,
   Effect.pc (base + 4#64),
   Effect.pc (base + 8#64),
   Effect.pc (base + 12#64), Effect.branch true,
   Effect.pc (base + 0x80#64),
   Effect.pc (base + 0x84#64),
   Effect.pc (base + 0x88#64), Effect.memWrite dstPtr 16,
   Effect.pc (base + 0x8c#64),
   Effect.pc (base + 0x90#64),
   Effect.pc (base + 0x94#64), Effect.branch false,
   Effect.pc (base + 0x98#64), Effect.nonDit [4#64],
   Effect.pc (base + 0x9c#64),
   Effect.pc (base + 0xa0#64),
   Effect.pc (base + 0xa4#64), Effect.branch false,
   Effect.pc (base + 0xa8#64), Effect.memWrite (a16 + 0x10#64) 16,
   Effect.pc (base + 0xac#64), Effect.memWrite (a16 + 0x20#64) 16, Effect.memWrite (a16 + 0x30#64) 16,
   Effect.pc (base + 0xb0#64),
   Effect.pc (base + 0xb4#64),
   Effect.pc (base + 0xb8#64),
   Effect.pc (base + 0xbc#64)] ++
  memsetZvaLoopDelta base a64 iters ++
  [Effect.pc (base + 0xd0#64), Effect.memWrite (endPtr - 0x40#64) 16, Effect.memWrite (endPtr - 0x30#64) 16,
   Effect.pc (base + 0xd4#64), Effect.memWrite (endPtr - 0x20#64) 16, Effect.memWrite (endPtr - 0x10#64) 16]

/-- Exact secret-independent CT trace of musl `memset(dstPtr, c, n)` across all size regimes,
    where `isZero = decide ((c &&& 0xff) = 0)`. For `n ≤ 96`, the trace is independent of `isZero`. -/
@[expose] public def memsetCtDelta (base dstPtr : BitVec 64) (isZero : Bool) (n : Nat) : List Effect :=
  let endPtr := dstPtr + BitVec.ofNat 64 n
  if n > 96 then
    let a16 := dstPtr &&& 0xfffffffffffffff0#64
    if isZero && decide (n ≥ 160) then
      memsetZeroGe160PreRetDelta base dstPtr n ++ [Effect.pc (base + 0xd8#64)]
    else
      let rem0 := (endPtr - a16).toNat - 80
      let iters := (rem0 + 63) / 64
      [Effect.pc base,
       Effect.pc (base + 4#64),
       Effect.pc (base + 8#64),
       Effect.pc (base + 12#64), Effect.branch true,
       Effect.pc (base + 0x80#64),
       Effect.pc (base + 0x84#64),
       Effect.pc (base + 0x88#64), Effect.memWrite dstPtr 16,
       Effect.pc (base + 0x8c#64),
       Effect.pc (base + 0x90#64),
       Effect.pc (base + 0x94#64), Effect.branch true,
       Effect.pc (base + 0xdc#64),
       Effect.pc (base + 0xe0#64),
       Effect.pc (base + 0xe4#64)] ++
      memsetStpLoopDelta base (a16 - 0x10#64) iters ++
      [Effect.pc (base + 0xf8#64), Effect.memWrite (endPtr - 0x40#64) 16, Effect.memWrite (endPtr - 0x30#64) 16,
       Effect.pc (base + 0xfc#64), Effect.memWrite (endPtr - 0x20#64) 16, Effect.memWrite (endPtr - 0x10#64) 16,
       Effect.pc (base + 0x100#64)]
  else if n ≥ 16 then
    [Effect.pc base, Effect.pc (base + 4#64), Effect.pc (base + 8#64),
     Effect.pc (base + 12#64), Effect.branch false,
     Effect.pc (base + 16#64), Effect.pc (base + 20#64), Effect.branch true,
     Effect.pc (base + 0x54#64), Effect.memWrite dstPtr 16] ++
    if (BitVec.ofNat 32 n).getLsbD 6 then
      [Effect.pc (base + 0x58#64), Effect.branch true,
       Effect.pc (base + 0x70#64), Effect.memWrite (dstPtr + 0x10#64) 16,
       Effect.pc (base + 0x74#64), Effect.memWrite (dstPtr + 0x20#64) 16, Effect.memWrite (dstPtr + 0x30#64) 16,
       Effect.pc (base + 0x78#64), Effect.memWrite (endPtr - 0x20#64) 16, Effect.memWrite (endPtr - 0x10#64) 16,
       Effect.pc (base + 0x7c#64)]
    else if (BitVec.ofNat 32 n).getLsbD 5 then
      [Effect.pc (base + 0x58#64), Effect.branch false,
       Effect.pc (base + 0x5c#64), Effect.memWrite (endPtr - 0x10#64) 16,
       Effect.pc (base + 0x60#64), Effect.branch false,
       Effect.pc (base + 0x64#64), Effect.memWrite (dstPtr + 0x10#64) 16,
       Effect.pc (base + 0x68#64), Effect.memWrite (endPtr - 0x20#64) 16,
       Effect.pc (base + 0x6c#64)]
    else
      [Effect.pc (base + 0x58#64), Effect.branch false,
       Effect.pc (base + 0x5c#64), Effect.memWrite (endPtr - 0x10#64) 16,
       Effect.pc (base + 0x60#64), Effect.branch true,
       Effect.pc (base + 0x6c#64)]
  else
    [Effect.pc base, Effect.pc (base + 4#64), Effect.pc (base + 8#64),
     Effect.pc (base + 12#64), Effect.branch false,
     Effect.pc (base + 16#64), Effect.pc (base + 20#64), Effect.branch false,
     Effect.pc (base + 24#64)] ++
    if (BitVec.ofNat 32 n).getLsbD 3 then
      [Effect.pc (base + 28#64), Effect.branch false,
       Effect.pc (base + 32#64), Effect.memWrite dstPtr 8,
       Effect.pc (base + 36#64), Effect.memWrite (endPtr - 8#64) 8,
       Effect.pc (base + 40#64)]
    else if (BitVec.ofNat 32 n).getLsbD 2 then
      [Effect.pc (base + 28#64), Effect.branch true,
       Effect.pc (base + 48#64), Effect.branch false,
       Effect.pc (base + 52#64), Effect.memWrite dstPtr 4,
       Effect.pc (base + 56#64), Effect.memWrite (endPtr - 4#64) 4,
       Effect.pc (base + 60#64)]
    else if n = 0 then
      [Effect.pc (base + 28#64), Effect.branch true,
       Effect.pc (base + 48#64), Effect.branch true,
       Effect.pc (base + 64#64), Effect.branch true,
       Effect.pc (base + 80#64)]
    else if (BitVec.ofNat 32 n).getLsbD 1 then
      [Effect.pc (base + 28#64), Effect.branch true,
       Effect.pc (base + 48#64), Effect.branch true,
       Effect.pc (base + 64#64), Effect.branch false,
       Effect.pc (base + 68#64), Effect.memWrite dstPtr 1,
       Effect.pc (base + 72#64), Effect.branch false,
       Effect.pc (base + 76#64), Effect.memWrite (endPtr - 2#64) 2,
       Effect.pc (base + 80#64)]
    else
      [Effect.pc (base + 28#64), Effect.branch true,
       Effect.pc (base + 48#64), Effect.branch true,
       Effect.pc (base + 64#64), Effect.branch false,
       Effect.pc (base + 68#64), Effect.memWrite dstPtr 1,
       Effect.pc (base + 72#64), Effect.branch true,
       Effect.pc (base + 80#64)]

/-- Exact secret-independent CT trace of musl `memset(dstPtr, 0, n)` across all size regimes. -/
public abbrev memsetZeroCtDelta (base dstPtr : BitVec 64) (n : Nat) : List Effect :=
  memsetCtDelta base dstPtr true n

public theorem memsetCtDelta_le96_eq_zero (base dstPtr : BitVec 64) (isZero : Bool)
    {n : Nat} (hle : n ≤ 96) :
    memsetCtDelta base dstPtr isZero n = memsetZeroCtDelta base dstPtr n := by
  unfold memsetZeroCtDelta memsetCtDelta
  have hnot : ¬(n > 96) := by omega
  simp [hnot]

public theorem memsetZeroCtDelta_ge160_eq (base dstPtr : BitVec 64) {n : Nat} (hge160 : 160 ≤ n) :
    memsetZeroCtDelta base dstPtr n =
      memsetZeroGe160PreRetDelta base dstPtr n ++ [Effect.pc (base + 0xd8#64)] := by
  unfold memsetZeroCtDelta memsetCtDelta
  have hgt96 : n > 96 := by omega
  simp [hgt96, hge160]

public theorem memsetZeroGe160PreRetDelta_aligned (base dstPtr : BitVec 64) (n : Nat) :
    IsPcAligned (memsetZeroGe160PreRetDelta base dstPtr n) := by
  unfold memsetZeroGe160PreRetDelta
  exact isPcAligned_pc _ _

public theorem memsetCtDelta_aligned (base dstPtr : BitVec 64) (isZero : Bool) (n : Nat) :
    IsPcAligned (memsetCtDelta base dstPtr isZero n) := by
  unfold memsetCtDelta
  split
  · split
    · exact isPcAligned_append (memsetZeroGe160PreRetDelta_aligned base dstPtr n) (isPcAligned_pc _ _)
    · exact isPcAligned_pc _ _
  · split <;> exact isPcAligned_pc _ _

public theorem memsetZeroCtDelta_aligned (base dstPtr : BitVec 64) (n : Nat) :
    IsPcAligned (memsetZeroCtDelta base dstPtr n) :=
  memsetCtDelta_aligned base dstPtr true n

/-! ## Trace Soundness (`noSvcEffects` & PC-In-Table Properties) -/

private theorem noSvc_memsetZvaLoopDelta (base : BitVec 64) :
    ∀ (curAddr : BitVec 64) (k : Nat), noSvcEffects (memsetZvaLoopDelta base curAddr k)
  | _, 0 => noSvcEffects_nil
  | curAddr, k + 1 => by
    unfold memsetZvaLoopDelta
    refine noSvcEffects_append ?_ (noSvc_memsetZvaLoopDelta base (curAddr + 0x40#64) k)
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem noSvc_memsetStpLoopDelta (base : BitVec 64) :
    ∀ (curAddr : BitVec 64) (k : Nat), noSvcEffects (memsetStpLoopDelta base curAddr k)
  | _, 0 => noSvcEffects_nil
  | curAddr, k + 1 => by
    unfold memsetStpLoopDelta
    refine noSvcEffects_append ?_ (noSvc_memsetStpLoopDelta base (curAddr + 0x40#64) k)
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

public theorem memsetZeroGe160PreRetDelta_noSvc (base dstPtr : BitVec 64) (n : Nat) :
    noSvcEffects (memsetZeroGe160PreRetDelta base dstPtr n) := by
  unfold memsetZeroGe160PreRetDelta
  refine noSvcEffects_append (noSvcEffects_append ?_ (noSvc_memsetZvaLoopDelta base _ _)) ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

public theorem memsetCtDelta_noSvc (base dstPtr : BitVec 64) (isZero : Bool) (n : Nat) :
    noSvcEffects (memsetCtDelta base dstPtr isZero n) := by
  unfold memsetCtDelta
  split
  · split
    · exact noSvcEffects_append (memsetZeroGe160PreRetDelta_noSvc base dstPtr n)
        (noSvcEffects_cons rfl noSvcEffects_nil)
    · refine noSvcEffects_append (noSvcEffects_append ?_ (noSvc_memsetStpLoopDelta base _ _)) ?_
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl <;> rfl
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · split
    · refine noSvcEffects_append ?_ ?_
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · split
        · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · split
          · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · refine noSvcEffects_append ?_ ?_
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · split
        · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · split
          · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          · split
            · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
            · split
              · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
              · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

public theorem memsetZeroCtDelta_noSvc (base dstPtr : BitVec 64) (n : Nat) :
    noSvcEffects (memsetZeroCtDelta base dstPtr n) :=
  memsetCtDelta_noSvc base dstPtr true n

private theorem memsetZvaLoopDelta_pc_in_table (base : BitVec 64) :
    ∀ (curAddr : BitVec 64) (k : Nat) (p : BitVec 64),
      Effect.pc p ∈ memsetZvaLoopDelta base curAddr k →
      ∃ i, i < 65 ∧ i ≠ 54 ∧ p = base + BitVec.ofNat 64 (4 * i)
  | _, 0, _, hp => by cases hp
  | curAddr, k + 1, p, hp => by
    unfold memsetZvaLoopDelta at hp
    rcases List.mem_append.mp hp with h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h1
      rcases h1 with rfl | rfl | rfl | rfl
      · exact ⟨48, by omega, by omega, rfl⟩
      · exact ⟨49, by omega, by omega, rfl⟩
      · exact ⟨50, by omega, by omega, rfl⟩
      · exact ⟨51, by omega, by omega, rfl⟩
    · exact memsetZvaLoopDelta_pc_in_table base (curAddr + 0x40#64) k p h2

private theorem memsetStpLoopDelta_pc_in_table (base : BitVec 64) :
    ∀ (curAddr : BitVec 64) (k : Nat) (p : BitVec 64),
      Effect.pc p ∈ memsetStpLoopDelta base curAddr k →
      ∃ i, i < 65 ∧ p = base + BitVec.ofNat 64 (4 * i)
  | _, 0, _, hp => by cases hp
  | curAddr, k + 1, p, hp => by
    unfold memsetStpLoopDelta at hp
    rcases List.mem_append.mp hp with h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h1
      rcases h1 with rfl | rfl | rfl | rfl
      · exact ⟨58, by omega, rfl⟩
      · exact ⟨59, by omega, rfl⟩
      · exact ⟨60, by omega, rfl⟩
      · exact ⟨61, by omega, rfl⟩
    · exact memsetStpLoopDelta_pc_in_table base (curAddr + 0x40#64) k p h2

public theorem memsetZeroGe160PreRetDelta_pc_in_table (base dstPtr : BitVec 64) (n : Nat) :
    ∀ p, Effect.pc p ∈ memsetZeroGe160PreRetDelta base dstPtr n →
      ∃ i, i < 65 ∧ i ≠ 54 ∧ p = base + BitVec.ofNat 64 (4 * i) := by
  intro p hp
  unfold memsetZeroGe160PreRetDelta at hp
  rcases List.mem_append.mp hp with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by omega, by omega, by bv_omega⟩
      · exact ⟨1, by omega, by omega, rfl⟩
      · exact ⟨2, by omega, by omega, rfl⟩
      · exact ⟨3, by omega, by omega, rfl⟩
      · exact ⟨32, by omega, by omega, rfl⟩
      · exact ⟨33, by omega, by omega, rfl⟩
      · exact ⟨34, by omega, by omega, rfl⟩
      · exact ⟨35, by omega, by omega, rfl⟩
      · exact ⟨36, by omega, by omega, rfl⟩
      · exact ⟨37, by omega, by omega, rfl⟩
      · exact ⟨38, by omega, by omega, rfl⟩
      · exact ⟨39, by omega, by omega, rfl⟩
      · exact ⟨40, by omega, by omega, rfl⟩
      · exact ⟨41, by omega, by omega, rfl⟩
      · exact ⟨42, by omega, by omega, rfl⟩
      · exact ⟨43, by omega, by omega, rfl⟩
      · exact ⟨44, by omega, by omega, rfl⟩
      · exact ⟨45, by omega, by omega, rfl⟩
      · exact ⟨46, by omega, by omega, rfl⟩
      · exact ⟨47, by omega, by omega, rfl⟩
    · exact memsetZvaLoopDelta_pc_in_table base _ _ p h2
  · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h3
    rcases h3 with rfl | rfl
    · exact ⟨52, by omega, by omega, rfl⟩
    · exact ⟨53, by omega, by omega, rfl⟩

public theorem memsetZeroGe160PreRetDelta_ne_ret {base : BitVec 64}
    (hnoWrap : base.toNat + 4 * 65 ≤ 2 ^ 64) (dstPtr : BitVec 64) (n : Nat) :
    Effect.pc (base + 0xd8#64) ∉ memsetZeroGe160PreRetDelta base dstPtr n := by
  intro hmem
  obtain ⟨i, hi, hne54, heq⟩ := memsetZeroGe160PreRetDelta_pc_in_table base dstPtr n _ hmem
  have h1 : (base + 0xd8#64).toNat = base.toNat + 216 := by
    rw [BitVec.toNat_add]; change (base.toNat + 216) % 2 ^ 64 = base.toNat + 216
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : (base + BitVec.ofNat 64 (4 * i)).toNat = base.toNat + 4 * i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * i < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  have hto := congrArg BitVec.toNat heq
  rw [h1, h2] at hto
  omega

public theorem memsetCtDelta_le96_pc_in_small_table (base dstPtr : BitVec 64) (isZero : Bool)
    {n : Nat} (hle : n ≤ 96) :
    ∀ p, Effect.pc p ∈ memsetCtDelta base dstPtr isZero n →
      ∃ i, i < 32 ∧ p = base + BitVec.ofNat 64 (4 * i) := by
  intro p hp
  unfold memsetCtDelta at hp
  have hnot : ¬(n > 96) := by omega
  simp only [hnot, ↓reduceIte] at hp
  split at hp
  · rcases List.mem_append.mp hp with h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by omega, by bv_omega⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
      · exact ⟨3, by omega, rfl⟩
      · exact ⟨4, by omega, rfl⟩
      · exact ⟨5, by omega, rfl⟩
      · exact ⟨21, by omega, rfl⟩
    · split at h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h2
        rcases h2 with rfl | rfl | rfl | rfl | rfl
        · exact ⟨22, by omega, rfl⟩
        · exact ⟨28, by omega, rfl⟩
        · exact ⟨29, by omega, rfl⟩
        · exact ⟨30, by omega, rfl⟩
        · exact ⟨31, by omega, rfl⟩
      · split at h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h2
          rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨22, by omega, rfl⟩
          · exact ⟨23, by omega, rfl⟩
          · exact ⟨24, by omega, rfl⟩
          · exact ⟨25, by omega, rfl⟩
          · exact ⟨26, by omega, rfl⟩
          · exact ⟨27, by omega, rfl⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h2
          rcases h2 with rfl | rfl | rfl | rfl
          · exact ⟨22, by omega, rfl⟩
          · exact ⟨23, by omega, rfl⟩
          · exact ⟨24, by omega, rfl⟩
          · exact ⟨27, by omega, rfl⟩
  · rcases List.mem_append.mp hp with h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by omega, by bv_omega⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
      · exact ⟨3, by omega, rfl⟩
      · exact ⟨4, by omega, rfl⟩
      · exact ⟨5, by omega, rfl⟩
      · exact ⟨6, by omega, rfl⟩
    · split at h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h2
        rcases h2 with rfl | rfl | rfl | rfl
        · exact ⟨7, by omega, rfl⟩
        · exact ⟨8, by omega, rfl⟩
        · exact ⟨9, by omega, rfl⟩
        · exact ⟨10, by omega, rfl⟩
      · split at h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h2
          rcases h2 with rfl | rfl | rfl | rfl | rfl
          · exact ⟨7, by omega, rfl⟩
          · exact ⟨12, by omega, rfl⟩
          · exact ⟨13, by omega, rfl⟩
          · exact ⟨14, by omega, rfl⟩
          · exact ⟨15, by omega, rfl⟩
        · split at h2
          · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h2
            rcases h2 with rfl | rfl | rfl | rfl
            · exact ⟨7, by omega, rfl⟩
            · exact ⟨12, by omega, rfl⟩
            · exact ⟨16, by omega, rfl⟩
            · exact ⟨20, by omega, rfl⟩
          · split at h2
            · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h2
              rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, by omega, rfl⟩
              · exact ⟨12, by omega, rfl⟩
              · exact ⟨16, by omega, rfl⟩
              · exact ⟨17, by omega, rfl⟩
              · exact ⟨18, by omega, rfl⟩
              · exact ⟨19, by omega, rfl⟩
              · exact ⟨20, by omega, rfl⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h2
              rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, by omega, rfl⟩
              · exact ⟨12, by omega, rfl⟩
              · exact ⟨16, by omega, rfl⟩
              · exact ⟨17, by omega, rfl⟩
              · exact ⟨18, by omega, rfl⟩
              · exact ⟨20, by omega, rfl⟩

public theorem memsetCtDelta_pc_in_table (base dstPtr : BitVec 64) (isZero : Bool) (n : Nat) :
    ∀ p, Effect.pc p ∈ memsetCtDelta base dstPtr isZero n →
      ∃ i, i < 65 ∧ p = base + BitVec.ofNat 64 (4 * i) := by
  intro p hp
  by_cases hgt96 : n > 96
  · unfold memsetCtDelta at hp
    simp only [hgt96, ↓reduceIte] at hp
    split at hp
    · rcases List.mem_append.mp hp with h1 | h2
      · obtain ⟨i, hi, _, heq⟩ := memsetZeroGe160PreRetDelta_pc_in_table base dstPtr n p h1
        exact ⟨i, hi, heq⟩
      · simp only [List.mem_singleton, AsmCore.Effect.pc.injEq] at h2
        exact ⟨54, by omega, h2⟩
    · rcases List.mem_append.mp hp with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h1
          rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, by omega, by bv_omega⟩
          · exact ⟨1, by omega, rfl⟩
          · exact ⟨2, by omega, rfl⟩
          · exact ⟨3, by omega, rfl⟩
          · exact ⟨32, by omega, rfl⟩
          · exact ⟨33, by omega, rfl⟩
          · exact ⟨34, by omega, rfl⟩
          · exact ⟨35, by omega, rfl⟩
          · exact ⟨36, by omega, rfl⟩
          · exact ⟨37, by omega, rfl⟩
          · exact ⟨55, by omega, rfl⟩
          · exact ⟨56, by omega, rfl⟩
          · exact ⟨57, by omega, rfl⟩
        · exact memsetStpLoopDelta_pc_in_table base _ _ p h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h3
        rcases h3 with rfl | rfl | rfl
        · exact ⟨62, by omega, rfl⟩
        · exact ⟨63, by omega, rfl⟩
        · exact ⟨64, by omega, rfl⟩
  · obtain ⟨i, hi, heq⟩ := memsetCtDelta_le96_pc_in_small_table base dstPtr isZero (by omega) p hp
    exact ⟨i, by omega, heq⟩

public theorem memsetZeroCtDelta_pc_in_table (base dstPtr : BitVec 64) (n : Nat) :
    ∀ p, Effect.pc p ∈ memsetZeroCtDelta base dstPtr n →
      ∃ i, i < 65 ∧ p = base + BitVec.ofNat 64 (4 * i) :=
  memsetCtDelta_pc_in_table base dstPtr true n

public theorem memsetZeroCtDelta_pc_bounds {base : BitVec 64}
    (hnoWrap : base.toNat + 260 ≤ 2 ^ 64) (dstPtr : BitVec 64) (n : Nat) :
    ∀ p, Effect.pc p ∈ memsetZeroCtDelta base dstPtr n →
      base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + 260 :=
  pc_bounds_of_in_table (count := 65) (by omega) (memsetZeroCtDelta_pc_in_table base dstPtr n)

public theorem memsetZeroCtDelta_ne_of_outside {base target : BitVec 64}
    (hnoWrap : base.toNat + 260 ≤ 2 ^ 64) (dstPtr : BitVec 64) (n : Nat)
    (hout : target.toNat < base.toNat ∨ base.toNat + 260 ≤ target.toNat) :
    Effect.pc target ∉ memsetZeroCtDelta base dstPtr n :=
  pc_ne_of_outside_table (count := 65) (by omega) (memsetZeroCtDelta_pc_in_table base dstPtr n) hout

end VerifiedLibraries.Musl.Ct
