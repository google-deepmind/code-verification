/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Ct.Defs

/-!
# Deterministic CT Effect Trace Deltas for Musl `memcpy` (`VerifiedLibraries.Musl.Proofs.Ct.MemcpyDelta`)

Position-independent deterministic `List Effect` trace deltas for musl 1.2.5 AArch64 `memcpy`
(`memcpyWords`, 99 words = 396 B) parameterized over arbitrary `(base dst src : BitVec 64)`:
- `memcpyLoopDelta` (64-byte aligned `STP`/`LDP` loop, words `76..85`)
- `memcpyCtDelta` (all `0 ≤ n ≤ 2 ^ 24` and arbitrary `(dst, src)` alignment)
- Alignment (`IsPcAligned`), zero-syscall (`noSvcEffects`), table-membership (`∃ i < 99`),
  small-table (`n ≤ 128 → ∃ i < 64`, `n ≤ 32 → ∃ i < 35`), and PC-range bounds lemmas.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Ct

open Arm64 Arm64.Process AtomSep AtomSep.Effects

/-- CT effect trace of `iters` iterations of musl `memcpy`'s 64-byte aligned copy loop
    (words `76..85`, offsets `304..340`), starting at destination/source offset `off`. -/
@[expose] public def memcpyLoopDelta (base dst src : BitVec 64) (off : Nat) : Nat → List Effect
  | 0 => []
  | k + 1 =>
    [Effect.pc (base + 304#64),
      .memWrite (dst + BitVec.ofNat 64 off) 8, .memWrite (dst + BitVec.ofNat 64 off + 8#64) 8,
     Effect.pc (base + 308#64),
      .memRead (src + BitVec.ofNat 64 (off + 64)) 8, .memRead (src + BitVec.ofNat 64 (off + 64) + 8#64) 8,
     Effect.pc (base + 312#64),
      .memWrite (dst + BitVec.ofNat 64 (off + 16)) 8, .memWrite (dst + BitVec.ofNat 64 (off + 16) + 8#64) 8,
     Effect.pc (base + 316#64),
      .memRead (src + BitVec.ofNat 64 (off + 80)) 8, .memRead (src + BitVec.ofNat 64 (off + 80) + 8#64) 8,
     Effect.pc (base + 320#64),
      .memWrite (dst + BitVec.ofNat 64 (off + 32)) 8, .memWrite (dst + BitVec.ofNat 64 (off + 32) + 8#64) 8,
     Effect.pc (base + 324#64),
      .memRead (src + BitVec.ofNat 64 (off + 96)) 8, .memRead (src + BitVec.ofNat 64 (off + 96) + 8#64) 8,
     Effect.pc (base + 328#64),
      .memWrite (dst + BitVec.ofNat 64 (off + 48)) 8, .memWrite (dst + BitVec.ofNat 64 (off + 48) + 8#64) 8,
     Effect.pc (base + 332#64),
      .memRead (src + BitVec.ofNat 64 (off + 112)) 8, .memRead (src + BitVec.ofNat 64 (off + 112) + 8#64) 8,
     Effect.pc (base + 336#64),
     Effect.pc (base + 340#64), .branch (decide (0 < k))] ++
    memcpyLoopDelta base dst src (off + 64) k

/-- Secret-independent CT effect trace of musl `memcpy(dst, src, n)` for all `0 ≤ n ≤ 2 ^ 24`
    and arbitrary `(dst, src)` alignment. -/
@[expose] public def memcpyCtDelta (base dst src : BitVec 64) (n : Nat) : List Effect :=
  let pfx0 : List Effect :=
    pcRange base 0 3 ++ [Effect.pc (base + 12#64), .branch (decide (128 < n))]
  if 128 < n then
    let r := dst.toNat % 16
    let a := 16 - r
    let iters := if n + r ≤ 144 then 0 else (n + r - 145) / 64 + 1
    let offEnd := a + 64 * iters
    let pro : List Effect :=
      [Effect.pc (base + 256#64), .memRead src 8, .memRead (src + 8#64) 8] ++
      pcRange base 65 4 ++
      [Effect.pc (base + 276#64),
        .memRead (src + BitVec.ofNat 64 a) 8, .memRead (src + BitVec.ofNat 64 a + 8#64) 8,
       Effect.pc (base + 280#64), .memWrite dst 8, .memWrite (dst + 8#64) 8,
       Effect.pc (base + 284#64),
        .memRead (src + BitVec.ofNat 64 (a + 16)) 8, .memRead (src + BitVec.ofNat 64 (a + 16) + 8#64) 8,
       Effect.pc (base + 288#64),
        .memRead (src + BitVec.ofNat 64 (a + 32)) 8, .memRead (src + BitVec.ofNat 64 (a + 32) + 8#64) 8,
       Effect.pc (base + 292#64),
        .memRead (src + BitVec.ofNat 64 (a + 48)) 8, .memRead (src + BitVec.ofNat 64 (a + 48) + 8#64) 8,
       Effect.pc (base + 296#64),
       Effect.pc (base + 300#64), .branch (decide (n + r ≤ 144))]
    let epi : List Effect :=
      [Effect.pc (base + 344#64),
        .memRead (src + BitVec.ofNat 64 (n - 64)) 8, .memRead (src + BitVec.ofNat 64 (n - 64) + 8#64) 8,
       Effect.pc (base + 348#64),
        .memWrite (dst + BitVec.ofNat 64 offEnd) 8, .memWrite (dst + BitVec.ofNat 64 offEnd + 8#64) 8,
       Effect.pc (base + 352#64),
        .memRead (src + BitVec.ofNat 64 (n - 48)) 8, .memRead (src + BitVec.ofNat 64 (n - 48) + 8#64) 8,
       Effect.pc (base + 356#64),
        .memWrite (dst + BitVec.ofNat 64 (offEnd + 16)) 8, .memWrite (dst + BitVec.ofNat 64 (offEnd + 16) + 8#64) 8,
       Effect.pc (base + 360#64),
        .memRead (src + BitVec.ofNat 64 (n - 32)) 8, .memRead (src + BitVec.ofNat 64 (n - 32) + 8#64) 8,
       Effect.pc (base + 364#64),
        .memWrite (dst + BitVec.ofNat 64 (offEnd + 32)) 8, .memWrite (dst + BitVec.ofNat 64 (offEnd + 32) + 8#64) 8,
       Effect.pc (base + 368#64),
        .memRead (src + BitVec.ofNat 64 (n - 16)) 8, .memRead (src + BitVec.ofNat 64 (n - 16) + 8#64) 8,
       Effect.pc (base + 372#64),
        .memWrite (dst + BitVec.ofNat 64 (offEnd + 48)) 8, .memWrite (dst + BitVec.ofNat 64 (offEnd + 48) + 8#64) 8,
       Effect.pc (base + 376#64),
        .memWrite (dst + BitVec.ofNat 64 (n - 64)) 8, .memWrite (dst + BitVec.ofNat 64 (n - 64) + 8#64) 8,
       Effect.pc (base + 380#64),
        .memWrite (dst + BitVec.ofNat 64 (n - 48)) 8, .memWrite (dst + BitVec.ofNat 64 (n - 48) + 8#64) 8,
       Effect.pc (base + 384#64),
        .memWrite (dst + BitVec.ofNat 64 (n - 32)) 8, .memWrite (dst + BitVec.ofNat 64 (n - 32) + 8#64) 8,
       Effect.pc (base + 388#64),
        .memWrite (dst + BitVec.ofNat 64 (n - 16)) 8, .memWrite (dst + BitVec.ofNat 64 (n - 16) + 8#64) 8,
       Effect.pc (base + 392#64)]
    pfx0 ++ pro ++ memcpyLoopDelta base dst src a iters ++ epi
  else
    let pfx1 : List Effect :=
      pfx0 ++ [Effect.pc (base + 16#64), Effect.pc (base + 20#64), .branch (decide (32 < n))]
    if 32 < n then
      let mid36_41 : List Effect :=
        [Effect.pc (base + 144#64), .memRead src 8, .memRead (src + 8#64) 8,
         Effect.pc (base + 148#64), .memRead (src + 16#64) 8, .memRead (src + 16#64 + 8#64) 8,
         Effect.pc (base + 152#64),
          .memRead (src + BitVec.ofNat 64 (n - 32)) 8, .memRead (src + BitVec.ofNat 64 (n - 32) + 8#64) 8,
         Effect.pc (base + 156#64),
          .memRead (src + BitVec.ofNat 64 (n - 16)) 8, .memRead (src + BitVec.ofNat 64 (n - 16) + 8#64) 8,
         Effect.pc (base + 160#64),
         Effect.pc (base + 164#64), .branch (decide (64 < n))]
      if 64 < n then
        let mid48_51 : List Effect :=
          [Effect.pc (base + 192#64), .memRead (src + 32#64) 8, .memRead (src + 32#64 + 8#64) 8,
           Effect.pc (base + 196#64), .memRead (src + 48#64) 8, .memRead (src + 48#64 + 8#64) 8,
           Effect.pc (base + 200#64),
           Effect.pc (base + 204#64), .branch (decide (n ≤ 96))]
        let mid52_55 : List Effect :=
          if n ≤ 96 then []
          else
            [Effect.pc (base + 208#64),
              .memRead (src + BitVec.ofNat 64 (n - 64)) 8, .memRead (src + BitVec.ofNat 64 (n - 64) + 8#64) 8,
             Effect.pc (base + 212#64),
              .memRead (src + BitVec.ofNat 64 (n - 48)) 8, .memRead (src + BitVec.ofNat 64 (n - 48) + 8#64) 8,
             Effect.pc (base + 216#64),
              .memWrite (dst + BitVec.ofNat 64 (n - 64)) 8, .memWrite (dst + BitVec.ofNat 64 (n - 64) + 8#64) 8,
             Effect.pc (base + 220#64),
              .memWrite (dst + BitVec.ofNat 64 (n - 48)) 8, .memWrite (dst + BitVec.ofNat 64 (n - 48) + 8#64) 8]
        let epi56_62 : List Effect :=
          [Effect.pc (base + 224#64), .memWrite dst 8, .memWrite (dst + 8#64) 8,
           Effect.pc (base + 228#64), .memWrite (dst + 16#64) 8, .memWrite (dst + 16#64 + 8#64) 8,
           Effect.pc (base + 232#64), .memWrite (dst + 32#64) 8, .memWrite (dst + 32#64 + 8#64) 8,
           Effect.pc (base + 236#64), .memWrite (dst + 48#64) 8, .memWrite (dst + 48#64 + 8#64) 8,
           Effect.pc (base + 240#64),
            .memWrite (dst + BitVec.ofNat 64 (n - 32)) 8, .memWrite (dst + BitVec.ofNat 64 (n - 32) + 8#64) 8,
           Effect.pc (base + 244#64),
            .memWrite (dst + BitVec.ofNat 64 (n - 16)) 8, .memWrite (dst + BitVec.ofNat 64 (n - 16) + 8#64) 8,
           Effect.pc (base + 248#64)]
        pfx1 ++ mid36_41 ++ mid48_51 ++ mid52_55 ++ epi56_62
      else
        pfx1 ++ mid36_41 ++
          [Effect.pc (base + 168#64), .memWrite dst 8, .memWrite (dst + 8#64) 8,
           Effect.pc (base + 172#64), .memWrite (dst + 16#64) 8, .memWrite (dst + 16#64 + 8#64) 8,
           Effect.pc (base + 176#64),
            .memWrite (dst + BitVec.ofNat 64 (n - 32)) 8, .memWrite (dst + BitVec.ofNat 64 (n - 32) + 8#64) 8,
           Effect.pc (base + 180#64),
            .memWrite (dst + BitVec.ofNat 64 (n - 16)) 8, .memWrite (dst + BitVec.ofNat 64 (n - 16) + 8#64) 8,
           Effect.pc (base + 184#64)]
    else if 16 ≤ n then
      pfx1 ++
        [Effect.pc (base + 24#64), Effect.pc (base + 28#64), .branch false,
         Effect.pc (base + 32#64), .memRead src 8, .memRead (src + 8#64) 8,
         Effect.pc (base + 36#64),
          .memRead (src + BitVec.ofNat 64 (n - 16)) 8, .memRead (src + BitVec.ofNat 64 (n - 16) + 8#64) 8,
         Effect.pc (base + 40#64), .memWrite dst 8, .memWrite (dst + 8#64) 8,
         Effect.pc (base + 44#64),
          .memWrite (dst + BitVec.ofNat 64 (n - 16)) 8, .memWrite (dst + BitVec.ofNat 64 (n - 16) + 8#64) 8,
         Effect.pc (base + 48#64)]
    else if 8 ≤ n then
      pfx1 ++
        [Effect.pc (base + 24#64), Effect.pc (base + 28#64), .branch true,
         Effect.pc (base + 52#64), .branch false,
         Effect.pc (base + 56#64), .memRead src 8,
         Effect.pc (base + 60#64), .memRead (src + BitVec.ofNat 64 (n - 8)) 8,
         Effect.pc (base + 64#64), .memWrite dst 8,
         Effect.pc (base + 68#64), .memWrite (dst + BitVec.ofNat 64 (n - 8)) 8,
         Effect.pc (base + 72#64)]
    else if 4 ≤ n then
      pfx1 ++
        [Effect.pc (base + 24#64), Effect.pc (base + 28#64), .branch true,
         Effect.pc (base + 52#64), .branch true,
         Effect.pc (base + 80#64), .branch false,
         Effect.pc (base + 84#64), .memRead src 4,
         Effect.pc (base + 88#64), .memRead (src + BitVec.ofNat 64 (n - 4)) 4,
         Effect.pc (base + 92#64), .memWrite dst 4,
         Effect.pc (base + 96#64), .memWrite (dst + BitVec.ofNat 64 (n - 4)) 4,
         Effect.pc (base + 100#64)]
    else if 1 ≤ n then
      pfx1 ++
        [Effect.pc (base + 24#64), Effect.pc (base + 28#64), .branch true,
         Effect.pc (base + 52#64), .branch true,
         Effect.pc (base + 80#64), .branch true,
         Effect.pc (base + 104#64), .branch false,
         Effect.pc (base + 108#64),
         Effect.pc (base + 112#64), .memRead src 1,
         Effect.pc (base + 116#64), .memRead (src + BitVec.ofNat 64 (n - 1)) 1,
         Effect.pc (base + 120#64), .memRead (src + BitVec.ofNat 64 (n / 2)) 1,
         Effect.pc (base + 124#64), .memWrite dst 1,
         Effect.pc (base + 128#64), .memWrite (dst + BitVec.ofNat 64 (n / 2)) 1,
         Effect.pc (base + 132#64), .memWrite (dst + BitVec.ofNat 64 (n - 1)) 1,
         Effect.pc (base + 136#64)]
    else
      pfx1 ++
        [Effect.pc (base + 24#64), Effect.pc (base + 28#64), .branch true,
         Effect.pc (base + 52#64), .branch true,
         Effect.pc (base + 80#64), .branch true,
         Effect.pc (base + 104#64), .branch true,
         Effect.pc (base + 136#64)]

public theorem memcpyCtDelta_aligned (base dst src : BitVec 64) (n : Nat) :
    IsPcAligned (memcpyCtDelta base dst src n) := by
  unfold memcpyCtDelta
  have hpfx0 : IsPcAligned (pcRange base 0 3 ++
      [Effect.pc (base + 12#64), .branch (decide (128 < n))]) :=
    isPcAligned_append (isPcAligned_pcRange _ _ _) (isPcAligned_pc _ _)
  split
  · exact isPcAligned_append (isPcAligned_append (isPcAligned_append hpfx0 (isPcAligned_pc _ _))
      (by cases (if n + dst.toNat % 16 ≤ 144 then 0 else (n + dst.toNat % 16 - 145) / 64 + 1) <;>
        simp [memcpyLoopDelta, IsPcAligned])) (isPcAligned_pc _ _)
  · have hpfx1 : IsPcAligned ((pcRange base 0 3 ++
        [Effect.pc (base + 12#64), .branch (decide (128 < n))]) ++
        [Effect.pc (base + 16#64), Effect.pc (base + 20#64), .branch (decide (32 < n))]) :=
      isPcAligned_append hpfx0 (isPcAligned_pc _ _)
    split
    · split
      · exact isPcAligned_append
          (isPcAligned_append (isPcAligned_append (isPcAligned_append hpfx1 (isPcAligned_pc _ _))
            (isPcAligned_pc _ _)) (by split <;> trivial)) (isPcAligned_pc _ _)
      · exact isPcAligned_append (isPcAligned_append hpfx1 (isPcAligned_pc _ _)) (isPcAligned_pc _ _)
    · split
      · exact isPcAligned_append hpfx1 (isPcAligned_pc _ _)
      · split
        · exact isPcAligned_append hpfx1 (isPcAligned_pc _ _)
        · split
          · exact isPcAligned_append hpfx1 (isPcAligned_pc _ _)
          · split
            · exact isPcAligned_append hpfx1 (isPcAligned_pc _ _)
            · exact isPcAligned_append hpfx1 (isPcAligned_pc _ _)

/-! ## Trace Soundness (`noSvcEffects` & PC-In-Table Properties) -/

private theorem noSvc_memcpyLoopDelta (base dst src : BitVec 64) :
    ∀ (off k : Nat), noSvcEffects (memcpyLoopDelta base dst src off k)
  | _, 0 => noSvcEffects_nil
  | off, k + 1 => by
    unfold memcpyLoopDelta
    refine noSvcEffects_append ?_ (noSvc_memcpyLoopDelta base dst src (off + 64) k)
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

public theorem memcpyCtDelta_noSvc (base dst src : BitVec 64) (n : Nat) :
    noSvcEffects (memcpyCtDelta base dst src n) := by
  unfold memcpyCtDelta
  have hpfx0 : noSvcEffects (pcRange base 0 3 ++ [Effect.pc (base + 12#64), .branch (decide (128 < n))]) :=
    noSvcEffects_append (noSvcEffects_pcRange _ _ _)
      (noSvcEffects_cons rfl (noSvcEffects_cons rfl noSvcEffects_nil))
  split
  · refine noSvcEffects_append (noSvcEffects_append (noSvcEffects_append hpfx0 ?_)
      (noSvc_memcpyLoopDelta base dst src _ _)) ?_
    · refine noSvcEffects_append (noSvcEffects_append ?_ (noSvcEffects_pcRange _ _ _)) ?_
      · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> rfl
      · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have hpfx1 : noSvcEffects ((pcRange base 0 3 ++ [Effect.pc (base + 12#64), .branch (decide (128 < n))]) ++
        [Effect.pc (base + 16#64), Effect.pc (base + 20#64), .branch (decide (32 < n))]) :=
      noSvcEffects_append hpfx0 (noSvcEffects_cons rfl (noSvcEffects_cons rfl (noSvcEffects_cons rfl noSvcEffects_nil)))
    split
    · have hmid : noSvcEffects
          [Effect.pc (base + 144#64), .memRead src 8, .memRead (src + 8#64) 8,
           Effect.pc (base + 148#64), .memRead (src + 16#64) 8, .memRead (src + 16#64 + 8#64) 8,
           Effect.pc (base + 152#64),
            .memRead (src + BitVec.ofNat 64 (n - 32)) 8, .memRead (src + BitVec.ofNat 64 (n - 32) + 8#64) 8,
           Effect.pc (base + 156#64),
            .memRead (src + BitVec.ofNat 64 (n - 16)) 8, .memRead (src + BitVec.ofNat 64 (n - 16) + 8#64) 8,
           Effect.pc (base + 160#64),
           Effect.pc (base + 164#64), .branch (decide (64 < n))] := by
        intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      split
      · refine noSvcEffects_append (noSvcEffects_append (noSvcEffects_append
            (noSvcEffects_append hpfx1 hmid) ?_) ?_) ?_
        · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · split
          · exact noSvcEffects_nil
          · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · refine noSvcEffects_append (noSvcEffects_append hpfx1 hmid) ?_
        intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · split
      · refine noSvcEffects_append hpfx1 (by repeat (first | exact noSvcEffects_nil | refine noSvcEffects_cons rfl ?_))
      · split
        · refine noSvcEffects_append hpfx1 (by repeat (first | exact noSvcEffects_nil | refine noSvcEffects_cons rfl ?_))
        · split
          · refine noSvcEffects_append hpfx1 (by repeat (first | exact noSvcEffects_nil | refine noSvcEffects_cons rfl ?_))
          · split
            · refine noSvcEffects_append hpfx1 (by repeat (first | exact noSvcEffects_nil | refine noSvcEffects_cons rfl ?_))
            · refine noSvcEffects_append hpfx1 (by repeat (first | exact noSvcEffects_nil | refine noSvcEffects_cons rfl ?_))

private theorem memcpyLoopDelta_pc_in_table (base dst src : BitVec 64) :
    ∀ (off k : Nat) (p : BitVec 64),
      Effect.pc p ∈ memcpyLoopDelta base dst src off k →
      ∃ i, i < 99 ∧ p = base + BitVec.ofNat 64 (4 * i)
  | _, 0, _, hp => by cases hp
  | off, k + 1, p, hp => by
    unfold memcpyLoopDelta at hp
    rcases List.mem_append.mp hp with h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨76, by omega, rfl⟩
      · exact ⟨77, by omega, rfl⟩
      · exact ⟨78, by omega, rfl⟩
      · exact ⟨79, by omega, rfl⟩
      · exact ⟨80, by omega, rfl⟩
      · exact ⟨81, by omega, rfl⟩
      · exact ⟨82, by omega, rfl⟩
      · exact ⟨83, by omega, rfl⟩
      · exact ⟨84, by omega, rfl⟩
      · exact ⟨85, by omega, rfl⟩
    · exact memcpyLoopDelta_pc_in_table base dst src (off + 64) k p h2

private theorem memcpy_pfx0_pc_in (base : BitVec 64) (b1 : Bool) (p : BitVec 64)
    (hp : Effect.pc p ∈ pcRange base 0 3 ++ [Effect.pc (base + 12#64), .branch b1]) :
    ∃ i, i < 4 ∧ p = base + BitVec.ofNat 64 (4 * i) := by
  rcases List.mem_append.mp hp with h1 | h2
  · obtain ⟨i, _, hi, heq⟩ := pcRange_pc_mem base 0 3 p h1
    exact ⟨i, by omega, heq⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, AsmCore.Effect.pc.injEq, reduceCtorEq] at h2
    exact ⟨3, by omega, h2⟩

private theorem memcpy_pfx1_pc_in (base : BitVec 64) (b1 b2 : Bool) (p : BitVec 64)
    (hp : Effect.pc p ∈ (pcRange base 0 3 ++ [Effect.pc (base + 12#64), .branch b1]) ++
        [Effect.pc (base + 16#64), Effect.pc (base + 20#64), .branch b2]) :
    ∃ i, i < 6 ∧ p = base + BitVec.ofNat 64 (4 * i) := by
  rcases List.mem_append.mp hp with h1 | h2
  · obtain ⟨i, hi, heq⟩ := memcpy_pfx0_pc_in base b1 p h1
    exact ⟨i, by omega, heq⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, AsmCore.Effect.pc.injEq, reduceCtorEq] at h2
    rcases h2 with rfl | rfl
    · exact ⟨4, by omega, rfl⟩
    · exact ⟨5, by omega, rfl⟩

public theorem memcpyCtDelta_le32_pc_in_le32_table (base dst src : BitVec 64)
    {n : Nat} (hle : n ≤ 32) :
    ∀ p, Effect.pc p ∈ memcpyCtDelta base dst src n →
      ∃ i, i < 35 ∧ p = base + BitVec.ofNat 64 (4 * i) := by
  intro p hp
  unfold memcpyCtDelta at hp
  have h128 : ¬(128 < n) := by omega
  have h32 : ¬(32 < n) := by omega
  simp only [h128, h32, ↓reduceIte] at hp
  split at hp
  · rcases List.mem_append.mp hp with h1 | h2
    · obtain ⟨i, hi, heq⟩ := memcpy_pfx1_pc_in base _ _ p h1; exact ⟨i, by omega, heq⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h2
      rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨6, by omega, rfl⟩
      · exact ⟨7, by omega, rfl⟩
      · exact ⟨8, by omega, rfl⟩
      · exact ⟨9, by omega, rfl⟩
      · exact ⟨10, by omega, rfl⟩
      · exact ⟨11, by omega, rfl⟩
      · exact ⟨12, by omega, rfl⟩
  · split at hp
    · rcases List.mem_append.mp hp with h1 | h2
      · obtain ⟨i, hi, heq⟩ := memcpy_pfx1_pc_in base _ _ p h1; exact ⟨i, by omega, heq⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h2
        rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨6, by omega, rfl⟩
        · exact ⟨7, by omega, rfl⟩
        · exact ⟨13, by omega, rfl⟩
        · exact ⟨14, by omega, rfl⟩
        · exact ⟨15, by omega, rfl⟩
        · exact ⟨16, by omega, rfl⟩
        · exact ⟨17, by omega, rfl⟩
        · exact ⟨18, by omega, rfl⟩
    · split at hp
      · rcases List.mem_append.mp hp with h1 | h2
        · obtain ⟨i, hi, heq⟩ := memcpy_pfx1_pc_in base _ _ p h1; exact ⟨i, by omega, heq⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h2
          rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨6, by omega, rfl⟩
          · exact ⟨7, by omega, rfl⟩
          · exact ⟨13, by omega, rfl⟩
          · exact ⟨20, by omega, rfl⟩
          · exact ⟨21, by omega, rfl⟩
          · exact ⟨22, by omega, rfl⟩
          · exact ⟨23, by omega, rfl⟩
          · exact ⟨24, by omega, rfl⟩
          · exact ⟨25, by omega, rfl⟩
      · split at hp
        · rcases List.mem_append.mp hp with h1 | h2
          · obtain ⟨i, hi, heq⟩ := memcpy_pfx1_pc_in base _ _ p h1; exact ⟨i, by omega, heq⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h2
            rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨6, by omega, rfl⟩
            · exact ⟨7, by omega, rfl⟩
            · exact ⟨13, by omega, rfl⟩
            · exact ⟨20, by omega, rfl⟩
            · exact ⟨26, by omega, rfl⟩
            · exact ⟨27, by omega, rfl⟩
            · exact ⟨28, by omega, rfl⟩
            · exact ⟨29, by omega, rfl⟩
            · exact ⟨30, by omega, rfl⟩
            · exact ⟨31, by omega, rfl⟩
            · exact ⟨32, by omega, rfl⟩
            · exact ⟨33, by omega, rfl⟩
            · exact ⟨34, by omega, rfl⟩
        · rcases List.mem_append.mp hp with h1 | h2
          · obtain ⟨i, hi, heq⟩ := memcpy_pfx1_pc_in base _ _ p h1; exact ⟨i, by omega, heq⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h2
            rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨6, by omega, rfl⟩
            · exact ⟨7, by omega, rfl⟩
            · exact ⟨13, by omega, rfl⟩
            · exact ⟨20, by omega, rfl⟩
            · exact ⟨26, by omega, rfl⟩
            · exact ⟨34, by omega, rfl⟩

public theorem memcpyCtDelta_le128_pc_in_small_table (base dst src : BitVec 64)
    {n : Nat} (hle : n ≤ 128) :
    ∀ p, Effect.pc p ∈ memcpyCtDelta base dst src n →
      ∃ i, i < 64 ∧ p = base + BitVec.ofNat 64 (4 * i) := by
  intro p hp
  by_cases h32 : 32 < n
  · unfold memcpyCtDelta at hp
    have h128 : ¬(128 < n) := by omega
    simp only [h128, h32, ↓reduceIte] at hp
    have hmid : ∀ q, Effect.pc q ∈
        [Effect.pc (base + 144#64), .memRead src 8, .memRead (src + 8#64) 8,
         Effect.pc (base + 148#64), .memRead (src + 16#64) 8, .memRead (src + 16#64 + 8#64) 8,
         Effect.pc (base + 152#64),
          .memRead (src + BitVec.ofNat 64 (n - 32)) 8, .memRead (src + BitVec.ofNat 64 (n - 32) + 8#64) 8,
         Effect.pc (base + 156#64),
          .memRead (src + BitVec.ofNat 64 (n - 16)) 8, .memRead (src + BitVec.ofNat 64 (n - 16) + 8#64) 8,
         Effect.pc (base + 160#64),
         Effect.pc (base + 164#64), .branch (decide (64 < n))] →
        ∃ i, i < 64 ∧ q = base + BitVec.ofNat 64 (4 * i) := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨36, by omega, rfl⟩
      · exact ⟨37, by omega, rfl⟩
      · exact ⟨38, by omega, rfl⟩
      · exact ⟨39, by omega, rfl⟩
      · exact ⟨40, by omega, rfl⟩
      · exact ⟨41, by omega, rfl⟩
    split at hp
    · rcases List.mem_append.mp hp with h1234 | h5
      · rcases List.mem_append.mp h1234 with h123 | h4
        · rcases List.mem_append.mp h123 with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · obtain ⟨i, hi, heq⟩ := memcpy_pfx1_pc_in base _ _ p h1; exact ⟨i, by omega, heq⟩
            · exact hmid p h2
          · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h3
            rcases h3 with rfl | rfl | rfl | rfl
            · exact ⟨48, by omega, rfl⟩
            · exact ⟨49, by omega, rfl⟩
            · exact ⟨50, by omega, rfl⟩
            · exact ⟨51, by omega, rfl⟩
        · split at h4
          · cases h4
          · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h4
            rcases h4 with rfl | rfl | rfl | rfl
            · exact ⟨52, by omega, rfl⟩
            · exact ⟨53, by omega, rfl⟩
            · exact ⟨54, by omega, rfl⟩
            · exact ⟨55, by omega, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h5
        rcases h5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨56, by omega, rfl⟩
        · exact ⟨57, by omega, rfl⟩
        · exact ⟨58, by omega, rfl⟩
        · exact ⟨59, by omega, rfl⟩
        · exact ⟨60, by omega, rfl⟩
        · exact ⟨61, by omega, rfl⟩
        · exact ⟨62, by omega, rfl⟩
    · rcases List.mem_append.mp hp with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · obtain ⟨i, hi, heq⟩ := memcpy_pfx1_pc_in base _ _ p h1; exact ⟨i, by omega, heq⟩
        · exact hmid p h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h3
        rcases h3 with rfl | rfl | rfl | rfl | rfl
        · exact ⟨42, by omega, rfl⟩
        · exact ⟨43, by omega, rfl⟩
        · exact ⟨44, by omega, rfl⟩
        · exact ⟨45, by omega, rfl⟩
        · exact ⟨46, by omega, rfl⟩
  · obtain ⟨i, hi, heq⟩ := memcpyCtDelta_le32_pc_in_le32_table base dst src (by omega) p hp
    exact ⟨i, by omega, heq⟩

public theorem memcpyCtDelta_pc_in_table (base dst src : BitVec 64) (n : Nat) :
    ∀ p, Effect.pc p ∈ memcpyCtDelta base dst src n →
      ∃ i, i < 99 ∧ p = base + BitVec.ofNat 64 (4 * i) := by
  intro p hp
  by_cases h128 : 128 < n
  · unfold memcpyCtDelta at hp
    simp only [h128, ↓reduceIte] at hp
    rcases List.mem_append.mp hp with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · obtain ⟨i, hi, heq⟩ := memcpy_pfx0_pc_in base _ p h1; exact ⟨i, by omega, heq⟩
        · rcases List.mem_append.mp h2 with h2a | h2b
          · rcases List.mem_append.mp h2a with h2a1 | h2a2
            · simp only [List.mem_cons, List.not_mem_nil, or_false, AsmCore.Effect.pc.injEq, reduceCtorEq] at h2a1
              exact ⟨64, by omega, h2a1⟩
            · obtain ⟨i, _, hi, heq⟩ := pcRange_pc_mem base 65 4 p h2a2
              exact ⟨i, by omega, heq⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h2b
            rcases h2b with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨69, by omega, rfl⟩
            · exact ⟨70, by omega, rfl⟩
            · exact ⟨71, by omega, rfl⟩
            · exact ⟨72, by omega, rfl⟩
            · exact ⟨73, by omega, rfl⟩
            · exact ⟨74, by omega, rfl⟩
            · exact ⟨75, by omega, rfl⟩
      · exact memcpyLoopDelta_pc_in_table base dst src _ _ p h3
    · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h4
      rcases h4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨86, by omega, rfl⟩
      · exact ⟨87, by omega, rfl⟩
      · exact ⟨88, by omega, rfl⟩
      · exact ⟨89, by omega, rfl⟩
      · exact ⟨90, by omega, rfl⟩
      · exact ⟨91, by omega, rfl⟩
      · exact ⟨92, by omega, rfl⟩
      · exact ⟨93, by omega, rfl⟩
      · exact ⟨94, by omega, rfl⟩
      · exact ⟨95, by omega, rfl⟩
      · exact ⟨96, by omega, rfl⟩
      · exact ⟨97, by omega, rfl⟩
      · exact ⟨98, by omega, rfl⟩
  · obtain ⟨i, hi, heq⟩ := memcpyCtDelta_le128_pc_in_small_table base dst src (by omega) p hp
    exact ⟨i, by omega, heq⟩

public theorem memcpyCtDelta_pc_bounds {base : BitVec 64}
    (hnoWrap : base.toNat + 396 ≤ 2 ^ 64) (dst src : BitVec 64) (n : Nat) :
    ∀ p, Effect.pc p ∈ memcpyCtDelta base dst src n →
      base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + 396 :=
  pc_bounds_of_in_table (count := 99) (by omega) (memcpyCtDelta_pc_in_table base dst src n)

public theorem memcpyCtDelta_ne_of_outside {base target : BitVec 64}
    (hnoWrap : base.toNat + 396 ≤ 2 ^ 64) (dst src : BitVec 64) (n : Nat)
    (hout : target.toNat < base.toNat ∨ base.toNat + 396 ≤ target.toNat) :
    Effect.pc target ∉ memcpyCtDelta base dst src n :=
  pc_ne_of_outside_table (count := 99) (by omega) (memcpyCtDelta_pc_in_table base dst src n) hout

end VerifiedLibraries.Musl.Ct
