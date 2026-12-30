/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Ct.Defs

/-!
# Deterministic CT Effect Trace Deltas for Zig/Musl `memmove` (`VerifiedLibraries.Musl.Proofs.Ct.MemmoveDelta`)

Position-independent deterministic `List Effect` trace deltas for Zig 0.17.1 `compiler_rt` AArch64
`memmove` (`memmoveWords`, 95 words = 380 B) parameterized over arbitrary `(base dstPtr srcPtr sp : BitVec 64)`:
- `memmoveBackLoopDelta` (backward 16-byte SIMD loop, words `64..67`)
- `memmoveFwdLoopDelta` (forward 16-byte SIMD loop, words `84..88`)
- `memmoveCtDelta` (all `0 ≤ n ≤ 2 ^ 24`)
- Alignment (`IsPcAligned`), zero-syscall (`noSvcEffects`), table-membership (`∃ i < 95`),
  small-table (`n ≤ 63 → ∃ i < 49`), and PC-range bounds lemmas.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Ct

open Arm64 Arm64.Process AtomSep AtomSep.Effects

/-- 16-byte/iteration backward SIMD loop trace (words `64..67`, offsets `0x100..0x10c`) for `memmove`. -/
@[expose] public def memmoveBackLoopDelta (base curDst curSrc : BitVec 64) : Nat → List Effect
  | 0 => []
  | k + 1 =>
    [Effect.pc (base + 0x100#64), Effect.memRead curSrc 16,
     Effect.pc (base + 0x104#64),
     Effect.pc (base + 0x108#64), Effect.memWrite curDst 16,
     Effect.pc (base + 0x10c#64), Effect.branch (decide (k ≠ 0))] ++
    memmoveBackLoopDelta base (curDst - 0x10#64) (curSrc - 0x10#64) k

/-- 16-byte/iteration forward SIMD loop trace (words `84..88`, offsets `0x150..0x160`) for `memmove`. -/
@[expose] public def memmoveFwdLoopDelta (base dstPtr srcPtr : BitVec 64) (off : Nat) : Nat → List Effect
  | 0 => []
  | k + 1 =>
    [Effect.pc (base + 0x150#64), Effect.memRead (srcPtr + BitVec.ofNat 64 off) 16,
     Effect.pc (base + 0x154#64),
     Effect.pc (base + 0x158#64), Effect.memWrite (dstPtr + BitVec.ofNat 64 off) 16,
     Effect.pc (base + 0x15c#64),
     Effect.pc (base + 0x160#64), Effect.branch (decide (k ≠ 0))] ++
    memmoveFwdLoopDelta base dstPtr srcPtr (off + 16) k

/-- Exact secret-independent CT trace of Zig/musl `memmove(dstPtr, srcPtr, n)` for all `0 ≤ n ≤ 2 ^ 24`. -/
@[expose] public def memmoveCtDelta (base dstPtr srcPtr sp : BitVec 64) (n : Nat) : List Effect :=
  if 16 ≤ n then
    let sp' := sp - 0x90#64
    let pro :=
      [Effect.pc base,
       Effect.pc (base + 4#64), Effect.branch true,
       Effect.pc (base + 0x38#64),
       Effect.pc (base + 0x3c#64), Effect.memWrite (sp' + 0x80#64) 8, Effect.memWrite (sp' + 0x88#64) 8,
       Effect.pc (base + 0x40#64),
       Effect.pc (base + 0x44#64)]
    if 64 ≤ n then
      if dstPtr.toNat ≤ srcPtr.toNat then
        let off0 := 16 - srcPtr.toNat % 16
        let cnt := (n - off0) / 16
        pro ++
        [Effect.pc (base + 0x48#64), Effect.branch true,
         Effect.pc (base + 0xc4#64),
         Effect.pc (base + 0xc8#64), Effect.branch true,
         Effect.pc (base + 0x12c#64),
         Effect.pc (base + 0x130#64),
         Effect.pc (base + 0x134#64),
         Effect.pc (base + 0x138#64),
         Effect.pc (base + 0x13c#64), Effect.memRead srcPtr 16,
         Effect.pc (base + 0x140#64), Effect.memRead (srcPtr + BitVec.ofNat 64 (n - 16)) 16,
         Effect.pc (base + 0x144#64),
         Effect.pc (base + 0x148#64),
         Effect.pc (base + 0x14c#64), Effect.memWrite (sp' + 0x60#64) 16, Effect.memWrite (sp' + 0x70#64) 16] ++
        memmoveFwdLoopDelta base dstPtr srcPtr off0 cnt ++
        [Effect.pc (base + 0x164#64), Effect.memRead (sp' + 0x60#64) 16, Effect.memRead (sp' + 0x70#64) 16,
         Effect.pc (base + 0x168#64), Effect.memWrite (dstPtr + BitVec.ofNat 64 (n - 16)) 16,
         Effect.pc (base + 0x16c#64), Effect.memWrite dstPtr 16,
         Effect.pc (base + 0x170#64), Effect.memRead (sp' + 0x80#64) 8, Effect.memRead (sp' + 0x88#64) 8,
         Effect.pc (base + 0x174#64),
         Effect.pc (base + 0x178#64)]
      else
        let remEnd := (dstPtr + BitVec.ofNat 64 n).toNat % 16
        let m := n - remEnd
        let cnt := m / 16
        pro ++
        [Effect.pc (base + 0x48#64), Effect.branch true,
         Effect.pc (base + 0xc4#64),
         Effect.pc (base + 0xc8#64), Effect.branch false,
         Effect.pc (base + 0xcc#64),
         Effect.pc (base + 0xd0#64),
         Effect.pc (base + 0xd4#64), Effect.memRead srcPtr 16,
         Effect.pc (base + 0xd8#64),
         Effect.pc (base + 0xdc#64), Effect.memRead (srcPtr + BitVec.ofNat 64 (n - 16)) 16,
         Effect.pc (base + 0xe0#64),
         Effect.pc (base + 0xe4#64), Effect.memWrite (sp' + 0x50#64) 16,
         Effect.pc (base + 0xe8#64),
         Effect.pc (base + 0xec#64), Effect.memWrite (sp' + 0x40#64) 16,
         Effect.pc (base + 0xf0#64), Effect.branch false,
         Effect.pc (base + 0xf4#64),
         Effect.pc (base + 0xf8#64),
         Effect.pc (base + 0xfc#64)] ++
        memmoveBackLoopDelta base (dstPtr + BitVec.ofNat 64 (m - 16)) (srcPtr + BitVec.ofNat 64 (m - 16)) cnt ++
        [Effect.pc (base + 0x110#64), Effect.memRead (sp' + 0x50#64) 16,
         Effect.pc (base + 0x114#64), Effect.memRead (sp' + 0x40#64) 16,
         Effect.pc (base + 0x118#64), Effect.memWrite dstPtr 16,
         Effect.pc (base + 0x11c#64), Effect.memWrite (dstPtr + BitVec.ofNat 64 (n - 16)) 16,
         Effect.pc (base + 0x120#64), Effect.memRead (sp' + 0x80#64) 8, Effect.memRead (sp' + 0x88#64) 8,
         Effect.pc (base + 0x124#64),
         Effect.pc (base + 0x128#64)]
    else
      let mid16 := if 32 ≤ n then 16 else 0
      let end16 := (n - 16) - mid16
      pro ++
      [Effect.pc (base + 0x48#64), Effect.branch false,
       Effect.pc (base + 0x4c#64),
       Effect.pc (base + 0x50#64),
       Effect.pc (base + 0x54#64), Effect.memRead srcPtr 16,
       Effect.pc (base + 0x58#64), Effect.memRead (srcPtr + BitVec.ofNat 64 (n - 16)) 16,
       Effect.pc (base + 0x5c#64),
       Effect.pc (base + 0x60#64),
       Effect.pc (base + 0x64#64), Effect.memRead (srcPtr + BitVec.ofNat 64 mid16) 16,
       Effect.pc (base + 0x68#64), Effect.memRead (srcPtr + BitVec.ofNat 64 end16) 16,
       Effect.pc (base + 0x6c#64), Effect.memWrite dstPtr 16,
       Effect.pc (base + 0x70#64), Effect.memWrite (dstPtr + BitVec.ofNat 64 mid16) 16,
       Effect.pc (base + 0x74#64), Effect.memWrite sp' 16, Effect.memWrite (sp' + 0x10#64) 16,
       Effect.pc (base + 0x78#64), Effect.memWrite (dstPtr + BitVec.ofNat 64 end16) 16,
       Effect.pc (base + 0x7c#64), Effect.memWrite (sp' + 0x20#64) 16, Effect.memWrite (sp' + 0x30#64) 16,
       Effect.pc (base + 0x80#64), Effect.memWrite (dstPtr + BitVec.ofNat 64 (n - 16)) 16,
       Effect.pc (base + 0x84#64), Effect.memRead (sp' + 0x80#64) 8, Effect.memRead (sp' + 0x88#64) 8,
       Effect.pc (base + 0x88#64),
       Effect.pc (base + 0x8c#64)]
  else if 4 ≤ n then
    let mid4 := if 8 ≤ n then 4 else 0
    let end4 := (n - 4) - mid4
    [Effect.pc base,
     Effect.pc (base + 4#64), Effect.branch false,
     Effect.pc (base + 8#64),
     Effect.pc (base + 12#64), Effect.branch true,
     Effect.pc (base + 0x90#64),
     Effect.pc (base + 0x94#64),
     Effect.pc (base + 0x98#64), Effect.memRead srcPtr 4,
     Effect.pc (base + 0x9c#64), Effect.memRead (srcPtr + BitVec.ofNat 64 (n - 4)) 4,
     Effect.pc (base + 0xa0#64),
     Effect.pc (base + 0xa4#64),
     Effect.pc (base + 0xa8#64), Effect.memRead (srcPtr + BitVec.ofNat 64 mid4) 4,
     Effect.pc (base + 0xac#64), Effect.memRead (srcPtr + BitVec.ofNat 64 end4) 4,
     Effect.pc (base + 0xb0#64), Effect.memWrite dstPtr 4,
     Effect.pc (base + 0xb4#64), Effect.memWrite (dstPtr + BitVec.ofNat 64 mid4) 4,
     Effect.pc (base + 0xb8#64), Effect.memWrite (dstPtr + BitVec.ofNat 64 end4) 4,
     Effect.pc (base + 0xbc#64), Effect.memWrite (dstPtr + BitVec.ofNat 64 (n - 4)) 4,
     Effect.pc (base + 0xc0#64)]
  else if 1 ≤ n then
    [Effect.pc base,
     Effect.pc (base + 4#64), Effect.branch false,
     Effect.pc (base + 8#64),
     Effect.pc (base + 12#64), Effect.branch false,
     Effect.pc (base + 16#64), Effect.branch false,
     Effect.pc (base + 20#64),
     Effect.pc (base + 24#64), Effect.memRead srcPtr 1,
     Effect.pc (base + 28#64),
     Effect.pc (base + 32#64), Effect.memRead (srcPtr + BitVec.ofNat 64 (n - 1)) 1,
     Effect.pc (base + 36#64), Effect.memRead (srcPtr + BitVec.ofNat 64 (n / 2)) 1,
     Effect.pc (base + 40#64), Effect.memWrite dstPtr 1,
     Effect.pc (base + 44#64), Effect.memWrite (dstPtr + BitVec.ofNat 64 (n / 2)) 1,
     Effect.pc (base + 48#64), Effect.memWrite (dstPtr + BitVec.ofNat 64 (n - 1)) 1,
     Effect.pc (base + 52#64)]
  else
    [Effect.pc base,
     Effect.pc (base + 4#64), Effect.branch false,
     Effect.pc (base + 8#64),
     Effect.pc (base + 12#64), Effect.branch false,
     Effect.pc (base + 16#64), Effect.branch true,
     Effect.pc (base + 0xc0#64)]

public theorem memmoveCtDelta_aligned (base dstPtr srcPtr sp : BitVec 64) (n : Nat) :
    IsPcAligned (memmoveCtDelta base dstPtr srcPtr sp n) := by
  unfold memmoveCtDelta
  repeat (first | split | exact isPcAligned_pc _ _)

/-! ## Trace Soundness (`noSvcEffects` & PC-In-Table Properties) -/

private theorem noSvc_memmoveBackLoopDelta (base : BitVec 64) :
    ∀ (curDst curSrc : BitVec 64) (k : Nat), noSvcEffects (memmoveBackLoopDelta base curDst curSrc k)
  | _, _, 0 => noSvcEffects_nil
  | curDst, curSrc, k + 1 => by
    unfold memmoveBackLoopDelta
    refine noSvcEffects_append ?_ (noSvc_memmoveBackLoopDelta base (curDst - 0x10#64) (curSrc - 0x10#64) k)
    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem noSvc_memmoveFwdLoopDelta (base dstPtr srcPtr : BitVec 64) :
    ∀ (off k : Nat), noSvcEffects (memmoveFwdLoopDelta base dstPtr srcPtr off k)
  | _, 0 => noSvcEffects_nil
  | off, k + 1 => by
    unfold memmoveFwdLoopDelta
    refine noSvcEffects_append ?_ (noSvc_memmoveFwdLoopDelta base dstPtr srcPtr (off + 16) k)
    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

public theorem memmoveCtDelta_noSvc (base dstPtr srcPtr sp : BitVec 64) (n : Nat) :
    noSvcEffects (memmoveCtDelta base dstPtr srcPtr sp n) := by
  unfold memmoveCtDelta
  split
  · have hpro : noSvcEffects
        [Effect.pc base,
         Effect.pc (base + 4#64), Effect.branch true,
         Effect.pc (base + 0x38#64),
         Effect.pc (base + 0x3c#64), Effect.memWrite (sp - 0x90#64 + 0x80#64) 8,
         Effect.memWrite (sp - 0x90#64 + 0x88#64) 8,
         Effect.pc (base + 0x40#64),
         Effect.pc (base + 0x44#64)] := by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    split
    · split
      · refine noSvcEffects_append (noSvcEffects_append (noSvcEffects_append hpro ?_)
            (noSvc_memmoveFwdLoopDelta base dstPtr srcPtr _ _)) ?_
        · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · refine noSvcEffects_append (noSvcEffects_append (noSvcEffects_append hpro ?_)
            (noSvc_memmoveBackLoopDelta base _ _ _)) ?_
        · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · refine noSvcEffects_append hpro ?_
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> rfl
  · split
    · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · split
      · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem memmoveBackLoopDelta_pc_in_table (base : BitVec 64) :
    ∀ (curDst curSrc : BitVec 64) (k : Nat) (p : BitVec 64),
      Effect.pc p ∈ memmoveBackLoopDelta base curDst curSrc k →
      ∃ i, i < 95 ∧ p = base + BitVec.ofNat 64 (4 * i)
  | _, _, 0, _, hp => by cases hp
  | curDst, curSrc, k + 1, p, hp => by
    unfold memmoveBackLoopDelta at hp
    rcases List.mem_append.mp hp with h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h1
      rcases h1 with rfl | rfl | rfl | rfl
      · exact ⟨64, by omega, rfl⟩
      · exact ⟨65, by omega, rfl⟩
      · exact ⟨66, by omega, rfl⟩
      · exact ⟨67, by omega, rfl⟩
    · exact memmoveBackLoopDelta_pc_in_table base (curDst - 0x10#64) (curSrc - 0x10#64) k p h2

private theorem memmoveFwdLoopDelta_pc_in_table (base dstPtr srcPtr : BitVec 64) :
    ∀ (off k : Nat) (p : BitVec 64),
      Effect.pc p ∈ memmoveFwdLoopDelta base dstPtr srcPtr off k →
      ∃ i, i < 95 ∧ p = base + BitVec.ofNat 64 (4 * i)
  | _, 0, _, hp => by cases hp
  | off, k + 1, p, hp => by
    unfold memmoveFwdLoopDelta at hp
    rcases List.mem_append.mp hp with h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl
      · exact ⟨84, by omega, rfl⟩
      · exact ⟨85, by omega, rfl⟩
      · exact ⟨86, by omega, rfl⟩
      · exact ⟨87, by omega, rfl⟩
      · exact ⟨88, by omega, rfl⟩
    · exact memmoveFwdLoopDelta_pc_in_table base dstPtr srcPtr (off + 16) k p h2

private theorem memmove_pro_pc_in (base sp' : BitVec 64) (p : BitVec 64)
    (hp : Effect.pc p ∈
      [Effect.pc base,
       Effect.pc (base + 4#64), Effect.branch true,
       Effect.pc (base + 0x38#64),
       Effect.pc (base + 0x3c#64), Effect.memWrite (sp' + 0x80#64) 8, Effect.memWrite (sp' + 0x88#64) 8,
       Effect.pc (base + 0x40#64),
       Effect.pc (base + 0x44#64)]) :
    ∃ i, i < 49 ∧ p = base + BitVec.ofNat 64 (4 * i) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by omega, by bv_omega⟩
  · exact ⟨1, by omega, rfl⟩
  · exact ⟨14, by omega, rfl⟩
  · exact ⟨15, by omega, rfl⟩
  · exact ⟨16, by omega, rfl⟩
  · exact ⟨17, by omega, rfl⟩

public theorem memmoveCtDelta_le63_pc_in_small_table (base dstPtr srcPtr sp : BitVec 64)
    {n : Nat} (hle : n ≤ 63) :
    ∀ p, Effect.pc p ∈ memmoveCtDelta base dstPtr srcPtr sp n →
      ∃ i, i < 49 ∧ p = base + BitVec.ofNat 64 (4 * i) := by
  intro p hp
  unfold memmoveCtDelta at hp
  split at hp
  · have h64 : ¬(64 ≤ n) := by omega
    simp only [h64, ↓reduceIte] at hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact memmove_pro_pc_in base _ p h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h2
      rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      · exact ⟨18, by omega, rfl⟩
      · exact ⟨19, by omega, rfl⟩
      · exact ⟨20, by omega, rfl⟩
      · exact ⟨21, by omega, rfl⟩
      · exact ⟨22, by omega, rfl⟩
      · exact ⟨23, by omega, rfl⟩
      · exact ⟨24, by omega, rfl⟩
      · exact ⟨25, by omega, rfl⟩
      · exact ⟨26, by omega, rfl⟩
      · exact ⟨27, by omega, rfl⟩
      · exact ⟨28, by omega, rfl⟩
      · exact ⟨29, by omega, rfl⟩
      · exact ⟨30, by omega, rfl⟩
      · exact ⟨31, by omega, rfl⟩
      · exact ⟨32, by omega, rfl⟩
      · exact ⟨33, by omega, rfl⟩
      · exact ⟨34, by omega, rfl⟩
      · exact ⟨35, by omega, rfl⟩
  · split at hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl
      · exact ⟨0, by omega, by bv_omega⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
      · exact ⟨3, by omega, rfl⟩
      · exact ⟨36, by omega, rfl⟩
      · exact ⟨37, by omega, rfl⟩
      · exact ⟨38, by omega, rfl⟩
      · exact ⟨39, by omega, rfl⟩
      · exact ⟨40, by omega, rfl⟩
      · exact ⟨41, by omega, rfl⟩
      · exact ⟨42, by omega, rfl⟩
      · exact ⟨43, by omega, rfl⟩
      · exact ⟨44, by omega, rfl⟩
      · exact ⟨45, by omega, rfl⟩
      · exact ⟨46, by omega, rfl⟩
      · exact ⟨47, by omega, rfl⟩
      · exact ⟨48, by omega, rfl⟩
    · split at hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, by omega, by bv_omega⟩
        · exact ⟨1, by omega, rfl⟩
        · exact ⟨2, by omega, rfl⟩
        · exact ⟨3, by omega, rfl⟩
        · exact ⟨4, by omega, rfl⟩
        · exact ⟨5, by omega, rfl⟩
        · exact ⟨6, by omega, rfl⟩
        · exact ⟨7, by omega, rfl⟩
        · exact ⟨8, by omega, rfl⟩
        · exact ⟨9, by omega, rfl⟩
        · exact ⟨10, by omega, rfl⟩
        · exact ⟨11, by omega, rfl⟩
        · exact ⟨12, by omega, rfl⟩
        · exact ⟨13, by omega, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, by omega, by bv_omega⟩
        · exact ⟨1, by omega, rfl⟩
        · exact ⟨2, by omega, rfl⟩
        · exact ⟨3, by omega, rfl⟩
        · exact ⟨4, by omega, rfl⟩
        · exact ⟨48, by omega, rfl⟩

public theorem memmoveCtDelta_pc_in_table (base dstPtr srcPtr sp : BitVec 64) (n : Nat) :
    ∀ p, Effect.pc p ∈ memmoveCtDelta base dstPtr srcPtr sp n →
      ∃ i, i < 95 ∧ p = base + BitVec.ofNat 64 (4 * i) := by
  intro p hp
  by_cases h64 : 64 ≤ n
  · unfold memmoveCtDelta at hp
    have h16 : 16 ≤ n := by omega
    simp only [h16, h64, ↓reduceIte] at hp
    split at hp
    · rcases List.mem_append.mp hp with h123 | h4
      · rcases List.mem_append.mp h123 with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨i, hi, heq⟩ := memmove_pro_pc_in base _ p h1; exact ⟨i, by omega, heq⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h2
            rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨18, by omega, rfl⟩
            · exact ⟨49, by omega, rfl⟩
            · exact ⟨50, by omega, rfl⟩
            · exact ⟨75, by omega, rfl⟩
            · exact ⟨76, by omega, rfl⟩
            · exact ⟨77, by omega, rfl⟩
            · exact ⟨78, by omega, rfl⟩
            · exact ⟨79, by omega, rfl⟩
            · exact ⟨80, by omega, rfl⟩
            · exact ⟨81, by omega, rfl⟩
            · exact ⟨82, by omega, rfl⟩
            · exact ⟨83, by omega, rfl⟩
        · exact memmoveFwdLoopDelta_pc_in_table base dstPtr srcPtr _ _ p h3
      · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h4
        rcases h4 with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨89, by omega, rfl⟩
        · exact ⟨90, by omega, rfl⟩
        · exact ⟨91, by omega, rfl⟩
        · exact ⟨92, by omega, rfl⟩
        · exact ⟨93, by omega, rfl⟩
        · exact ⟨94, by omega, rfl⟩
    · rcases List.mem_append.mp hp with h123 | h4
      · rcases List.mem_append.mp h123 with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨i, hi, heq⟩ := memmove_pro_pc_in base _ p h1; exact ⟨i, by omega, heq⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h2
            rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl
            · exact ⟨18, by omega, rfl⟩
            · exact ⟨49, by omega, rfl⟩
            · exact ⟨50, by omega, rfl⟩
            · exact ⟨51, by omega, rfl⟩
            · exact ⟨52, by omega, rfl⟩
            · exact ⟨53, by omega, rfl⟩
            · exact ⟨54, by omega, rfl⟩
            · exact ⟨55, by omega, rfl⟩
            · exact ⟨56, by omega, rfl⟩
            · exact ⟨57, by omega, rfl⟩
            · exact ⟨58, by omega, rfl⟩
            · exact ⟨59, by omega, rfl⟩
            · exact ⟨60, by omega, rfl⟩
            · exact ⟨61, by omega, rfl⟩
            · exact ⟨62, by omega, rfl⟩
            · exact ⟨63, by omega, rfl⟩
        · exact memmoveBackLoopDelta_pc_in_table base _ _ _ p h3
      · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at h4
        rcases h4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨68, by omega, rfl⟩
        · exact ⟨69, by omega, rfl⟩
        · exact ⟨70, by omega, rfl⟩
        · exact ⟨71, by omega, rfl⟩
        · exact ⟨72, by omega, rfl⟩
        · exact ⟨73, by omega, rfl⟩
        · exact ⟨74, by omega, rfl⟩
  · obtain ⟨i, hi, heq⟩ := memmoveCtDelta_le63_pc_in_small_table base dstPtr srcPtr sp (by omega) p hp
    exact ⟨i, by omega, heq⟩

public theorem memmoveCtDelta_pc_bounds {base : BitVec 64}
    (hnoWrap : base.toNat + 380 ≤ 2 ^ 64) (dstPtr srcPtr sp : BitVec 64) (n : Nat) :
    ∀ p, Effect.pc p ∈ memmoveCtDelta base dstPtr srcPtr sp n →
      base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + 380 :=
  pc_bounds_of_in_table (count := 95) (by omega) (memmoveCtDelta_pc_in_table base dstPtr srcPtr sp n)

public theorem memmoveCtDelta_ne_of_outside {base target : BitVec 64}
    (hnoWrap : base.toNat + 380 ≤ 2 ^ 64) (dstPtr srcPtr sp : BitVec 64) (n : Nat)
    (hout : target.toNat < base.toNat ∨ base.toNat + 380 ≤ target.toNat) :
    Effect.pc target ∉ memmoveCtDelta base dstPtr srcPtr sp n :=
  pc_ne_of_outside_table (count := 95) (by omega) (memmoveCtDelta_pc_in_table base dstPtr srcPtr sp n) hout

end VerifiedLibraries.Musl.Ct
