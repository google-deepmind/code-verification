/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortPairDefs
public import VerifiedLibraries.RustStd.Generated.Sort.QuicksortU32U32Decomp
public import VerifiedLibraries.RustStd.Proofs.Sort.QuicksortU32U32Net

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort.QuicksortU32U32

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Generated.Sort.QuicksortU32U32Decomp

private def sort9NetA : List (Nat × Nat) :=
  [(0, 3), (1, 7), (2, 5), (4, 8), (0, 7), (2, 4), (3, 8), (5, 6), (0, 2)]

private def sort9NetB : List (Nat × Nat) :=
  [(1, 3), (4, 5), (7, 8), (1, 4), (3, 6), (5, 7), (0, 1), (2, 4), (3, 5), (6, 8),
   (2, 3), (4, 5), (6, 7), (1, 2), (3, 4), (5, 6)]

private theorem sort9Net_eq_append : sort9Net = sort9NetA ++ sort9NetB := rfl

private def spB2_42 (midPtr vBase mid totalLen curLen curPtr : BitVec 64) : List (Option (BitVec 32)) :=
  [none, none,
   some (midPtr.truncate 32), some ((midPtr >>> 32).truncate 32),
   some (vBase.truncate 32), some ((vBase >>> 32).truncate 32),
   some (mid.truncate 32), some ((mid >>> 32).truncate 32),
   some (totalLen.truncate 32), some ((totalLen >>> 32).truncate 32),
   none, none, none, none, none, none, none, none, none, none,
   none, none, none, none, none, none, none, none, none, none,
   none, none, none, none, none, none, none, none, none, none,
   none, none, none, none,
   some (curLen.truncate 32), some ((curLen >>> 32).truncate 32),
   none, none, none, none, none, none,
   some ((curPtr + 64#64).truncate 32), some (((curPtr + 64#64) >>> 32).truncate 32),
   some ((curPtr + 56#64).truncate 32), some (((curPtr + 56#64) >>> 32).truncate 32),
   none, none, none, none, none, none, none, none]

-- First half of 9-element branchless sorting network (`blk 31..41` → `blk 42`).
-- `maxRecDepth 4096`: L2 blocks B39, B41 unfold up to ~100 env cons cells.
set_option maxRecDepth 4096 in
private theorem sort9_part1
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {vBase : BitVec 64} {totalLen baseOff : Nat} {bsPre bsPost : List (BitVec 8)}
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 : BitVec 64} {m : BufMem}
    {midPtr mid totBv curLen : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    (hinv : NetInv (ab 0) vBase totalLen baseOff 9 bsPre bsPost
      [x0, x1, x2, x3, x4, x5, x6, x7, x8] (spB2 midPtr vBase mid totBv) m)
    (h42 : ∀ y0 y1 y2 y3 y4 y5 y6 y7 y8 g1 g0 m1,
      [y0, y1, y2, y3, y4, y5, y6, y7, y8] = applyNet64 sort9NetA [x0, x1, x2, x3, x4, x5, x6, x7, x8] →
      cmin64 y1 y3 = g1 → cmin64 y4 y5 = g0 →
      NetInv (ab 0) vBase totalLen baseOff 9 bsPre bsPost
        [y0, y1, y2, y3, y4, y5, y6, y7, y8] (spB2_42 midPtr vBase mid totBv curLen (sliceBase vBase baseOff)) m1 →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 42
        [.int .w64 56#64,
         .int .w64 (sliceBase vBase baseOff + if pairLt64 y3 y1 = true then 8#64 else 24#64),
         .int .w64 (sliceBase vBase baseOff + 16#64), .int .w64 (sliceBase vBase baseOff),
         .int .w64 g1, .int .w64 64#64, .int .w64 vBase,
         .int .w64 (sliceBase vBase baseOff + if pairLt64 y5 y4 = true then 32#64 else 40#64),
         .int .w64 (if pairLt64 y5 y4 = true then 32#64 else 40#64), .int .w64 8#64,
         .int .w64 (sliceBase vBase baseOff + 56#64),
         .int .w64 ((y6.truncate 32).zeroExtend 64), .int .w64 midPtr,
         .int .w64 (sliceBase vBase baseOff + 24#64),
         .int .w64 (sliceBase vBase baseOff + 40#64), .int .w64 g0,
         .bool (!pairLt64 y8 y7),
         .int .w64 ((y2.truncate 32).zeroExtend 64),
         .int .w64 (sliceBase vBase baseOff + 48#64),
         .int .w64 (((y2 >>> 32).truncate 32).zeroExtend 64), .int .w64 y0,
         .int .w64 (sliceBase vBase baseOff + 32#64),
         .int .w64 (sliceBase vBase baseOff + 8#64),
         .int .w64 (sliceBase vBase baseOff + 64#64),
         .int .w64 (sliceBase vBase baseOff + 40#64),
         .int .w64 (((y6 >>> 32).truncate 32).zeroExtend 64),
         .int .w64 (if pairLt64 y3 y1 = true then 8#64 else 24#64),
         .int .w64 (g0 >>> 32)] [] m1) :
    BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 31
      [.int .w64 (sliceBase vBase baseOff), .int .w64 vBase, .int .w64 16#64, .int .w64 curLen, .int .w64 midPtr] [] m := by
  unfold spB2 at hinv; have hcs0 : True := trivial
  net_step_diamond hinv hcs0
  net_step_diamond hinv hcs0
  net_step_diamond hinv hcs0
  net_step_diamond hinv hcs0
  net_step_diamond hinv hcs0
  net_step_straight_hcs hinv hcs0
  exact h42 _ _ _ _ _ _ _ _ _ _ _ _ (by net_close_applyNet sort9NetA) (by assumption) (by assumption) hinv


private def sort9NetB1 : List (Nat × Nat) :=
  [(1, 3), (4, 5), (7, 8), (1, 4), (3, 6), (5, 7), (0, 1), (2, 4)]

private def sort9NetB2 : List (Nat × Nat) :=
  [(3, 5), (6, 8), (2, 3), (4, 5), (6, 7), (1, 2), (3, 4), (5, 6)]

private theorem sort9NetB_eq_append : sort9NetB = sort9NetB1 ++ sort9NetB2 := rfl

private def spB2_44 (midPtr vBase mid totalLen curLen curPtr : BitVec 64) : List (Option (BitVec 32)) :=
  [none, none,
   some (midPtr.truncate 32), some ((midPtr >>> 32).truncate 32),
   some (vBase.truncate 32), some ((vBase >>> 32).truncate 32),
   some (mid.truncate 32), some ((mid >>> 32).truncate 32),
   some (totalLen.truncate 32), some ((totalLen >>> 32).truncate 32),
   none, none, none, none, none, none, none, none, none, none,
   none, none, none, none, none, none, none, none, none, none,
   none, none, none, none, none, none, none, none, none, none,
   none, none, none, none,
   some (curLen.truncate 32), some ((curLen >>> 32).truncate 32),
   none, none, none, none, none, none,
   some ((curPtr + 64#64).truncate 32), some (((curPtr + 64#64) >>> 32).truncate 32),
   some ((curPtr + 56#64).truncate 32), some (((curPtr + 56#64) >>> 32).truncate 32),
   some ((curPtr + 8#64).truncate 32), some (((curPtr + 8#64) >>> 32).truncate 32),
   none, none, none, none, none, none]

-- First two straight-line blocks of `sort9_part2` (`blk 42..43` → `blk 44`).
set_option maxRecDepth 4096 in
private theorem sort9_part2a
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {vBase : BitVec 64} {totalLen baseOff : Nat} {bsPre bsPost : List (BitVec 8)}
    {y0 y1 y2 y3 y4 y5 y6 y7 y8 g1 g0 : BitVec 64} {m1 : BufMem}
    {midPtr mid totBv curLen : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    (hg1 : cmin64 y1 y3 = g1) (hg0 : cmin64 y4 y5 = g0)
    (hinv : NetInv (ab 0) vBase totalLen baseOff 9 bsPre bsPost
      [y0, y1, y2, y3, y4, y5, y6, y7, y8] (spB2_42 midPtr vBase mid totBv curLen (sliceBase vBase baseOff)) m1)
    (h44 : ∀ u0 u1 u2 u3 u4 u5 u6 u7 u8 m0 m',
      [u0, u1, u2, u3, u4, u5, u6, u7, u8] = applyNet64 sort9NetB1 [y0, y1, y2, y3, y4, y5, y6, y7, y8] →
      cmin64 u3 u5 = m0 →
      NetInv (ab 0) vBase totalLen baseOff 9 bsPre bsPost [u0, u1, u2, u3, u4, u5, u6, u7, u8]
        (spB2_44 midPtr vBase mid totBv curLen (sliceBase vBase baseOff)) m' →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 44
        [.int .w64 (sliceBase vBase baseOff + 32#64), .int .w64 (sliceBase vBase baseOff + 16#64),
         .int .w64 (sliceBase vBase baseOff), .int .w64 m0, .int .w64 (sliceBase vBase baseOff + 32#64),
         .int .w64 vBase, .int .w64 (((u4 >>> 32).truncate 32).zeroExtend 64),
         .int .w64 (if pairLt64 u5 u3 = true then 24#64 else 40#64),
         .int .w64 (if pairLt64 u8 u6 = true then 64#64 else 48#64),
         .int .w64 (if pairLt64 u8 u6 = true then 48#64 else 64#64),
         .int .w64 (sliceBase vBase baseOff + if pairLt64 u8 u6 = true then 48#64 else 64#64), .int .w64 midPtr,
         .int .w64 (sliceBase vBase baseOff + 24#64), .bool ((u2.truncate 32).ule (m0.truncate 32)),
         .int .w64 (sliceBase vBase baseOff + 40#64),
         .int .w64 (((u1 >>> 32).truncate 32).zeroExtend 64),
         .bool (m0.truncate 32 == u2.truncate 32),
         .int .w64 ((u1.truncate 32).zeroExtend 64), .int .w64 24#64,
         .int .w64 ((u7.truncate 32).zeroExtend 64),
         .int .w64 (((u7 >>> 32).truncate 32).zeroExtend 64),
         .int .w64 (sliceBase vBase baseOff + 48#64), .int .w64 16#64, .int .w64 40#64,
         .int .w64 ((if ((u2 >>> 32).truncate 32).ule ((m0 >>> 32).truncate 32) = true then 0#32 else 1#32).zeroExtend 64),
         .int .w64 (sliceBase vBase baseOff + 40#64), .int .w64 u2,
         .int .w64 (sliceBase vBase baseOff + if pairLt64 u5 u3 = true then 24#64 else 40#64),
         .int .w64 ((u4.truncate 32).zeroExtend 64)] [] m') :
    BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 42
      [.int .w64 56#64,
       .int .w64 (sliceBase vBase baseOff + if pairLt64 y3 y1 = true then 8#64 else 24#64),
       .int .w64 (sliceBase vBase baseOff + 16#64), .int .w64 (sliceBase vBase baseOff),
       .int .w64 g1, .int .w64 64#64, .int .w64 vBase,
       .int .w64 (sliceBase vBase baseOff + if pairLt64 y5 y4 = true then 32#64 else 40#64),
       .int .w64 (if pairLt64 y5 y4 = true then 32#64 else 40#64), .int .w64 8#64,
       .int .w64 (sliceBase vBase baseOff + 56#64),
       .int .w64 ((y6.truncate 32).zeroExtend 64), .int .w64 midPtr,
       .int .w64 (sliceBase vBase baseOff + 24#64),
       .int .w64 (sliceBase vBase baseOff + 40#64), .int .w64 g0,
       .bool (!pairLt64 y8 y7),
       .int .w64 ((y2.truncate 32).zeroExtend 64),
       .int .w64 (sliceBase vBase baseOff + 48#64),
       .int .w64 (((y2 >>> 32).truncate 32).zeroExtend 64), .int .w64 y0,
       .int .w64 (sliceBase vBase baseOff + 32#64),
       .int .w64 (sliceBase vBase baseOff + 8#64),
       .int .w64 (sliceBase vBase baseOff + 64#64),
       .int .w64 (sliceBase vBase baseOff + 40#64),
       .int .w64 (((y6 >>> 32).truncate 32).zeroExtend 64),
       .int .w64 (if pairLt64 y3 y1 = true then 8#64 else 24#64),
       .int .w64 (g0 >>> 32)] [] m1 := by
  unfold spB2_42 at hinv
  net_step_straight hinv
  net_step_straight hinv
  exact h44 _ _ _ _ _ _ _ _ _ _ _ (by net_close_applyNet sort9NetB1) (by assumption) hinv

-- Last two straight-line blocks of `sort9_part2` (`blk 44..45` → `blk 46`).
set_option maxRecDepth 4096 in
private theorem sort9_part2b
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {vBase : BitVec 64} {totalLen baseOff : Nat} {bsPre bsPost : List (BitVec 8)}
    {u0 u1 u2 u3 u4 u5 u6 u7 u8 m0 : BitVec 64} {m1 : BufMem}
    {midPtr mid totBv curLen : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    (hm0 : cmin64 u3 u5 = m0)
    (hinv : NetInv (ab 0) vBase totalLen baseOff 9 bsPre bsPost [u0, u1, u2, u3, u4, u5, u6, u7, u8]
      (spB2_44 midPtr vBase mid totBv curLen (sliceBase vBase baseOff)) m1)
    (h46 : ∀ v0 v1 sp' m',
      NetInv (ab 0) vBase totalLen baseOff 9 bsPre bsPost
        (applyNet64 sort9NetB2 [u0, u1, u2, u3, u4, u5, u6, u7, u8]) sp' m' →
      SpB2Ok sp' midPtr vBase mid totBv →
      sp'.getD 44 none = some (curLen.truncate 32) →
      sp'.getD 45 none = some ((curLen >>> 32).truncate 32) →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 46
        [.int .w64 v0, .int .w64 v1, .int .w64 (sliceBase vBase baseOff), .int .w64 totBv,
         .int .w64 vBase, .int .w64 16#64, .int .w64 midPtr, .int .w64 9#64] [] m') :
    BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 44
      [.int .w64 (sliceBase vBase baseOff + 32#64), .int .w64 (sliceBase vBase baseOff + 16#64),
       .int .w64 (sliceBase vBase baseOff), .int .w64 m0, .int .w64 (sliceBase vBase baseOff + 32#64),
       .int .w64 vBase, .int .w64 (((u4 >>> 32).truncate 32).zeroExtend 64),
       .int .w64 (if pairLt64 u5 u3 = true then 24#64 else 40#64),
       .int .w64 (if pairLt64 u8 u6 = true then 64#64 else 48#64),
       .int .w64 (if pairLt64 u8 u6 = true then 48#64 else 64#64),
       .int .w64 (sliceBase vBase baseOff + if pairLt64 u8 u6 = true then 48#64 else 64#64), .int .w64 midPtr,
       .int .w64 (sliceBase vBase baseOff + 24#64), .bool ((u2.truncate 32).ule (m0.truncate 32)),
       .int .w64 (sliceBase vBase baseOff + 40#64),
       .int .w64 (((u1 >>> 32).truncate 32).zeroExtend 64),
       .bool (m0.truncate 32 == u2.truncate 32),
       .int .w64 ((u1.truncate 32).zeroExtend 64), .int .w64 24#64,
       .int .w64 ((u7.truncate 32).zeroExtend 64),
       .int .w64 (((u7 >>> 32).truncate 32).zeroExtend 64),
       .int .w64 (sliceBase vBase baseOff + 48#64), .int .w64 16#64, .int .w64 40#64,
       .int .w64 ((if ((u2 >>> 32).truncate 32).ule ((m0 >>> 32).truncate 32) = true then 0#32 else 1#32).zeroExtend 64),
       .int .w64 (sliceBase vBase baseOff + 40#64), .int .w64 u2,
       .int .w64 (sliceBase vBase baseOff + if pairLt64 u5 u3 = true then 24#64 else 40#64),
       .int .w64 ((u4.truncate 32).zeroExtend 64)] [] m1 := by
  unfold spB2_44 at hinv
  net_step_straight hinv
  net_step_straight hinv
  have hinv' : NetInv (ab 0) vBase totalLen baseOff 9 bsPre bsPost
      (applyNet64 sort9NetB2 [u0, u1, u2, u3, u4, u5, u6, u7, u8]) _ _ :=
    hinv.cast_xs (by net_close_applyNet sort9NetB2)
  exact h46 _ _ _ _ hinv'
    ⟨by net_eval_sp, by net_eval_sp, by net_eval_sp, by net_eval_sp,
     by net_eval_sp, by net_eval_sp, by net_eval_sp, by net_eval_sp⟩
    (by net_eval_sp) (by net_eval_sp)

private theorem sort9_part2
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {vBase : BitVec 64} {totalLen baseOff : Nat} {bsPre bsPost : List (BitVec 8)}
    {y0 y1 y2 y3 y4 y5 y6 y7 y8 g1 g0 : BitVec 64} {m1 : BufMem}
    {midPtr mid totBv curLen : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    (hg1 : cmin64 y1 y3 = g1) (hg0 : cmin64 y4 y5 = g0)
    (hinv : NetInv (ab 0) vBase totalLen baseOff 9 bsPre bsPost
      [y0, y1, y2, y3, y4, y5, y6, y7, y8] (spB2_42 midPtr vBase mid totBv curLen (sliceBase vBase baseOff)) m1)
    (h46 : ∀ v0 v1 sp' m',
      NetInv (ab 0) vBase totalLen baseOff 9 bsPre bsPost
        (applyNet64 sort9NetB [y0, y1, y2, y3, y4, y5, y6, y7, y8]) sp' m' →
      SpB2Ok sp' midPtr vBase mid totBv →
      sp'.getD 44 none = some (curLen.truncate 32) →
      sp'.getD 45 none = some ((curLen >>> 32).truncate 32) →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 46
        [.int .w64 v0, .int .w64 v1, .int .w64 (sliceBase vBase baseOff), .int .w64 totBv,
         .int .w64 vBase, .int .w64 16#64, .int .w64 midPtr, .int .w64 9#64] [] m') :
    BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 42
      [.int .w64 56#64,
       .int .w64 (sliceBase vBase baseOff + if pairLt64 y3 y1 = true then 8#64 else 24#64),
       .int .w64 (sliceBase vBase baseOff + 16#64), .int .w64 (sliceBase vBase baseOff),
       .int .w64 g1, .int .w64 64#64, .int .w64 vBase,
       .int .w64 (sliceBase vBase baseOff + if pairLt64 y5 y4 = true then 32#64 else 40#64),
       .int .w64 (if pairLt64 y5 y4 = true then 32#64 else 40#64), .int .w64 8#64,
       .int .w64 (sliceBase vBase baseOff + 56#64),
       .int .w64 ((y6.truncate 32).zeroExtend 64), .int .w64 midPtr,
       .int .w64 (sliceBase vBase baseOff + 24#64),
       .int .w64 (sliceBase vBase baseOff + 40#64), .int .w64 g0,
       .bool (!pairLt64 y8 y7),
       .int .w64 ((y2.truncate 32).zeroExtend 64),
       .int .w64 (sliceBase vBase baseOff + 48#64),
       .int .w64 (((y2 >>> 32).truncate 32).zeroExtend 64), .int .w64 y0,
       .int .w64 (sliceBase vBase baseOff + 32#64),
       .int .w64 (sliceBase vBase baseOff + 8#64),
       .int .w64 (sliceBase vBase baseOff + 64#64),
       .int .w64 (sliceBase vBase baseOff + 40#64),
       .int .w64 (((y6 >>> 32).truncate 32).zeroExtend 64),
       .int .w64 (if pairLt64 y3 y1 = true then 8#64 else 24#64),
       .int .w64 (g0 >>> 32)] [] m1 := by
  refine sort9_part2a hg1 hg0 hinv fun u0 u1 u2 u3 u4 u5 u6 u7 u8 m0 m1' hB1 hm0 hinv1 => ?_
  refine sort9_part2b hm0 hinv1 fun v0 v1 sp' m' hinv2 hsp2 h44_2 h45_2 => ?_
  have hinv' : NetInv (ab 0) vBase totalLen baseOff 9 bsPre bsPost
      (applyNet64 sort9NetB [y0, y1, y2, y3, y4, y5, y6, y7, y8]) sp' m' := by
    rw [sort9NetB_eq_append, applyNet64_append, ← hB1]; exact hinv2
  exact h46 v0 v1 sp' m' hinv' hsp2 h44_2 h45_2

public theorem sort9_ok
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {vBase : BitVec 64} {totalLen baseOff : Nat} {bsPre bsPost : List (BitVec 8)}
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 : BitVec 64} {m : BufMem}
    {midPtr mid totBv curLen : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    (hinv : NetInv (ab 0) vBase totalLen baseOff 9 bsPre bsPost
      [x0, x1, x2, x3, x4, x5, x6, x7, x8] (spB2 midPtr vBase mid totBv) m)
    (h46 : ∀ v0 v1 sp' m',
      NetInv (ab 0) vBase totalLen baseOff 9 bsPre bsPost
        (applyNet64 sort9Net [x0, x1, x2, x3, x4, x5, x6, x7, x8]) sp' m' →
      SpB2Ok sp' midPtr vBase mid totBv →
      sp'.getD 44 none = some (curLen.truncate 32) →
      sp'.getD 45 none = some ((curLen >>> 32).truncate 32) →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 46
        [.int .w64 v0, .int .w64 v1, .int .w64 (sliceBase vBase baseOff), .int .w64 totBv,
         .int .w64 vBase, .int .w64 16#64, .int .w64 midPtr, .int .w64 9#64] [] m') :
    BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 31
      [.int .w64 (sliceBase vBase baseOff), .int .w64 vBase, .int .w64 16#64, .int .w64 curLen, .int .w64 midPtr] [] m := by
  refine sort9_part1 hinv fun y0 y1 y2 y3 y4 y5 y6 y7 y8 g1 g0 m1 hA hg1 hg0 hinv1 => ?_
  refine sort9_part2 hg1 hg0 hinv1 fun v0 v1 sp' m' hinv2 hsp h44 h45 => ?_
  have hinv' : NetInv (ab 0) vBase totalLen baseOff 9 bsPre bsPost
      (applyNet64 sort9Net [x0, x1, x2, x3, x4, x5, x6, x7, x8]) sp' m' := by
    rw [sort9Net_eq_append, applyNet64_append, ← hA]; exact hinv2
  exact h46 v0 v1 sp' m' hinv' hsp h44 h45


end VerifiedLibraries.RustStd.Sort.QuicksortU32U32
