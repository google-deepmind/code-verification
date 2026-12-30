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

@[expose] public def spB2_18 (midPtr vBase mid totalLen curLen curPtr y5 y10 y12 : BitVec 64) :
    List (Option (BitVec 32)) :=
  [none, none,
   some (midPtr.truncate 32), some ((midPtr >>> 32).truncate 32),
   some (vBase.truncate 32), some ((vBase >>> 32).truncate 32),
   some (mid.truncate 32), some ((mid >>> 32).truncate 32),
   some (totalLen.truncate 32), some ((totalLen >>> 32).truncate 32),
   none, none, none, none, none, none, none, none,
   some (y5.truncate 32), some ((y5 >>> 32).truncate 32),
   none, none,
   some ((y12 >>> 32).truncate 32), none,
   some ((curPtr + 96#64).truncate 32), some (((curPtr + 96#64) >>> 32).truncate 32),
   none, none, none, none, none, none, none, none, none, none, none, none,
   some (y12.truncate 32), none, none, none,
   some ((curPtr + 40#64).truncate 32), some (((curPtr + 40#64) >>> 32).truncate 32),
   some (curLen.truncate 32), some ((curLen >>> 32).truncate 32),
   none, none,
   some (y10.truncate 32), none, none, none,
   some ((curPtr + 80#64).truncate 32), some (((curPtr + 80#64) >>> 32).truncate 32),
   some ((curPtr + 48#64).truncate 32), some (((curPtr + 48#64) >>> 32).truncate 32),
   some ((curPtr + 56#64).truncate 32), some (((curPtr + 56#64) >>> 32).truncate 32),
   none, none, none, none, none, none]

-- Segment 1 of 13-element branchless sorting network (`blk 4..17` → `blk 18`).
-- `maxRecDepth 4096`: L2 block B16 unfolds up to ~90 env cons cells.
set_option maxRecDepth 4096 in
public theorem sort13_part1
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {vBase : BitVec 64} {totalLen baseOff : Nat} {bsPre bsPost : List (BitVec 8)}
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : BitVec 64} {m : BufMem}
    {midPtr mid totBv curLen : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    (hinv : NetInv (ab 0) vBase totalLen baseOff 13 bsPre bsPost
      [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12] (spB2 midPtr vBase mid totBv) m)
    (h18 : ∀ y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 (fl : Bool) m1,
      [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] =
        applyNet64 sort13NetA [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12] →
      fl = !pairLt64 y11 y4 →
      NetInv (ab 0) vBase totalLen baseOff 13 bsPre bsPost
        [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12]
        (spB2_18 midPtr vBase mid totBv curLen (sliceBase vBase baseOff) y5 y10 y12) m1 →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 18
        [.int .w64 (((y8 >>> 32).truncate 32).zeroExtend 64),
         .int .w64 (((y7 >>> 32).truncate 32).zeroExtend 64),
         .int .w64 (sliceBase vBase baseOff),
         .int .w64 (((y6 >>> 32).truncate 32).zeroExtend 64),
         .int .w64 (sliceBase vBase baseOff + 72#64), .int .w64 y1,
         .int .w64 (sliceBase vBase baseOff + 64#64),
         .int .w64 (sliceBase vBase baseOff + 16#64),
         .int .w64 (sliceBase vBase baseOff + 88#64),
         .int .w64 ((y6.truncate 32).zeroExtend 64),
         .int .w64 ((y3.truncate 32).zeroExtend 64),
         .int .w64 (((y3 >>> 32).truncate 32).zeroExtend 64),
         .bool fl, .int .w64 y2,
         .int .w64 ((y9.truncate 32).zeroExtend 64), .int .w64 y0,
         .int .w64 (((y9 >>> 32).truncate 32).zeroExtend 64),
         .int .w64 ((y7.truncate 32).zeroExtend 64),
         .int .w64 (((y10 >>> 32).truncate 32).zeroExtend 64),
         .int .w64 (sliceBase vBase baseOff + 8#64),
         .int .w64 ((y8.truncate 32).zeroExtend 64),
         .int .w64 (sliceBase vBase baseOff + 32#64),
         .int .w64 (sliceBase vBase baseOff + 24#64)] [] m1) :
    BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 4
      [.int .w64 (sliceBase vBase baseOff), .int .w64 16#64, .int .w64 curLen] [] m := by
  unfold spB2 at hinv; have hcs0 : True := trivial
  net_step_diamond hinv hcs0
  net_step_diamond hinv hcs0
  net_step_diamond hinv hcs0
  net_step_diamond hinv hcs0
  net_step_diamond hinv hcs0
  net_step_diamond hinv hcs0
  net_step_diamond hinv hcs0
  exact h18 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by net_close_applyNet sort13NetA) hcs0 hinv

-- Segment 2 of 13-element branchless sorting network (`blk 18..20` → `blk 21`).
-- `maxRecDepth 4096`: L2 blocks B18..B20 unfold up to ~100 env cons cells.
set_option maxRecDepth 4096 in
public theorem sort13_part2
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {vBase : BitVec 64} {totalLen baseOff : Nat} {bsPre bsPost : List (BitVec 8)}
    {y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 : BitVec 64} {fl : Bool} {m1 : BufMem}
    {midPtr mid totBv curLen : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    (hfl : fl = !pairLt64 y11 y4)
    (hinv : NetInv (ab 0) vBase totalLen baseOff 13 bsPre bsPost
      [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12]
      (spB2_18 midPtr vBase mid totBv curLen (sliceBase vBase baseOff) y5 y10 y12) m1)
    (h21 : ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 h9 h4 h1 h3 h2 h0 m2,
      [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12] =
        applyNet64 sort13NetB [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] →
      cmin64 z7 z8 = h9 → cmax64 z7 z8 = h4 →
      cmin64 z9 z10 = h1 → cmax64 z9 z10 = h3 →
      cmin64 z11 z12 = h2 → cmax64 z11 z12 = h0 →
      NetInv (ab 0) vBase totalLen baseOff 13 bsPre bsPost
        [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12]
        (spB2_21 midPtr vBase mid totBv curLen (sliceBase vBase baseOff) z1 z2 z5) m2 →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 21
        [.int .w64 ((h4.truncate 32).zeroExtend 64),
         .int .w64 ((h3.truncate 32).zeroExtend 64),
         .int .w64 (sliceBase vBase baseOff + 56#64),
         .int .w64 (sliceBase vBase baseOff), .int .w64 z3,
         .int .w64 (sliceBase vBase baseOff + 64#64),
         .int .w64 (sliceBase vBase baseOff + 96#64),
         .int .w64 (if pairLt64 z6 z4 = true then 32#64 else 48#64),
         .int .w64 (if pairLt64 z6 z4 = true then 48#64 else 32#64),
         .int .w64 (h2 >>> 32), .int .w64 h1,
         .int .w64 (sliceBase vBase baseOff + 72#64),
         .int .w64 (sliceBase vBase baseOff + 88#64), .int .w64 z0, .int .w64 h9,
         .int .w64 (sliceBase vBase baseOff + 64#64),
         .int .w64 ((h0.truncate 32).zeroExtend 64),
         .int .w64 (sliceBase vBase baseOff + 40#64),
         .int .w64 (sliceBase vBase baseOff + 48#64),
         .int .w64 (sliceBase vBase baseOff + if pairLt64 z6 z4 = true then 32#64 else 48#64),
         .int .w64 (sliceBase vBase baseOff + 32#64),
         .int .w64 (sliceBase vBase baseOff + if pairLt64 z10 z9 = true then 72#64 else 80#64),
         .int .w64 (sliceBase vBase baseOff + if pairLt64 z12 z11 = true then 88#64 else 96#64),
         .int .w64 (sliceBase vBase baseOff + 80#64),
         .int .w64 (((h4 >>> 32).truncate 32).zeroExtend 64), .int .w64 h2,
         .int .w64 ((if pairLt64 h1 z5 = true then 1#32 else 0#32).zeroExtend 64),
         .int .w64 (sliceBase vBase baseOff + 80#64)] [] m2) :
    BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 18
      [.int .w64 (((y8 >>> 32).truncate 32).zeroExtend 64),
       .int .w64 (((y7 >>> 32).truncate 32).zeroExtend 64),
       .int .w64 (sliceBase vBase baseOff),
       .int .w64 (((y6 >>> 32).truncate 32).zeroExtend 64),
       .int .w64 (sliceBase vBase baseOff + 72#64), .int .w64 y1,
       .int .w64 (sliceBase vBase baseOff + 64#64),
       .int .w64 (sliceBase vBase baseOff + 16#64),
       .int .w64 (sliceBase vBase baseOff + 88#64),
       .int .w64 ((y6.truncate 32).zeroExtend 64),
       .int .w64 ((y3.truncate 32).zeroExtend 64),
       .int .w64 (((y3 >>> 32).truncate 32).zeroExtend 64),
       .bool fl, .int .w64 y2,
       .int .w64 ((y9.truncate 32).zeroExtend 64), .int .w64 y0,
       .int .w64 (((y9 >>> 32).truncate 32).zeroExtend 64),
       .int .w64 ((y7.truncate 32).zeroExtend 64),
       .int .w64 (((y10 >>> 32).truncate 32).zeroExtend 64),
       .int .w64 (sliceBase vBase baseOff + 8#64),
       .int .w64 ((y8.truncate 32).zeroExtend 64),
       .int .w64 (sliceBase vBase baseOff + 32#64),
       .int .w64 (sliceBase vBase baseOff + 24#64)] [] m1 := by
  unfold spB2_18 at hinv
  net_step_straight_hcs hinv hfl
  net_step_straight hinv
  net_step_straight hinv
  exact h21 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by net_close_applyNet sort13NetB) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) hinv


end VerifiedLibraries.RustStd.Sort.QuicksortU32U32
