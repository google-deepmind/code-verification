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

private def sort13NetC1 : List (Nat × Nat) :=
  [(7, 8), (9, 10), (11, 12), (4, 6), (5, 9), (8, 11), (10, 12)]

private def sort13NetC2 : List (Nat × Nat) :=
  [(0, 5), (3, 8), (4, 7), (6, 11), (9, 10), (0, 1), (2, 5)]

private theorem sort13NetC_eq_append : sort13NetC = sort13NetC1 ++ sort13NetC2 := rfl

private def spB2_23 (midPtr vBase mid totalLen curLen curPtr z1 z2 z5 u6 u11 : BitVec 64) :
    List (Option (BitVec 32)) :=
  [none, none,
   some (midPtr.truncate 32), some ((midPtr >>> 32).truncate 32),
   some (vBase.truncate 32), some ((vBase >>> 32).truncate 32),
   some (mid.truncate 32), some ((mid >>> 32).truncate 32),
   some (totalLen.truncate 32), some ((totalLen >>> 32).truncate 32),
   some ((curPtr + 48#64).truncate 32), some (((curPtr + 48#64) >>> 32).truncate 32),
   some (z1.truncate 32), some ((z1 >>> 32).truncate 32),
   none, some ((z2 >>> 32).truncate 32),
   some ((curPtr + 8#64).truncate 32), some (((curPtr + 8#64) >>> 32).truncate 32),
   some (z5.truncate 32), some ((z5 >>> 32).truncate 32),
   some ((curPtr + 16#64).truncate 32), some (((curPtr + 16#64) >>> 32).truncate 32),
   some (z2.truncate 32), none,
   some ((curPtr + if pairLt64 u11 u6 = true then 48#64 else 88#64).truncate 32),
   some (((curPtr + if pairLt64 u11 u6 = true then 48#64 else 88#64) >>> 32).truncate 32),
   some ((curPtr + 88#64).truncate 32), some (((curPtr + 88#64) >>> 32).truncate 32),
   some ((curPtr + 80#64).truncate 32), some (((curPtr + 80#64) >>> 32).truncate 32),
   some ((curPtr + 88#64).truncate 32), some (((curPtr + 88#64) >>> 32).truncate 32),
   some ((curPtr + 56#64).truncate 32), some (((curPtr + 56#64) >>> 32).truncate 32),
   some ((curPtr + 32#64).truncate 32), some (((curPtr + 32#64) >>> 32).truncate 32),
   some ((curPtr + 64#64).truncate 32), some (((curPtr + 64#64) >>> 32).truncate 32),
   some ((curPtr + 24#64).truncate 32), some (((curPtr + 24#64) >>> 32).truncate 32),
   some ((curPtr + 24#64).truncate 32), some (((curPtr + 24#64) >>> 32).truncate 32),
   some ((curPtr + 40#64).truncate 32), some (((curPtr + 40#64) >>> 32).truncate 32),
   some (curLen.truncate 32), some ((curLen >>> 32).truncate 32),
   some ((curPtr + 64#64).truncate 32), some (((curPtr + 64#64) >>> 32).truncate 32),
   some ((curPtr + 32#64).truncate 32), some (((curPtr + 32#64) >>> 32).truncate 32),
   some ((curPtr + 72#64).truncate 32), some (((curPtr + 72#64) >>> 32).truncate 32),
   some ((curPtr + 80#64).truncate 32), some (((curPtr + 80#64) >>> 32).truncate 32),
   some ((curPtr + 48#64).truncate 32), some (((curPtr + 48#64) >>> 32).truncate 32),
   some ((curPtr + 56#64).truncate 32), some (((curPtr + 56#64) >>> 32).truncate 32),
   none, none, none, none, none, none]

set_option maxRecDepth 4096 in
private theorem sort13_part3a
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {vBase : BitVec 64} {totalLen baseOff : Nat} {bsPre bsPost : List (BitVec 8)}
    {z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 h9 h4 h1 h3 h2 h0 : BitVec 64} {m2 : BufMem}
    {midPtr mid totBv curLen : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    (hh9 : cmin64 z7 z8 = h9) (hh4 : cmax64 z7 z8 = h4)
    (hh1 : cmin64 z9 z10 = h1) (hh3 : cmax64 z9 z10 = h3)
    (hh2 : cmin64 z11 z12 = h2) (hh0 : cmax64 z11 z12 = h0)
    (hinv : NetInv (ab 0) vBase totalLen baseOff 13 bsPre bsPost
      [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12]
      (spB2_21 midPtr vBase mid totBv curLen (sliceBase vBase baseOff) z1 z2 z5) m2)
    (h23 : ∀ u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 m7 m2' m1' m0' m23,
      [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12] =
        applyNet64 sort13NetC1 [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12] →
      cmin64 u0 u5 = m7 → cmin64 u4 u7 = m2' → cmin64 u3 u8 = m1' → cmin64 u9 u10 = m0' →
      NetInv (ab 0) vBase totalLen baseOff 13 bsPre bsPost
        [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]
        (spB2_23 midPtr vBase mid totBv curLen (sliceBase vBase baseOff) u1 u2 z5 u6 u11) m23 →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 23
        [.int .w64 (u1 >>> 32), .int .w64 m2', .int .w64 (sliceBase vBase baseOff + 80#64),
         .int .w64 (sliceBase vBase baseOff), .int .w64 (if pairLt64 u7 u4 = true then 32#64 else 56#64),
         .int .w64 (sliceBase vBase baseOff + 40#64), .int .w64 m1',
         .int .w64 (sliceBase vBase baseOff + 56#64), .int .w64 m7,
         .int .w64 (sliceBase vBase baseOff + 64#64), .int .w64 80#64,
         .int .w64 (sliceBase vBase baseOff + if pairLt64 u5 u0 = true then 0#64 else 40#64),
         .bool (!pairLt64 u10 u9),
         .int .w64 (sliceBase vBase baseOff + if pairLt64 u8 u3 = true then 24#64 else 64#64), .int .w64 72#64,
         .int .w64 u1, .int .w64 m0',
         .int .w64 (sliceBase vBase baseOff + if pairLt64 u7 u4 = true then 32#64 else 56#64),
         .int .w64 (sliceBase vBase baseOff + 48#64),
         .int .w64 (if pairLt64 u11 u6 = true then 88#64 else 48#64),
         .int .w64 (if pairLt64 u8 u3 = true then 24#64 else 64#64),
         .int .w64 (if pairLt64 u11 u6 = true then 48#64 else 88#64)] [] m23) :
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
       .int .w64 (sliceBase vBase baseOff + 80#64)] [] m2 := by
  unfold spB2_21 at hinv
  net_step_straight hinv
  net_step_straight hinv
  exact h23 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by net_close_applyNet sort13NetC1) (by assumption) (by assumption) (by assumption) (by assumption) hinv

set_option maxRecDepth 4096 in
private theorem sort13_part3b
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {vBase : BitVec 64} {totalLen baseOff : Nat} {bsPre bsPost : List (BitVec 8)}
    {u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 z5 m7 m2' m1' m0' : BitVec 64} {m23 : BufMem}
    {midPtr mid totBv curLen : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    (hm7 : cmin64 u0 u5 = m7) (hm2 : cmin64 u4 u7 = m2') (hm1 : cmin64 u3 u8 = m1') (hm0 : cmin64 u9 u10 = m0')
    (hinv : NetInv (ab 0) vBase totalLen baseOff 13 bsPre bsPost
      [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]
      (spB2_23 midPtr vBase mid totBv curLen (sliceBase vBase baseOff) u1 u2 z5 u6 u11) m23)
    (h25 : ∀ w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 k6 k1 k0 s12 s18 s22 s24 (s15 : BitVec 32) m3,
      [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12] =
        applyNet64 sort13NetC2 [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12] →
      cmin64 w6 w9 = k6 → cmax64 w6 w9 = k1 → cmin64 w1 w3 = k0 →
      NetInv (ab 0) vBase totalLen baseOff 13 bsPre bsPost
        [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12]
        (spB2_25 midPtr vBase mid totBv curLen (sliceBase vBase baseOff) s12 s18 s22 s24 w10 w11 s15) m3 →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 25
        [.int .w64 w4, .int .w64 (sliceBase vBase baseOff + 48#64),
         .int .w64 (sliceBase vBase baseOff),
         .int .w64 (if pairLt64 w11 w10 = true then 80#64 else 88#64),
         .int .w64 (sliceBase vBase baseOff + 32#64),
         .int .w64 (sliceBase vBase baseOff + 48#64), .int .w64 w2,
         .int .w64 ((w5.truncate 32).zeroExtend 64),
         .int .w64 ((k1.truncate 32).zeroExtend 64),
         .int .w64 (sliceBase vBase baseOff + 16#64),
         .int .w64 (sliceBase vBase baseOff + 24#64),
         .int .w64 (sliceBase vBase baseOff + 56#64), .int .w64 k0,
         .int .w64 (sliceBase vBase baseOff + 64#64),
         .int .w64 (sliceBase vBase baseOff + if pairLt64 w3 w1 = true then 8#64 else 24#64),
         .int .w64 (sliceBase vBase baseOff + 88#64),
         .int .w64 (sliceBase vBase baseOff + if pairLt64 w9 w6 = true then 48#64 else 72#64),
         .int .w64 (w4 >>> 32), .int .w64 (sliceBase vBase baseOff + 8#64), .int .w64 k6,
         .int .w64 (sliceBase vBase baseOff + if pairLt64 w11 w10 = true then 88#64 else 80#64),
         .int .w64 (sliceBase vBase baseOff + 80#64),
         .int .w64 (sliceBase vBase baseOff + if pairLt64 w8 w7 = true then 64#64 else 56#64),
         .int .w64 48#64,
         .int .w64 (sliceBase vBase baseOff + if pairLt64 w8 w7 = true then 56#64 else 64#64),
         .int .w64 (if pairLt64 w8 w7 = true then 56#64 else 64#64),
         .int .w64 (if pairLt64 w3 w1 = true then 8#64 else 24#64),
         .int .w64 (((w5 >>> 32).truncate 32).zeroExtend 64)] [] m3) :
    BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 23
      [.int .w64 (u1 >>> 32), .int .w64 m2', .int .w64 (sliceBase vBase baseOff + 80#64),
       .int .w64 (sliceBase vBase baseOff), .int .w64 (if pairLt64 u7 u4 = true then 32#64 else 56#64),
       .int .w64 (sliceBase vBase baseOff + 40#64), .int .w64 m1',
       .int .w64 (sliceBase vBase baseOff + 56#64), .int .w64 m7,
       .int .w64 (sliceBase vBase baseOff + 64#64), .int .w64 80#64,
       .int .w64 (sliceBase vBase baseOff + if pairLt64 u5 u0 = true then 0#64 else 40#64),
       .bool (!pairLt64 u10 u9),
       .int .w64 (sliceBase vBase baseOff + if pairLt64 u8 u3 = true then 24#64 else 64#64), .int .w64 72#64,
       .int .w64 u1, .int .w64 m0',
       .int .w64 (sliceBase vBase baseOff + if pairLt64 u7 u4 = true then 32#64 else 56#64),
       .int .w64 (sliceBase vBase baseOff + 48#64),
       .int .w64 (if pairLt64 u11 u6 = true then 88#64 else 48#64),
       .int .w64 (if pairLt64 u8 u3 = true then 24#64 else 64#64),
       .int .w64 (if pairLt64 u11 u6 = true then 48#64 else 88#64)] [] m23 := by
  unfold spB2_23 at hinv
  net_step_straight hinv
  net_step_straight hinv
  exact h25 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by net_close_applyNet sort13NetC2) (by assumption) (by assumption) (by assumption) hinv

public theorem sort13_part3
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {vBase : BitVec 64} {totalLen baseOff : Nat} {bsPre bsPost : List (BitVec 8)}
    {z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 h9 h4 h1 h3 h2 h0 : BitVec 64} {m2 : BufMem}
    {midPtr mid totBv curLen : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    (hh9 : cmin64 z7 z8 = h9) (hh4 : cmax64 z7 z8 = h4)
    (hh1 : cmin64 z9 z10 = h1) (hh3 : cmax64 z9 z10 = h3)
    (hh2 : cmin64 z11 z12 = h2) (hh0 : cmax64 z11 z12 = h0)
    (hinv : NetInv (ab 0) vBase totalLen baseOff 13 bsPre bsPost
      [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12]
      (spB2_21 midPtr vBase mid totBv curLen (sliceBase vBase baseOff) z1 z2 z5) m2)
    (h25 : ∀ w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 k6 k1 k0 s12 s18 s22 s24 (s15 : BitVec 32) m3,
      [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12] =
        applyNet64 sort13NetC [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12] →
      cmin64 w6 w9 = k6 → cmax64 w6 w9 = k1 → cmin64 w1 w3 = k0 →
      NetInv (ab 0) vBase totalLen baseOff 13 bsPre bsPost
        [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12]
        (spB2_25 midPtr vBase mid totBv curLen (sliceBase vBase baseOff) s12 s18 s22 s24 w10 w11 s15) m3 →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 25
        [.int .w64 w4, .int .w64 (sliceBase vBase baseOff + 48#64),
         .int .w64 (sliceBase vBase baseOff),
         .int .w64 (if pairLt64 w11 w10 = true then 80#64 else 88#64),
         .int .w64 (sliceBase vBase baseOff + 32#64),
         .int .w64 (sliceBase vBase baseOff + 48#64), .int .w64 w2,
         .int .w64 ((w5.truncate 32).zeroExtend 64),
         .int .w64 ((k1.truncate 32).zeroExtend 64),
         .int .w64 (sliceBase vBase baseOff + 16#64),
         .int .w64 (sliceBase vBase baseOff + 24#64),
         .int .w64 (sliceBase vBase baseOff + 56#64), .int .w64 k0,
         .int .w64 (sliceBase vBase baseOff + 64#64),
         .int .w64 (sliceBase vBase baseOff + if pairLt64 w3 w1 = true then 8#64 else 24#64),
         .int .w64 (sliceBase vBase baseOff + 88#64),
         .int .w64 (sliceBase vBase baseOff + if pairLt64 w9 w6 = true then 48#64 else 72#64),
         .int .w64 (w4 >>> 32), .int .w64 (sliceBase vBase baseOff + 8#64), .int .w64 k6,
         .int .w64 (sliceBase vBase baseOff + if pairLt64 w11 w10 = true then 88#64 else 80#64),
         .int .w64 (sliceBase vBase baseOff + 80#64),
         .int .w64 (sliceBase vBase baseOff + if pairLt64 w8 w7 = true then 64#64 else 56#64),
         .int .w64 48#64,
         .int .w64 (sliceBase vBase baseOff + if pairLt64 w8 w7 = true then 56#64 else 64#64),
         .int .w64 (if pairLt64 w8 w7 = true then 56#64 else 64#64),
         .int .w64 (if pairLt64 w3 w1 = true then 8#64 else 24#64),
         .int .w64 (((w5 >>> 32).truncate 32).zeroExtend 64)] [] m3) :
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
       .int .w64 (sliceBase vBase baseOff + 80#64)] [] m2 := by
  refine sort13_part3a hh9 hh4 hh1 hh3 hh2 hh0 hinv fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 m7 m2' m1' m0' m23 hC1 hm7 hm2 hm1 hm0 hinv23 => ?_
  refine sort13_part3b hm7 hm2 hm1 hm0 hinv23 fun w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 k6 k1 k0 s12 s18 s22 s24 s15 m3 hC2 hk6 hk1 hk0 hinv3 => ?_
  exact h25 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 k6 k1 k0 s12 s18 s22 s24 s15 m3
    (by rw [sort13NetC_eq_append, applyNet64_append, ← hC1]; exact hC2) hk6 hk1 hk0 hinv3

end VerifiedLibraries.RustStd.Sort.QuicksortU32U32
