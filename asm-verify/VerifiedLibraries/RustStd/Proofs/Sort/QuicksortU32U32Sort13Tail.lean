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

private def sort13NetD1 : List (Nat × Nat) :=
  [(6, 9), (7, 8), (10, 11), (1, 3), (2, 4), (5, 6), (9, 10), (1, 2)]

private def sort13NetD2 : List (Nat × Nat) :=
  [(3, 4), (5, 7), (6, 8), (2, 3), (4, 5), (6, 7), (8, 9), (3, 4), (5, 6)]

private theorem sort13NetD_eq_append : sort13NetD = sort13NetD1 ++ sort13NetD2 := rfl

set_option maxRecDepth 4096 in
private theorem sort13_part4a
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {vBase : BitVec 64} {totalLen baseOff : Nat} {bsPre bsPost : List (BitVec 8)}
    {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 k6 k1 k0 s12 s18 s22 s24 : BitVec 64}
    {s15 : BitVec 32} {m3 : BufMem}
    {midPtr mid totBv curLen : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    (hk6 : cmin64 w6 w9 = k6) (hk1 : cmax64 w6 w9 = k1) (hk0 : cmin64 w1 w3 = k0)
    (hinv : NetInv (ab 0) vBase totalLen baseOff 13 bsPre bsPost
      [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12]
      (spB2_25 midPtr vBase mid totBv curLen (sliceBase vBase baseOff) s12 s18 s22 s24 w10 w11 s15) m3)
    (h27 : ∀ u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 m2' m1' m0' m27,
      [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12] =
        applyNet64 sort13NetD1 [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12] →
      cmin64 u5 u7 = m2' → cmin64 u3 u4 = m1' → cmax64 u3 u4 = m0' →
      NetInv (ab 0) vBase totalLen baseOff 13 bsPre bsPost
        [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]
        (spB2_25 midPtr vBase mid totBv curLen (sliceBase vBase baseOff) s12 s18 s22 s24 w10 w11 s15) m27 →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 27
        [.int .w64 (((u2 >>> 32).truncate 32).zeroExtend 64),
         .int .w64 (sliceBase vBase baseOff + 48#64), .int .w64 (sliceBase vBase baseOff),
         .int .w64 (if pairLt64 u7 u5 = true then 40#64 else 56#64),
         .int .w64 (sliceBase vBase baseOff + 32#64), .int .w64 (sliceBase vBase baseOff + 48#64),
         .int .w64 (sliceBase vBase baseOff + 56#64), .int .w64 u9,
         .int .w64 (sliceBase vBase baseOff + 16#64), .int .w64 (sliceBase vBase baseOff + 24#64),
         .int .w64 (sliceBase vBase baseOff + 40#64), .int .w64 ((u2.truncate 32).zeroExtend 64),
         .int .w64 (sliceBase vBase baseOff + 64#64), .int .w64 64#64,
         .int .w64 (sliceBase vBase baseOff + 24#64), .int .w64 48#64, .bool (!pairLt64 u8 u6),
         .int .w64 m1', .int .w64 (sliceBase vBase baseOff + if pairLt64 u7 u5 = true then 40#64 else 56#64),
         .int .w64 (m2' >>> 32), .int .w64 (sliceBase vBase baseOff + 32#64),
         .int .w64 ((m0'.truncate 32).zeroExtend 64), .int .w64 m2',
         .int .w64 (sliceBase vBase baseOff + if pairLt64 u4 u3 = true then 24#64 else 32#64)] [] m27) :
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
       .int .w64 (((w5 >>> 32).truncate 32).zeroExtend 64)] [] m3 := by
  unfold spB2_25 at hinv
  net_step_straight hinv
  net_step_straight hinv
  exact h27 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by net_close_applyNet sort13NetD1) (by assumption) (by assumption) (by assumption) hinv

set_option maxRecDepth 4096 in
private theorem sort13_part4b
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {vBase : BitVec 64} {totalLen baseOff : Nat} {bsPre bsPost : List (BitVec 8)}
    {u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 m2' m1' m0' s12 s18 s22 s24 w10 w11 : BitVec 64}
    {s15 : BitVec 32} {m27 : BufMem}
    {midPtr mid totBv curLen : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    (hm2 : cmin64 u5 u7 = m2') (hm1 : cmin64 u3 u4 = m1') (hm0 : cmax64 u3 u4 = m0')
    (hinv : NetInv (ab 0) vBase totalLen baseOff 13 bsPre bsPost
      [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]
      (spB2_25 midPtr vBase mid totBv curLen (sliceBase vBase baseOff) s12 s18 s22 s24 w10 w11 s15) m27)
    (h46 : ∀ v0 v1 sp' m',
      NetInv (ab 0) vBase totalLen baseOff 13 bsPre bsPost
        (applyNet64 sort13NetD2 [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]) sp' m' →
      SpB2Ok sp' midPtr vBase mid totBv →
      sp'.getD 44 none = some (curLen.truncate 32) →
      sp'.getD 45 none = some ((curLen >>> 32).truncate 32) →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 46
        [.int .w64 v0, .int .w64 v1, .int .w64 (sliceBase vBase baseOff), .int .w64 totBv,
         .int .w64 vBase, .int .w64 16#64, .int .w64 midPtr, .int .w64 13#64] [] m') :
    BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 27
      [.int .w64 (((u2 >>> 32).truncate 32).zeroExtend 64),
       .int .w64 (sliceBase vBase baseOff + 48#64), .int .w64 (sliceBase vBase baseOff),
       .int .w64 (if pairLt64 u7 u5 = true then 40#64 else 56#64),
       .int .w64 (sliceBase vBase baseOff + 32#64), .int .w64 (sliceBase vBase baseOff + 48#64),
       .int .w64 (sliceBase vBase baseOff + 56#64), .int .w64 u9,
       .int .w64 (sliceBase vBase baseOff + 16#64), .int .w64 (sliceBase vBase baseOff + 24#64),
       .int .w64 (sliceBase vBase baseOff + 40#64), .int .w64 ((u2.truncate 32).zeroExtend 64),
       .int .w64 (sliceBase vBase baseOff + 64#64), .int .w64 64#64,
       .int .w64 (sliceBase vBase baseOff + 24#64), .int .w64 48#64, .bool (!pairLt64 u8 u6),
       .int .w64 m1', .int .w64 (sliceBase vBase baseOff + if pairLt64 u7 u5 = true then 40#64 else 56#64),
       .int .w64 (m2' >>> 32), .int .w64 (sliceBase vBase baseOff + 32#64),
       .int .w64 ((m0'.truncate 32).zeroExtend 64), .int .w64 m2',
       .int .w64 (sliceBase vBase baseOff + if pairLt64 u4 u3 = true then 24#64 else 32#64)] [] m27 := by
  unfold spB2_25 at hinv
  net_step_straight hinv
  net_step_straight hinv
  net_step_straight hinv
  have hinv' : NetInv (ab 0) vBase totalLen baseOff 13 bsPre bsPost
      (applyNet64 sort13NetD2 [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]) _ _ :=
    hinv.cast_xs (by net_close_applyNet sort13NetD2)
  exact h46 _ _ _ _ hinv'
    ⟨by net_eval_sp, by net_eval_sp, by net_eval_sp, by net_eval_sp,
     by net_eval_sp, by net_eval_sp, by net_eval_sp, by net_eval_sp⟩
    (by net_eval_sp) (by net_eval_sp)

public theorem sort13_part4
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {vBase : BitVec 64} {totalLen baseOff : Nat} {bsPre bsPost : List (BitVec 8)}
    {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 k6 k1 k0 s12 s18 s22 s24 : BitVec 64}
    {s15 : BitVec 32} {m3 : BufMem}
    {midPtr mid totBv curLen : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    (hk6 : cmin64 w6 w9 = k6) (hk1 : cmax64 w6 w9 = k1) (hk0 : cmin64 w1 w3 = k0)
    (hinv : NetInv (ab 0) vBase totalLen baseOff 13 bsPre bsPost
      [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12]
      (spB2_25 midPtr vBase mid totBv curLen (sliceBase vBase baseOff) s12 s18 s22 s24 w10 w11 s15) m3)
    (h46 : ∀ v0 v1 sp' m',
      NetInv (ab 0) vBase totalLen baseOff 13 bsPre bsPost
        (applyNet64 sort13NetD [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12]) sp' m' →
      SpB2Ok sp' midPtr vBase mid totBv →
      sp'.getD 44 none = some (curLen.truncate 32) →
      sp'.getD 45 none = some ((curLen >>> 32).truncate 32) →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 46
        [.int .w64 v0, .int .w64 v1, .int .w64 (sliceBase vBase baseOff), .int .w64 totBv,
         .int .w64 vBase, .int .w64 16#64, .int .w64 midPtr, .int .w64 13#64] [] m') :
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
       .int .w64 (((w5 >>> 32).truncate 32).zeroExtend 64)] [] m3 := by
  refine sort13_part4a hk6 hk1 hk0 hinv fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 m2' m1' m0' m27 hD1 hm2 hm1 hm0 hinv27 => ?_
  refine sort13_part4b hm2 hm1 hm0 hinv27 fun v0 v1 sp' m' hinv2 hsp2 h44 h45 => ?_
  have hinv' : NetInv (ab 0) vBase totalLen baseOff 13 bsPre bsPost
      (applyNet64 sort13NetD [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12]) sp' m' := by
    rw [sort13NetD_eq_append, applyNet64_append, ← hD1]; exact hinv2
  exact h46 v0 v1 sp' m' hinv' hsp2 h44 h45

end VerifiedLibraries.RustStd.Sort.QuicksortU32U32
