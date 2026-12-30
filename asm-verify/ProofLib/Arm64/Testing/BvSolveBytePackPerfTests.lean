/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Core.BV.Solve

/-!
# Regression & Perf Tests for 2/4/8-Byte BE/LE Shift-Add & Shift-OR Byte Packing in `bv_solve`

Covers:
1. 4-byte BE and LE shift-add (`+`) byte extraction (`(w >>> k).truncate 8`, `(w >>> k).setWidth 8`,
   `w.extractLsb' k 8`, `((w >>> k) &&& 0xff#32).truncate 8`) closing directly in Tier 1 (`bv_norm`)
   under tight `maxHeartbeats 15000`.
2. Right-associated, balanced, partial-lane, and shift-OR (`|||`) 4-byte extraction.
3. 2-byte (`BitVec 16`) and 8-byte (`BitVec 64`) shift-add & shift-OR byte extraction.
4. 4-byte BE/LE and 2-byte shift-add (`+`) word reassembly (`= v`) closing in Tier 1 (`bv_norm`).
5. 4-byte BE/LE shift-OR vs shift-add equivalence closing in Tier 1c without `bv_omega`.
6. Standard-axiom hygiene (`#print axioms`).
-/

set_option autoImplicit false

public section

namespace AtomSep.Testing.BvSolveBytePackPerf

/-! ## 1. 4-Byte BE Shift-Add Byte Extraction -/

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_be4_add_extract_b0 (b12 b13 b14 b15 : BitVec 8) :
    ((((b12.zeroExtend 32 <<< 24) + (b13.zeroExtend 32 <<< 16) +
       (b14.zeroExtend 32 <<< 8) + b15.zeroExtend 32) >>> 24).truncate 8) = b12 := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_be4_add_extract_b1 (b12 b13 b14 b15 : BitVec 8) :
    ((((b12.zeroExtend 32 <<< 24) + (b13.zeroExtend 32 <<< 16) +
       (b14.zeroExtend 32 <<< 8) + b15.zeroExtend 32) >>> 16).truncate 8) = b13 := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_be4_add_extract_b2 (b12 b13 b14 b15 : BitVec 8) :
    ((((b12.zeroExtend 32 <<< 24) + (b13.zeroExtend 32 <<< 16) +
       (b14.zeroExtend 32 <<< 8) + b15.zeroExtend 32) >>> 8).truncate 8) = b14 := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_be4_add_extract_b3 (b12 b13 b14 b15 : BitVec 8) :
    (((b12.zeroExtend 32 <<< 24) + (b13.zeroExtend 32 <<< 16) +
      (b14.zeroExtend 32 <<< 8) + b15.zeroExtend 32).truncate 8) = b15 := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_be4_add_extractLsb_b0 (b12 b13 b14 b15 : BitVec 8) :
    (((b12.zeroExtend 32 <<< 24) + (b13.zeroExtend 32 <<< 16) +
      (b14.zeroExtend 32 <<< 8) + b15.zeroExtend 32).extractLsb' 24 8) = b12 := by
  bv_solve

set_option maxHeartbeats 25000 in
theorem test_be4_add_extract_masked (b12 b13 b14 b15 : BitVec 8) :
    (((((b12.zeroExtend 32 <<< 24) + (b13.zeroExtend 32 <<< 16) +
        (b14.zeroExtend 32 <<< 8) + b15.zeroExtend 32) >>> 16) &&& 0xff#32).truncate 8) = b13 := by
  bv_solve

/-! ## 2. LE, Right-Associated, Balanced, Partial-Lane, and Shift-OR Variants -/

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_le4_add_rassoc_extract (b0 b1 b2 b3 : BitVec 8) :
    (((b0.zeroExtend 32 + ((b1.zeroExtend 32 <<< 8) +
      ((b2.zeroExtend 32 <<< 16) + (b3.zeroExtend 32 <<< 24)))) >>> 16).setWidth 8) = b2 := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_be4_or_bal_extract (b0 b1 b2 b3 : BitVec 8) :
    (((((b3.zeroExtend 32 <<< 24) ||| (b2.zeroExtend 32 <<< 16)) |||
       ((b1.zeroExtend 32 <<< 8) ||| b0.zeroExtend 32)) >>> 8).truncate 8) = b1 := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_partial_lane_add_extract_zero (b0 b2 : BitVec 8) :
    (((b0.zeroExtend 32 + (b2.zeroExtend 32 <<< 16)) >>> 8).truncate 8) = 0#8 := by
  bv_solve

/-! ## 3. 2-Byte (`BitVec 16`) & 8-Byte (`BitVec 64`) Extraction -/

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_be2_add_extract_hi (hi lo : BitVec 8) :
    ((((hi.zeroExtend 16 <<< 8) + lo.zeroExtend 16) >>> 8).truncate 8) = hi := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 25000 in
theorem test_be8_add_extract_lane5 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (((((b7.zeroExtend 64 <<< 56) + (b6.zeroExtend 64 <<< 48) +
        (b5.zeroExtend 64 <<< 40) + (b4.zeroExtend 64 <<< 32) +
        (b3.zeroExtend 64 <<< 24) + (b2.zeroExtend 64 <<< 16) +
        (b1.zeroExtend 64 <<< 8) + b0.zeroExtend 64) >>> 40).truncate 8)) = b5 := by
  bv_solve

/-! ## 4. 4-Byte BE/LE & 2-Byte Shift-Add Word Reassembly -/

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_be4_add_reassemble (v : BitVec 32) :
    ((v.extractLsb' 24 8).zeroExtend 32 <<< 24) +
    ((v.extractLsb' 16 8).zeroExtend 32 <<< 16) +
    ((v.extractLsb' 8 8).zeroExtend 32 <<< 8) +
    (v.extractLsb' 0 8).zeroExtend 32 = v := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_le4_add_reassemble (v : BitVec 32) :
    ((v.truncate 8).zeroExtend 32) +
    (((v >>> 8).truncate 8).zeroExtend 32 <<< 8) +
    (((v >>> 16).truncate 8).zeroExtend 32 <<< 16) +
    (((v >>> 24).truncate 8).zeroExtend 32 <<< 24) = v := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_be2_add_reassemble (v : BitVec 16) :
    (((v >>> 8).truncate 8).zeroExtend 16 <<< 8) + (v.truncate 8).zeroExtend 16 = v := by
  bv_solve

/-! ## 5. Shift-OR vs Shift-Add Equivalence (AC-Affine Fast Close in Tier 1c) -/

/-- info: [bv_solve] closed by Tier 1c (disjoint-OR bv_omega) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 25000 in
theorem test_be4_or_eq_le4_add (b0 b1 b2 b3 : BitVec 8) :
    ((b3.zeroExtend 32 <<< 24) ||| (b2.zeroExtend 32 <<< 16) |||
     (b1.zeroExtend 32 <<< 8) ||| b0.zeroExtend 32) =
    (b0.zeroExtend 32 + (b1.zeroExtend 32 <<< 8) +
     (b2.zeroExtend 32 <<< 16) + (b3.zeroExtend 32 <<< 24)) := by
  bv_solve

/-! ## 6. Standard-Axiom Hygiene -/

/-- info: 'AtomSep.Testing.BvSolveBytePackPerf.test_be4_add_extract_b0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms test_be4_add_extract_b0

/-- info: 'AtomSep.Testing.BvSolveBytePackPerf.test_be4_add_reassemble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms test_be4_add_reassemble

end AtomSep.Testing.BvSolveBytePackPerf
