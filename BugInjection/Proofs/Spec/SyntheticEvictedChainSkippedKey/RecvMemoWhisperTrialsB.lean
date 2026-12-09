/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk2

/-!
# Fresh-Chain `whisperTrials` Lookup Table and Checker

Defines `newChainRows`, `lookupNewChain`, and `newChainCheck` used by `RecvMemoRealCheck` and
`EvictedChainSkippedKey.NodesMemoCol`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoWhisperTrialsB

open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagData (dagSize dagOp)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrials
  (isKdfOp isConcatOp allSeedTuples)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk0 (checkDhRand)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalkSend (getSendRow)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk1 (meta0 stateMetas)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk2 (whisperMsgMeta)

abbrev NewChainRow := Nat × Nat × Nat × Bool × Nat × Nat × Nat × Nat × Nat × Nat × Nat

def newChainRows : List NewChainRow := [
  (93, 67, 156, true, 158, 159, 160, 161, 162, 170, 169), (160, 156, 156, false, 208, 209, 210, 211, 212, 214, 213),
  (93, 67, 249, true, 277, 278, 279, 280, 281, 283, 282), (160, 156, 249, true, 251, 252, 253, 254, 255, 263, 262),
  (253, 249, 249, false, 358, 359, 360, 361, 362, 364, 363), (93, 67, 405, true, 433, 434, 435, 436, 437, 439, 438),
  (160, 156, 405, true, 488, 489, 490, 491, 492, 494, 493), (253, 249, 405, true, 407, 408, 409, 410, 411, 419, 418),
  (409, 405, 405, false, 585, 586, 587, 588, 589, 591, 590), (93, 67, 640, true, 668, 669, 670, 671, 672, 674, 673),
  (160, 156, 640, true, 733, 734, 735, 736, 737, 739, 738), (253, 249, 640, true, 796, 797, 798, 799, 800, 802, 801),
  (409, 405, 640, true, 642, 643, 644, 645, 646, 654, 653), (644, 640, 640, false, 907, 908, 909, 910, 911, 913, 912),
  (93, 67, 970, true, 998, 999, 1000, 1001, 1002, 1004, 1003), (160, 156, 970, true, 1069, 1070, 1071, 1072, 1073, 1075, 1074),
  (253, 249, 970, true, 1142, 1143, 1144, 1145, 1146, 1148, 1147), (409, 405, 970, true, 1213, 1214, 1215, 1216, 1217, 1219, 1218),
  (644, 640, 970, true, 972, 973, 974, 975, 976, 984, 983), (974, 970, 970, false, 1340, 1341, 1342, 1343, 1344, 1346, 1345),
  (93, 67, 1411, true, 1439, 1440, 1441, 1442, 1443, 1445, 1444), (160, 156, 1411, true, 1520, 1521, 1522, 1523, 1524, 1526, 1525),
  (253, 249, 1411, true, 1599, 1600, 1601, 1602, 1603, 1605, 1604), (409, 405, 1411, true, 1678, 1679, 1680, 1681, 1682, 1684, 1683),
  (644, 640, 1411, true, 1757, 1758, 1759, 1760, 1761, 1763, 1762), (974, 970, 1411, true, 1413, 1414, 1415, 1416, 1417, 1425, 1424),
  (1415, 1411, 1411, false, 1900, 1901, 1902, 1903, 1904, 1906, 1905), (93, 67, 1979, true, 2007, 2008, 2009, 2010, 2011, 2013, 2012),
  (160, 156, 1979, true, 2094, 2095, 2096, 2097, 2098, 2100, 2099), (253, 249, 1979, true, 2183, 2184, 2185, 2186, 2187, 2189, 2188),
  (409, 405, 1979, true, 2270, 2271, 2272, 2273, 2274, 2276, 2275), (644, 640, 1979, true, 2357, 2358, 2359, 2360, 2361, 2363, 2362),
  (974, 970, 1979, true, 2444, 2445, 2446, 2447, 2448, 2450, 2449), (1415, 1411, 1979, true, 1981, 1982, 1983, 1984, 1985, 1993, 1992),
  (1983, 1979, 1979, false, 2603, 2604, 2605, 2606, 2607, 2609, 2608), (93, 67, 2690, true, 2718, 2719, 2720, 2721, 2722, 2724, 2723),
  (160, 156, 2690, true, 2815, 2816, 2817, 2818, 2819, 2821, 2820), (253, 249, 2690, true, 2910, 2911, 2912, 2913, 2914, 2916, 2915),
  (409, 405, 2690, true, 3005, 3006, 3007, 3008, 3009, 3011, 3010), (644, 640, 2690, true, 3100, 3101, 3102, 3103, 3104, 3106, 3105),
  (974, 970, 2690, true, 3195, 3196, 3197, 3198, 3199, 3201, 3200), (1415, 1411, 2690, true, 3290, 3291, 3292, 3293, 3294, 3296, 3295),
  (1983, 1979, 2690, true, 2692, 2693, 2694, 2695, 2696, 2704, 2703), (2694, 2690, 2690, false, 3465, 3466, 3467, 3468, 3469, 3471, 3470),
  (93, 67, 3560, true, 3588, 3589, 3590, 3591, 3592, 3594, 3593), (160, 156, 3560, true, 3691, 3692, 3693, 3694, 3695, 3697, 3696),
  (253, 249, 3560, true, 3796, 3797, 3798, 3799, 3800, 3802, 3801), (409, 405, 3560, true, 3899, 3900, 3901, 3902, 3903, 3905, 3904),
  (644, 640, 3560, true, 4002, 4003, 4004, 4005, 4006, 4008, 4007), (974, 970, 3560, true, 4105, 4106, 4107, 4108, 4109, 4111, 4110),
  (1415, 1411, 3560, true, 4208, 4209, 4210, 4211, 4212, 4214, 4213), (1983, 1979, 3560, true, 4311, 4312, 4313, 4314, 4315, 4317, 4316),
  (2694, 2690, 3560, true, 3562, 3563, 3564, 3565, 3566, 3574, 3573), (3564, 3560, 3560, false, 4502, 4503, 4504, 4505, 4506, 4508, 4507),
  (93, 67, 4605, true, 4633, 4634, 4635, 4636, 4637, 4639, 4638), (160, 156, 4605, true, 4746, 4747, 4748, 4749, 4750, 4752, 4751),
  (253, 249, 4605, true, 4857, 4858, 4859, 4860, 4861, 4863, 4862), (409, 405, 4605, true, 4968, 4969, 4970, 4971, 4972, 4974, 4973),
  (644, 640, 4605, true, 5079, 5080, 5081, 5082, 5083, 5085, 5084), (974, 970, 4605, true, 5190, 5191, 5192, 5193, 5194, 5196, 5195),
  (1415, 1411, 4605, true, 5301, 5302, 5303, 5304, 5305, 5307, 5306), (1983, 1979, 4605, true, 5412, 5413, 5414, 5415, 5416, 5418, 5417),
  (2694, 2690, 4605, true, 5523, 5524, 5525, 5526, 5527, 5529, 5528), (3564, 3560, 4605, true, 4607, 4608, 4609, 4610, 4611, 4619, 4618),
  (4609, 4605, 4605, false, 5730, 5731, 5732, 5733, 5734, 5736, 5735), (93, 67, 67, false, 5850, 5851, 5852, 5853, 5854, 5856, 5855),
  (253, 249, 67, false, 277, 6059, 6060, 6061, 6062, 6064, 6063), (644, 640, 67, false, 668, 6169, 6170, 6171, 6172, 6174, 6173),
  (1415, 1411, 67, false, 1439, 6279, 6280, 6281, 6282, 6284, 6283), (2694, 2690, 67, false, 2718, 6389, 6390, 6391, 6392, 6394, 6393),
  (4609, 4605, 67, false, 4633, 6499, 6500, 6501, 6502, 6504, 6503), (5845, 5841, 67, false, 6609, 6610, 6611, 6612, 6613, 6615, 6614)
]

def lookupNewChain (rk_id sk_id msg_sk : Nat) :
    Bool × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  match newChainRows.find? (fun r =>
    r.1 == rk_id && r.2.1 == sk_id && r.2.2.1 == msg_sk) with
  | some (_, _, _, sym, dh, prk, rk2, c2, cks, nck, sd) =>
    (sym, dh, prk, rk2, c2, cks, nck, sd)
  | none => (false, 0, 0, 0, 0, 0, 0, 0)

def newChainCheck (k i : Nat) : Bool :=
  let m := stateMetas.getD i meta0
  let msg_ts := (whisperMsgMeta k).1
  let msg_sk := (whisperMsgMeta k).2
  let j := if k = 24 then 0 else (k - 5) / 2 + 2
  let msg_pk := (getSendRow j).pk_id
  let nSalts := if k = 24 then 13 else (k - 5) / 2 + 4
  let pIk_id := if m.isBob then 30 else 31
  let mIk_id := if m.isBob then 31 else 30
  let wire_id := (getSendRow j).wire_id
  m.chains.any (fun cm => decide (cm.ts = msg_ts)) ||
  let (sym, dh_id, prk_id, rk2_id, c2_id, cks_id, nck_id, seed_id) :=
    lookupNewChain m.rk_id m.sk_id msg_sk
  (if sym then checkDhRand m.sk_id m.pk_id msg_sk msg_pk dh_id m.dhs_ts msg_ts
   else checkDhRand msg_sk msg_pk m.sk_id m.pk_id dh_id msg_ts m.dhs_ts) &&
  (decide (prk_id < dagSize) && isKdfOp (dagOp prk_id) m.rk_id dh_id) &&
  (decide (rk2_id < dagSize) && isKdfOp (dagOp rk2_id) prk_id 16) &&
  (decide (c2_id < dagSize) && isConcatOp (dagOp c2_id) rk2_id 17) &&
  (decide (cks_id < dagSize) && isKdfOp (dagOp cks_id) prk_id c2_id) &&
  (decide (seed_id < dagSize) && isKdfOp (dagOp seed_id) cks_id 2) &&
  (decide (nck_id < dagSize) && isKdfOp (dagOp nck_id) cks_id 3) &&
  decide ((nSalts, seed_id, pIk_id, mIk_id, wire_id) ∈ allSeedTuples)

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoWhisperTrialsB
