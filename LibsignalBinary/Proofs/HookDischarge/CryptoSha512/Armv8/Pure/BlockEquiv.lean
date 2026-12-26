/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Defs
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Pure.OpsEquiv -- proof-setup: allow-public-import
import ProofLib.Arm64

/-!
# Single-Block & Multi-Block ARMv8 Hardware SHA-512 Equivalence (`Armv8.Pure.BlockEquiv`)

Proves that `armv8Sha512InnerIter` advances 16 rounds (`8` double-rounds) of the FIPS 180-4 SHA-512
state and message schedule, that `armv8Sha512Block128` agrees with `Sha512Ref.sha512CompressState`
on every 128-byte block, and that `armv8Sha512FoldBlocks` over `chunks128 bs` agrees with
`(chunks128 bs).foldl sha512CompressState st` both on packed 128-bit register quadruples and on
64-byte little-endian `sha512StateBytesLE` buffers.
-/

public section

set_option autoImplicit false

namespace LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Pure.BlockEquiv

open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs
  (bytesToU128LE u128ToBytesLE)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Defs
  (u128OfU64sLE simdRev64 simdAdd2D sha512DoubleRound sha512SchedStep sha512KPair
   armv8Sha512InnerIter armv8Sha512Block128 packSha512State128)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Pure.OpsEquiv
  (simdAdd2D_u128OfU64sLE packWords8 packSha512State128_eq_packWords8 packSha512State128_bytes
   sha512WPair simdRev64_bytesToU128LE_slice sha512SchedStep_sha512WPair_idx
   sha512DoubleRound_pair)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Ref
  (sha512K beU64OfBytes sha512Schedule sha512Round sha512CompressBlock sha512CompressState
   sha512CompressState_toList)
open LibsignalBinary.Proofs.Crypto.Sha2.Sha512RoundDefs
  (sha512W sha512Schedule_getD_eq_sha512W)
open CryptoVerification.E2E (Sha512State sha512StateBytesLE chunks128)

private theorem bv_add_left_comm {w : Nat} (a b c : BitVec w) : a + (b + c) = b + (a + c) := by
  rw [← BitVec.add_assoc, BitVec.add_comm a b, BitVec.add_assoc]

local macro "bv_lin" : tactic =>
  `(tactic| simp only [BitVec.add_assoc, BitVec.add_comm, bv_add_left_comm])

/-! ## 1. Partial Round Prefix (`sha512RoundsUpTo`) & Schedule Window (`sha512SchedWindow`) -/

/-- Run the first `n` rounds (`0..n-1`) of FIPS 180-4 SHA-512 compression on working state `ws`. -/
@[expose] def sha512RoundsUpTo (ws : List (BitVec 64)) (blk : List (BitVec 8))
    (n : Nat) : List (BitVec 64) :=
  (List.range n).foldl (fun cur i =>
    sha512Round cur (sha512K.getD i 0#64) (sha512W blk i)) ws

/-- The 8-vector of consecutive 128-bit schedule word pairs at outer iteration `iter` (`pairs 8*iter .. 8*iter+7`). -/
@[expose] def sha512SchedWindow (blk : List (BitVec 8)) (iter : Nat) : Vector (BitVec 128) 8 :=
  Vector.ofFn fun i : Fin 8 => sha512WPair blk (8 * iter + i.val)

theorem sha512RoundsUpTo_zero (ws : List (BitVec 64)) (blk : List (BitVec 8)) :
    sha512RoundsUpTo ws blk 0 = ws :=
  rfl

theorem sha512RoundsUpTo_succ (ws : List (BitVec 64)) (blk : List (BitVec 8)) (n : Nat) :
    sha512RoundsUpTo ws blk (n + 1) =
      sha512Round (sha512RoundsUpTo ws blk n) (sha512K.getD n 0#64) (sha512W blk n) := by
  simp only [sha512RoundsUpTo, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem sha512SchedWindow_getElem (blk : List (BitVec 8)) (iter : Nat)
    (i : Nat) (hi : i < 8) :
    (sha512SchedWindow blk iter)[i] = sha512WPair blk (8 * iter + i) := by
  simp only [sha512SchedWindow, Vector.getElem_ofFn]

theorem sha512SchedWindow_eq_vec (blk : List (BitVec 8)) (iter : Nat) :
    sha512SchedWindow blk iter =
      #v[sha512WPair blk (8 * iter + 0),
         sha512WPair blk (8 * iter + 1),
         sha512WPair blk (8 * iter + 2),
         sha512WPair blk (8 * iter + 3),
         sha512WPair blk (8 * iter + 4),
         sha512WPair blk (8 * iter + 5),
         sha512WPair blk (8 * iter + 6),
         sha512WPair blk (8 * iter + 7)] := by
  apply Vector.ext
  intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp only [sha512SchedWindow, Vector.getElem_ofFn, Vector.getElem_mk,
      List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]

theorem sha512DoubleRound_roundsUpTo (ws : List (BitVec 64)) (blk : List (BitVec 8))
    (p n0 n2 : Nat) (hn0 : 2 * p = n0 := by omega) (hn2 : 2 * p + 2 = n2 := by omega) :
    sha512DoubleRound
      (packWords8 (sha512RoundsUpTo ws blk n0)).1
      (packWords8 (sha512RoundsUpTo ws blk n0)).2.1
      (packWords8 (sha512RoundsUpTo ws blk n0)).2.2.1
      (packWords8 (sha512RoundsUpTo ws blk n0)).2.2.2
      (simdAdd2D (sha512WPair blk p) (sha512KPair p)) =
    packWords8 (sha512RoundsUpTo ws blk n2) := by
  subst hn0; subst hn2
  have h := sha512DoubleRound_pair (sha512RoundsUpTo ws blk (2 * p)) blk p
  dsimp only at h
  rw [h, ← sha512RoundsUpTo_succ, ← sha512RoundsUpTo_succ]

private theorem doubleRound_eq_of_pack (ws : List (BitVec 64)) (blk : List (BitVec 8))
    (p n0 n2 : Nat) {ab cd ef gh ab' cd' ef' gh' s_k : BitVec 128}
    (hq0 : packWords8 (sha512RoundsUpTo ws blk n0) = (ab, cd, ef, gh))
    (hq2 : packWords8 (sha512RoundsUpTo ws blk n2) = (ab', cd', ef', gh'))
    (hs : s_k = sha512WPair blk p)
    (hn0 : 2 * p = n0 := by omega) (hn2 : 2 * p + 2 = n2 := by omega) :
    sha512DoubleRound ab cd ef gh (simdAdd2D s_k (sha512KPair p)) = (ab', cd', ef', gh') := by
  subst hs
  have hdr := sha512DoubleRound_roundsUpTo ws blk p n0 n2 hn0 hn2
  rw [hq0, hq2] at hdr
  exact hdr

/-! ## 2. Inner 16-Round (`8` Double-Round) Loop Equivalence (`armv8Sha512InnerIter`) -/

theorem armv8Sha512InnerIter_eq (ws : List (BitVec 64)) (blk : List (BitVec 8))
    (iter : Nat) (hiter : iter < 4) :
    armv8Sha512InnerIter iter
      (packWords8 (sha512RoundsUpTo ws blk (16 * (iter + 1))),
       sha512SchedWindow blk iter) =
    (packWords8 (sha512RoundsUpTo ws blk (16 * (iter + 2))),
     sha512SchedWindow blk (iter + 1)) := by
  let s := sha512SchedWindow blk iter
  have hs_get (i : Nat) (hi : i < 8 := by decide) : s[i] = sha512WPair blk (8 * iter + i) :=
    sha512SchedWindow_getElem blk iter i hi
  let base := 8 * (iter + 1)
  let s0 := sha512SchedStep s[0] s[1] s[4] s[5] s[7]
  let s1 := sha512SchedStep s[1] s[2] s[5] s[6] s0
  let s2 := sha512SchedStep s[2] s[3] s[6] s[7] s1
  let s3 := sha512SchedStep s[3] s[4] s[7] s0 s2
  let s4 := sha512SchedStep s[4] s[5] s0 s1 s3
  let s5 := sha512SchedStep s[5] s[6] s1 s2 s4
  let s6 := sha512SchedStep s[6] s[7] s2 s3 s5
  let s7 := sha512SchedStep s[7] s0 s3 s4 s6
  have hs0 : s0 = sha512WPair blk (base + 0) := by
    dsimp only [s0]; rw [hs_get 0, hs_get 1, hs_get 4, hs_get 5, hs_get 7]
    exact sha512SchedStep_sha512WPair_idx blk _ _ _ _ _ _
  have hs1 : s1 = sha512WPair blk (base + 1) := by
    dsimp only [s1]; rw [hs_get 1, hs_get 2, hs_get 5, hs_get 6, hs0]
    exact sha512SchedStep_sha512WPair_idx blk _ _ _ _ _ _
  have hs2 : s2 = sha512WPair blk (base + 2) := by
    dsimp only [s2]; rw [hs_get 2, hs_get 3, hs_get 6, hs_get 7, hs1]
    exact sha512SchedStep_sha512WPair_idx blk _ _ _ _ _ _
  have hs3 : s3 = sha512WPair blk (base + 3) := by
    dsimp only [s3]; rw [hs_get 3, hs_get 4, hs_get 7, hs0, hs2]
    exact sha512SchedStep_sha512WPair_idx blk _ _ _ _ _ _
  have hs4 : s4 = sha512WPair blk (base + 4) := by
    dsimp only [s4]; rw [hs_get 4, hs_get 5, hs0, hs1, hs3]
    exact sha512SchedStep_sha512WPair_idx blk _ _ _ _ _ _
  have hs5 : s5 = sha512WPair blk (base + 5) := by
    dsimp only [s5]; rw [hs_get 5, hs_get 6, hs1, hs2, hs4]
    exact sha512SchedStep_sha512WPair_idx blk _ _ _ _ _ _
  have hs6 : s6 = sha512WPair blk (base + 6) := by
    dsimp only [s6]; rw [hs_get 6, hs_get 7, hs2, hs3, hs5]
    exact sha512SchedStep_sha512WPair_idx blk _ _ _ _ _ _
  have hs7 : s7 = sha512WPair blk (base + 7) := by
    dsimp only [s7]; rw [hs_get 7, hs0, hs3, hs4, hs6]
    exact sha512SchedStep_sha512WPair_idx blk _ _ _ _ _ _
  rcases hq0 : packWords8 (sha512RoundsUpTo ws blk (16 * (iter + 1))) with ⟨a0, c0, e0, g0⟩
  rcases hq1 : packWords8 (sha512RoundsUpTo ws blk (16 * (iter + 1) + 2)) with ⟨a1, c1, e1, g1⟩
  rcases hq2 : packWords8 (sha512RoundsUpTo ws blk (16 * (iter + 1) + 4)) with ⟨a2, c2, e2, g2⟩
  rcases hq3 : packWords8 (sha512RoundsUpTo ws blk (16 * (iter + 1) + 6)) with ⟨a3, c3, e3, g3⟩
  rcases hq4 : packWords8 (sha512RoundsUpTo ws blk (16 * (iter + 1) + 8)) with ⟨a4, c4, e4, g4⟩
  rcases hq5 : packWords8 (sha512RoundsUpTo ws blk (16 * (iter + 1) + 10)) with ⟨a5, c5, e5, g5⟩
  rcases hq6 : packWords8 (sha512RoundsUpTo ws blk (16 * (iter + 1) + 12)) with ⟨a6, c6, e6, g6⟩
  rcases hq7 : packWords8 (sha512RoundsUpTo ws blk (16 * (iter + 1) + 14)) with ⟨a7, c7, e7, g7⟩
  rcases hq8 : packWords8 (sha512RoundsUpTo ws blk (16 * (iter + 2))) with ⟨a8, c8, e8, g8⟩
  change
    (let (ab1, cd1, ef1, gh1) := sha512DoubleRound a0 c0 e0 g0 (simdAdd2D s0 (sha512KPair (base + 0)))
     let (ab2, cd2, ef2, gh2) := sha512DoubleRound ab1 cd1 ef1 gh1 (simdAdd2D s1 (sha512KPair (base + 1)))
     let (ab3, cd3, ef3, gh3) := sha512DoubleRound ab2 cd2 ef2 gh2 (simdAdd2D s2 (sha512KPair (base + 2)))
     let (ab4, cd4, ef4, gh4) := sha512DoubleRound ab3 cd3 ef3 gh3 (simdAdd2D s3 (sha512KPair (base + 3)))
     let (ab5, cd5, ef5, gh5) := sha512DoubleRound ab4 cd4 ef4 gh4 (simdAdd2D s4 (sha512KPair (base + 4)))
     let (ab6, cd6, ef6, gh6) := sha512DoubleRound ab5 cd5 ef5 gh5 (simdAdd2D s5 (sha512KPair (base + 5)))
     let (ab7, cd7, ef7, gh7) := sha512DoubleRound ab6 cd6 ef6 gh6 (simdAdd2D s6 (sha512KPair (base + 6)))
     let (ab8, cd8, ef8, gh8) := sha512DoubleRound ab7 cd7 ef7 gh7 (simdAdd2D s7 (sha512KPair (base + 7)))
     ((ab8, cd8, ef8, gh8), #v[s0, s1, s2, s3, s4, s5, s6, s7])) =
    ((a8, c8, e8, g8), sha512SchedWindow blk (iter + 1))
  clear_value s0 s1 s2 s3 s4 s5 s6 s7
  rw [doubleRound_eq_of_pack ws blk (base + 0) _ _ hq0 hq1 hs0]; dsimp only
  rw [doubleRound_eq_of_pack ws blk (base + 1) _ _ hq1 hq2 hs1]; dsimp only
  rw [doubleRound_eq_of_pack ws blk (base + 2) _ _ hq2 hq3 hs2]; dsimp only
  rw [doubleRound_eq_of_pack ws blk (base + 3) _ _ hq3 hq4 hs3]; dsimp only
  rw [doubleRound_eq_of_pack ws blk (base + 4) _ _ hq4 hq5 hs4]; dsimp only
  rw [doubleRound_eq_of_pack ws blk (base + 5) _ _ hq5 hq6 hs5]; dsimp only
  rw [doubleRound_eq_of_pack ws blk (base + 6) _ _ hq6 hq7 hs6]; dsimp only
  rw [doubleRound_eq_of_pack ws blk (base + 7) _ _ hq7 hq8 hs7]; dsimp only
  dsimp only [base] at hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7
  subst hs0; subst hs1; subst hs2; subst hs3; subst hs4; subst hs5; subst hs6; subst hs7
  rw [← sha512SchedWindow_eq_vec]

/-! ## 3. Single-Block Equivalence (`armv8Sha512Block128` vs. `sha512CompressState`) -/

private theorem sInit_eq_sha512SchedWindow_0 (blk : List (BitVec 8)) (hblk : blk.length = 128) :
    (Vector.ofFn fun i : Fin 8 => simdRev64 (bytesToU128LE ((blk.drop (16 * i.val)).take 16))) =
      sha512SchedWindow blk 0 := by
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn, sha512SchedWindow, Nat.mul_zero, Nat.zero_add]
  exact simdRev64_bytesToU128LE_slice blk hblk i hi

private theorem sha512CompressBlock_eq_roundsUpTo80 (ws : List (BitVec 64))
    (blk : List (BitVec 8)) :
    sha512CompressBlock ws blk =
      let st' := sha512RoundsUpTo ws blk 80
      (List.range 8).map fun i => ws.getD i 0#64 + st'.getD i 0#64 := by
  simp only [sha512CompressBlock, sha512RoundsUpTo]
  have hfn :
      (fun cur i =>
        sha512Round cur (sha512K.getD i 0#64)
          ((sha512Schedule
              ((List.range 16).map fun j => beU64OfBytes ((blk.drop (8 * j)).take 8))).getD
            i 0#64)) =
      (fun cur i => sha512Round cur (sha512K.getD i 0#64) (sha512W blk i)) := by
    funext cur i
    rw [sha512Schedule_getD_eq_sha512W]
  rw [hfn]

private theorem feedForward_packWords8 (ws : List (BitVec 64)) (blk : List (BitVec 8))
    {ab0 cd0 ef0 gh0 abF cdF efF ghF : BitVec 128}
    (hq0 : packWords8 ws = (ab0, cd0, ef0, gh0))
    (h80 : packWords8 (sha512RoundsUpTo ws blk 80) = (abF, cdF, efF, ghF)) :
    (simdAdd2D abF ab0, simdAdd2D cdF cd0, simdAdd2D efF ef0, simdAdd2D ghF gh0) =
      packWords8 (sha512CompressBlock ws blk) := by
  rw [sha512CompressBlock_eq_roundsUpTo80]
  generalize sha512RoundsUpTo ws blk 80 = st' at h80 ⊢
  have h1 : ab0 = (packWords8 ws).1 := by rw [hq0]
  have h2 : cd0 = (packWords8 ws).2.1 := by rw [hq0]
  have h3 : ef0 = (packWords8 ws).2.2.1 := by rw [hq0]
  have h4 : gh0 = (packWords8 ws).2.2.2 := by rw [hq0]
  have g1 : abF = (packWords8 st').1 := by rw [h80]
  have g2 : cdF = (packWords8 st').2.1 := by rw [h80]
  have g3 : efF = (packWords8 st').2.2.1 := by rw [h80]
  have g4 : ghF = (packWords8 st').2.2.2 := by rw [h80]
  rw [h1, h2, h3, h4, g1, g2, g3, g4]
  have hr8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  dsimp only
  rw [hr8]
  simp only [packWords8, simdAdd2D_u128OfU64sLE, List.map_cons, List.map_nil,
    List.getD_cons_zero, List.getD_cons_succ]
  refine Prod.ext (congrArg₂ u128OfU64sLE (by bv_lin) (by bv_lin))
    (Prod.ext (congrArg₂ u128OfU64sLE (by bv_lin) (by bv_lin))
      (Prod.ext (congrArg₂ u128OfU64sLE (by bv_lin) (by bv_lin))
        (congrArg₂ u128OfU64sLE (by bv_lin) (by bv_lin))))

set_option maxHeartbeats 400000 in
attribute [local irreducible] sha512DoubleRound armv8Sha512InnerIter sha512RoundsUpTo packWords8 in
theorem armv8Sha512Block128_packWords8 (ws : List (BitVec 64)) (blk : List (BitVec 8))
    (hblk : blk.length = 128) :
    let (ab0, cd0, ef0, gh0) := packWords8 ws
    armv8Sha512Block128 ab0 cd0 ef0 gh0 blk =
      packWords8 (sha512CompressBlock ws blk) := by
  have hq0_init : packWords8 (sha512RoundsUpTo ws blk 0) = packWords8 ws := by
    rw [sha512RoundsUpTo_zero]
  rcases hq0 : packWords8 ws with ⟨ab0, cd0, ef0, gh0⟩
  rw [hq0] at hq0_init
  rcases hq1 : packWords8 (sha512RoundsUpTo ws blk 2) with ⟨a1, c1, e1, g1⟩
  rcases hq2 : packWords8 (sha512RoundsUpTo ws blk 4) with ⟨a2, c2, e2, g2⟩
  rcases hq3 : packWords8 (sha512RoundsUpTo ws blk 6) with ⟨a3, c3, e3, g3⟩
  rcases hq4 : packWords8 (sha512RoundsUpTo ws blk 8) with ⟨a4, c4, e4, g4⟩
  rcases hq5 : packWords8 (sha512RoundsUpTo ws blk 10) with ⟨a5, c5, e5, g5⟩
  rcases hq6 : packWords8 (sha512RoundsUpTo ws blk 12) with ⟨a6, c6, e6, g6⟩
  rcases hq7 : packWords8 (sha512RoundsUpTo ws blk 14) with ⟨a7, c7, e7, g7⟩
  rcases hq8 : packWords8 (sha512RoundsUpTo ws blk 16) with ⟨a8, c8, e8, g8⟩
  dsimp only
  unfold armv8Sha512Block128
  rw [sInit_eq_sha512SchedWindow_0 blk hblk]
  dsimp (config := { iota := false, proj := false, zeta := true, zetaHave := true }) only
  have hsInit (i : Nat) (hi : i < 8 := by decide) :
      (sha512SchedWindow blk 0)[i] = sha512WPair blk i := by
    simpa only [Nat.mul_zero, Nat.zero_add] using sha512SchedWindow_getElem blk 0 i hi
  rw [doubleRound_eq_of_pack ws blk 0 0 2 hq0_init hq1 (hsInit 0)]; dsimp only
  rw [doubleRound_eq_of_pack ws blk 1 2 4 hq1 hq2 (hsInit 1)]; dsimp only
  rw [doubleRound_eq_of_pack ws blk 2 4 6 hq2 hq3 (hsInit 2)]; dsimp only
  rw [doubleRound_eq_of_pack ws blk 3 6 8 hq3 hq4 (hsInit 3)]; dsimp only
  rw [doubleRound_eq_of_pack ws blk 4 8 10 hq4 hq5 (hsInit 4)]; dsimp only
  rw [doubleRound_eq_of_pack ws blk 5 10 12 hq5 hq6 (hsInit 5)]; dsimp only
  rw [doubleRound_eq_of_pack ws blk 6 12 14 hq6 hq7 (hsInit 6)]; dsimp only
  rw [doubleRound_eq_of_pack ws blk 7 14 16 hq7 hq8 (hsInit 7)]; dsimp only
  have hi0 := armv8Sha512InnerIter_eq ws blk 0 (by decide)
  have hi1 := armv8Sha512InnerIter_eq ws blk 1 (by decide)
  have hi2 := armv8Sha512InnerIter_eq ws blk 2 (by decide)
  have hi3 := armv8Sha512InnerIter_eq ws blk 3 (by decide)
  rw [show (16 * (0 + 1) : Nat) = 16 from rfl] at hi0
  rw [show (16 * (3 + 2) : Nat) = 80 from rfl] at hi3
  rw [← hq8, hi0, hi1, hi2, hi3]
  rcases h80 : packWords8 (sha512RoundsUpTo ws blk 80) with ⟨abF, cdF, efF, ghF⟩
  dsimp only
  exact feedForward_packWords8 ws blk hq0 h80

theorem armv8Sha512Block128_eq_sha512CompressState (st : Sha512State) (blk : List (BitVec 8))
    (hblk : blk.length = 128) :
    let (ab0, cd0, ef0, gh0) := packSha512State128 st
    armv8Sha512Block128 ab0 cd0 ef0 gh0 blk =
      packSha512State128 (sha512CompressState st blk) := by
  rw [packSha512State128_eq_packWords8 st, packSha512State128_eq_packWords8 (sha512CompressState st blk),
    sha512CompressState_toList]
  exact armv8Sha512Block128_packWords8 st.toList blk hblk

theorem armv8Sha512Block128_bytes_eq_sha512StateBytesLE (st : Sha512State) (blk : List (BitVec 8))
    (hblk : blk.length = 128) :
    let (ab0, cd0, ef0, gh0) := packSha512State128 st
    let (ab1, cd1, ef1, gh1) := armv8Sha512Block128 ab0 cd0 ef0 gh0 blk
    u128ToBytesLE ab1 ++ u128ToBytesLE cd1 ++ u128ToBytesLE ef1 ++ u128ToBytesLE gh1 =
      sha512StateBytesLE (sha512CompressState st blk) := by
  have hblk_eq := armv8Sha512Block128_eq_sha512CompressState st blk hblk
  dsimp only at hblk_eq ⊢
  rw [hblk_eq]
  exact packSha512State128_bytes (sha512CompressState st blk)

/-! ## 4. Multi-Block Fold Equivalence (`armv8Sha512FoldBlocks` & `chunks128`) -/

/-- Fold `armv8Sha512Block128` across a list of 128-byte blocks starting from `(ab, cd, ef, gh)`. -/
@[expose] def armv8Sha512FoldBlocks (ab cd ef gh : BitVec 128)
    (blks : List (List (BitVec 8))) :
    BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  blks.foldl (fun (a, c, e, g) blk => armv8Sha512Block128 a c e g blk) (ab, cd, ef, gh)

theorem armv8Sha512FoldBlocks_nil (ab cd ef gh : BitVec 128) :
    armv8Sha512FoldBlocks ab cd ef gh [] = (ab, cd, ef, gh) :=
  rfl

theorem armv8Sha512FoldBlocks_cons (ab cd ef gh : BitVec 128)
    (blk : List (BitVec 8)) (blks : List (List (BitVec 8))) :
    armv8Sha512FoldBlocks ab cd ef gh (blk :: blks) =
      let (ab', cd', ef', gh') := armv8Sha512Block128 ab cd ef gh blk
      armv8Sha512FoldBlocks ab' cd' ef' gh' blks := by
  simp only [armv8Sha512FoldBlocks, List.foldl_cons]

theorem armv8Sha512FoldBlocks_append (ab cd ef gh : BitVec 128)
    (blks1 blks2 : List (List (BitVec 8))) :
    armv8Sha512FoldBlocks ab cd ef gh (blks1 ++ blks2) =
      let (ab', cd', ef', gh') := armv8Sha512FoldBlocks ab cd ef gh blks1
      armv8Sha512FoldBlocks ab' cd' ef' gh' blks2 := by
  simp only [armv8Sha512FoldBlocks, List.foldl_append]

theorem armv8Sha512FoldBlocks_eq_foldl_of_forall (st : Sha512State)
    (blks : List (List (BitVec 8))) (hblks : ∀ blk ∈ blks, blk.length = 128) :
    let (ab0, cd0, ef0, gh0) := packSha512State128 st
    armv8Sha512FoldBlocks ab0 cd0 ef0 gh0 blks =
      packSha512State128 (blks.foldl sha512CompressState st) := by
  induction blks generalizing st with
  | nil =>
    dsimp only [armv8Sha512FoldBlocks, List.foldl_nil]
  | cons blk rest ih =>
    have hblk : blk.length = 128 := hblks blk (List.mem_cons_self ..)
    have hrest : ∀ b ∈ rest, b.length = 128 :=
      fun b hb => hblks b (List.mem_cons_of_mem blk hb)
    have h1 := armv8Sha512Block128_eq_sha512CompressState st blk hblk
    have h2 := ih (sha512CompressState st blk) hrest
    dsimp only at h1 h2 ⊢
    rw [armv8Sha512FoldBlocks_cons, h1, List.foldl_cons]
    exact h2

theorem chunks128_length (bs : List (BitVec 8)) :
    (chunks128 bs).length = bs.length / 128 := by
  simp only [chunks128, List.length_ofFn]

theorem chunks128_mem_length (bs : List (BitVec 8)) {blk : List (BitVec 8)}
    (hmem : blk ∈ chunks128 bs) :
    blk.length = 128 := by
  simp only [chunks128, List.mem_ofFn] at hmem
  rcases hmem with ⟨i, rfl⟩
  have hi : i.val < bs.length / 128 := i.isLt
  rw [List.length_take, List.length_drop]
  omega

theorem chunks128_of_lt (bs : List (BitVec 8)) (h : bs.length < 128) :
    chunks128 bs = [] := by
  have hdiv : bs.length / 128 = 0 := Nat.div_eq_of_lt h
  simp only [chunks128, hdiv, List.ofFn_zero]

theorem chunks128_cons_of_le (bs : List (BitVec 8)) (h : 128 ≤ bs.length) :
    chunks128 bs = bs.take 128 :: chunks128 (bs.drop 128) := by
  have hdiv : bs.length / 128 = (bs.length - 128) / 128 + 1 := by omega
  unfold chunks128
  have hdrop_div : (bs.drop 128).length / 128 = (bs.length - 128) / 128 := by
    rw [List.length_drop]
  apply List.ext_getElem
  · simp only [List.length_cons, List.length_ofFn, hdrop_div, hdiv]
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi1
    cases i with
    | zero =>
      simp only [List.getElem_ofFn, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
    | succ k =>
      simp only [List.getElem_ofFn, List.getElem_cons_succ, List.drop_drop]
      have hmul : 128 * (k + 1) = 128 + 128 * k := by omega
      rw [hmul]

theorem armv8Sha512FoldBlocks_chunks128 (st : Sha512State) (bs : List (BitVec 8)) :
    let (ab0, cd0, ef0, gh0) := packSha512State128 st
    armv8Sha512FoldBlocks ab0 cd0 ef0 gh0 (chunks128 bs) =
      packSha512State128 ((chunks128 bs).foldl sha512CompressState st) :=
  armv8Sha512FoldBlocks_eq_foldl_of_forall st (chunks128 bs)
    (fun _ hmem => chunks128_mem_length bs hmem)

theorem armv8Sha512Blocks_eq_foldl (st : Sha512State) (bs : List (BitVec 8))
    (n : Nat) (_hbs : bs.length = 128 * n) :
    let (ab0, cd0, ef0, gh0) := packSha512State128 st
    armv8Sha512FoldBlocks ab0 cd0 ef0 gh0 (chunks128 bs) =
      packSha512State128 ((chunks128 bs).foldl sha512CompressState st) :=
  armv8Sha512FoldBlocks_chunks128 st bs

theorem armv8Sha512FoldBlocks_chunks128_bytes (st : Sha512State) (bs : List (BitVec 8)) :
    let (ab0, cd0, ef0, gh0) := packSha512State128 st
    let (ab1, cd1, ef1, gh1) := armv8Sha512FoldBlocks ab0 cd0 ef0 gh0 (chunks128 bs)
    u128ToBytesLE ab1 ++ u128ToBytesLE cd1 ++ u128ToBytesLE ef1 ++ u128ToBytesLE gh1 =
      sha512StateBytesLE ((chunks128 bs).foldl sha512CompressState st) := by
  have hf := armv8Sha512FoldBlocks_chunks128 st bs
  dsimp only at hf ⊢
  rw [hf]
  exact packSha512State128_bytes ((chunks128 bs).foldl sha512CompressState st)

theorem armv8Sha512Blocks_bytes_eq_foldl (st : Sha512State) (bs : List (BitVec 8))
    (n : Nat) (_hbs : bs.length = 128 * n) :
    let (ab0, cd0, ef0, gh0) := packSha512State128 st
    let (ab1, cd1, ef1, gh1) := armv8Sha512FoldBlocks ab0 cd0 ef0 gh0 (chunks128 bs)
    u128ToBytesLE ab1 ++ u128ToBytesLE cd1 ++ u128ToBytesLE ef1 ++ u128ToBytesLE gh1 =
      sha512StateBytesLE ((chunks128 bs).foldl sha512CompressState st) :=
  armv8Sha512FoldBlocks_chunks128_bytes st bs

end LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Pure.BlockEquiv
