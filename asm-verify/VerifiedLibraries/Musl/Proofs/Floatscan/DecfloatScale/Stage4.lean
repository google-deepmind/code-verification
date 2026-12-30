/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Floatscan.FloatscanEnv
public import VerifiedLibraries.Musl.Proofs.Floatscan.DecfloatScalePure
public import VerifiedLibraries.Musl.Proofs.Floatscan.DecfloatScale.Base

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics

/-!
# Stage 4 (`decfloatShiftRightFuel`) for `DecfloatScale`
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Musl.Floatscan

open Arm64 Arm64.Process AtomSep ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.Generated.FloatscanFloatscanV4

/-! ## Stage 4: Downscale 1/9-Bit Right-Shift Loop (`B213..B236 → B254`) -/

private abbrev b214Args (ab : AllocaId → BitVec 64) (e2_64 rp64 : BitVec 64)
    (z : Nat) (bits : BitVec 32) (a : Nat) : List Val :=
  [Val.int .w64 658440191#64,
   Val.int .w64 e2_64,
   Val.int .w64 rp64,
   Val.int .w64 1000000000#64,
   Val.int .w64 (BitVec.ofNat 64 z),
   Val.int .w64 (bits.zeroExtend 64),
   Val.int .w64 (BitVec.ofNat 64 a),
   Val.int .w64 10384593#64,
   Val.int .w64 717069655#64,
   Val.int .w64 9#64,
   Val.int .w64 0xffffffff#64,
   Val.int .w64 257060992#64,
   Val.int .w64 (ab 0 + 72#64)]

private abbrev b215Args (ab : AllocaId → BitVec 64) (e2_64 rp64 : BitVec 64)
    (z : Nat) (bits : BitVec 32) (a : Nat) : List Val :=
  [Val.int .w64 658440191#64,
   Val.int .w64 (BitVec.ofNat 64 ((z + 2047) % 2048)),
   Val.int .w64 e2_64,
   Val.int .w64 rp64,
   Val.int .w64 1000000000#64,
   Val.int .w64 (BitVec.ofNat 64 z),
   Val.int .w64 (bits.zeroExtend 64),
   Val.int .w64 (BitVec.ofNat 64 a),
   Val.int .w64 10384593#64,
   Val.int .w64 717069655#64,
   Val.int .w64 (BitVec.ofNat 64 z),
   Val.int .w64 (BitVec.ofNat 64 ((z + 1) % 2048)),
   Val.int .w64 (BitVec.ofNat 64 ((z + 2) % 2048)),
   Val.int .w64 (BitVec.ofNat 64 ((z + 3) % 2048)),
   Val.int .w64 9#64,
   Val.int .w64 0xffffffff#64,
   Val.int .w64 257060992#64,
   Val.int .w64 (ab 0 + 72#64)]

private abbrev b219Args (ab : AllocaId → BitVec 64) (e2_64 xa64 rp64 : BitVec 64)
    (z : Nat) (bits : BitVec 32) (a : Nat) : List Val :=
  [Val.int .w64 658440191#64,
   Val.int .w64 (BitVec.ofNat 64 ((z + 2047) % 2048)),
   Val.int .w64 e2_64,
   Val.int .w64 xa64,
   Val.int .w64 rp64,
   Val.int .w64 1000000000#64,
   Val.int .w64 (BitVec.ofNat 64 z),
   Val.int .w64 (bits.zeroExtend 64),
   Val.int .w64 (BitVec.ofNat 64 a),
   Val.int .w64 10384593#64,
   Val.int .w64 717069655#64,
   Val.int .w64 (BitVec.ofNat 64 z),
   Val.int .w64 (BitVec.ofNat 64 ((z + 1) % 2048)),
   Val.int .w64 (BitVec.ofNat 64 ((z + 2) % 2048)),
   Val.int .w64 (BitVec.ofNat 64 ((z + 3) % 2048)),
   Val.int .w64 9#64,
   Val.int .w64 0xffffffff#64,
   Val.int .w64 257060992#64,
   Val.int .w64 (ab 0 + 72#64)]

private abbrev b232Args (ab : AllocaId → BitVec 64) (e2_64 carry64 rp64 : BitVec 64)
    (z : Nat) (bits : BitVec 32) (a : Nat) (sh : Nat) (mul mask : BitVec 32) (cur : Nat) : List Val :=
  [Val.int .w64 658440191#64,
   Val.int .w64 (BitVec.ofNat 64 ((z + 2047) % 2048)),
   Val.int .w64 carry64,
   Val.int .w64 e2_64,
   Val.int .w64 rp64,
   Val.int .w64 1000000000#64,
   Val.int .w64 (BitVec.ofNat 64 z),
   Val.int .w64 (bits.zeroExtend 64),
   Val.int .w64 (BitVec.ofNat 64 a),
   Val.int .w64 10384593#64,
   Val.int .w64 717069655#64,
   Val.int .w64 (BitVec.ofNat 64 z),
   Val.int .w64 (BitVec.ofNat 64 ((z + 1) % 2048)),
   Val.int .w64 (BitVec.ofNat 64 ((z + 2) % 2048)),
   Val.int .w64 (BitVec.ofNat 64 ((z + 3) % 2048)),
   Val.int .w64 9#64,
   Val.int .w64 0xffffffff#64,
   Val.int .w64 257060992#64,
   Val.int .w64 (ab 0 + 72#64),
   Val.int .w64 (BitVec.ofNat 64 sh),
   Val.int .w64 (mul.zeroExtend 64),
   Val.int .w64 (mask.zeroExtend 64),
   Val.int .w64 (BitVec.ofNat 64 cur)]

private abbrev b233Args (ab : AllocaId → BitVec 64) (e2_64 carry64 rp64 : BitVec 64)
    (z : Nat) (bits : BitVec 32) (a : Nat) : List Val :=
  [Val.int .w64 658440191#64,
   Val.int .w64 (BitVec.ofNat 64 ((z + 2047) % 2048)),
   Val.int .w64 carry64,
   Val.int .w64 e2_64,
   Val.int .w64 rp64,
   Val.int .w64 1000000000#64,
   Val.int .w64 (BitVec.ofNat 64 z),
   Val.int .w64 (bits.zeroExtend 64),
   Val.int .w64 (BitVec.ofNat 64 a),
   Val.int .w64 10384593#64,
   Val.int .w64 717069655#64,
   Val.int .w64 (BitVec.ofNat 64 z),
   Val.int .w64 (BitVec.ofNat 64 ((z + 1) % 2048)),
   Val.int .w64 (BitVec.ofNat 64 ((z + 2) % 2048)),
   Val.int .w64 (BitVec.ofNat 64 ((z + 3) % 2048)),
   Val.int .w64 9#64,
   Val.int .w64 0xffffffff#64,
   Val.int .w64 257060992#64,
   Val.int .w64 (ab 0 + 72#64)]

private theorem bv32_add_small_and_0x7ff {n k : Nat} (hn : n < 2048) (hk : k < 2048) :
    (BitVec.ofNat 32 n + BitVec.ofNat 32 k) &&& 0x000007ff#32 = BitVec.ofNat 32 ((n + k) % 2048) := by
  apply BitVec.eq_of_toNat_eq
  have hmask : (0x000007ff#32 : BitVec 32).toNat = 2 ^ 11 - 1 := rfl
  rw [BitVec.toNat_and, hmask, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : n + k < 2 ^ 32), Nat.mod_eq_of_lt (by omega : (n + k) % 2048 < 2 ^ 32),
      Nat.and_two_pow_sub_one_eq_mod]

private theorem bv32_and_0x7ff_small {n : Nat} (hn : n < 2048) :
    BitVec.ofNat 32 n &&& 0x000007ff#32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]
  have hmask : (0x000007ff#32 : BitVec 32).toNat = 2 ^ 11 - 1 := rfl
  rw [hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hn]

private theorem stage4_b214_to_b215_wp {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {P : SepProp} {e2_64 rp64 : BitVec 64} {z a : Nat} {bits : BitVec 32}
    (hz : z < 2048)
    (hCont : P ⊢ FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 215
      (b215Args ab e2_64 rp64 z bits a) tailPost) :
    P ⊢ FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 214
      (b214Args ab e2_64 rp64 z bits a) tailPost := by
  prog_enter
  prog_pure_n 28
  prog_term
  prog_term
  refine wpBlk_args_eq ?_ hCont
  have hTrZ : (BitVec.ofNat 64 z).truncate 32 = BitVec.ofNat 32 z := bv32_trunc_ofNat64 (by omega)
  have hZ0 : BitVec.ofNat 32 z &&& 0x000007ff#32 = BitVec.ofNat 32 z := bv32_and_0x7ff_small hz
  have hZ1 : (BitVec.ofNat 32 z + 1#32) &&& 0x000007ff#32 = BitVec.ofNat 32 ((z + 1) % 2048) :=
    bv32_add_small_and_0x7ff hz (by omega : 1 < 2048)
  have hZ2 : (BitVec.ofNat 32 z + 2#32) &&& 0x000007ff#32 = BitVec.ofNat 32 ((z + 2) % 2048) :=
    bv32_add_small_and_0x7ff hz (by omega : 2 < 2048)
  have hZ3 : (BitVec.ofNat 32 z + 3#32) &&& 0x000007ff#32 = BitVec.ofNat 32 ((z + 3) % 2048) :=
    bv32_add_small_and_0x7ff hz (by omega : 3 < 2048)
  have hZm1 : (BitVec.ofNat 32 z - 1#32) &&& 0x000007ff#32 = BitVec.ofNat 32 ((z + 2047) % 2048) :=
    bv32_sub_one_and_0x7ff hz
  simp only [b215Args, hTrZ, hZ0, hZ1, hZ2, hZ3, hZm1,
    bv64_zext32_ofNat (by omega : z < 2 ^ 32),
    bv64_zext32_ofNat (by omega : (z + 1) % 2048 < 2 ^ 32),
    bv64_zext32_ofNat (by omega : (z + 2) % 2048 < 2 ^ 32),
    bv64_zext32_ofNat (by omega : (z + 3) % 2048 < 2 ^ 32),
    bv64_zext32_ofNat (by omega : (z + 2047) % 2048 < 2 ^ 32)]

private theorem stage4_b219_wp {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {P : SepProp} {e2_64 xa64 rp64 : BitVec 64} {z a : Nat} {bits rp : BitVec 32}
    (hrp : rp64.truncate 32 = rp)
    (hShift : rp ≠ 36#32 →
      P ⊢ FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 230
        (b215Args ab e2_64 rp64 z bits a) tailPost)
    (hExit : rp = 36#32 →
      P ⊢ FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post bAssemble4
        [Val.int .w64 e2_64, Val.int .w64 xa64, Val.int .w64 (BitVec.ofNat 64 z),
         Val.int .w64 (bits.zeroExtend 64), Val.int .w64 (BitVec.ofNat 64 a)] tailPost) :
    P ⊢ FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 219
      (b219Args ab e2_64 xa64 rp64 z bits a) tailPost := by
  prog_enter
  prog_steps_block
  split
  · rename_i hNe
    have hrpNe : rp ≠ 36#32 := by
      intro h; rw [hrp, h] at hNe; simp at hNe
    exact hShift hrpNe
  · rename_i hEq
    have hrpEq : rp = 36#32 := by
      by_cases h : rp = 36#32
      · exact h
      · exact False.elim (hEq (by rw [hrp]; exact bne_iff_ne.2 h))
    prog_enter
    prog_term
    prog_term
    exact hExit hrpEq

private theorem stage4_b225_check_wp {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {arr : List (BitVec 32)} {a z : Nat}
    {e2_64 rp64 : BitVec 64} {bits rp : BitVec 32}
    (hLen : arr.length = 2048) (ha : a < 2048) (hz : z < 2048) (hrp : rp64.truncate 32 = rp)
    (hShift : decfloatNeedShiftRightAux arr a z rp 2 2 = true →
      ptsToWords32 (ab 0 + 72#64) arr ∗ F ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 230
          (b215Args ab e2_64 rp64 z bits a) tailPost)
    (hExit : decfloatNeedShiftRightAux arr a z rp 2 2 = false →
      ptsToWords32 (ab 0 + 72#64) arr ∗ F ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post bAssemble4
          [Val.int .w64 e2_64, Val.int .w64 ((ringGet arr a).zeroExtend 64),
           Val.int .w64 (BitVec.ofNat 64 z), Val.int .w64 (bits.zeroExtend 64),
           Val.int .w64 (BitVec.ofNat 64 a)] tailPost) :
    ptsToWords32 (ab 0 + 72#64) arr ∗ F ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 225
        (b219Args ab e2_64 ((ringGet arr a).zeroExtend 64) rp64 z bits a) tailPost := by
  have hzMod : z % 2048 = z := Nat.mod_eq_of_lt hz
  have hTrA : (BitVec.ofNat 64 a).truncate 32 = BitVec.ofNat 32 a := bv32_trunc_ofNat64 (by omega)
  have hTrZ : (BitVec.ofNat 64 z).truncate 32 = BitVec.ofNat 32 z := bv32_trunc_ofNat64 (by omega)
  have hA2 : (BitVec.ofNat 32 a + 2#32) &&& 0x000007ff#32 = BitVec.ofNat 32 ((a + 2) % 2048) :=
    bv32_add_small_and_0x7ff ha (by omega : 2 < 2048)
  have hA3 : (BitVec.ofNat 32 a + 3#32) &&& 0x000007ff#32 = BitVec.ofNat 32 ((a + 3) % 2048) :=
    bv32_add_small_and_0x7ff ha (by omega : 3 < 2048)
  have hZextA2 : (BitVec.ofNat 32 ((a + 2) % 2048)).zeroExtend 64 = BitVec.ofNat 64 ((a + 2) % 2048) :=
    bv64_zext32_ofNat (by omega)
  have hZextA3 : (BitVec.ofNat 32 ((a + 3) % 2048)).zeroExtend 64 = BitVec.ofNat 64 ((a + 3) % 2048) :=
    bv64_zext32_ofNat (by omega)
  prog_enter
  prog_steps_block
  split
  · -- (a+2)%2048 == z -> B219
    rename_i hEq2
    have hk2 : (a + 2) % 2048 = z := by
      rw [hTrA, hTrZ, hA2] at hEq2
      have hbv := eq_of_beq hEq2
      have ht := congrArg BitVec.toNat hbv
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : (a + 2) % 2048 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : z < 2 ^ 32)] at ht; exact ht
    exact stage4_b219_wp hrp
      (fun hne => hShift (by unfold decfloatNeedShiftRightAux; simp [hzMod, hk2, hne]))
      (fun heq => hExit (by unfold decfloatNeedShiftRightAux; simp [hzMod, hk2, heq]))
  · -- (a+2)%2048 ≠ z -> B226
    rename_i hNe2
    have hk2 : (a + 2) % 2048 ≠ z := fun h =>
      hNe2 (by rw [hTrA, hTrZ, hA2, h]; exact beq_self_eq_true _)
    have hAddr2 : (ab 0 + 72#64) +
        ((((BitVec.ofNat 32 ((a + 2) % 2048)).zeroExtend 64).truncate 32).zeroExtend 64 <<< 2) =
        (ab 0 + 72#64) + BitVec.ofNat 64 (4 * (((a + 2) % 2048) % 2048)) := by
      rw [bv32_trunc_zext64_eq, hZextA2, Nat.mod_mod, bv64_add_scale4_nat]
    prog_enter
    prog_steps_block
    simp only [hTrA, hA2]
    refine with_ring_ro hLen hAddr2 ?_
    prog_load
    refine unfocus_ring_ro ?_
    prog_steps_block
    have hth2 : (257060992#32 : BitVec 32) = decfloatTh 2 := rfl
    split
    · -- x[a+2] <u th[2] -> B219
      rename_i hUlt2
      have hlt2 : (ringGet arr ((a + 2) % 2048)).toNat < (decfloatTh 2).toNat := by
        rw [hth2] at hUlt2; exact BitVec.lt_def.1 (BitVec.ult_iff_lt.1 hUlt2)
      exact stage4_b219_wp hrp
        (fun hne => hShift (by unfold decfloatNeedShiftRightAux; simp [hzMod, hk2, hlt2, hne]))
        (fun heq => hExit (by unfold decfloatNeedShiftRightAux; simp [hzMod, hk2, hlt2, heq]))
    · -- x[a+2] ≥u th[2] -> B227
      rename_i hGe2
      have hnotLt2 : ¬ ((ringGet arr ((a + 2) % 2048)).toNat < (decfloatTh 2).toNat) := fun hlt =>
        hGe2 (by rw [hth2]; exact BitVec.ult_iff_lt.2 (BitVec.lt_def.2 hlt))
      prog_enter
      prog_steps_block
      split
      · -- x[a+2] == th[2] -> B228
        rename_i hEqTh2
        have hEq2Nat : (ringGet arr ((a + 2) % 2048)).toNat = (decfloatTh 2).toNat := by
          rw [hth2] at hEqTh2; exact congrArg BitVec.toNat (eq_of_beq hEqTh2)
        have hAux2 : decfloatNeedShiftRightAux arr a z rp 2 2 =
            decfloatNeedShiftRightAux arr a z rp 1 3 := by
          rw [decfloatNeedShiftRightAux.eq_2]
          simp only [hzMod, hk2, ↓reduceIte, hEq2Nat, Nat.lt_irrefl, gt_iff_lt]
        prog_enter
        prog_steps_block
        split
        · -- (a+3)%2048 == z -> B219
          rename_i hEq3
          have hk3 : (a + 3) % 2048 = z := by
            rw [hTrA, hTrZ, hA3] at hEq3
            have ht := congrArg BitVec.toNat (eq_of_beq hEq3)
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : (a + 3) % 2048 < 2 ^ 32),
                Nat.mod_eq_of_lt (by omega : z < 2 ^ 32)] at ht; exact ht
          exact stage4_b219_wp hrp
            (fun hne => hShift (by rw [hAux2]; unfold decfloatNeedShiftRightAux; simp [hzMod, hk3, hne]))
            (fun heq => hExit (by rw [hAux2]; unfold decfloatNeedShiftRightAux; simp [hzMod, hk3, heq]))
        · -- (a+3)%2048 ≠ z -> B229
          rename_i hNe3
          have hk3 : (a + 3) % 2048 ≠ z := fun h =>
            hNe3 (by rw [hTrA, hTrZ, hA3, h]; exact beq_self_eq_true _)
          have hAddr3 : (ab 0 + 72#64) +
              ((BitVec.ofNat 32 ((a + 3) % 2048)).zeroExtend 64 <<< 2) =
              (ab 0 + 72#64) + BitVec.ofNat 64 (4 * (((a + 3) % 2048) % 2048)) := by
            rw [hZextA3, Nat.mod_mod, bv64_add_scale4_nat]
          prog_enter
          prog_steps_block
          simp only [hTrA, hA3]
          refine with_ring_ro hLen hAddr3 ?_
          prog_load
          refine unfocus_ring_ro ?_
          prog_steps_block
          have hth3 : (658440191#32 : BitVec 32) = decfloatTh 3 := rfl
          split
          · -- x[a+3] ≤u th[3] -> B219
            rename_i hUle3
            have hle3 : (ringGet arr ((a + 3) % 2048)).toNat ≤ (decfloatTh 3).toNat := by
              rw [hth3] at hUle3; exact BitVec.le_def.1 (BitVec.ule_iff_le.1 hUle3)
            have hAux3 : decfloatNeedShiftRightAux arr a z rp 1 3 = decide (rp ≠ 36#32) := by
              unfold decfloatNeedShiftRightAux
              simp only [hzMod, hk3, ↓reduceIte]
              by_cases hlt : (ringGet arr ((a + 3) % 2048)).toNat < (decfloatTh 3).toNat
              · simp [hlt]
              · have hnotGt : ¬ ((ringGet arr ((a + 3) % 2048)).toNat > (decfloatTh 3).toNat) := by omega
                simp [hlt, hnotGt, decfloatNeedShiftRightAux]
            exact stage4_b219_wp hrp
              (fun hne => hShift (by rw [hAux2, hAux3]; simp [hne]))
              (fun heq => hExit (by rw [hAux2, hAux3]; simp [heq]))
          · -- x[a+3] >u th[3] -> B230
            rename_i hGt3
            have hgt3 : (ringGet arr ((a + 3) % 2048)).toNat > (decfloatTh 3).toNat := by
              by_cases h : (ringGet arr ((a + 3) % 2048)).toNat > (decfloatTh 3).toNat
              · exact h
              · exact False.elim (hGt3 (by rw [hth3]; exact BitVec.ule_iff_le.2 (BitVec.le_def.2 (by omega))))
            exact hShift (by
              rw [hAux2]; unfold decfloatNeedShiftRightAux
              simp [hzMod, hk3, show ¬ ((ringGet arr ((a + 3) % 2048)).toNat < (decfloatTh 3).toNat) by omega, hgt3])
      · -- x[a+2] >u th[2] -> B230
        rename_i hNeTh2
        have hgt2 : (ringGet arr ((a + 2) % 2048)).toNat > (decfloatTh 2).toNat := by
          have hne : ringGet arr ((a + 2) % 2048) ≠ decfloatTh 2 := fun h =>
            hNeTh2 (by rw [hth2, h]; exact beq_self_eq_true _)
          have hneNat : (ringGet arr ((a + 2) % 2048)).toNat ≠ (decfloatTh 2).toNat := fun h =>
            hne (BitVec.eq_of_toNat_eq h)
          omega
        exact hShift (by unfold decfloatNeedShiftRightAux; simp [hzMod, hk2, hnotLt2, hgt2])

private theorem stage4_b215_check_wp {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {arr : List (BitVec 32)} {a z : Nat}
    {e2_64 rp64 : BitVec 64} {bits rp : BitVec 32}
    (hLen : arr.length = 2048) (ha : a < 2048) (hz : z < 2048) (haz : a ≠ z)
    (hrp : rp64.truncate 32 = rp)
    (hShift : decfloatNeedShiftRight arr a z rp = true →
      ptsToWords32 (ab 0 + 72#64) arr ∗ F ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 230
          (b215Args ab e2_64 rp64 z bits a) tailPost)
    (hExit : decfloatNeedShiftRight arr a z rp = false →
      ptsToWords32 (ab 0 + 72#64) arr ∗ F ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post bAssemble4
          [Val.int .w64 e2_64, Val.int .w64 ((ringGet arr a).zeroExtend 64),
           Val.int .w64 (BitVec.ofNat 64 z), Val.int .w64 (bits.zeroExtend 64),
           Val.int .w64 (BitVec.ofNat 64 a)] tailPost) :
    ptsToWords32 (ab 0 + 72#64) arr ∗ F ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 215
        (b215Args ab e2_64 rp64 z bits a) tailPost := by
  have haMod : a % 2048 = a := Nat.mod_eq_of_lt ha
  have hzMod : z % 2048 = z := Nat.mod_eq_of_lt hz
  have hTrA : (BitVec.ofNat 64 a).truncate 32 = BitVec.ofNat 32 a := bv32_trunc_ofNat64 (by omega)
  have hTrZ : (BitVec.ofNat 64 z).truncate 32 = BitVec.ofNat 32 z := bv32_trunc_ofNat64 (by omega)
  have hAM : BitVec.ofNat 32 a &&& 0x000007ff#32 = BitVec.ofNat 32 a := bv32_and_0x7ff_small ha
  have hZextA : (BitVec.ofNat 32 a).zeroExtend 64 = BitVec.ofNat 64 a := bv64_zext32_ofNat (by omega)
  have hA1 : (BitVec.ofNat 32 a + 1#32) &&& 0x000007ff#32 = BitVec.ofNat 32 ((a + 1) % 2048) :=
    bv32_add_small_and_0x7ff ha (by omega : 1 < 2048)
  have hZextA1 : (BitVec.ofNat 32 ((a + 1) % 2048)).zeroExtend 64 = BitVec.ofNat 64 ((a + 1) % 2048) :=
    bv64_zext32_ofNat (by omega)
  have hAddr0 : (ab 0 + 72#64) +
      ((((BitVec.ofNat 32 a).zeroExtend 64).truncate 32).zeroExtend 64 <<< 2) =
      (ab 0 + 72#64) + BitVec.ofNat 64 (4 * (a % 2048)) := by
    rw [bv32_trunc_zext64_eq, hZextA, haMod, bv64_add_scale4_nat]
  prog_enter
  prog_steps_block
  prog_branch_true by
    rw [hTrA, hTrZ, hAM]
    apply bne_iff_ne.2
    intro hbv; have ht := congrArg BitVec.toNat hbv
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : a < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : z < 2 ^ 32)] at ht; exact haz ht
  -- B218: load x[a]
  prog_enter
  prog_steps_block
  simp only [hTrA, hAM]
  refine with_ring_ro hLen hAddr0 ?_
  prog_load
  refine unfocus_ring_ro ?_
  prog_steps_block
  have hth0 : (10384593#32 : BitVec 32) = decfloatTh 0 := rfl
  split
  · -- x[a] ≥u th[0] -> B221
    rename_i hUge0
    have hnotLt0 : ¬ ((ringGet arr a).toNat < (decfloatTh 0).toNat) := by
      rw [hth0] at hUge0
      have hge := BitVec.le_def.1 (BitVec.ule_iff_le.1 hUge0); omega
    prog_enter
    prog_steps_block
    split
    · -- x[a] == th[0] -> B222
      rename_i hEqTh0
      have hEq0Nat : (ringGet arr a).toNat = (decfloatTh 0).toNat := by
        rw [hth0] at hEqTh0; exact congrArg BitVec.toNat (eq_of_beq hEqTh0)
      have hAux0 : decfloatNeedShiftRight arr a z rp =
          decfloatNeedShiftRightAux arr a z rp 3 1 := by
        unfold decfloatNeedShiftRight
        rw [decfloatNeedShiftRightAux.eq_2]
        simp only [Nat.add_zero, haMod, hzMod, haz, ↓reduceIte, hEq0Nat, Nat.lt_irrefl, gt_iff_lt]
      prog_enter
      prog_steps_block
      split
      · -- (a+1)%2048 == z -> B219
        rename_i hEq1
        have hk1 : (a + 1) % 2048 = z := by
          rw [hTrA, hTrZ, hA1] at hEq1
          have ht := congrArg BitVec.toNat (eq_of_beq hEq1)
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : (a + 1) % 2048 < 2 ^ 32),
              Nat.mod_eq_of_lt (by omega : z < 2 ^ 32)] at ht; exact ht
        exact stage4_b219_wp hrp
          (fun hne => hShift (by rw [hAux0]; unfold decfloatNeedShiftRightAux; simp [hzMod, hk1, hne]))
          (fun heq => hExit (by rw [hAux0]; unfold decfloatNeedShiftRightAux; simp [hzMod, hk1, heq]))
      · -- (a+1)%2048 ≠ z -> B223
        rename_i hNe1
        have hk1 : (a + 1) % 2048 ≠ z := fun h =>
          hNe1 (by rw [hTrA, hTrZ, hA1, h]; exact beq_self_eq_true _)
        have hAddr1 : (ab 0 + 72#64) +
            ((BitVec.ofNat 32 ((a + 1) % 2048)).zeroExtend 64 <<< 2) =
            (ab 0 + 72#64) + BitVec.ofNat 64 (4 * (((a + 1) % 2048) % 2048)) := by
          rw [hZextA1, Nat.mod_mod, bv64_add_scale4_nat]
        prog_enter
        prog_steps_block
        simp only [hTrA, hA1]
        refine with_ring_ro hLen hAddr1 ?_
        prog_load
        refine unfocus_ring_ro ?_
        prog_steps_block
        have hth1 : (717069655#32 : BitVec 32) = decfloatTh 1 := rfl
        split
        · -- x[a+1] <u th[1] -> B219
          rename_i hUlt1
          have hlt1 : (ringGet arr ((a + 1) % 2048)).toNat < (decfloatTh 1).toNat := by
            rw [hth1] at hUlt1; exact BitVec.lt_def.1 (BitVec.ult_iff_lt.1 hUlt1)
          exact stage4_b219_wp hrp
            (fun hne => hShift (by rw [hAux0]; unfold decfloatNeedShiftRightAux; simp [hzMod, hk1, hlt1, hne]))
            (fun heq => hExit (by rw [hAux0]; unfold decfloatNeedShiftRightAux; simp [hzMod, hk1, hlt1, heq]))
        · -- x[a+1] ≥u th[1] -> B224
          rename_i hGe1
          have hnotLt1 : ¬ ((ringGet arr ((a + 1) % 2048)).toNat < (decfloatTh 1).toNat) := fun hlt =>
            hGe1 (by rw [hth1]; exact BitVec.ult_iff_lt.2 (BitVec.lt_def.2 hlt))
          prog_enter
          prog_steps_block
          split
          · -- x[a+1] == th[1] -> B225
            rename_i hEqTh1
            have hEq1Nat : (ringGet arr ((a + 1) % 2048)).toNat = (decfloatTh 1).toNat := by
              rw [hth1] at hEqTh1; exact congrArg BitVec.toNat (eq_of_beq hEqTh1)
            have hAux1 : decfloatNeedShiftRight arr a z rp =
                decfloatNeedShiftRightAux arr a z rp 2 2 := by
              rw [hAux0, decfloatNeedShiftRightAux.eq_2]
              simp only [hzMod, hk1, ↓reduceIte, hEq1Nat, Nat.lt_irrefl, gt_iff_lt]
            exact stage4_b225_check_wp hLen ha hz hrp
              (fun h => hShift (by rw [hAux1]; exact h))
              (fun h => hExit (by rw [hAux1]; exact h))
          · -- x[a+1] >u th[1] -> B230
            rename_i hNeTh1
            have hgt1 : (ringGet arr ((a + 1) % 2048)).toNat > (decfloatTh 1).toNat := by
              have hne : ringGet arr ((a + 1) % 2048) ≠ decfloatTh 1 := fun h =>
                hNeTh1 (by rw [hth1, h]; exact beq_self_eq_true _)
              have hneNat : (ringGet arr ((a + 1) % 2048)).toNat ≠ (decfloatTh 1).toNat := fun h =>
                hne (BitVec.eq_of_toNat_eq h)
              omega
            exact hShift (by rw [hAux0]; unfold decfloatNeedShiftRightAux; simp [hzMod, hk1, hnotLt1, hgt1])
    · -- x[a] >u th[0] -> B230
      rename_i hNeTh0
      have hgt0 : (ringGet arr a).toNat > (decfloatTh 0).toNat := by
        have hne : ringGet arr a ≠ decfloatTh 0 := fun h =>
          hNeTh0 (by rw [hth0, h]; exact beq_self_eq_true _)
        have hneNat : (ringGet arr a).toNat ≠ (decfloatTh 0).toNat := fun h =>
          hne (BitVec.eq_of_toNat_eq h)
        omega
      exact hShift (by
        unfold decfloatNeedShiftRight decfloatNeedShiftRightAux
        simp [Nat.add_zero, haMod, hzMod, haz, hnotLt0, hgt0])
  · -- x[a] <u th[0] -> B219
    rename_i hLt0
    have hlt0 : (ringGet arr a).toNat < (decfloatTh 0).toNat := by
      by_cases h : (ringGet arr a).toNat < (decfloatTh 0).toNat
      · exact h
      · exact False.elim (hLt0 (by rw [hth0]; exact BitVec.ule_iff_le.2 (BitVec.le_def.2 (by omega))))
    exact stage4_b219_wp hrp
      (fun hne => hShift (by unfold decfloatNeedShiftRight decfloatNeedShiftRightAux; simp [Nat.add_zero, haMod, hzMod, haz, hlt0, hne]))
      (fun heq => hExit (by unfold decfloatNeedShiftRight decfloatNeedShiftRightAux; simp [Nat.add_zero, haMod, hzMod, haz, hlt0, heq]))

private theorem stage4_b232_wp {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {z sh : Nat} {e2_64 : BitVec 64} {bits mask mul : BitVec 32}
    {arrF : List (BitVec 32)} {aF : Nat} {rpF cF : BitVec 32}
    (hz : z < 2048) (hsh : sh = 1 ∨ sh = 9)
    (hCont : ∀ rpF64 : BitVec 64, rpF64.truncate 32 = rpF →
      ptsToWords32 (ab 0 + 72#64) arrF ∗ F ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 233
          (b233Args ab e2_64 (cF.zeroExtend 64) rpF64 z bits aF) tailPost) :
    ∀ (arr : List (BitVec 32)) (a cur steps : Nat) (rp64 : BitVec 64) (rp carry : BitVec 32),
      arr.length = 2048 → a < 2048 → cur < 2048 → 1 ≤ steps → steps ≤ 2047 →
      (cur + steps) % 2048 = z →
      rp64.truncate 32 = rp →
      decfloatShiftRightInner arr a z sh mask mul steps cur rp carry = (arrF, aF, rpF, cF) →
      ptsToWords32 (ab 0 + 72#64) arr ∗ F ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 232
          (b232Args ab e2_64 (carry.zeroExtend 64) rp64 z bits a sh mul mask cur) tailPost := by
  intro arr0 a0 cur0 steps0 rp64_0 rp0 carry0 hlen0 ha0 hcur0 hst1 hstLe hdist0 hrp0 hres0
  let Inv : Nat → List Val → SepProp := fun steps args =>
    ∃ₛ (st : List (BitVec 32) × Nat × Nat × BitVec 64 × BitVec 32 × BitVec 32),
      let (arr, a, cur, rp64, rp, carry) := st
      ⌜arr.length = 2048 ∧ a < 2048 ∧ cur < 2048 ∧ 1 ≤ steps ∧ steps ≤ 2047 ∧
        (cur + steps) % 2048 = z ∧
        rp64.truncate 32 = rp ∧
        decfloatShiftRightInner arr a z sh mask mul steps cur rp carry = (arrF, aF, rpF, cF) ∧
        args = b232Args ab e2_64 (carry.zeroExtend 64) rp64 z bits a sh mul mask cur⌝ ∗
      (ptsToWords32 (ab 0 + 72#64) arr ∗ F)
  refine Entails.trans ?_ (floatscan_loop_nat 232 Inv (by
    intro steps args ih
    refine sepExists_elim fun ⟨arr, a, cur, rp64, rp, carry⟩ => ?_
    refine pure_sepConj_elim_left fun ⟨hlen, ha, hcur, hst1, hstLe, hdist, hrp, hloop, hargs⟩ => ?_
    subst hargs
    have hcurMod : cur % 2048 = cur := Nat.mod_eq_of_lt hcur
    have hTrCur : (BitVec.ofNat 64 cur).truncate 32 = BitVec.ofNat 32 cur := bv32_trunc_ofNat64 (by omega)
    have hTrA : (BitVec.ofNat 64 a).truncate 32 = BitVec.ofNat 32 a := bv32_trunc_ofNat64 (by omega)
    have hTrZ : (BitVec.ofNat 64 z).truncate 32 = BitVec.ofNat 32 z := bv32_trunc_ofNat64 (by omega)
    have hTrSh : (BitVec.ofNat 64 sh).truncate 32 = BitVec.ofNat 32 sh := bv32_trunc_ofNat64 (by omega)
    have hSextCur : (BitVec.ofNat 32 cur).signExtend 64 = BitVec.ofNat 64 cur := bv64_sext32_ofNat (by omega)
    have haddr : (ab 0 + 72#64) + (((BitVec.ofNat 64 cur).truncate 32).signExtend 64 <<< 2) =
        (ab 0 + 72#64) + BitVec.ofNat 64 (4 * (cur % 2048)) := by
      rw [hTrCur, hSextCur, hcurMod, bv64_add_scale4_nat]
    have hShMod : (BitVec.truncate 32 (BitVec.ofNat 64 sh)).toNat % 32 = sh := by
      rcases hsh with rfl | rfl <;> rfl
    prog_enter
    prog_steps_block
    refine with_ring_rw hlen haddr ?_
    prog_load
    prog_pure_n 17
    prog_store
    refine unfocus_ring_rw ?_
    prog_steps_block
    simp only [Val.asInt, ↓reduceDIte, hShMod]
    have hstepsSucc : steps = (steps - 1) + 1 := by omega
    rw [hstepsSucc] at hloop
    simp only [decfloatShiftRightInner] at hloop
    let curVal := ringGet arr cur
    let rem := curVal &&& mask
    let nv := (curVal >>> sh) + carry
    let arr' := ringSet arr cur nv
    let carry' := mul * rem
    let aNext := (a + 1) % 2048
    let curNext := (cur + 1) % 2048
    let a' : Nat := if nv = 0#32 ∧ cur = a then aNext else a
    let rp' : BitVec 32 := if nv = 0#32 ∧ cur = a then rp - 9#32 else rp
    have hFst : (if nv = 0#32 ∧ cur = a then (aNext, rp - 9#32) else (a, rp)).1 = a' := by
      by_cases hc : nv = 0#32 ∧ cur = a <;> simp [a', hc]
    have hSnd : (if nv = 0#32 ∧ cur = a then (aNext, rp - 9#32) else (a, rp)).2 = rp' := by
      by_cases hc : nv = 0#32 ∧ cur = a <;> simp [rp', hc]
    rw [show (if ringGet arr cur >>> sh + carry = 0#32 ∧ cur = a then ((a + 1) % 2048, rp - 9#32) else (a, rp)).1 = a' from hFst,
        show (if ringGet arr cur >>> sh + carry = 0#32 ∧ cur = a then ((a + 1) % 2048, rp - 9#32) else (a, rp)).2 = rp' from hSnd] at hloop
    have hCarry'Eq : (ringGet arr cur &&& mask) * mul = carry' := BitVec.mul_comm _ _
    have hCurNextBv : (BitVec.ofNat 32 cur + 1#32) &&& 0x000007ff#32 = BitVec.ofNat 32 curNext :=
      bv32_add_small_and_0x7ff hcur (by omega : 1 < 2048)
    have hANextBv : (BitVec.ofNat 32 a + 1#32) &&& 0x000007ff#32 = BitVec.ofNat 32 aNext :=
      bv32_add_small_and_0x7ff ha (by omega : 1 < 2048)
    have hZextCurNext : (BitVec.ofNat 32 curNext).zeroExtend 64 = BitVec.ofNat 64 curNext :=
      bv64_zext32_ofNat (by omega)
    have hCurEqA : (BitVec.ofNat 32 cur == BitVec.ofNat 32 a) = decide (cur = a) := by
      apply Bool.eq_iff_iff.2; simp only [beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h; have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cur < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : a < 2 ^ 32)] at ht; exact ht
      · intro h; subst h; rfl
    have hNvEq0 : (nv == 0#32) = decide (nv = 0#32) := by
      apply Bool.eq_iff_iff.2; simp only [beq_iff_eq, decide_eq_true_eq]
    have hStripA :
        (if (if (BitVec.ofNat 32 cur == BitVec.ofNat 32 a) = true then nv == 0#32 else false) = true then
            BitVec.ofNat 32 aNext else BitVec.ofNat 32 a).zeroExtend 64 = BitVec.ofNat 64 a' := by
      rw [hCurEqA, hNvEq0]
      by_cases h1 : nv = 0#32
      · by_cases h2 : cur = a
        · have ha'Eq : a' = aNext := ite_eq_left ⟨h1, h2⟩
          rw [ha'Eq, decide_eq_true h2, decide_eq_true h1]
          simp only [↓reduceIte, bv64_zext32_ofNat (by omega : aNext < 2 ^ 32)]
        · have ha'Eq : a' = a := ite_eq_right (fun h => h2 h.2)
          rw [ha'Eq, decide_eq_false h2]
          simp only [Bool.false_eq_true, ↓reduceIte, bv64_zext32_ofNat (by omega : a < 2 ^ 32)]
      · have ha'Eq : a' = a := ite_eq_right (fun h => h1 h.1)
        rw [ha'Eq, decide_eq_false h1]
        by_cases h2 : cur = a
        · rw [decide_eq_true h2]; simp only [↓reduceIte, Bool.false_eq_true, bv64_zext32_ofNat (by omega : a < 2 ^ 32)]
        · rw [decide_eq_false h2]; simp only [Bool.false_eq_true, ↓reduceIte, bv64_zext32_ofNat (by omega : a < 2 ^ 32)]
    have hStripRp :
        (if (if (BitVec.ofNat 32 cur == BitVec.ofNat 32 a) = true then nv == 0#32 else false) = true then
            rp - 9#32 else rp).zeroExtend 64 = rp'.zeroExtend 64 := by
      rw [hCurEqA, hNvEq0]
      by_cases h1 : nv = 0#32
      · by_cases h2 : cur = a
        · have hrp'Eq : rp' = rp - 9#32 := ite_eq_left ⟨h1, h2⟩
          rw [hrp'Eq, decide_eq_true h2, decide_eq_true h1]; simp only [↓reduceIte]
        · have hrp'Eq : rp' = rp := ite_eq_right (fun h => h2 h.2)
          rw [hrp'Eq, decide_eq_false h2]; simp only [Bool.false_eq_true, ↓reduceIte]
      · have hrp'Eq : rp' = rp := ite_eq_right (fun h => h1 h.1)
        rw [hrp'Eq, decide_eq_false h1]
        by_cases h2 : cur = a
        · rw [decide_eq_true h2]; simp only [↓reduceIte, Bool.false_eq_true]
        · rw [decide_eq_false h2]; simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [nv, curVal] at hStripA hStripRp
    have hLen' : arr'.length = 2048 := by simp [arr', ringSet, hlen]
    have ha'Lt : a' < 2048 := by
      by_cases hc : nv = 0#32 ∧ cur = a
      · rw [show a' = aNext from ite_eq_left hc]; exact Nat.mod_lt _ (by omega)
      · rw [show a' = a from ite_eq_right hc]; exact ha
    have hCurNextLt : curNext < 2048 := Nat.mod_lt _ (by omega)
    split
    · -- curNext != z -> continue loop at B232!
      rename_i hNeZ
      have hneZ : curNext ≠ z := by
        intro h; rw [hTrCur, hTrZ, hCurNextBv, h] at hNeZ; simp at hNeZ
      have hstGe2 : 2 ≤ steps := by
        by_cases h1 : steps = 1
        · subst h1; exact False.elim (hneZ hdist)
        · omega
      have hDistNext : (curNext + (steps - 1)) % 2048 = z := by
        unfold curNext; omega
      have hInvNext : ptsToWords32 (ab 0 + 72#64) arr' ∗ F ⊢
          Inv (steps - 1)
            (b232Args ab e2_64 (carry'.zeroExtend 64) (rp'.zeroExtend 64) z bits a' sh mul mask curNext) := by
        dsimp only [Inv]
        refine Entails.trans ?_
          (sepExists_intro _ (arr', a', curNext, rp'.zeroExtend 64, rp', carry'))
        exact pure_sep_intro ⟨hLen', ha'Lt, hCurNextLt, by omega, by omega, hDistNext,
          bv32_trunc_zext64_eq rp', hloop, rfl⟩
      refine wpBlk_args_eq ?_ (Entails.trans hInvNext (ih (steps - 1) _ (by omega)))
      simp only [b232Args, hTrCur, hTrA, hrp, hCarry'Eq,
        hCurNextBv, hANextBv, hZextCurNext, hStripA, hStripRp]
    · -- curNext == z -> exit to B233!
      rename_i hEqZ
      have heqZ : curNext = z := by
        by_cases h : curNext = z
        · exact h
        · have hne32 : BitVec.ofNat 32 curNext ≠ BitVec.ofNat 32 z := by
            intro hbv; have ht := congrArg BitVec.toNat hbv
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : curNext < 2 ^ 32),
                Nat.mod_eq_of_lt (by omega : z < 2 ^ 32)] at ht; exact h ht
          exact False.elim (hEqZ (by rw [hTrCur, hTrZ, hCurNextBv]; exact bne_iff_ne.2 hne32))
      have hst1Eq : steps - 1 = 0 := by
        unfold curNext at heqZ; omega
      rw [hst1Eq] at hloop
      simp only [decfloatShiftRightInner] at hloop
      rcases Prod.mk.inj hloop with ⟨rfl, r1⟩
      rcases Prod.mk.inj r1 with ⟨rfl, r2⟩
      rcases Prod.mk.inj r2 with ⟨rfl, rfl⟩
      refine wpBlk_args_eq ?_ (hCont (rp'.zeroExtend 64) (bv32_trunc_zext64_eq rp'))
      simp only [b233Args, hTrCur, hTrA, hrp, hCarry'Eq,
        hANextBv, hStripA, hStripRp]
      rfl) steps0 _)
  dsimp only [Inv]
  refine Entails.trans ?_ (sepExists_intro _ (arr0, a0, cur0, rp64_0, rp0, carry0))
  exact pure_sep_intro ⟨hlen0, ha0, hcur0, hst1, hstLe, hdist0, hrp0, hres0, rfl⟩

private theorem stage4_b233_to_b215_wp {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {arr1 arr' : List (BitVec 32)} {a1 z z' : Nat}
    {e2'_64 rp1_64 : BitVec 64} {bits carry : BitVec 32}
    (hLen1 : arr1.length = 2048) (ha1 : a1 < 2048) (hz : z < 2048)
    (hPostEq : (if carry = 0#32 then (arr1, z)
      else if (z + 1) % 2048 = a1 then
        (ringSet arr1 ((z + 2047) % 2048) (ringGet arr1 ((z + 2047) % 2048) ||| 1#32), z)
      else
        (ringSet arr1 z carry, (z + 1) % 2048)) = (arr', z'))
    (hCont : ptsToWords32 (ab 0 + 72#64) arr' ∗ F ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 215
        (b215Args ab e2'_64 rp1_64 z' bits a1) tailPost) :
    ptsToWords32 (ab 0 + 72#64) arr1 ∗ F ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 233
        (b233Args ab e2'_64 (carry.zeroExtend 64) rp1_64 z bits a1) tailPost := by
  prog_enter
  prog_steps_block
  split
  · -- carry == 0 -> B215
    rename_i hc0
    have hcEq : carry = 0#32 := eq_of_beq hc0
    simp only [hcEq, ↓reduceIte] at hPostEq
    rcases Prod.mk.inj hPostEq with ⟨rfl, rfl⟩
    exact hCont
  · -- carry ≠ 0 -> B234
    rename_i hcNe
    have hcNe0 : carry ≠ 0#32 := fun h => hcNe (by rw [h]; rfl)
    simp only [hcNe0, ↓reduceIte] at hPostEq
    have hTrZp1 : (BitVec.ofNat 64 ((z + 1) % 2048)).truncate 32 = BitVec.ofNat 32 ((z + 1) % 2048) :=
      bv32_trunc_ofNat64 (by omega)
    have hTrA1 : (BitVec.ofNat 64 a1).truncate 32 = BitVec.ofNat 32 a1 := bv32_trunc_ofNat64 (by omega)
    prog_enter
    prog_steps_block
    split
    · -- (z+1)%2048 != a1 -> B236 -> B214 -> B215
      rename_i hNeA1
      have hne : (z + 1) % 2048 ≠ a1 := by
        intro h; rw [hTrZp1, hTrA1, h] at hNeA1; simp at hNeA1
      simp only [hne, ↓reduceIte] at hPostEq
      rcases Prod.mk.inj hPostEq with ⟨rfl, rfl⟩
      have hzMod : z % 2048 = z := Nat.mod_eq_of_lt hz
      have haddrZ : (ab 0 + 72#64) + (((BitVec.ofNat 64 z).truncate 32).zeroExtend 64 <<< 2) =
          (ab 0 + 72#64) + BitVec.ofNat 64 (4 * (z % 2048)) := by
        rw [bv32_trunc_ofNat64 (by omega), bv64_zext32_ofNat (by omega), hzMod, bv64_add_scale4_nat]
      prog_enter
      prog_steps_block
      refine with_ring_rw hLen1 haddrZ ?_
      prog_store
      refine unfocus_ring_rw ?_
      prog_pure_n 2
      prog_term
      prog_term
      simp only [Val.asInt, ↓reduceDIte]
      refine wpBlk_args_eq ?_ (stage4_b214_to_b215_wp (Nat.mod_lt _ (by omega)) hCont)
      have hZextZp1 : ((BitVec.ofNat 64 ((z + 1) % 2048)).truncate 32).zeroExtend 64 =
          BitVec.ofNat 64 ((z + 1) % 2048) := by
        rw [hTrZp1, bv64_zext32_ofNat (by omega)]
      simp only [b214Args, hZextZp1]
    · -- (z+1)%2048 == a1 -> B235 -> B215
      rename_i hEqA1
      have heq : (z + 1) % 2048 = a1 := by
        by_cases h : (z + 1) % 2048 = a1
        · exact h
        · have hne32 : BitVec.ofNat 32 ((z + 1) % 2048) ≠ BitVec.ofNat 32 a1 := by
            intro hbv; have ht := congrArg BitVec.toNat hbv
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : (z + 1) % 2048 < 2 ^ 32),
                Nat.mod_eq_of_lt (by omega : a1 < 2 ^ 32)] at ht; exact h ht
          exact False.elim (hEqA1 (by rw [hTrZp1, hTrA1]; exact bne_iff_ne.2 hne32))
      simp only [heq, ↓reduceIte] at hPostEq
      rcases Prod.mk.inj hPostEq with ⟨rfl, rfl⟩
      let prev := (z + 2047) % 2048
      have hPrevMod : prev % 2048 = prev := Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
      have haddrPrev : (ab 0 + 72#64) + (((BitVec.ofNat 64 prev).truncate 32).zeroExtend 64 <<< 2) =
          (ab 0 + 72#64) + BitVec.ofNat 64 (4 * (prev % 2048)) := by
        rw [bv32_trunc_ofNat64 (by omega), bv64_zext32_ofNat (by omega), hPrevMod, bv64_add_scale4_nat]
      prog_enter
      prog_steps_block
      refine with_ring_rw hLen1 haddrPrev ?_
      prog_load
      prog_steps_block
      refine unfocus_ring_rw ?_
      simp only [Val.asInt, ↓reduceDIte]
      exact hCont

private theorem stage4_b230_once_wp {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {arr : List (BitVec 32)} {a z : Nat}
    {rp64 : BitVec 64} {bits rp e2 : BitVec 32}
    (hInv : RightInv arr a z rp e2)
    (hNeed : decfloatNeedShiftRight arr a z rp = true)
    (hrp : rp64.truncate 32 = rp)
    (hCont :
      let (arr', a', z', rp', e2') := decfloatShiftRightOnce arr a z rp e2
      ∀ rp'64 : BitVec 64, rp'64.truncate 32 = rp' →
        ptsToWords32 (ab 0 + 72#64) arr' ∗ F ⊢
          FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 215
            (b215Args ab (e2'.zeroExtend 64) rp'64 z' bits a') tailPost) :
    ptsToWords32 (ab 0 + 72#64) arr ∗ F ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 230
        (b215Args ab (e2.zeroExtend 64) rp64 z bits a) tailPost := by
  have hLen : arr.length = 2048 := hInv.1
  have ha : a < 2048 := hInv.2.1
  have hz : z < 2048 := hInv.2.2.1
  have haz : a ≠ z := hInv.2.2.2.1
  have haMod : a % 2048 = a := Nat.mod_eq_of_lt ha
  have hzMod : z % 2048 = z := Nat.mod_eq_of_lt hz
  have hTrA : (BitVec.ofNat 64 a).truncate 32 = BitVec.ofNat 32 a := bv32_trunc_ofNat64 (by omega)
  have hTrZ : (BitVec.ofNat 64 z).truncate 32 = BitVec.ofNat 32 z := bv32_trunc_ofNat64 (by omega)
  have hZextA : (BitVec.ofNat 32 a).zeroExtend 64 = BitVec.ofNat 64 a := bv64_zext32_ofNat (by omega)
  prog_enter
  prog_steps_block
  prog_branch_false by
    rw [hTrA, hTrZ]
    apply beq_false_of_ne
    intro hbv; have ht := congrArg BitVec.toNat hbv
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : a < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : z < 2 ^ 32)] at ht; exact haz ht
  prog_enter
  prog_pure_n 12
  prog_term
  prog_term
  have hPres := decfloatShiftRightOnce_pres hInv hNeed
  generalize hOnce : decfloatShiftRightOnce arr a z rp e2 = onceRes
  rw [hOnce] at hCont hPres
  rcases onceRes with ⟨arr', a', z', rp', e2'⟩
  dsimp only at hCont
  let len0 := (z + 2048 - a) % 2048
  have hlenPos : 1 ≤ len0 ∧ len0 ≤ 2047 := by unfold len0; omega
  have hDist0 : (a + len0) % 2048 = z := by unfold len0; omega
  by_cases h45 : 45 < rp.toInt
  · -- sh = 9, mask = 511#32, mul = 1953125#32
    have hSgt : (45#32 : BitVec 32).slt rp = true := BitVec.slt_iff_toInt_lt.2 h45
    have hOnceUnf : (let (arr1, a1, rp1, carry) :=
        decfloatShiftRightInner arr a z 9 511#32 1953125#32 len0 a rp 0#32
        if carry = 0#32 then (arr1, a1, z, rp1, e2 + 9#32)
        else if (z + 1) % 2048 = a1 then
          (ringSet arr1 ((z + 2047) % 2048) (ringGet arr1 ((z + 2047) % 2048) ||| 1#32), a1, z, rp1, e2 + 9#32)
        else (ringSet arr1 z carry, a1, (z + 1) % 2048, rp1, e2 + 9#32)) = (arr', a', z', rp', e2') := by
      rw [← hOnce]; unfold decfloatShiftRightOnce; simp only [h45, ↓reduceIte, haMod, hzMod]; rfl
    generalize hIn : decfloatShiftRightInner arr a z 9 511#32 1953125#32 len0 a rp 0#32 = inRes
    rw [hIn] at hOnceUnf
    rcases inRes with ⟨arr1, a1, rp1, carry⟩
    dsimp only at hOnceUnf
    have hInProps := decfloatShiftRightInner_props z hz 9 511#32 1953125#32 (Or.inr ⟨rfl, rfl, rfl⟩)
      len0 arr a a rp 0#32 hLen ha ha hlenPos.2 hDist0 (Or.inl rfl)
      (fun _ => Or.inl ⟨hlenPos.1, hInv.2.2.2.2.1⟩)
      (fun k hk => hInv.2.2.2.2.2.1 k (by unfold ringLen; rw [haMod]; exact hk))
      (fun hc => by exfalso; exact hc rfl) (by decide)
    rw [hIn] at hInProps
    have hLen1 : arr1.length = 2048 := hInProps.1
    have ha1Lt : a1 < 2048 := hInProps.2.1
    have hRestEq : a1 = a' ∧ rp1 = rp' ∧ e2 + 9#32 = e2' ∧
        (if carry = 0#32 then (arr1, z)
          else if (z + 1) % 2048 = a1 then
            (ringSet arr1 ((z + 2047) % 2048) (ringGet arr1 ((z + 2047) % 2048) ||| 1#32), z)
          else (ringSet arr1 z carry, (z + 1) % 2048)) = (arr', z') := by
      by_cases hc : carry = 0#32
      · simp only [hc, ↓reduceIte] at hOnceUnf ⊢
        rcases Prod.mk.inj hOnceUnf with ⟨rfl, r1⟩
        rcases Prod.mk.inj r1 with ⟨rfl, r2⟩
        rcases Prod.mk.inj r2 with ⟨rfl, r3⟩
        rcases Prod.mk.inj r3 with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, rfl, rfl⟩
      · by_cases hfull : (z + 1) % 2048 = a1
        · simp only [hc, hfull, ↓reduceIte] at hOnceUnf ⊢
          rcases Prod.mk.inj hOnceUnf with ⟨rfl, r1⟩
          rcases Prod.mk.inj r1 with ⟨rfl, r2⟩
          rcases Prod.mk.inj r2 with ⟨rfl, r3⟩
          rcases Prod.mk.inj r3 with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl, rfl, rfl⟩
        · simp only [hc, hfull, ↓reduceIte] at hOnceUnf ⊢
          rcases Prod.mk.inj hOnceUnf with ⟨rfl, r1⟩
          rcases Prod.mk.inj r1 with ⟨rfl, r2⟩
          rcases Prod.mk.inj r2 with ⟨rfl, r3⟩
          rcases Prod.mk.inj r3 with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl, rfl, rfl⟩
    rcases hRestEq with ⟨ha1Eq, hrp1Eq, he2'Eq, hPostEq⟩
    refine wpBlk_args_eq ?_
      (stage4_b232_wp hz (Or.inr rfl)
        (fun rp1_64 hrp1 => by
          rw [hrp1Eq] at hrp1
          exact stage4_b233_to_b215_wp hLen1 ha1Lt hz hPostEq
            (by rw [ha1Eq]; exact hCont rp1_64 hrp1))
        arr a a len0 rp64 rp 0#32 hLen ha ha hlenPos.1 hlenPos.2 hDist0 hrp hIn)
    simp only [b232Args, hrp, hSgt, ↓reduceIte, hTrA, hZextA,
      BitVec.add_comm 9#32 e2, he2'Eq]
    rfl
  · -- sh = 1, mask = 1#32, mul = 500000000#32
    have hSgt : (45#32 : BitVec 32).slt rp = false :=
      Bool.eq_false_iff.2 (fun h => h45 (BitVec.slt_iff_toInt_lt.1 h))
    have hOnceUnf : (let (arr1, a1, rp1, carry) :=
        decfloatShiftRightInner arr a z 1 1#32 500000000#32 len0 a rp 0#32
        if carry = 0#32 then (arr1, a1, z, rp1, e2 + 1#32)
        else if (z + 1) % 2048 = a1 then
          (ringSet arr1 ((z + 2047) % 2048) (ringGet arr1 ((z + 2047) % 2048) ||| 1#32), a1, z, rp1, e2 + 1#32)
        else (ringSet arr1 z carry, a1, (z + 1) % 2048, rp1, e2 + 1#32)) = (arr', a', z', rp', e2') := by
      rw [← hOnce]; unfold decfloatShiftRightOnce; simp only [h45, ↓reduceIte, haMod, hzMod]; rfl
    generalize hIn : decfloatShiftRightInner arr a z 1 1#32 500000000#32 len0 a rp 0#32 = inRes
    rw [hIn] at hOnceUnf
    rcases inRes with ⟨arr1, a1, rp1, carry⟩
    dsimp only at hOnceUnf
    have hInProps := decfloatShiftRightInner_props z hz 1 1#32 500000000#32 (Or.inl ⟨rfl, rfl, rfl⟩)
      len0 arr a a rp 0#32 hLen ha ha hlenPos.2 hDist0 (Or.inl rfl)
      (fun _ => Or.inl ⟨hlenPos.1, hInv.2.2.2.2.1⟩)
      (fun k hk => hInv.2.2.2.2.2.1 k (by unfold ringLen; rw [haMod]; exact hk))
      (fun hc => by exfalso; exact hc rfl) (by decide)
    rw [hIn] at hInProps
    have hLen1 : arr1.length = 2048 := hInProps.1
    have ha1Lt : a1 < 2048 := hInProps.2.1
    have hRestEq : a1 = a' ∧ rp1 = rp' ∧ e2 + 1#32 = e2' ∧
        (if carry = 0#32 then (arr1, z)
          else if (z + 1) % 2048 = a1 then
            (ringSet arr1 ((z + 2047) % 2048) (ringGet arr1 ((z + 2047) % 2048) ||| 1#32), z)
          else (ringSet arr1 z carry, (z + 1) % 2048)) = (arr', z') := by
      by_cases hc : carry = 0#32
      · simp only [hc, ↓reduceIte] at hOnceUnf ⊢
        rcases Prod.mk.inj hOnceUnf with ⟨rfl, r1⟩
        rcases Prod.mk.inj r1 with ⟨rfl, r2⟩
        rcases Prod.mk.inj r2 with ⟨rfl, r3⟩
        rcases Prod.mk.inj r3 with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, rfl, rfl⟩
      · by_cases hfull : (z + 1) % 2048 = a1
        · simp only [hc, hfull, ↓reduceIte] at hOnceUnf ⊢
          rcases Prod.mk.inj hOnceUnf with ⟨rfl, r1⟩
          rcases Prod.mk.inj r1 with ⟨rfl, r2⟩
          rcases Prod.mk.inj r2 with ⟨rfl, r3⟩
          rcases Prod.mk.inj r3 with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl, rfl, rfl⟩
        · simp only [hc, hfull, ↓reduceIte] at hOnceUnf ⊢
          rcases Prod.mk.inj hOnceUnf with ⟨rfl, r1⟩
          rcases Prod.mk.inj r1 with ⟨rfl, r2⟩
          rcases Prod.mk.inj r2 with ⟨rfl, r3⟩
          rcases Prod.mk.inj r3 with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl, rfl, rfl⟩
    rcases hRestEq with ⟨ha1Eq, hrp1Eq, he2'Eq, hPostEq⟩
    refine wpBlk_args_eq ?_
      (stage4_b232_wp hz (Or.inl rfl)
        (fun rp1_64 hrp1 => by
          rw [hrp1Eq] at hrp1
          exact stage4_b233_to_b215_wp hLen1 ha1Lt hz hPostEq
            (by rw [ha1Eq]; exact hCont rp1_64 hrp1))
        arr a a len0 rp64 rp 0#32 hLen ha ha hlenPos.1 hlenPos.2 hDist0 hrp hIn)
    simp only [b232Args, hrp, hSgt, Bool.false_eq_true, ↓reduceIte, hTrA, hZextA,
      BitVec.add_comm 1#32 e2, he2'Eq]
    rfl

private theorem stage4_b215_loop_wp {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {bits : BitVec 32}
    {arrR : List (BitVec 32)} {aR zR : Nat} {rpR e2R : BitVec 32}
    (hCont :
      ptsToWords32 (ab 0 + 72#64) arrR ∗ F ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post bAssemble4
          [Val.int .w64 (e2R.zeroExtend 64),
           Val.int .w64 ((ringGet arrR aR).zeroExtend 64),
           Val.int .w64 (BitVec.ofNat 64 zR),
           Val.int .w64 (bits.zeroExtend 64),
           Val.int .w64 (BitVec.ofNat 64 aR)] tailPost) :
    ∀ (arr : List (BitVec 32)) (a z : Nat) (rp64 : BitVec 64) (rp e2 : BitVec 32),
      RightInv arr a z rp e2 →
      rp64.truncate 32 = rp →
      decfloatShiftRightFuel arr a z rp e2 (shiftRightMeasure arr a rp) = (arrR, aR, zR, rpR, e2R) →
      ptsToWords32 (ab 0 + 72#64) arr ∗ F ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 215
          (b215Args ab (e2.zeroExtend 64) rp64 z bits a) tailPost := by
  intro arr0 a0 z0 rp64_0 rp0 e2_0 hInv0 hrp0 hFuel0
  let Inv : Nat → List Val → SepProp := fun m args =>
    ∃ₛ (st : List (BitVec 32) × Nat × Nat × BitVec 64 × BitVec 32 × BitVec 32),
      let (arr, a, z, rp64, rp, e2) := st
      ⌜RightInv arr a z rp e2 ∧ m = shiftRightMeasure arr a rp ∧
        rp64.truncate 32 = rp ∧
        decfloatShiftRightFuel arr a z rp e2 m = (arrR, aR, zR, rpR, e2R) ∧
        args = b215Args ab (e2.zeroExtend 64) rp64 z bits a⌝ ∗
      (ptsToWords32 (ab 0 + 72#64) arr ∗ F)
  refine Entails.trans ?_ (floatscan_loop_nat 215 Inv (by
    intro m args ih
    refine sepExists_elim fun ⟨arr, a, z, rp64, rp, e2⟩ => ?_
    refine pure_sepConj_elim_left fun ⟨hInv, hm, hrp, hFuel, hargs⟩ => ?_
    subst hargs
    refine stage4_b215_check_wp hInv.1 hInv.2.1 hInv.2.2.1 hInv.2.2.2.1 hrp ?_ ?_
    · -- Need shift right -> B230 -> B215 (smaller measure!)
      intro hNeed
      have hPres := decfloatShiftRightOnce_pres hInv hNeed
      generalize hOnce : decfloatShiftRightOnce arr a z rp e2 = onceRes
      rw [hOnce] at hPres
      rcases onceRes with ⟨arr', a', z', rp', e2'⟩
      have hmPos : 1 ≤ m := by omega
      have hmEq : m = (m - 1) + 1 := by omega
      have hFuelNext : decfloatShiftRightFuel arr' a' z' rp' e2' (shiftRightMeasure arr' a' rp') =
          (arrR, aR, zR, rpR, e2R) := by
        rw [hmEq] at hFuel
        simp only [decfloatShiftRightFuel, hNeed, ↓reduceIte, hOnce] at hFuel
        rw [← hFuel]
        exact decfloatShiftRightFuel_ge hPres.1 (Nat.le_refl _) (by omega)
      refine stage4_b230_once_wp hInv hNeed hrp ?_
      rw [hOnce]
      intro rp'64 hrp'
      have hInv' : ptsToWords32 (ab 0 + 72#64) arr' ∗ F ⊢
          Inv (shiftRightMeasure arr' a' rp')
            (b215Args ab (e2'.zeroExtend 64) rp'64 z' bits a') := by
        dsimp only [Inv]
        refine Entails.trans ?_ (sepExists_intro _ (arr', a', z', rp'64, rp', e2'))
        exact pure_sep_intro ⟨hPres.1, rfl, hrp', hFuelNext, rfl⟩
      exact Entails.trans hInv' (ih (shiftRightMeasure arr' a' rp') _ (by omega))
    · -- Done! -> B254
      intro hNeedF
      have hEq : (arr, a, z, rp, e2) = (arrR, aR, zR, rpR, e2R) := by
        have h0 := decfloatShiftRightFuel_ge hInv (Nat.le_refl _)
          (by omega : shiftRightMeasure arr a rp ≤ shiftRightMeasure arr a rp + 1)
        rw [← hm, hFuel] at h0
        simp only [decfloatShiftRightFuel, hNeedF, Bool.false_eq_true, ↓reduceIte] at h0
        exact h0.symm
      rcases Prod.mk.inj hEq with ⟨rfl, r1⟩
      rcases Prod.mk.inj r1 with ⟨rfl, r2⟩
      rcases Prod.mk.inj r2 with ⟨rfl, r3⟩
      rcases Prod.mk.inj r3 with ⟨rfl, rfl⟩
      exact hCont) (shiftRightMeasure arr0 a0 rp0) _)
  dsimp only [Inv]
  refine Entails.trans ?_ (sepExists_intro _ (arr0, a0, z0, rp64_0, rp0, e2_0))
  exact pure_sep_intro ⟨hInv0, rfl, hrp0, hFuel0, rfl⟩

theorem stage4_shiftRight_wp {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {arr : List (BitVec 32)} {a z fuelR : Nat}
    {rp64 : BitVec 64} {rp e2 bits : BitVec 32}
    (hInv : RightInv arr a z rp e2)
    (hmLe : shiftRightMeasure arr a rp ≤ fuelR)
    (hrp : rp64.truncate 32 = rp)
    (hCont :
      let (arrR, aR, zR, _rpR, e2R) := decfloatShiftRightFuel arr a z rp e2 fuelR
      ptsToWords32 (ab 0 + 72#64) arrR ∗ F ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post bAssemble4
          [Val.int .w64 (e2R.zeroExtend 64),
           Val.int .w64 ((ringGet arrR aR).zeroExtend 64),
           Val.int .w64 (BitVec.ofNat 64 zR),
           Val.int .w64 (bits.zeroExtend 64),
           Val.int .w64 (BitVec.ofNat 64 aR)] tailPost) :
    ptsToWords32 (ab 0 + 72#64) arr ∗ F ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 213
        (b213Args (e2.zeroExtend 64) rp64 z bits a) tailPost := by
  have hFuelEq := decfloatShiftRightFuel_ge hInv hmLe (Nat.le_refl _)
  rw [hFuelEq] at hCont
  generalize hF : decfloatShiftRightFuel arr a z rp e2 (shiftRightMeasure arr a rp) = resR
  rcases resR with ⟨arrR, aR, zR, rpR, e2R⟩
  rw [hF] at hCont
  dsimp only at hCont
  prog_enter
  prog_pure_n 12
  prog_term
  prog_term
  refine wpBlk_args_eq ?_
    (stage4_b214_to_b215_wp hInv.2.2.1 (stage4_b215_loop_wp hCont arr a z rp64 rp e2 hInv hrp hF))
  simp only [b214Args]


end VerifiedLibraries.Musl.Floatscan
