/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Floatscan.FloatscanEnv
public import VerifiedLibraries.Musl.Proofs.Floatscan.DecfloatScalePure

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Proofs.Floatscan.DecfloatScale.Base

/-!
# Stages 1–2 (`bStripZeros` & `decfloatAlign9`) for `DecfloatScale`
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Musl.Floatscan

open Arm64 Arm64.Process AtomSep ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.Generated.FloatscanFloatscanV4

private theorem stage1_b188_wp {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {arr : List (BitVec 32)} {rp64 : BitVec 64} {zFinal : Nat}
    (hlen : arr.length = 2048) (h0 : arr.getD 0 0#32 ≠ 0#32)
    (hCont :
      ptsToWords32 (ab 0 + 72#64) arr ∗ F ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 189
          [Val.int .w64 rp64,
           Val.int .w64 (BitVec.ofNat 64 zFinal),
           Val.int .w64 ((ab 0 + 72#64) + BitVec.ofNat 64 (4 * zFinal))] tailPost) :
    ∀ (z : Nat), 1 ≤ z → z ≤ 2045 → decfloatStripZeros arr z = zFinal →
      ptsToWords32 (ab 0 + 72#64) arr ∗ F ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 188
          [Val.int .w64 rp64,
           Val.int .w64 (BitVec.ofNat 64 (z + 1)),
           Val.int .w64 ((ab 0 + 72#64) + BitVec.ofNat 64 (4 * (z + 1)))] tailPost := by
  intro z hz1 hzle hEqZ
  let Inv : Nat → List Val → SepProp := fun n args =>
    ⌜1 ≤ n ∧ n ≤ 2045 ∧ decfloatStripZeros arr n = zFinal ∧
      args = [Val.int .w64 rp64,
              Val.int .w64 (BitVec.ofNat 64 (n + 1)),
              Val.int .w64 ((ab 0 + 72#64) + BitVec.ofNat 64 (4 * (n + 1)))]⌝ ∗
    (ptsToWords32 (ab 0 + 72#64) arr ∗ F)
  refine Entails.trans (pure_sep_intro ⟨hz1, hzle, hEqZ, rfl⟩)
    (floatscan_loop_nat 188 Inv (by
      intro n args ih
      refine pure_sepConj_elim_left fun ⟨hn1, hnle, hsz, hargs⟩ => ?_
      subst hargs
      prog_enter
      prog_pure_n 2
      refine with_ring_ro hlen (bv64_add_ofNat_sub_8 (ab 0 + 72#64) hn1 (by omega)) ?_
      prog_load
      refine unfocus_ring_ro ?_
      prog_steps_block
      split
      · rename_i hEq
        have hget : arr.getD (n - 1) 0#32 = 0#32 := by
          have hr := ringGet_lt arr (i := n - 1) (by omega)
          rw [← hr]; exact of_decide_eq_true hEq
        have hn2 : 2 ≤ n := by
          by_cases h1 : n = 1
          · subst h1; exact False.elim (h0 hget)
          · omega
        have hsz' : decfloatStripZeros arr (n - 1) = zFinal := by
          cases n with
          | zero => omega
          | succ m =>
            simp only [Nat.add_sub_cancel] at hget
            simp only [decfloatStripZeros, Nat.add_sub_cancel] at hsz ⊢
            rw [ite_eq_left hget] at hsz
            exact hsz
        refine wpBlk_args_eq ?_ (Entails.trans (pure_sep_intro ⟨by omega, by omega, hsz', rfl⟩)
          (ih (n - 1) _ (by omega)))
        have hsub1 : BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 ((n - 1) + 1) := by
          rw [bv64_ofNat_sub_one (by omega)]; congr 1; omega
        have hsub4 : (ab 0 + 72#64) + BitVec.ofNat 64 (4 * (n + 1)) - 4#64 =
            (ab 0 + 72#64) + BitVec.ofNat 64 (4 * ((n - 1) + 1)) := by
          rw [bv64_sub_4_step]; congr 2; omega
        simp only [hsub1, hsub4]
      · rename_i hNe
        have hget : arr.getD (n - 1) 0#32 ≠ 0#32 := by
          intro heq
          have hr := ringGet_lt arr (i := n - 1) (by omega)
          exact hNe (by rw [hr, heq]; rfl)
        have hsz' : n = zFinal := by
          cases n with
          | zero => omega
          | succ m =>
            simp only [Nat.add_sub_cancel] at hget
            simp only [decfloatStripZeros] at hsz
            rw [ite_eq_right hget] at hsz
            exact hsz
        refine wpBlk_args_eq ?_ hCont
        have hsub1 : BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 zFinal := by
          rw [bv64_ofNat_sub_one (by omega)]; simp [hsz']
        have hsub4 : (ab 0 + 72#64) + BitVec.ofNat 64 (4 * (n + 1)) - 4#64 =
            (ab 0 + 72#64) + BitVec.ofNat 64 (4 * zFinal) := by
          rw [bv64_sub_4_step, hsz']
        simp only [hsub1, hsub4]) z _)

theorem stage1_stripZeros_wp {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {arr : List (BitVec 32)} {kP : Nat} {rp64 k64 : BitVec 64}
    (hlen : arr.length = 2048) (hk1 : 1 ≤ kP) (hkle : kP ≤ 2045)
    (h0 : arr.getD 0 0#32 ≠ 0#32)
    (hk64 : k64.truncate 32 = BitVec.ofNat 32 kP)
    (hCont :
      let zS := decfloatStripZeros arr kP
      ptsToWords32 (ab 0 + 72#64) arr ∗ F ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 189
          [Val.int .w64 rp64,
           Val.int .w64 (BitVec.ofNat 64 zS),
           Val.int .w64 ((ab 0 + 72#64) + BitVec.ofNat 64 (4 * zS))] tailPost) :
    ptsToWords32 (ab 0 + 72#64) arr ∗ F ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post bStripZeros
        [Val.int .w64 rp64, Val.int .w64 k64] tailPost := by
  prog_enter
  prog_steps_block
  refine wpBlk_args_eq ?_ (stage1_b188_wp hlen h0 hCont kP hk1 hkle rfl)
  have h1 := bv64_shl32_ashr32_ofNat hk64 (by omega)
  have h2 : (k64.truncate 32).signExtend 64 = BitVec.ofNat 64 kP := by
    rw [hk64]; exact bv64_sext32_ofNat (by omega)
  have h3 : BitVec.ofNat 64 kP + 1#64 = BitVec.ofNat 64 (kP + 1) := by
    rw [BitVec.ofNat_add]
  have h4 : (ab 0 + 72#64) + (BitVec.ofNat 64 kP <<< 2) + 4#64 =
      (ab 0 + 72#64) + BitVec.ofNat 64 (4 * (kP + 1)) := by
    rw [bv64_add_scale4_nat, BitVec.add_assoc]
    have h4' : BitVec.ofNat 64 (4 * kP) + 4#64 = BitVec.ofNat 64 (4 * (kP + 1)) := by
      rw [show 4 * (kP + 1) = 4 * kP + 4 by omega, BitVec.ofNat_add]
    rw [h4']
  simp only [h1, h2, h3, h4]

/-! ## Stage 2: Radix-Point `mod 9` Alignment (`B189 → B190..B197 → B198`) -/

private theorem bv64_slt_zero_eq_msb (x : BitVec 64) :
    x.slt 0#64 = x.msb := by
  rw [BitVec.slt, BitVec.toInt_zero]
  by_cases hm : x.msb = true
  · rw [hm]; exact decide_eq_true (BitVec.toInt_neg_of_msb_true hm)
  · have hmf : x.msb = false := Bool.eq_false_iff.2 hm
    rw [hmf]; exact decide_eq_false (by have := BitVec.toInt_nonneg_of_msb_false hmf; omega)

private theorem bv32_sub_add_9_eq_add_ofInt (rp : BitVec 32) {rpm9 : Nat} (h1 : 1 ≤ rpm9) (h2 : rpm9 ≤ 8) :
    rp - BitVec.ofNat 32 rpm9 + 9#32 = rp + BitVec.ofInt 32 (9 - (rpm9 : Int)) := by
  have hsub : BitVec.ofInt 32 (9 - (rpm9 : Int)) = 9#32 - BitVec.ofNat 32 rpm9 := by
    apply BitVec.eq_of_toNat_eq
    have hle : (BitVec.ofNat 32 rpm9).toNat ≤ (9#32 : BitVec 32).toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; change rpm9 ≤ 9; omega
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 hle), BitVec.toNat_ofInt]
    have h9 : (9#32 : BitVec 32).toNat = 9 := rfl
    have hr : (BitVec.ofNat 32 rpm9).toNat = rpm9 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [h9, hr]
    have hmod : (9 - (rpm9 : Int)) % ((2 ^ 32 : Nat) : Int) = 9 - (rpm9 : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]; omega
  rw [hsub, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  congr 1
  exact BitVec.add_comm (-BitVec.ofNat 32 rpm9) 9#32

private theorem bv32_div9_magic_comm {rp : BitVec 32}
    (hlo : -100000 ≤ rp.toInt) (hhi : rp.toInt ≤ 100000) :
    let p : BitVec 64 := BitVec.signExtend 64 rp * BitVec.signExtend 64 (0x38e38e39#32 : BitVec 32)
    let q : BitVec 32 := BitVec.truncate 32 (p.sshiftRight 33 + (p >>> 63))
    let q9 : BitVec 32 := q + (q <<< 3)
    (rp - q9).toInt = rp.toInt.tmod 9 ∧ (rp = q9 ↔ rp.toInt.tmod 9 = 0) := by
  have hm := bv32_div9_magic hlo hhi
  let p : BitVec 64 := BitVec.signExtend 64 rp * BitVec.signExtend 64 (0x38e38e39#32 : BitVec 32)
  let q : BitVec 32 := BitVec.truncate 32 (p.sshiftRight 33 + (p >>> 63))
  let q9 : BitVec 32 := q + (q <<< 3)
  have hsubEq : rp - q9 = BitVec.ofInt 32 (rp.toInt.tmod 9) := hm.2
  have htmBounds : -8 ≤ rp.toInt.tmod 9 ∧ rp.toInt.tmod 9 ≤ 8 := by
    have ha : (rp.toInt.tmod 9).natAbs = rp.toInt.natAbs % 9 := Int.natAbs_tmod rp.toInt 9
    have hlt : rp.toInt.natAbs % 9 < 9 := Nat.mod_lt _ (by omega)
    omega
  have hrem : (rp - q9).toInt = rp.toInt.tmod 9 := by
    rw [hsubEq, BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  refine ⟨hrem, ⟨fun heq => ?_, fun h0 => ?_⟩⟩
  · have hsub0 : rp - q9 = 0#32 := by rw [heq, BitVec.sub_self]
    rw [hsub0, BitVec.toInt_zero] at hrem; exact hrem.symm
  · rw [h0] at hrem
    have hsub0 : rp - q9 = 0#32 := BitVec.eq_of_toInt_eq hrem
    have hcancel : (rp - q9) + q9 = rp := BitVec.sub_add_cancel rp q9
    rw [hsub0, BitVec.zero_add] at hcancel
    exact hcancel.symm

private theorem stage2_b193_to_b198_wp {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {arr : List (BitVec 32)} {zS a rpm9 : Nat}
    {rp64 : BitVec 64} {bits rp carry : BitVec 32}
    (hlen : arr.length = 2048) (hzS : zS ≤ 2045) (_ha : a < 2048)
    (hrpm1 : 1 ≤ rpm9) (hrpm8 : rpm9 ≤ 8) (hrp : rp64.truncate 32 = rp)
    (hCont :
      let (arrF, zF) := if carry = 0#32 then (arr, zS) else (arr.set zS carry, zS + 1)
      let rpF := rp + BitVec.ofInt 32 (9 - (rpm9 : Int))
      ptsToWords32 (ab 0 + 72#64) arrF ∗ F ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 198
          [Val.int .w64 (rpF.zeroExtend 64),
           Val.int .w64 1000000000#64,
           Val.int .w64 (BitVec.ofNat 64 zF),
           Val.int .w64 (bits.zeroExtend 64),
           Val.int .w64 (BitVec.ofNat 64 a)] tailPost) :
    ptsToWords32 (ab 0 + 72#64) arr ∗ F ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 193
        [Val.int .w64 rp64,
         Val.int .w64 1000000000#64,
         Val.int .w64 (BitVec.ofNat 64 zS),
         Val.int .w64 (bits.zeroExtend 64),
         Val.int .w64 (BitVec.ofNat 64 a),
         Val.int .w64 ((ab 0 + 72#64) + BitVec.ofNat 64 (4 * zS)),
         Val.int .w64 (BitVec.ofNat 64 rpm9),
         Val.int .w64 (carry.zeroExtend 64)] tailPost := by
  have hTrC : (carry.zeroExtend 64).truncate 32 = carry := bv32_trunc_zext64_eq carry
  have hTrRpm : (BitVec.ofNat 64 rpm9).truncate 32 = BitVec.ofNat 32 rpm9 :=
    bv32_trunc_ofNat64 (by omega)
  have hRpEq : rp - BitVec.ofNat 32 rpm9 + 9#32 = rp + BitVec.ofInt 32 (9 - (rpm9 : Int)) :=
    bv32_sub_add_9_eq_add_ofInt rp hrpm1 hrpm8
  prog_enter
  prog_steps_block
  split
  · -- carry == 0#32 -> B197 -> B198
    rename_i hEq
    have hc0 : carry = 0#32 := of_decide_eq_true hEq
    prog_enter
    prog_pure_n 6
    prog_term
    prog_term
    simp only [hc0, ↓reduceIte] at hCont
    refine wpBlk_args_eq ?_ hCont
    simp only [hrp, hTrRpm, hRpEq]
  · -- carry ≠ 0#32 -> B194 -> B197 -> B198
    rename_i hNe
    have hcNe : carry ≠ 0#32 := fun h => hNe (by rw [h]; rfl)
    have hzMod : zS % 2048 = zS := Nat.mod_eq_of_lt (by omega)
    have haddr : (ab 0 + 72#64) + BitVec.ofNat 64 (4 * zS) =
        (ab 0 + 72#64) + BitVec.ofNat 64 (4 * (zS % 2048)) := by rw [hzMod]
    prog_enter
    prog_pure_n 5
    refine with_ring_rw hlen haddr ?_
    prog_store
    refine unfocus_ring_rw ?_
    prog_term
    prog_term
    prog_enter
    prog_pure_n 6
    prog_term
    prog_term
    simp only [Val.asInt, ↓reduceDIte]
    have hset : ringSet arr zS carry = arr.set zS carry := by unfold ringSet; rw [hzMod]
    rw [hset]
    simp only [hcNe, ↓reduceIte] at hCont
    refine wpBlk_args_eq ?_ hCont
    have hZ1 : ((BitVec.ofNat 64 zS).truncate 32 + 1#32).zeroExtend 64 =
        BitVec.ofNat 64 (zS + 1) := by
      rw [bv32_trunc_ofNat64 (by omega), show BitVec.ofNat 32 zS + 1#32 = BitVec.ofNat 32 (zS + 1) by
        rw [BitVec.ofNat_add], bv64_zext32_ofNat (by omega)]
    simp only [hrp, hTrRpm, hRpEq, hZ1]

private theorem stage2_b192_wp {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {zS rpm9 : Nat} {bits p10 : BitVec 32}
    {arrF : List (BitVec 32)} {aF zF : Nat} {rpF : BitVec 32}
    (hzS : zS ≤ 2045) (hrpm1 : 1 ≤ rpm9) (hrpm8 : rpm9 ≤ 8) (hp10 : p10 ≠ 0#32)
    (hCont :
      let rpOut := rpF + BitVec.ofInt 32 (9 - (rpm9 : Int))
      ptsToWords32 (ab 0 + 72#64) arrF ∗ F ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 198
          [Val.int .w64 (rpOut.zeroExtend 64),
           Val.int .w64 1000000000#64,
           Val.int .w64 (BitVec.ofNat 64 zF),
           Val.int .w64 (bits.zeroExtend 64),
           Val.int .w64 (BitVec.ofNat 64 aF)] tailPost) :
    ∀ (arr : List (BitVec 32)) (idx a : Nat) (rp64 : BitVec 64) (rp carry : BitVec 32),
      arr.length = 2048 → idx < zS → a < 2048 → rp64.truncate 32 = rp →
      decfloatAlign9Loop arr p10 zS (zS - idx) idx a rp carry = (arrF, aF, zF, rpF) →
      ptsToWords32 (ab 0 + 72#64) arr ∗ F ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 192
          [Val.int .w64 rp64,
           Val.int .w64 1000000000#64,
           Val.int .w64 (BitVec.ofNat 64 zS),
           Val.int .w64 (bits.zeroExtend 64),
           Val.int .w64 (BitVec.ofNat 64 a),
           Val.int .w64 ((ab 0 + 72#64) + BitVec.ofNat 64 (4 * zS)),
           Val.int .w64 (BitVec.ofNat 64 rpm9),
           Val.int .w64 (carry.zeroExtend 64),
           Val.int .w64 (BitVec.ofNat 64 idx),
           Val.int .w64 (p10.zeroExtend 64),
           Val.int .w64 ((BitVec.sdiv 1000000000#32 p10).zeroExtend 64),
           Val.int .w64 (BitVec.ofNat 64 zS),
           Val.int .w64 (ab 0 + 72#64)] tailPost := by
  intro arr0 idx0 a0 rp64_0 rp0 carry0 hlen0 hidx0 ha0 hrp0 hres0
  let mul : BitVec 32 := BitVec.sdiv 1000000000#32 p10
  let Inv : Nat → List Val → SepProp := fun rem args =>
    ∃ₛ (st : List (BitVec 32) × Nat × Nat × BitVec 64 × BitVec 32 × BitVec 32),
      let (arr, idx, a, rp64, rp, carry) := st
      ⌜arr.length = 2048 ∧ idx < zS ∧ rem = zS - idx ∧ a < 2048 ∧
        rp64.truncate 32 = rp ∧
        decfloatAlign9Loop arr p10 zS rem idx a rp carry = (arrF, aF, zF, rpF) ∧
        args = [Val.int .w64 rp64,
                Val.int .w64 1000000000#64,
                Val.int .w64 (BitVec.ofNat 64 zS),
                Val.int .w64 (bits.zeroExtend 64),
                Val.int .w64 (BitVec.ofNat 64 a),
                Val.int .w64 ((ab 0 + 72#64) + BitVec.ofNat 64 (4 * zS)),
                Val.int .w64 (BitVec.ofNat 64 rpm9),
                Val.int .w64 (carry.zeroExtend 64),
                Val.int .w64 (BitVec.ofNat 64 idx),
                Val.int .w64 (p10.zeroExtend 64),
                Val.int .w64 (mul.zeroExtend 64),
                Val.int .w64 (BitVec.ofNat 64 zS),
                Val.int .w64 (ab 0 + 72#64)]⌝ ∗
      (ptsToWords32 (ab 0 + 72#64) arr ∗ F)
  refine Entails.trans ?_ (floatscan_loop_nat 192 Inv (by
    intro rem args ih
    refine sepExists_elim fun ⟨arr, idx, a, rp64, rp, carry⟩ => ?_
    refine pure_sepConj_elim_left fun ⟨hlen, hidx, hrem, ha, hrp, hloop, hargs⟩ => ?_
    subst hargs
    have hidxMod : idx % 2048 = idx := Nat.mod_eq_of_lt (by omega)
    have haddr : (ab 0 + 72#64) + (BitVec.ofNat 64 idx <<< 2) =
        (ab 0 + 72#64) + BitVec.ofNat 64 (4 * (idx % 2048)) := by
      rw [hidxMod, bv64_add_scale4_nat]
    prog_enter
    prog_pure_n 3
    refine with_ring_rw hlen haddr ?_
    prog_load
    prog_pure_n 19
    prog_store
    refine unfocus_ring_rw ?_
    prog_steps_block
    have hTrA : (BitVec.ofNat 64 a).truncate 32 = BitVec.ofNat 32 a := bv32_trunc_ofNat64 (by omega)
    have hTrP10 : (p10.zeroExtend 64).truncate 32 = p10 := bv32_trunc_zext64_eq p10
    have hTrMul : (mul.zeroExtend 64).truncate 32 = mul := bv32_trunc_zext64_eq mul
    have hTrC : (carry.zeroExtend 64).truncate 32 = carry := bv32_trunc_zext64_eq carry
    have hZextA : (BitVec.ofNat 32 a).zeroExtend 64 = BitVec.ofNat 64 a := bv64_zext32_ofNat (by omega)
    have hIdx1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
      rw [BitVec.ofNat_add]
    have hA1 : ((BitVec.ofNat 32 a + 1#32) &&& 0x000007ff#32).zeroExtend 64 =
        BitVec.ofNat 64 ((a + 1) % 2048) := by
      rw [show BitVec.ofNat 32 a + 1#32 = BitVec.ofNat 32 (a + 1) by rw [BitVec.ofNat_add],
          bv32_and_0x7ff, bv64_zext32_ofNat (by omega)]
    have hget : arr.getD idx 0#32 = ringGet arr idx := by rw [ringGet_lt arr (by omega)]
    let cur := ringGet arr idx
    let q := BitVec.udiv cur p10
    let remW := cur - q * p10
    let nv := q + carry
    let arr' := ringSet arr idx nv
    let carry' := mul * remW
    have hset : arr.set idx (BitVec.udiv (ringGet arr idx) p10 + carry) = arr' := by
      unfold arr' ringSet; rw [hidxMod]
    have hLen' : arr'.length = 2048 := by simp [arr', ringSet, hlen]
    have hremPos : rem = (zS - (idx + 1)) + 1 := by omega
    rw [hremPos] at hloop
    simp only [decfloatAlign9Loop, hget, hset] at hloop
    have hIdxEqA : (BitVec.ofNat 64 idx == BitVec.ofNat 64 a) = decide (idx = a) := by
      apply Bool.eq_iff_iff.2
      simp only [beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h; have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at ht; exact ht
      · intro h; subst h; rfl
    have hNvEq0 : (nv == 0#32) = decide (nv = 0#32) := by
      apply Bool.eq_iff_iff.2; simp
    let condB : Bool := decide (nv = 0#32 ∧ idx = a)
    let a' : Nat := if nv = 0#32 ∧ idx = a then (a + 1) % 2048 else a
    let rp' : BitVec 32 := if nv = 0#32 ∧ idx = a then rp - 9#32 else rp
    have hLoopStep : decfloatAlign9Loop arr' p10 zS (zS - (idx + 1)) (idx + 1) a' rp' carry' =
        (arrF, aF, zF, rpF) := by
      by_cases hc : nv = 0#32 ∧ idx = a
      · have hc1 : BitVec.udiv (ringGet arr idx) p10 + carry = 0#32 := hc.1
        have hc2 : idx = a := hc.2
        rw [ite_eq_left ⟨hc1, hc2⟩] at hloop
        dsimp only at hloop
        have ha' : a' = (a + 1) % 2048 := ite_eq_left hc
        have hrp' : rp' = rp - 9#32 := ite_eq_left hc
        rw [ha', hrp']
        exact hloop
      · have hc' : ¬ (BitVec.udiv (ringGet arr idx) p10 + carry = 0#32 ∧ idx = a) := hc
        rw [ite_eq_right hc'] at hloop
        dsimp only at hloop
        have ha' : a' = a := ite_eq_right hc
        have hrp' : rp' = rp := ite_eq_right hc
        rw [ha', hrp']
        exact hloop
    have hCondEq : (if (BitVec.ofNat 64 idx == (BitVec.ofNat 32 a).zeroExtend 64) = true then
        nv == 0#32 else false) = condB := by
      rw [hZextA, hIdxEqA, hNvEq0]
      by_cases h1 : idx = a <;> by_cases h2 : nv = 0#32 <;> simp [condB, h1, h2]
    have hRpSel : (if condB = true then rp - 9#32 else rp).zeroExtend 64 = rp'.zeroExtend 64 := by
      by_cases hc : nv = 0#32 ∧ idx = a <;> simp [condB, rp', hc]
    have hASel : (if condB = true then (BitVec.ofNat 32 a + 1#32) &&& 0x000007ff#32
        else BitVec.ofNat 32 a).zeroExtend 64 = BitVec.ofNat 64 a' := by
      by_cases hc : nv = 0#32 ∧ idx = a
      · simp only [condB, a', hc]; exact hA1
      · simp only [condB, a', hc, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hZextA
    have hCarryComm : (cur - q * p10) * mul = carry' := by
      exact BitVec.mul_comm _ _
    have hA'Lt : a' < 2048 := by
      by_cases hc : nv = 0#32 ∧ idx = a
      · simp only [a', hc]; exact Nat.mod_lt _ (by omega)
      · simp only [a', hc, ↓reduceIte]; exact ha
    have hUdivEq : evalBinOp BinOp.udiv W.w32 (ringGet arr idx) p10 = q := by
      have hpne : (p10.toNat == 0) = false := beq_false_of_ne (fun h => hp10 (BitVec.eq_of_toNat_eq h))
      unfold evalBinOp
      simp only [hpne, Bool.false_eq_true, ↓reduceIte]
      rfl
    simp only [Val.asInt, ↓reduceDIte, hUdivEq]
    split
    · -- idx + 1 ≠ zS -> loop!
      rename_i hNe
      have hidx1 : idx + 1 < zS := by
        by_cases hge : idx + 1 = zS
        · rw [hIdx1, hge] at hNe; simp at hNe
        · omega
      have hInvNext : ptsToWords32 (ab 0 + 72#64) arr' ∗ F ⊢
          Inv (zS - (idx + 1))
            [Val.int .w64 (rp'.zeroExtend 64),
             Val.int .w64 1000000000#64,
             Val.int .w64 (BitVec.ofNat 64 zS),
             Val.int .w64 (bits.zeroExtend 64),
             Val.int .w64 (BitVec.ofNat 64 a'),
             Val.int .w64 ((ab 0 + 72#64) + BitVec.ofNat 64 (4 * zS)),
             Val.int .w64 (BitVec.ofNat 64 rpm9),
             Val.int .w64 (carry'.zeroExtend 64),
             Val.int .w64 (BitVec.ofNat 64 (idx + 1)),
             Val.int .w64 (p10.zeroExtend 64),
             Val.int .w64 (mul.zeroExtend 64),
             Val.int .w64 (BitVec.ofNat 64 zS),
             Val.int .w64 (ab 0 + 72#64)] := by
        dsimp only [Inv]
        refine Entails.trans ?_ (sepExists_intro _ (arr', idx + 1, a', rp'.zeroExtend 64, rp', carry'))
        exact pure_sep_intro ⟨hLen', hidx1, rfl, hA'Lt, bv32_trunc_zext64_eq rp', hLoopStep, rfl⟩
      refine wpBlk_args_eq ?_ (Entails.trans hInvNext (ih (zS - (idx + 1)) _ (by omega)))
      simp only [hTrA, hrp, hIdx1, hCondEq, hRpSel, hASel, hCarryComm,
        cur, q, nv]
    · -- idx + 1 = zS -> exit to B193!
      rename_i hEq
      have hidxEq : idx + 1 = zS := by
        by_cases he : idx + 1 = zS
        · exact he
        · have hne64 : BitVec.ofNat 64 zS ≠ BitVec.ofNat 64 (idx + 1) := by
            intro h; have ht := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega)] at ht; exact he ht.symm
          have htb : (BitVec.ofNat 64 zS != BitVec.ofNat 64 idx + 1#64) = true := by
            rw [hIdx1]; exact bne_iff_ne.2 hne64
          exact False.elim (hEq htb)
      have hrem0 : zS - (idx + 1) = 0 := by omega
      rw [hrem0] at hLoopStep
      simp only [decfloatAlign9Loop] at hLoopStep
      have hCont' :
          let (arrOut, zOut) := if carry' = 0#32 then (arr', zS) else (arr'.set zS carry', zS + 1)
          let rpOut := rp' + BitVec.ofInt 32 (9 - (rpm9 : Int))
          ptsToWords32 (ab 0 + 72#64) arrOut ∗ F ⊢
            FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 198
              [Val.int .w64 (rpOut.zeroExtend 64),
               Val.int .w64 1000000000#64,
               Val.int .w64 (BitVec.ofNat 64 zOut),
               Val.int .w64 (bits.zeroExtend 64),
               Val.int .w64 (BitVec.ofNat 64 a')] tailPost := by
        by_cases hc0 : carry' = 0#32
        · simp only [hc0, ↓reduceIte] at hLoopStep ⊢
          rcases Prod.mk.inj hLoopStep with ⟨rfl, hrest⟩
          rcases Prod.mk.inj hrest with ⟨rfl, hrest2⟩
          rcases Prod.mk.inj hrest2 with ⟨rfl, rfl⟩
          exact hCont
        · simp only [hc0, ↓reduceIte] at hLoopStep ⊢
          rcases Prod.mk.inj hLoopStep with ⟨rfl, hrest⟩
          rcases Prod.mk.inj hrest with ⟨rfl, hrest2⟩
          rcases Prod.mk.inj hrest2 with ⟨rfl, rfl⟩
          exact hCont
      refine wpBlk_args_eq ?_
        (stage2_b193_to_b198_wp hLen' hzS hA'Lt hrpm1 hrpm8 (bv32_trunc_zext64_eq rp') hCont')
      simp only [hTrA, hrp, hCondEq, hRpSel, hASel, hCarryComm,
        cur, q, nv]) (zS - idx0) _)
  exact Entails.trans (pure_sep_intro ⟨hlen0, hidx0, rfl, ha0, hrp0, hres0, rfl⟩)
    (sepExists_intro (fun st =>
      let (arr, idx, a, rp64, rp, carry) := st
      ⌜arr.length = 2048 ∧ idx < zS ∧ zS - idx0 = zS - idx ∧ a < 2048 ∧
        rp64.truncate 32 = rp ∧
        decfloatAlign9Loop arr p10 zS (zS - idx0) idx a rp carry = (arrF, aF, zF, rpF) ∧
        [Val.int .w64 rp64_0,
         Val.int .w64 1000000000#64,
         Val.int .w64 (BitVec.ofNat 64 zS),
         Val.int .w64 (bits.zeroExtend 64),
         Val.int .w64 (BitVec.ofNat 64 a0),
         Val.int .w64 ((ab 0 + 72#64) + BitVec.ofNat 64 (4 * zS)),
         Val.int .w64 (BitVec.ofNat 64 rpm9),
         Val.int .w64 (carry0.zeroExtend 64),
         Val.int .w64 (BitVec.ofNat 64 idx0),
         Val.int .w64 (p10.zeroExtend 64),
         Val.int .w64 (mul.zeroExtend 64),
         Val.int .w64 (BitVec.ofNat 64 zS),
         Val.int .w64 (ab 0 + 72#64)] =
        [Val.int .w64 rp64,
         Val.int .w64 1000000000#64,
         Val.int .w64 (BitVec.ofNat 64 zS),
         Val.int .w64 (bits.zeroExtend 64),
         Val.int .w64 (BitVec.ofNat 64 a),
         Val.int .w64 ((ab 0 + 72#64) + BitVec.ofNat 64 (4 * zS)),
         Val.int .w64 (BitVec.ofNat 64 rpm9),
         Val.int .w64 (carry.zeroExtend 64),
         Val.int .w64 (BitVec.ofNat 64 idx),
         Val.int .w64 (p10.zeroExtend 64),
         Val.int .w64 (mul.zeroExtend 64),
         Val.int .w64 (BitVec.ofNat 64 zS),
         Val.int .w64 (ab 0 + 72#64)]⌝ ∗
      (ptsToWords32 (ab 0 + 72#64) arr ∗ F)) (arr0, idx0, a0, rp64_0, rp0, carry0))

theorem stage2_align9_wp {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {arr : List (BitVec 32)} {zS : Nat}
    {rp64 : BitVec 64} {rp32 bits : BitVec 32}
    (hlen : arr.length = 2048) (hz1 : 1 ≤ zS) (hzle : zS ≤ 2045)
    (hrpLo : -100000 ≤ rp32.toInt) (hrpHi : rp32.toInt ≤ 100000)
    (hrpTr : rp64.truncate 32 = rp32) (hrpMsb : rp64.msb = rp32.msb)
    (hCont :
      let (arrA, aA, zA, rpA) := decfloatAlign9 arr zS rp32
      ∀ rpA64 : BitVec 64, rpA64.truncate 32 = rpA →
        ptsToWords32 (ab 0 + 72#64) arrA ∗
          (ptsToU32 (ab 0 + 12#64) .full bits ∗
            (ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗ F)) ⊢
          FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 198
            [Val.int .w64 rpA64,
             Val.int .w64 1000000000#64,
             Val.int .w64 (BitVec.ofNat 64 zA),
             Val.int .w64 (bits.zeroExtend 64),
             Val.int .w64 (BitVec.ofNat 64 aA)] tailPost) :
    ptsToU32 (ab 0 + 12#64) .full bits ∗
      (ptsToWords32 (ab 0 + 72#64) arr ∗
        (ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗ F)) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 189
        [Val.int .w64 rp64,
         Val.int .w64 (BitVec.ofNat 64 zS),
         Val.int .w64 ((ab 0 + 72#64) + BitVec.ofNat 64 (4 * zS))] tailPost := by
  prog_enter
  prog_pure_n 2
  prog_load
  prog_steps_block
  split
  · -- rp32 == 9 * q -> remSigned = 0 -> B195 -> B198
    rename_i hEq
    have hmagic := bv32_div9_magic_comm hrpLo hrpHi
    prog_enter
    prog_pure_n 1
    prog_term
    prog_term
    have hrem0 : rp32.toInt.tmod 9 = 0 := by
      rw [hrpTr] at hEq
      exact hmagic.2.1 (of_decide_eq_true hEq)
    have hAlign : decfloatAlign9 arr zS rp32 = (arr, 0, zS, rp32) := by
      unfold decfloatAlign9; simp [hrem0]
    rw [hAlign] at hCont
    refine Entails.trans (by sep_perm) (wpBlk_args_eq ?_ (hCont rp64 hrpTr))
    rfl
  · -- rp32 ≠ 9 * q -> remSigned ≠ 0 -> B190 -> B191 -> B192
    rename_i hNe
    have hmagic := bv32_div9_magic_comm hrpLo hrpHi
    have hremNe : rp32.toInt.tmod 9 ≠ 0 := by
      intro h0
      have heq := hmagic.2.2 h0
      rw [hrpTr] at hNe
      exact hNe (by rw [← heq]; exact beq_self_eq_true _)
    prog_enter
    prog_steps_block
    prog_branch_false by
      apply beq_false_of_ne
      intro hzt
      have ht := congrArg BitVec.toNat hzt
      have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h0] at ht
      exact absurd ht (by omega)
    -- zS ≠ 0 -> B191
    let remSigned : Int := rp32.toInt.tmod 9
    let rpm9Int : Int := if rp32.toInt < 0 then remSigned + 9 else remSigned
    have hndvd : ¬ (9 ∣ rp32.toInt) := by
      intro ⟨k, hk⟩
      have h0 : rp32.toInt.tmod 9 = 0 := by rw [hk, Int.mul_tmod]; simp
      exact hremNe h0
    have hEmod : rp32.toInt % 9 = rpm9Int := by
      have he := Int.emod_eq_tmod (a := rp32.toInt) (b := 9)
      by_cases hneg : rp32.toInt < 0
      · have hnot : ¬ (0 ≤ rp32.toInt ∨ (9 : Int) ∣ rp32.toInt) := fun h => h.elim (by omega) hndvd
        simp only [hnot, ↓reduceIte] at he
        simp only [rpm9Int, hneg, ↓reduceIte, remSigned]
        omega
      · have hor : 0 ≤ rp32.toInt ∨ (9 : Int) ∣ rp32.toInt := Or.inl (by omega)
        simp only [hor, ↓reduceIte] at he
        simp only [rpm9Int, hneg, ↓reduceIte, remSigned]
        omega
    have hmodNe0 : rp32.toInt % 9 ≠ 0 := fun h0 => hndvd (Int.dvd_of_emod_eq_zero h0)
    have hrpmBounds : 1 ≤ rpm9Int ∧ rpm9Int ≤ 8 := by omega
    have hremRange : -8 ≤ remSigned ∧ remSigned ≤ 8 := by
      by_cases hneg : rp32.toInt < 0 <;> simp only [rpm9Int, hneg, ↓reduceIte] at hrpmBounds <;> omega
    let rpm9 : Nat := rpm9Int.toNat
    have hrpm1 : 1 ≤ rpm9 := by omega
    have hrpm8 : rpm9 ≤ 8 := by omega
    have hrpmCast : (rpm9 : Int) = rpm9Int := by omega
    have hIdxLt : 8 - rpm9 < 8 := by omega
    have hSlt : rp64.slt 0#64 = decide (rp32.toInt < 0) := by
      rw [bv64_slt_zero_eq_msb, hrpMsb]
      by_cases hm : rp32.msb = true
      · rw [hm]; have := BitVec.toInt_neg_of_msb_true hm; symm; exact decide_eq_true this
      · have hmf : rp32.msb = false := Bool.eq_false_iff.2 hm
        rw [hmf]; have := BitVec.toInt_nonneg_of_msb_false hmf; symm; exact decide_eq_false (by omega)
    let q64 := ((BitVec.signExtend 64 rp32 *
        BitVec.signExtend 64 (0x38e38e39#32 : BitVec 32)).sshiftRight 33) +
        ((BitVec.signExtend 64 rp32 *
          BitVec.signExtend 64 (0x38e38e39#32 : BitVec 32)) >>> 63)
    let rem32 := rp32 - (q64.truncate 32 + (q64.truncate 32 <<< 3))
    have hRemToInt : rem32.toInt = remSigned := hmagic.1
    have hSelRpm :
        (if rp64.slt 0#64 = true then
          rp32 - (BitVec.truncate 32 ((BitVec.signExtend 64 rp32 * BitVec.signExtend 64 (0x38e38e39#32 : BitVec 32)).sshiftRight 33 +
            ((BitVec.signExtend 64 rp32 * BitVec.signExtend 64 (0x38e38e39#32 : BitVec 32)) >>> 63)) +
            (BitVec.truncate 32 ((BitVec.signExtend 64 rp32 * BitVec.signExtend 64 (0x38e38e39#32 : BitVec 32)).sshiftRight 33 +
              ((BitVec.signExtend 64 rp32 * BitVec.signExtend 64 (0x38e38e39#32 : BitVec 32)) >>> 63)) <<< 3)) + 9#32
         else
          rp32 - (BitVec.truncate 32 ((BitVec.signExtend 64 rp32 * BitVec.signExtend 64 (0x38e38e39#32 : BitVec 32)).sshiftRight 33 +
            ((BitVec.signExtend 64 rp32 * BitVec.signExtend 64 (0x38e38e39#32 : BitVec 32)) >>> 63)) +
            (BitVec.truncate 32 ((BitVec.signExtend 64 rp32 * BitVec.signExtend 64 (0x38e38e39#32 : BitVec 32)).sshiftRight 33 +
              ((BitVec.signExtend 64 rp32 * BitVec.signExtend 64 (0x38e38e39#32 : BitVec 32)) >>> 63)) <<< 3))) =
        BitVec.ofNat 32 rpm9 := by
      change (if rp64.slt 0#64 = true then rem32 + 9#32 else rem32) = BitVec.ofNat 32 rpm9
      rw [hSlt]
      apply BitVec.eq_of_toInt_eq
      have hOfNat : (BitVec.ofNat 32 rpm9).toInt = rpm9Int := by
        rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        split <;> omega
      rw [hOfNat]
      by_cases hneg : rp32.toInt < 0
      · simp only [hneg, decide_true, ↓reduceIte, rpm9Int]
        rw [BitVec.toInt_add, hRemToInt, show (9#32 : BitVec 32).toInt = 9 by rfl]
        exact Int.bmod_eq_of_le (by omega) (by omega)
      · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte, rpm9Int]
        exact hRemToInt
    have hP10Addr : symAddr symP10s +
        ((8#32 - BitVec.ofNat 32 rpm9).signExtend 64 <<< 2) =
        symAddr symP10s + BitVec.ofNat 64 (4 * (8 - rpm9)) := by
      have hsub : 8#32 - BitVec.ofNat 32 rpm9 = BitVec.ofNat 32 (8 - rpm9) := by
        apply BitVec.eq_of_toNat_eq
        have hle : (BitVec.ofNat 32 rpm9).toNat ≤ (8#32 : BitVec 32).toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; change rpm9 ≤ 8; exact hrpm8
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 hle)]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rpm9 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : 8 - rpm9 < 2 ^ 32)]
      rw [hsub, bv64_sext32_ofNat (by omega), bv64_add_scale4_nat]
    prog_enter
    prog_pure_n 10
    refine Entails.trans (by sep_perm :
      ptsToU32 (ab 0 + 12#64) .full bits ∗ (ptsToWords32 (ab 0 + 72#64) arr ∗
        (ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗ F)) ⊢
      ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗
        (ptsToWords32 (ab 0 + 72#64) arr ∗ (ptsToU32 (ab 0 + 12#64) .full bits ∗ F))) ?_
    refine with_p10s_ro (addr := symAddr symP10s + BitVec.ofNat 64 (4 * (8 - rpm9))) hIdxLt rfl ?_
    have hSym12 : arm64V4Arch.symAddr
        (floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab) 12 = symAddr symP10s := rfl
    simp only [hrpTr, hSelRpm, hSym12, hP10Addr]
    prog_load
    refine drop_head_ro ?_
    refine Entails.trans (by sep_perm :
      ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗
        (ptsToWords32 (ab 0 + 72#64) arr ∗ (ptsToU32 (ab 0 + 12#64) .full bits ∗ F)) ⊢
      ptsToWords32 (ab 0 + 72#64) arr ∗
        (ptsToU32 (ab 0 + 12#64) .full bits ∗
          (ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗ F))) ?_
    prog_pure_n 8
    prog_term
    prog_term
    have hAlign : decfloatAlign9 arr zS rp32 =
        let (arr', a', z', rp') :=
          decfloatAlign9Loop arr (decfloatP10s (8 - rpm9)) zS zS 0 0 rp32 0#32
        (arr', a', z', rp' + BitVec.ofInt 32 (9 - (rpm9 : Int))) := by
      unfold decfloatAlign9
      have h8eq : (8 - rpm9Int).toNat = 8 - rpm9 := by omega
      simp only [remSigned, hremNe, ↓reduceIte, rpm9Int, h8eq, hrpmCast]
    rw [hAlign] at hCont
    generalize hL : decfloatAlign9Loop arr (decfloatP10s (8 - rpm9)) zS zS 0 0 rp32 0#32 = loopRes
    rcases loopRes with ⟨arrF, aF, zF, rpF⟩
    rw [hL] at hCont
    dsimp only at hCont
    refine wpBlk_args_eq ?_
      (stage2_b192_wp hzle hrpm1 hrpm8 (decfloatP10s_props hIdxLt).1
        (hCont _ (bv32_trunc_zext64_eq _))
        arr 0 0 rp64 rp32 0#32 hlen hz1 (by omega) hrpTr (by simpa using hL))
    have hZextZ : ((BitVec.ofNat 64 zS).truncate 32).zeroExtend 64 = BitVec.ofNat 64 zS := by
      rw [bv32_trunc_ofNat64 (by omega), bv64_zext32_ofNat (by omega)]
    have hSdiv : evalBinOp BinOp.sdiv W.w32 1000000000#32 (decfloatP10s (8 - rpm9)) =
        BitVec.sdiv 1000000000#32 (decfloatP10s (8 - rpm9)) := by
      have hp0 := (decfloatP10s_props hIdxLt).1
      have hne0 : ((decfloatP10s (8 - rpm9)).toInt == 0) = false :=
        beq_false_of_ne (fun h => hp0 (BitVec.eq_of_toInt_eq h))
      unfold evalBinOp
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    simp only [hZextZ, hSdiv, bv64_zext32_ofNat (by omega : rpm9 < 2 ^ 32)]
    rfl


end VerifiedLibraries.Musl.Floatscan
