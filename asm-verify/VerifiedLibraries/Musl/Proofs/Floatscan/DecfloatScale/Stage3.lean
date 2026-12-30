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
# Stage 3 (`decfloatShiftLeftFuel`) for `DecfloatScale`
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Musl.Floatscan

open Arm64 Arm64.Process AtomSep ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.Generated.FloatscanFloatscanV4

/-! ## Stage 3: Upscale 29-Bit Left-Shift Loop (`B198..B212 → B213`) -/

private abbrev b204Args (ab : AllocaId → BitVec 64) (e2_64 rp64 : BitVec 64)
    (z : Nat) (bits : BitVec 32) (a : Nat) : List Val :=
  [Val.int .w64 e2_64,
   Val.int .w64 rp64,
   Val.int .w64 1000000000#64,
   Val.int .w64 (BitVec.ofNat 64 z),
   Val.int .w64 (bits.zeroExtend 64),
   Val.int .w64 (BitVec.ofNat 64 a),
   Val.int .w64 10384593#64,
   Val.int .w64 1000000000#64,
   Val.int .w64 (ab 0 + 72#64),
   Val.int .w64 19342813113834067#64]

private theorem bv64_mul29_tmp_lt {x carry : BitVec 32}
    (hx : x.toNat < 2 ^ 30) (hc : carry.toNat < 2 ^ 30) :
    ((x.zeroExtend 64 <<< 29) + carry.zeroExtend 64).toNat < 2 ^ 60 := by
  have hx64 : (x.zeroExtend 64).toNat = x.toNat := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hc64 : (carry.zeroExtend 64).toNat = carry.toNat := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hsh : (x.zeroExtend 64 <<< 29).toNat = x.toNat * 2 ^ 29 := by
    rw [BitVec.toNat_shiftLeft, hx64, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, hsh, hc64]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

private theorem bv64_mul29_step_gt {x carry : BitVec 32}
    (hx : x.toNat < 2 ^ 30) (hc : carry.toNat < 2 ^ 30)
    (hgt : (1000000000#64 : BitVec 64).ult ((x.zeroExtend 64 <<< 29) + carry.zeroExtend 64) = true) :
    let tmp := (x.zeroExtend 64 <<< 29) + carry.zeroExtend 64
    let q64 := evalBinOp BinOp.mulhU W.w64 (tmp >>> 9) 19342813113834067#64 >>> 11
    let r64 := tmp - q64 * 1000000000#64
    q64 = (decfloatMul29Step x carry).2.zeroExtend 64 ∧
    r64 = (decfloatMul29Step x carry).1.zeroExtend 64 := by
  intro tmp q64 r64
  have htmpLt : tmp.toNat < 2 ^ 60 := bv64_mul29_tmp_lt hx hc
  have hnotLe : ¬ (tmp ≤ 1000000000#64) := by
    rw [BitVec.ult_iff_lt] at hgt
    intro hle; exact Nat.not_lt.2 (BitVec.le_def.1 hle) (BitVec.lt_def.1 hgt)
  have hmulh : q64 = BitVec.ofNat 64 (tmp.toNat / 1000000000) := by
    change BitVec.ofNat 64 (((tmp >>> 9).toNat * (19342813113834067#64 : BitVec 64).toNat) / 2 ^ 64) >>> 11 = _
    exact bv64_div1e9_umulh htmpLt
  have hqSmall : tmp.toNat / 1000000000 < 2 ^ 32 := by omega
  have hrSmall : tmp.toNat % 1000000000 < 1000000000 := Nat.mod_lt _ (by omega)
  have hqEq : q64 = (BitVec.truncate 32 (BitVec.ofNat 64 (tmp.toNat / 1000000000))).zeroExtend 64 := by
    rw [hmulh, bv32_trunc_ofNat64 hqSmall, bv64_zext32_ofNat hqSmall]
  have hr64Eq : r64 = BitVec.ofNat 64 (tmp.toNat % 1000000000) := by
    change tmp - q64 * 1000000000#64 = _
    rw [hmulh]
    apply BitVec.eq_of_toNat_eq
    have hmul : (BitVec.ofNat 64 (tmp.toNat / 1000000000) * 1000000000#64).toNat =
        (tmp.toNat / 1000000000) * 1000000000 := by
      have h1e9 : (1000000000#64 : BitVec 64).toNat = 1000000000 := rfl
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tmp.toNat / 1000000000 < 2 ^ 64), h1e9]
      exact Nat.mod_eq_of_lt (by omega)
    have hle : (BitVec.ofNat 64 (tmp.toNat / 1000000000) * 1000000000#64).toNat ≤ tmp.toNat := by
      rw [hmul]; exact Nat.div_mul_le_self _ _
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 hle), hmul, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : tmp.toNat % 1000000000 < 2 ^ 64)]
    have hdm := Nat.div_add_mod tmp.toNat 1000000000
    rw [Nat.mul_comm] at hdm; omega
  have hr32Eq : BitVec.truncate 32 tmp -
      BitVec.truncate 32 (BitVec.ofNat 64 (tmp.toNat / 1000000000)) * 1000000000#32 =
      BitVec.ofNat 32 (tmp.toNat % 1000000000) := by
    have htmpTr : BitVec.truncate 32 tmp =
        BitVec.ofNat 32 (tmp.toNat % 1000000000) +
          BitVec.truncate 32 (BitVec.ofNat 64 (tmp.toNat / 1000000000)) * 1000000000#32 := by
      apply BitVec.eq_of_toNat_eq
      have h1e9 : (1000000000#32 : BitVec 32).toNat = 1000000000 := rfl
      have hqTr : (BitVec.truncate 32 (BitVec.ofNat 64 (tmp.toNat / 1000000000))).toNat =
          tmp.toNat / 1000000000 := by
        rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : tmp.toNat / 1000000000 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : tmp.toNat / 1000000000 < 2 ^ 32)]
      have hlhs : (BitVec.truncate 32 tmp).toNat = tmp.toNat % 2 ^ 32 := by
        rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
      have hrhs : (BitVec.ofNat 32 (tmp.toNat % 1000000000) +
          BitVec.truncate 32 (BitVec.ofNat 64 (tmp.toNat / 1000000000)) * 1000000000#32).toNat =
          (tmp.toNat % 1000000000 + (tmp.toNat / 1000000000) * 1000000000 % 2 ^ 32) % 2 ^ 32 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_mul, hqTr, h1e9,
            Nat.mod_eq_of_lt (by omega : tmp.toNat % 1000000000 < 2 ^ 32)]
      rw [hlhs, hrhs]
      have hdm : tmp.toNat = tmp.toNat % 1000000000 + (tmp.toNat / 1000000000) * 1000000000 := by
        have h := Nat.div_add_mod tmp.toNat 1000000000; rw [Nat.mul_comm] at h; omega
      calc tmp.toNat % 2 ^ 32
          = (tmp.toNat % 1000000000 + (tmp.toNat / 1000000000) * 1000000000) % 2 ^ 32 := by rw [← hdm]
        _ = (tmp.toNat % 1000000000 + (tmp.toNat / 1000000000) * 1000000000 % 2 ^ 32) % 2 ^ 32 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : tmp.toNat % 1000000000 < 2 ^ 32)]
    rw [htmpTr, BitVec.add_sub_cancel]
  have hrEq : r64 = (BitVec.truncate 32 tmp -
      BitVec.truncate 32 (BitVec.ofNat 64 (tmp.toNat / 1000000000)) * 1000000000#32).zeroExtend 64 := by
    rw [hr32Eq, bv64_zext32_ofNat (by omega), hr64Eq]
  unfold decfloatMul29Step
  simp only [tmp, hnotLe, ↓reduceIte]
  exact ⟨hqEq, hrEq⟩

private theorem bv64_mul29_step_le {x carry : BitVec 32}
    (hle : ¬ ((1000000000#64 : BitVec 64).ult ((x.zeroExtend 64 <<< 29) + carry.zeroExtend 64) = true)) :
    let tmp := (x.zeroExtend 64 <<< 29) + carry.zeroExtend 64
    (0#64 : BitVec 64) = (decfloatMul29Step x carry).2.zeroExtend 64 ∧
    tmp = (decfloatMul29Step x carry).1.zeroExtend 64 := by
  intro tmp
  have hle' : tmp ≤ 1000000000#64 := by
    rw [BitVec.le_def]
    by_cases h : tmp.toNat ≤ (1000000000#64 : BitVec 64).toNat
    · exact h
    · have hlt : (1000000000#64 : BitVec 64) < tmp := BitVec.lt_def.2 (by omega)
      exact False.elim (hle (BitVec.ult_iff_lt.2 hlt))
  have htmpLt32 : tmp.toNat < 2 ^ 32 := by
    have h1 := BitVec.le_def.1 hle'
    have h1e9 : (1000000000#64 : BitVec 64).toNat = 1000000000 := rfl
    omega
  have htmpZext : tmp = (BitVec.truncate 32 tmp).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_setWidth, Nat.mod_eq_of_lt htmpLt32, Nat.mod_eq_of_lt (by omega : tmp.toNat < 2 ^ 64)]
  unfold decfloatMul29Step
  simp only [tmp, hle', ↓reduceIte]
  exact ⟨rfl, htmpZext⟩

private theorem stage3_b206_wp {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {arr : List (BitVec 32)} {a z cur : Nat}
    {e2_64 rp64 : BitVec 64} {bits nv carry' : BitVec 32}
    (ha : a < 2048) (hz : z < 2048) (hcur : cur < 2048)
    (hContEq : cur = a →
      ptsToWords32 (ab 0 + 72#64) (ringSet arr cur nv) ∗ F ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 200
          [Val.int .w64 e2_64,
           Val.int .w64 rp64,
           Val.int .w64 1000000000#64,
           Val.int .w64 (bits.zeroExtend 64),
           Val.int .w64 (BitVec.ofNat 64 a),
           Val.int .w64 10384593#64,
           Val.int .w64 1000000000#64,
           Val.int .w64 (ab 0 + 72#64),
           Val.int .w64 19342813113834067#64,
           Val.int .w64 (carry'.zeroExtend 64),
           Val.int .w64 (BitVec.ofNat 64 z),
           Val.int .w64 (BitVec.ofNat 64 ((z + 2047) % 2048))] tailPost)
    (hContNe : cur ≠ a →
      let z' : Nat := if cur = (z + 2047) % 2048 ∧ nv = 0#32 ∧ cur ≠ a then cur else z
      ptsToWords32 (ab 0 + 72#64) (ringSet arr cur nv) ∗ F ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 207
          (b204Args ab e2_64 rp64 z' bits a ++
            [Val.int .w64 (carry'.zeroExtend 64),
             Val.int .w64 ((BitVec.ofNat 32 cur - 1#32).zeroExtend 64)]) tailPost) :
    ptsToU32 ((ab 0 + 72#64) + BitVec.ofNat 64 (4 * (cur % 2048))) .full (ringGet arr cur) ∗
      ((∀ₛ v : BitVec 32,
          ptsToU32 ((ab 0 + 72#64) + BitVec.ofNat 64 (4 * (cur % 2048))) .full v -∗
            ptsToWords32 (ab 0 + 72#64) (ringSet arr cur v)) ∗ F) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 206
        [Val.int .w64 e2_64,
         Val.int .w64 rp64,
         Val.int .w64 1000000000#64,
         Val.int .w64 (bits.zeroExtend 64),
         Val.int .w64 (BitVec.ofNat 64 a),
         Val.int .w64 10384593#64,
         Val.int .w64 1000000000#64,
         Val.int .w64 (ab 0 + 72#64),
         Val.int .w64 19342813113834067#64,
         Val.int .w64 (carry'.zeroExtend 64),
         Val.int .w64 (BitVec.ofNat 64 z),
         Val.int .w64 (BitVec.ofNat 64 cur),
         Val.int .w64 (nv.zeroExtend 64)] tailPost := by
  have hcurMod : cur % 2048 = cur := Nat.mod_eq_of_lt hcur
  have haddr : (ab 0 + 72#64) + (BitVec.ofNat 64 cur <<< 2) =
      (ab 0 + 72#64) + BitVec.ofNat 64 (4 * (cur % 2048)) := by
    rw [hcurMod, bv64_add_scale4_nat]
  prog_enter
  prog_pure_n 9
  simp only [haddr]
  prog_store
  refine unfocus_ring_rw ?_
  prog_steps_block
  simp only [Val.asInt, ↓reduceDIte]
  have hTrZ : (BitVec.ofNat 64 z).truncate 32 = BitVec.ofNat 32 z := bv32_trunc_ofNat64 (by omega)
  have hTrA : (BitVec.ofNat 64 a).truncate 32 = BitVec.ofNat 32 a := bv32_trunc_ofNat64 (by omega)
  have hTrCur : (BitVec.ofNat 64 cur).truncate 32 = BitVec.ofNat 32 cur := bv32_trunc_ofNat64 (by omega)
  have hPrevZ : (BitVec.ofNat 32 z - 1#32) &&& 0x000007ff#32 = BitVec.ofNat 32 ((z + 2047) % 2048) :=
    bv32_sub_one_and_0x7ff hz
  have hZextPrevZ : (BitVec.ofNat 32 ((z + 2047) % 2048)).zeroExtend 64 =
      BitVec.ofNat 64 ((z + 2047) % 2048) := bv64_zext32_ofNat (by omega)
  have hZextCur : (BitVec.ofNat 32 cur).zeroExtend 64 = BitVec.ofNat 64 cur := bv64_zext32_ofNat (by omega)
  have hZextZ : (BitVec.ofNat 32 z).zeroExtend 64 = BitVec.ofNat 64 z := bv64_zext32_ofNat (by omega)
  have hCurEqA : (BitVec.ofNat 32 cur == BitVec.ofNat 32 a) = decide (cur = a) := by
    apply Bool.eq_iff_iff.2; simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at ht; exact ht
    · intro h; subst h; rfl
  have hCurNeA : (BitVec.ofNat 32 cur != BitVec.ofNat 32 a) = decide (cur ≠ a) := by
    rw [bne, hCurEqA]; by_cases h : cur = a <;> simp [h]
  have hPrevZEqCur : (BitVec.ofNat 32 cur == BitVec.ofNat 32 ((z + 2047) % 2048)) =
      decide (cur = (z + 2047) % 2048) := by
    apply Bool.eq_iff_iff.2; simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : cur < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : (z + 2047) % 2048 < 2 ^ 32)] at ht; exact ht
    · intro h; rw [h]
  have hNv0 : (nv.zeroExtend 64 == 0#64) = decide (nv = 0#32) := by
    apply Bool.eq_iff_iff.2; simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h; have ht := congrArg BitVec.toNat h
      have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
      have hnv : nv.toNat < 2 ^ 64 := by have := nv.isLt; omega
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hnv, h0] at ht
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_zero]; exact ht)
    · intro h; rw [h]; rfl
  let z' : Nat := if cur = (z + 2047) % 2048 ∧ nv = 0#32 ∧ cur ≠ a then cur else z
  have hZSel :
      (if (!(if (BitVec.ofNat 32 cur != BitVec.ofNat 32 a) = true then
          BitVec.ofNat 32 cur == BitVec.ofNat 32 ((z + 2047) % 2048) else false)) = true then
        BitVec.ofNat 32 z
       else if (nv.zeroExtend 64 == 0#64) = true then BitVec.ofNat 32 cur else BitVec.ofNat 32 z).zeroExtend 64 =
      BitVec.ofNat 64 z' := by
    rw [hCurNeA, hPrevZEqCur, hNv0]
    by_cases h3 : cur = a
    · have h3' : ¬ (cur ≠ a) := fun hne => hne h3
      have hz'Eq : z' = z := ite_eq_right (fun h => h3' h.2.2)
      rw [hz'Eq, decide_eq_false h3']
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, hZextZ]
    · by_cases h1 : cur = (z + 2047) % 2048
      · by_cases h2 : nv = 0#32
        · have hz'Eq : z' = cur := ite_eq_left ⟨h1, h2, h3⟩
          rw [hz'Eq, decide_eq_true h3, decide_eq_true h1, decide_eq_true h2]
          simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, hZextCur]
        · have hz'Eq : z' = z := ite_eq_right (fun h => h2 h.2.1)
          rw [hz'Eq, decide_eq_true h3, decide_eq_true h1, decide_eq_false h2]
          simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, hZextZ]
      · have hz'Eq : z' = z := ite_eq_right (fun h => h1 h.1)
        rw [hz'Eq, decide_eq_true h3, decide_eq_false h1]
        simp only [↓reduceIte, Bool.not_false, hZextZ]
  split
  · rename_i hEqA
    have hca : cur = a := by rw [hTrCur, hTrA, hCurEqA] at hEqA; exact of_decide_eq_true hEqA
    refine wpBlk_args_eq ?_ (hContEq hca)
    simp only [hTrZ, hPrevZ, hZextPrevZ]
  · rename_i hNeA
    have hca : cur ≠ a := fun h => hNeA (by rw [hTrCur, hTrA, hCurEqA, decide_eq_true h])
    refine wpBlk_args_eq ?_ (hContNe hca)
    simp only [b204Args, List.cons_append, List.nil_append, hTrZ, hTrA, hTrCur, hPrevZ, hZSel]
    rfl

private theorem stage3_b207_wp {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {a : Nat} {e2_64 rp64 : BitVec 64} {bits : BitVec 32}
    {arrF : List (BitVec 32)} {zF : Nat} {cF : BitVec 32}
    (ha : a < 2048)
    (hCont :
      ptsToWords32 (ab 0 + 72#64) arrF ∗ F ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 200
          [Val.int .w64 e2_64,
           Val.int .w64 rp64,
           Val.int .w64 1000000000#64,
           Val.int .w64 (bits.zeroExtend 64),
           Val.int .w64 (BitVec.ofNat 64 a),
           Val.int .w64 10384593#64,
           Val.int .w64 1000000000#64,
           Val.int .w64 (ab 0 + 72#64),
           Val.int .w64 19342813113834067#64,
           Val.int .w64 (cF.zeroExtend 64),
           Val.int .w64 (BitVec.ofNat 64 zF),
           Val.int .w64 (BitVec.ofNat 64 ((zF + 2047) % 2048))] tailPost) :
    ∀ (arr : List (BitVec 32)) (z cur steps : Nat) (carry : BitVec 32) (curRaw : BitVec 64),
      arr.length = 2048 → z < 2048 → cur < 2048 → 1 ≤ steps → steps ≤ 2047 →
      ((cur + 2048 - a) % 2048) + 1 = steps →
      (curRaw.truncate 32 &&& 0x000007ff#32) = BitVec.ofNat 32 cur →
      carry.toNat < 1000000000 →
      (∀ k < steps, (ringGet arr (a + k)).toNat < 2 ^ 30) →
      decfloatShiftLeftInner arr a z steps cur carry = (arrF, zF, cF) →
      ptsToWords32 (ab 0 + 72#64) arr ∗ F ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 207
          (b204Args ab e2_64 rp64 z bits a ++
            [Val.int .w64 (carry.zeroExtend 64), Val.int .w64 curRaw]) tailPost := by
  intro arr0 z0 cur0 steps0 carry0 curRaw0 hlen0 hz0 hcur0 hst1 hstLe hdist0 hcurRaw0 hc0 hlt0 hres0
  let Inv : Nat → List Val → SepProp := fun steps args =>
    ∃ₛ (st : List (BitVec 32) × Nat × Nat × BitVec 32 × BitVec 64),
      let (arr, z, cur, carry, curRaw) := st
      ⌜arr.length = 2048 ∧ z < 2048 ∧ cur < 2048 ∧ 1 ≤ steps ∧ steps ≤ 2047 ∧
        ((cur + 2048 - a) % 2048) + 1 = steps ∧
        (curRaw.truncate 32 &&& 0x000007ff#32) = BitVec.ofNat 32 cur ∧
        carry.toNat < 1000000000 ∧
        (∀ k < steps, (ringGet arr (a + k)).toNat < 2 ^ 30) ∧
        decfloatShiftLeftInner arr a z steps cur carry = (arrF, zF, cF) ∧
        args = b204Args ab e2_64 rp64 z bits a ++
          [Val.int .w64 (carry.zeroExtend 64), Val.int .w64 curRaw]⌝ ∗
      (ptsToWords32 (ab 0 + 72#64) arr ∗ F)
  refine Entails.trans ?_ (floatscan_loop_nat 207 Inv (by
    intro steps args ih
    refine sepExists_elim fun ⟨arr, z, cur, carry, curRaw⟩ => ?_
    refine pure_sepConj_elim_left fun ⟨hlen, hz, hcur, hst1, hstLe, hdist, hcurRaw, hcLt, hLimbs, hloop, hargs⟩ => ?_
    subst hargs
    have hcurMod : cur % 2048 = cur := Nat.mod_eq_of_lt hcur
    have hZextCur : (BitVec.ofNat 32 cur).zeroExtend 64 = BitVec.ofNat 64 cur :=
      bv64_zext32_ofNat (by omega)
    have hCurLt : (ringGet arr cur).toNat < 2 ^ 30 := by
      have hk : (cur + 2048 - a) % 2048 < steps := by omega
      have hidx : (a + (cur + 2048 - a) % 2048) % 2048 = cur := by omega
      have h := hLimbs ((cur + 2048 - a) % 2048) hk
      rw [← ringGet_mod arr (a + (cur + 2048 - a) % 2048), hidx] at h
      exact h
    have haddr : (ab 0 + 72#64) + (BitVec.ofNat 64 cur <<< 2) =
        (ab 0 + 72#64) + BitVec.ofNat 64 (4 * (cur % 2048)) := by
      rw [hcurMod, bv64_add_scale4_nat]
    generalize hstepEq : decfloatMul29Step (ringGet arr cur) carry = mulRes
    rcases mulRes with ⟨nv, carry'⟩
    have hStepProps := decfloatMul29Step_props hCurLt hcLt
    rw [hstepEq] at hStepProps
    have hc'Lt : carry'.toNat < 1000000000 := hStepProps.2.1
    have hstepsSucc : steps = (steps - 1) + 1 := by omega
    rw [hstepsSucc] at hloop
    simp only [decfloatShiftLeftInner, hstepEq] at hloop
    have hB206 := stage3_b206_wp (ab := ab) (e2_64 := e2_64) (rp64 := rp64) (bits := bits)
      (nv := nv) (carry' := carry') ha hz hcur
      (fun hca => by
        subst hca
        simp only [ne_self_iff_false, and_false, ↓reduceIte] at hloop
        rcases Prod.mk.inj hloop with ⟨rfl, hrest⟩
        rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
        exact hCont)
      (fun hca => by
        simp only [hca, ↓reduceIte] at hloop
        let arr' := ringSet arr cur nv
        let z' : Nat := if cur = (z + 2047) % 2048 ∧ nv = 0#32 ∧ cur ≠ a then cur else z
        have hLen' : arr'.length = 2048 := by simp [arr', ringSet, hlen]
        have hz'Lt : z' < 2048 := by
          by_cases hc : cur = (z + 2047) % 2048 ∧ nv = 0#32 ∧ cur ≠ a
          · rw [show z' = cur from ite_eq_left hc]; exact hcur
          · rw [show z' = z from ite_eq_right hc]; exact hz
        let curNext := (cur + 2047) % 2048
        have hCurNextLt : curNext < 2048 := Nat.mod_lt _ (by omega)
        have hDistNext : ((curNext + 2048 - a) % 2048) + 1 = steps - 1 := by omega
        have hCurRawNext : (((BitVec.ofNat 32 cur - 1#32).zeroExtend 64).truncate 32 &&& 0x000007ff#32) =
            BitVec.ofNat 32 curNext := by
          rw [bv32_trunc_zext64_eq]; exact bv32_sub_one_and_0x7ff hcur
        have hLimbsNext : ∀ k < steps - 1, (ringGet arr' (a + k)).toNat < 2 ^ 30 := by
          intro k hk
          have hneMod : cur % 2048 ≠ (a + k) % 2048 := by omega
          rw [ringGet_ringSet_ne arr cur (a + k) nv hneMod]
          exact hLimbs k (by omega)
        have hInvNext : ptsToWords32 (ab 0 + 72#64) arr' ∗ F ⊢
            Inv (steps - 1)
              (b204Args ab e2_64 rp64 z' bits a ++
                [Val.int .w64 (carry'.zeroExtend 64),
                 Val.int .w64 ((BitVec.ofNat 32 cur - 1#32).zeroExtend 64)]) := by
          dsimp only [Inv]
          refine Entails.trans ?_
            (sepExists_intro _ (arr', z', curNext, carry', (BitVec.ofNat 32 cur - 1#32).zeroExtend 64))
          exact pure_sep_intro ⟨hLen', hz'Lt, hCurNextLt, by omega, by omega, hDistNext, hCurRawNext,
            hc'Lt, hLimbsNext, hloop, rfl⟩
        exact Entails.trans hInvNext (ih (steps - 1) _ (by omega)))
    -- Now step B207 -> (B205 | B208) -> B206
    prog_enter
    prog_steps_block
    simp only [hcurRaw, hZextCur, haddr]
    refine with_ring_rw (i := cur) hlen rfl ?_
    prog_load
    prog_steps_block
    have hcomm : carry.zeroExtend 64 + ((ringGet arr cur).zeroExtend 64 <<< 29) =
        ((ringGet arr cur).zeroExtend 64 <<< 29) + carry.zeroExtend 64 := BitVec.add_comm _ _
    split
    · -- tmp >u 10^9 -> B205 -> B206
      rename_i hgt
      rw [hcomm] at hgt
      prog_enter
      prog_pure_n 7
      prog_term
      prog_term
      have hStep := bv64_mul29_step_gt hCurLt (by omega) hgt
      rw [hstepEq] at hStep
      dsimp only at hStep
      refine wpBlk_args_eq ?_ hB206
      have hZextZ : ((BitVec.ofNat 64 z).truncate 32).zeroExtend 64 = BitVec.ofNat 64 z := by
        rw [bv32_trunc_ofNat64 (by omega), bv64_zext32_ofNat (by omega)]
      rw [hcomm, hStep.2, hStep.1, hZextZ]
    · -- tmp ≤u 10^9 -> B208 -> B206
      rename_i hle
      rw [hcomm] at hle
      prog_enter
      prog_pure_n 1
      prog_term
      prog_term
      have hStep := bv64_mul29_step_le hle
      rw [hstepEq] at hStep
      dsimp only at hStep
      refine wpBlk_args_eq ?_ hB206
      have hZextZ : ((BitVec.ofNat 64 z).truncate 32).zeroExtend 64 = BitVec.ofNat 64 z := by
        rw [bv32_trunc_ofNat64 (by omega), bv64_zext32_ofNat (by omega)]
      rw [hcomm, hStep.2, hStep.1, hZextZ]) steps0 _)
  dsimp only [Inv]
  refine Entails.trans ?_ (sepExists_intro _ (arr0, z0, cur0, carry0, curRaw0))
  exact pure_sep_intro ⟨hlen0, hz0, hcur0, hst1, hstLe, hdist0, hcurRaw0, hc0, hlt0, hres0, rfl⟩

private theorem stage3_b202_wp {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {arr : List (BitVec 32)} {a z : Nat}
    {e2_64 rp64 : BitVec 64} {bits rp : BitVec 32}
    (hlen : arr.length = 2048) (ha : a < 2048) (_hrp : rp64.truncate 32 = rp)
    (hGe36 : ¬ (rp.toInt < 36))
    (hLoop : decfloatNeedShiftLeft arr a rp = true →
      ptsToWords32 (ab 0 + 72#64) arr ∗ F ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 204
          (b204Args ab e2_64 rp64 z bits a) tailPost)
    (hExit : decfloatNeedShiftLeft arr a rp = false →
      ptsToWords32 (ab 0 + 72#64) arr ∗ F ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 213
          (b213Args e2_64 rp64 z bits a) tailPost) :
    ptsToWords32 (ab 0 + 72#64) arr ∗ F ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 202
        (b204Args ab e2_64 rp64 z bits a ++ [Val.bool (rp == 36#32)]) tailPost := by
  prog_enter
  prog_steps_block
  split
  · -- rp == 36#32 -> B203
    rename_i hEq36
    have hrp36 : rp = 36#32 := of_decide_eq_true hEq36
    have haMod : a % 2048 = a := Nat.mod_eq_of_lt ha
    have haddr : (ab 0 + 72#64) + (((BitVec.ofNat 64 a).truncate 32).signExtend 64 <<< 2) =
        (ab 0 + 72#64) + BitVec.ofNat 64 (4 * (a % 2048)) := by
      rw [bv32_trunc_ofNat64 (by omega), bv64_sext32_ofNat (by omega), bv64_add_scale4_nat, haMod]
    prog_enter
    prog_pure_n 5
    refine with_ring_ro hlen haddr ?_
    prog_load
    refine unfocus_ring_ro ?_
    prog_steps_block
    split
    · -- x[a] ≥u th[0] -> B213 (exit!)
      rename_i hUge
      have hNeedF : decfloatNeedShiftLeft arr a rp = false := by
        unfold decfloatNeedShiftLeft
        have hth : (10384593#32 : BitVec 32) = decfloatTh 0 := rfl
        have hgeNat : (decfloatTh 0).toNat ≤ (ringGet arr a).toNat := by
          rw [hth] at hUge; exact BitVec.le_def.1 (BitVec.ule_iff_le.1 hUge)
        simp [hrp36, show ¬ ((ringGet arr a).toNat < (decfloatTh 0).toNat) by omega]
      exact hExit hNeedF
    · -- x[a] <u th[0] -> B204 (continue loop!)
      rename_i hUlt
      have hNeedT : decfloatNeedShiftLeft arr a rp = true := by
        unfold decfloatNeedShiftLeft
        have hth : (10384593#32 : BitVec 32) = decfloatTh 0 := rfl
        have hltNat : (ringGet arr a).toNat < (decfloatTh 0).toNat := by
          by_cases hlt : (ringGet arr a).toNat < (decfloatTh 0).toNat
          · exact hlt
          · have hule : (10384593#32 : BitVec 32).ule (ringGet arr a) = true :=
              BitVec.ule_iff_le.2 (BitVec.le_def.2 (by rw [hth]; omega))
            exact False.elim (hUlt hule)
        simp [hrp36, hltNat]
      exact hLoop hNeedT
  · -- rp ≠ 36#32 -> B213 (exit!)
    rename_i hNe36
    have hrpNe : rp ≠ 36#32 := fun h => hNe36 (by rw [h]; rfl)
    have hNeedF : decfloatNeedShiftLeft arr a rp = false := by
      unfold decfloatNeedShiftLeft; simp [hGe36, hrpNe]
    exact hExit hNeedF

private theorem stage3_b200_wp {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {arr1 arr' : List (BitVec 32)} {a z1 a' z' : Nat}
    {e2_64 rp64 : BitVec 64} {bits rp e2 carry rp' e2' : BitVec 32}
    (hLen1 : arr1.length = 2048) (ha : a < 2048) (hz1 : z1 < 2048)
    (hLen' : arr'.length = 2048) (ha' : a' < 2048) (hz' : z' < 2048)
    (he2 : e2_64.truncate 32 = e2) (hrp : rp64.truncate 32 = rp)
    (hOnceEq : (if carry = 0#32 then (arr1, a, z1, rp, e2 - 29#32)
        else
          let a1 := (a + 2047) % 2048
          let rp1 := rp + 9#32
          if z1 = a1 then
            let prev := (z1 + 2047) % 2048
            let prev2 := (prev + 2047) % 2048
            let arr2 := ringSet arr1 prev2 (ringGet arr1 prev2 ||| ringGet arr1 prev)
            (ringSet arr2 a1 carry, a1, prev, rp1, e2 - 29#32)
          else
            (ringSet arr1 a1 carry, a1, z1, rp1, e2 - 29#32)) = (arr', a', z', rp', e2'))
    (hContB204 : ∀ (rp'_64 : BitVec 64),
        rp'_64.truncate 32 = rp' →
        decfloatNeedShiftLeft arr' a' rp' = true →
        ptsToWords32 (ab 0 + 72#64) arr' ∗ F ⊢
          FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 204
            (b204Args ab (e2'.zeroExtend 64) rp'_64 z' bits a') tailPost)
    (hContB213 : ∀ (rp'_64 : BitVec 64),
        rp'_64.truncate 32 = rp' →
        decfloatNeedShiftLeft arr' a' rp' = false →
        ptsToWords32 (ab 0 + 72#64) arr' ∗ F ⊢
          FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 213
            (b213Args (e2'.zeroExtend 64) rp'_64 z' bits a') tailPost) :
    ptsToWords32 (ab 0 + 72#64) arr1 ∗ F ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 200
        [Val.int .w64 e2_64,
         Val.int .w64 rp64,
         Val.int .w64 1000000000#64,
         Val.int .w64 (bits.zeroExtend 64),
         Val.int .w64 (BitVec.ofNat 64 a),
         Val.int .w64 10384593#64,
         Val.int .w64 1000000000#64,
         Val.int .w64 (ab 0 + 72#64),
         Val.int .w64 19342813113834067#64,
         Val.int .w64 (carry.zeroExtend 64),
         Val.int .w64 (BitVec.ofNat 64 z1),
         Val.int .w64 (BitVec.ofNat 64 ((z1 + 2047) % 2048))] tailPost := by
  prog_enter
  prog_steps_block
  split
  · -- carry ≠ 0 -> B209
    rename_i hcNe64
    have hcNe : carry ≠ 0#32 := by
      intro hc0; rw [hc0] at hcNe64; simp at hcNe64
    simp only [hcNe, ↓reduceIte] at hOnceEq
    let a1 := (a + 2047) % 2048
    have ha1Lt : a1 < 2048 := Nat.mod_lt _ (by omega)
    have hA1 : (BitVec.ofNat 32 a - 1#32) &&& 0x000007ff#32 = BitVec.ofNat 32 a1 :=
      bv32_sub_one_and_0x7ff ha
    have hZextA1 : (BitVec.ofNat 32 a1).zeroExtend 64 = BitVec.ofNat 64 a1 :=
      bv64_zext32_ofNat (by omega)
    have hTrA : (BitVec.ofNat 64 a).truncate 32 = BitVec.ofNat 32 a := bv32_trunc_ofNat64 (by omega)
    have hTrZ1 : (BitVec.ofNat 64 z1).truncate 32 = BitVec.ofNat 32 z1 := bv32_trunc_ofNat64 (by omega)
    have hB211 : ∀ (arrPre : List (BitVec 32)) (zPre : Nat),
        arrPre.length = 2048 → zPre = z' →
        ringSet arrPre a1 carry = arr' → a1 = a' → rp + 9#32 = rp' → e2 - 29#32 = e2' →
        ptsToWords32 (ab 0 + 72#64) arrPre ∗ F ⊢
          FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 211
            [Val.int .w64 ((e2 - 29#32).zeroExtend 64),
             Val.int .w64 rp64,
             Val.int .w64 1000000000#64,
             Val.int .w64 (bits.zeroExtend 64),
             Val.int .w64 (BitVec.ofNat 64 a1),
             Val.int .w64 10384593#64,
             Val.int .w64 1000000000#64,
             Val.int .w64 (ab 0 + 72#64),
             Val.int .w64 19342813113834067#64,
             Val.int .w64 (carry.zeroExtend 64),
             Val.int .w64 (BitVec.ofNat 64 zPre)] tailPost := by
      intro arrPre zPre hLenPre hzPreEq hArrPreEq ha1Eq hrp'Eq he2'Eq
      have ha1Mod : a1 % 2048 = a1 := Nat.mod_eq_of_lt ha1Lt
      have haddrA1 : (ab 0 + 72#64) + (((BitVec.ofNat 64 a1).truncate 32).zeroExtend 64 <<< 2) =
          (ab 0 + 72#64) + BitVec.ofNat 64 (4 * (a1 % 2048)) := by
        rw [bv32_trunc_ofNat64 (by omega), bv64_zext32_ofNat (by omega), bv64_add_scale4_nat, ha1Mod]
      prog_enter
      prog_steps_block
      refine with_ring_rw hLenPre haddrA1 ?_
      prog_store
      refine unfocus_ring_rw ?_
      prog_steps_block
      simp only [Val.asInt, ↓reduceDIte, hArrPreEq]
      have hZextZPre : ((BitVec.ofNat 64 zPre).truncate 32).zeroExtend 64 = BitVec.ofNat 64 z' := by
        rw [hzPreEq, bv32_trunc_ofNat64 (by omega), bv64_zext32_ofNat (by omega)]
      split
      · -- rp' ≥s 36 -> B202
        rename_i hSge
        have hGe36 : ¬ (rp'.toInt < 36) := by
          rw [hrp, hrp'Eq] at hSge
          have hle := BitVec.sle_iff_toInt_le.1 hSge
          change (36 : Int) ≤ rp'.toInt at hle
          omega
        refine wpBlk_args_eq ?_
          (stage3_b202_wp hLen' ha' (bv32_trunc_zext64_eq rp') hGe36
            (hContB204 _ (bv32_trunc_zext64_eq rp'))
            (hContB213 _ (bv32_trunc_zext64_eq rp')))
        simp only [b204Args, List.cons_append, List.nil_append, hrp, hrp'Eq, he2'Eq, ha1Eq, hZextZPre]
      · -- rp' <s 36 -> B212 -> B204
        rename_i hSlt
        have hLt36 : rp'.toInt < 36 := by
          rw [hrp, hrp'Eq] at hSlt
          by_cases hlt : rp'.toInt < 36
          · exact hlt
          · exact False.elim (hSlt (BitVec.sle_iff_toInt_le.2 (by change (36 : Int) ≤ rp'.toInt; omega)))
        have hNeed' : decfloatNeedShiftLeft arr' a' rp' = true := by
          unfold decfloatNeedShiftLeft; simp [hLt36]
        prog_enter
        prog_term
        prog_term
        refine wpBlk_args_eq ?_
          (hContB204 _ (bv32_trunc_zext64_eq rp') hNeed')
        simp only [b204Args, hrp, hrp'Eq, he2'Eq, ha1Eq, hZextZPre]
    prog_enter
    prog_steps_block
    split
    · -- a1 ≠ z1 -> B211 directly!
      rename_i hNeZ1
      have hz1Ne : z1 ≠ (a + 2047) % 2048 := by
        intro h; rw [hTrA, hTrZ1, hA1, h] at hNeZ1; simp [a1] at hNeZ1
      simp only [hz1Ne, ↓reduceIte] at hOnceEq
      rcases Prod.mk.inj hOnceEq with ⟨hArrEq, r1⟩
      rcases Prod.mk.inj r1 with ⟨ha1Eq, r2⟩
      rcases Prod.mk.inj r2 with ⟨hz1Eq, r3⟩
      rcases Prod.mk.inj r3 with ⟨hrp'Eq, he2'Eq⟩
      refine wpBlk_args_eq ?_ (hB211 arr1 z1 hLen1 hz1Eq hArrEq ha1Eq hrp'Eq he2'Eq)
      simp only [he2, hTrA, hA1, hZextA1]
    · -- a1 = z1 -> B210 (ring-full OR fold) -> B211!
      rename_i hEqZ1
      have hz1EqA1 : z1 = (a + 2047) % 2048 := by
        by_cases h : z1 = (a + 2047) % 2048
        · exact h
        · have hne32 : BitVec.ofNat 32 a1 ≠ BitVec.ofNat 32 z1 := by
            intro hbv; have ht := congrArg BitVec.toNat hbv
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega)] at ht; exact h ht.symm
          exact False.elim (hEqZ1 (by rw [hTrA, hTrZ1, hA1]; exact bne_iff_ne.2 hne32))
      simp only [hz1EqA1, ↓reduceIte] at hOnceEq
      rcases Prod.mk.inj hOnceEq with ⟨hArrEq, r1⟩
      rcases Prod.mk.inj r1 with ⟨ha1Eq, r2⟩
      rcases Prod.mk.inj r2 with ⟨hz1Eq, r3⟩
      rcases Prod.mk.inj r3 with ⟨hrp'Eq, he2'Eq⟩
      let prev := (z1 + 2047) % 2048
      let prev2 := (prev + 2047) % 2048
      have hPrev2Eq : (z1 + 2046) % 2048 = prev2 := by unfold prev2 prev; omega
      have hPrevMod : prev % 2048 = prev := Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
      have hPrev2Mod : prev2 % 2048 = prev2 := Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
      have hAddrPrev : (ab 0 + 72#64) + (((BitVec.ofNat 64 prev).truncate 32).zeroExtend 64 <<< 2) =
          (ab 0 + 72#64) + BitVec.ofNat 64 (4 * (prev % 2048)) := by
        rw [bv32_trunc_ofNat64 (by omega), bv64_zext32_ofNat (by omega), bv64_add_scale4_nat, hPrevMod]
      have hPrev2Bv : ((BitVec.ofNat 64 z1).truncate 32 + 0x000007fe#32) &&& 0x000007ff#32 =
          BitVec.ofNat 32 prev2 := by
        rw [bv32_trunc_ofNat64 (by omega), bv32_add_0x7fe_and_0x7ff, hPrev2Eq]
      have hAddrPrev2 : (ab 0 + 72#64) + ((BitVec.ofNat 32 prev2).zeroExtend 64 <<< 2) =
          (ab 0 + 72#64) + BitVec.ofNat 64 (4 * (prev2 % 2048)) := by
        rw [bv64_zext32_ofNat (by omega), bv64_add_scale4_nat, hPrev2Mod]
      prog_enter
      prog_steps_block
      refine with_ring_ro hLen1 hAddrPrev ?_
      prog_load
      refine unfocus_ring_ro ?_
      prog_steps_block
      simp only [hPrev2Bv]
      refine with_ring_rw hLen1 hAddrPrev2 ?_
      prog_load
      prog_steps_block
      refine unfocus_ring_rw ?_
      simp only [Val.asInt, ↓reduceDIte]
      have hLen2 : (ringSet arr1 prev2 (ringGet arr1 prev2 ||| ringGet arr1 prev)).length = 2048 := by
        simp [ringSet, hLen1]
      have hZextPrev : ((BitVec.ofNat 64 prev).truncate 32).zeroExtend 64 = BitVec.ofNat 64 prev := by
        rw [bv32_trunc_ofNat64 (by omega), bv64_zext32_ofNat (by omega)]
      have hz1Eq' : prev = z' := by simpa only [prev, hz1EqA1] using hz1Eq
      have hArr2Eq : ringSet (ringSet arr1 prev2 (ringGet arr1 prev2 ||| ringGet arr1 prev)) a1 carry = arr' := by
        simpa only [prev2, prev, a1, hz1EqA1] using hArrEq
      refine wpBlk_args_eq ?_ (hB211 _ prev hLen2 hz1Eq' hArr2Eq ha1Eq hrp'Eq he2'Eq)
      simp only [he2, hTrA, hA1, hZextA1]
      rw [show (z1 + 2047) % 2048 = prev from rfl, hZextPrev]
  · -- carry = 0 -> B201
    rename_i hcEq64
    have hc0 : carry = 0#32 := by
      by_cases h : carry = 0#32
      · exact h
      · have hne64 : carry.zeroExtend 64 ≠ 0#64 := by
          intro h0; exact h (by rw [← bv32_trunc_zext64_eq carry, h0]; rfl)
        exact False.elim (hcEq64 (bne_iff_ne.2 hne64))
    simp only [hc0, ↓reduceIte] at hOnceEq
    rcases Prod.mk.inj hOnceEq with ⟨rfl, r1⟩
    rcases Prod.mk.inj r1 with ⟨rfl, r2⟩
    rcases Prod.mk.inj r2 with ⟨rfl, r3⟩
    rcases Prod.mk.inj r3 with ⟨rfl, he2'Eq⟩
    prog_enter
    prog_steps_block
    split
    · -- rp <s 36 -> B204
      rename_i hSlt
      have hLt36 : rp.toInt < 36 := by
        rw [hrp] at hSlt; exact BitVec.slt_iff_toInt_lt.1 hSlt
      have hNeed' : decfloatNeedShiftLeft arr1 a rp = true := by
        unfold decfloatNeedShiftLeft; simp [hLt36]
      refine wpBlk_args_eq ?_
        (hContB204 rp64 hrp hNeed')
      have hZextZ1 : ((BitVec.ofNat 64 z1).truncate 32).zeroExtend 64 = BitVec.ofNat 64 z1 := by
        rw [bv32_trunc_ofNat64 (by omega), bv64_zext32_ofNat (by omega)]
      simp only [b204Args, he2, he2'Eq, hZextZ1]
    · -- rp ≥s 36 -> B202
      rename_i hNotSlt
      have hGe36 : ¬ (rp.toInt < 36) := fun hlt =>
        hNotSlt (by rw [hrp]; exact BitVec.slt_iff_toInt_lt.2 hlt)
      refine wpBlk_args_eq ?_
        (stage3_b202_wp hLen1 ha hrp hGe36
          (hContB204 rp64 hrp)
          (hContB213 rp64 hrp))
      have hZextZ1 : ((BitVec.ofNat 64 z1).truncate 32).zeroExtend 64 = BitVec.ofNat 64 z1 := by
        rw [bv32_trunc_ofNat64 (by omega), bv64_zext32_ofNat (by omega)]
      simp only [b204Args, List.cons_append, List.nil_append, he2, he2'Eq, hrp, hZextZ1]

private theorem stage3_b204_loop_wp {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {bits : BitVec 32}
    {arrL : List (BitVec 32)} {aL zL : Nat} {rpL e2L : BitVec 32}
    (hCont : ∀ rpL64 : BitVec 64, rpL64.truncate 32 = rpL →
      ptsToWords32 (ab 0 + 72#64) arrL ∗ F ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 213
          (b213Args (e2L.zeroExtend 64) rpL64 zL bits aL) tailPost) :
    ∀ (arr : List (BitVec 32)) (a z : Nat) (rp64 : BitVec 64) (rp e2 : BitVec 32),
      LeftInv arr a z rp e2 →
      decfloatNeedShiftLeft arr a rp = true →
      rp64.truncate 32 = rp →
      decfloatShiftLeftFuel arr a z rp e2 (shiftLeftMeasure arr a rp) = (arrL, aL, zL, rpL, e2L) →
      ptsToWords32 (ab 0 + 72#64) arr ∗ F ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 204
          (b204Args ab (e2.zeroExtend 64) rp64 z bits a) tailPost := by
  intro arr0 a0 z0 rp64_0 rp0 e2_0 hInv0 hNeed0 hrp0 hFuel0
  let Inv : Nat → List Val → SepProp := fun m args =>
    ∃ₛ (st : List (BitVec 32) × Nat × Nat × BitVec 64 × BitVec 32 × BitVec 32),
      let (arr, a, z, rp64, rp, e2) := st
      ⌜LeftInv arr a z rp e2 ∧ decfloatNeedShiftLeft arr a rp = true ∧
        m = shiftLeftMeasure arr a rp ∧
        rp64.truncate 32 = rp ∧
        decfloatShiftLeftFuel arr a z rp e2 m = (arrL, aL, zL, rpL, e2L) ∧
        args = b204Args ab (e2.zeroExtend 64) rp64 z bits a⌝ ∗
      (ptsToWords32 (ab 0 + 72#64) arr ∗ F)
  refine Entails.trans ?_ (floatscan_loop_nat 204 Inv (by
    intro m args ih
    refine sepExists_elim fun ⟨arr, a, z, rp64, rp, e2⟩ => ?_
    refine pure_sepConj_elim_left fun ⟨hInv, hNeed, hm, hrp, hFuel, hargs⟩ => ?_
    subst hargs
    have hPres := decfloatShiftLeftOnce_pres hInv hNeed
    generalize hOnce : decfloatShiftLeftOnce arr a z rp e2 = onceRes
    rw [hOnce] at hPres
    rcases onceRes with ⟨arr', a', z', rp', e2'⟩
    have hmPos : 1 ≤ m := by omega
    have hmEq : m = (m - 1) + 1 := by omega
    have hFuelNext : decfloatShiftLeftFuel arr' a' z' rp' e2' (shiftLeftMeasure arr' a' rp') =
        (arrL, aL, zL, rpL, e2L) := by
      rw [hmEq] at hFuel
      simp only [decfloatShiftLeftFuel, hNeed, ↓reduceIte, hOnce] at hFuel
      rw [← hFuel]
      exact decfloatShiftLeftFuel_ge hPres.1 (Nat.le_refl _) (by omega)
    have hLen : arr.length = 2048 := hInv.1
    have ha : a < 2048 := hInv.2.1
    have hz : z < 2048 := hInv.2.2.1
    have haz : a ≠ z := hInv.2.2.2.1
    have hLimbs : ∀ k < ringLen a z, (ringGet arr (a + k)).toNat < 2 ^ 30 := hInv.2.2.2.2.2.1
    have haMod : a % 2048 = a := Nat.mod_eq_of_lt ha
    have hzMod : z % 2048 = z := Nat.mod_eq_of_lt hz
    let len0 := ringLen a z
    let start0 := (z + 2047) % 2048
    have hlenPos : 1 ≤ len0 ∧ len0 ≤ 2047 := by
      unfold len0 ringLen; omega
    generalize hInner : decfloatShiftLeftInner arr a z len0 start0 0#32 = innerRes
    rcases innerRes with ⟨arr1, z1, carry⟩
    have hInnerProps := decfloatShiftLeftInner_props a ha len0 arr z start0 0#32 hLen hz
      (Nat.mod_lt _ (by omega)) haz hlenPos.1 (Nat.le_refl _)
      (by unfold start0 len0 ringLen; omega) (by decide) hLimbs hInv.2.2.2.2.2.2.1
    rw [hInner] at hInnerProps
    have hLen1 : arr1.length = 2048 := hInnerProps.1
    have hz1 : z1 < 2048 := hInnerProps.2.1
    prog_enter
    prog_pure_n 5
    prog_term
    prog_term
    have hCurRaw0 : ((((BitVec.ofNat 64 z).truncate 32 + 0x000007ff#32).zeroExtend 64).truncate 32 &&&
        0x000007ff#32) = BitVec.ofNat 32 start0 := by
      rw [bv32_trunc_zext64_eq, bv32_trunc_ofNat64 (by omega)]
      exact bv32_add_0x7ff_and_0x7ff z
    refine stage3_b207_wp ha ?_ arr z start0 len0 0#32 _ hLen hz (Nat.mod_lt _ (by omega))
      hlenPos.1 hlenPos.2 (by unfold start0 len0 ringLen; omega) hCurRaw0 (by decide) hLimbs hInner
    have hOnceEq : (if carry = 0#32 then (arr1, a, z1, rp, e2 - 29#32)
        else
          let a1 := (a + 2047) % 2048
          let rp1 := rp + 9#32
          if z1 = a1 then
            let prev := (z1 + 2047) % 2048
            let prev2 := (prev + 2047) % 2048
            let arr2 := ringSet arr1 prev2 (ringGet arr1 prev2 ||| ringGet arr1 prev)
            (ringSet arr2 a1 carry, a1, prev, rp1, e2 - 29#32)
          else
            (ringSet arr1 a1 carry, a1, z1, rp1, e2 - 29#32)) = (arr', a', z', rp', e2') := by
      rw [← hOnce]
      unfold decfloatShiftLeftOnce
      simp only [haMod, hzMod]
      have hInner' : decfloatShiftLeftInner arr a z ((z + 2048 - a) % 2048) ((z + 2047) % 2048) 0#32 =
          (arr1, z1, carry) := by
        unfold len0 ringLen start0 at hInner; rw [haMod] at hInner; exact hInner
      simp only [hInner']
    exact stage3_b200_wp hLen1 ha hz1 hPres.1.1 hPres.1.2.1 hPres.1.2.2.1 (bv32_trunc_zext64_eq e2) hrp hOnceEq
      (fun rp'_64 hrp' hNeed' => by
        have hInv' : ptsToWords32 (ab 0 + 72#64) arr' ∗ F ⊢
            Inv (shiftLeftMeasure arr' a' rp') (b204Args ab (e2'.zeroExtend 64) rp'_64 z' bits a') := by
          dsimp only [Inv]
          refine Entails.trans ?_ (sepExists_intro _ (arr', a', z', rp'_64, rp', e2'))
          exact pure_sep_intro ⟨hPres.1, hNeed', rfl, hrp', hFuelNext, rfl⟩
        exact Entails.trans hInv' (ih (shiftLeftMeasure arr' a' rp') _ (by omega)))
      (fun rp'_64 hrp' hNeedF' => by
        have hEqFinal : (arr', a', z', rp', e2') = (arrL, aL, zL, rpL, e2L) := by
          have h0 := decfloatShiftLeftFuel_ge hPres.1 (Nat.le_refl _)
            (by omega : shiftLeftMeasure arr' a' rp' ≤ shiftLeftMeasure arr' a' rp' + 1)
          rw [hFuelNext] at h0
          simp only [decfloatShiftLeftFuel, hNeedF', Bool.false_eq_true, ↓reduceIte] at h0
          exact h0.symm
        rcases Prod.mk.inj hEqFinal with ⟨rfl, r1⟩
        rcases Prod.mk.inj r1 with ⟨rfl, r2⟩
        rcases Prod.mk.inj r2 with ⟨rfl, r3⟩
        rcases Prod.mk.inj r3 with ⟨rfl, rfl⟩
        exact hCont rp'_64 hrp')) (shiftLeftMeasure arr0 a0 rp0) _)
  dsimp only [Inv]
  refine Entails.trans ?_ (sepExists_intro _ (arr0, a0, z0, rp64_0, rp0, e2_0))
  exact pure_sep_intro ⟨hInv0, hNeed0, rfl, hrp0, hFuel0, rfl⟩

theorem stage3_shiftLeft_wp {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {arr : List (BitVec 32)} {a z fuelL : Nat}
    {rp64 : BitVec 64} {rp bits : BitVec 32}
    (hInv : LeftInv arr a z rp 0#32)
    (hmLe : shiftLeftMeasure arr a rp ≤ fuelL)
    (hrp : rp64.truncate 32 = rp)
    (hCont :
      let (arrL, aL, zL, rpL, e2L) := decfloatShiftLeftFuel arr a z rp 0#32 fuelL
      ∀ rpL64 : BitVec 64, rpL64.truncate 32 = rpL →
        ptsToWords32 (ab 0 + 72#64) arrL ∗ F ⊢
          FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 213
            (b213Args (e2L.zeroExtend 64) rpL64 zL bits aL) tailPost) :
    ptsToWords32 (ab 0 + 72#64) arr ∗ F ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post 198
        [Val.int .w64 rp64,
         Val.int .w64 1000000000#64,
         Val.int .w64 (BitVec.ofNat 64 z),
         Val.int .w64 (bits.zeroExtend 64),
         Val.int .w64 (BitVec.ofNat 64 a)] tailPost := by
  have hFuelEq := decfloatShiftLeftFuel_ge hInv hmLe (Nat.le_refl _)
  rw [hFuelEq] at hCont
  generalize hF : decfloatShiftLeftFuel arr a z rp 0#32 (shiftLeftMeasure arr a rp) = resL
  rcases resL with ⟨arrL, aL, zL, rpL, e2L⟩
  rw [hF] at hCont
  dsimp only at hCont
  prog_enter
  prog_steps_block
  split
  · -- rp <s 36 -> B204
    rename_i hSlt
    have hLt36 : rp.toInt < 36 := by rw [hrp] at hSlt; exact BitVec.slt_iff_toInt_lt.1 hSlt
    have hNeed : decfloatNeedShiftLeft arr a rp = true := by
      unfold decfloatNeedShiftLeft; simp [hLt36]
    exact stage3_b204_loop_wp hCont arr a z rp64 rp 0#32 hInv hNeed hrp hF
  · -- rp ≥s 36 -> B199 -> B202
    rename_i hNotSlt
    have hGe36 : ¬ (rp.toInt < 36) := fun hlt =>
      hNotSlt (by rw [hrp]; exact BitVec.slt_iff_toInt_lt.2 hlt)
    prog_enter
    prog_term
    prog_term
    refine wpBlk_args_eq ?_
      (stage3_b202_wp hInv.1 hInv.2.1 hrp hGe36
        (fun hNeed => stage3_b204_loop_wp hCont arr a z rp64 rp 0#32 hInv hNeed hrp hF)
        (fun hNeedF => by
          have hEq : (arr, a, z, rp, 0#32) = (arrL, aL, zL, rpL, e2L) := by
            have h0 := decfloatShiftLeftFuel_ge hInv (Nat.le_refl _)
              (by omega : shiftLeftMeasure arr a rp ≤ shiftLeftMeasure arr a rp + 1)
            rw [hF] at h0
            simp only [decfloatShiftLeftFuel, hNeedF, Bool.false_eq_true, ↓reduceIte] at h0
            exact h0.symm
          rcases Prod.mk.inj hEq with ⟨rfl, r1⟩
          rcases Prod.mk.inj r1 with ⟨rfl, r2⟩
          rcases Prod.mk.inj r2 with ⟨rfl, r3⟩
          rcases Prod.mk.inj r3 with ⟨rfl, rfl⟩
          exact hCont rp64 hrp))
    simp only [b204Args, List.cons_append, List.nil_append, hrp]
    rfl


end VerifiedLibraries.Musl.Floatscan
