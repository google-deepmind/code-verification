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

/-!
# Phase 2 (`DecfloatScale`) ProofLib V5 Machine-Code Proof for `__floatscan`

Verifies blocks `bStripZeros` (`187`) through `b236` reaching `bAssemble4` (`254`) of musl's
`__floatscan` (`floatscan_l2`) using ProofLib V5 `MidProg` (`FloatscanWpBlk`), with zero calls
and zero `isaRaw` instructions:
1. Trailing zero-limb strip (`B187 → B188 → B189`), matching `decfloatStripZeros`.
2. Radix-point `mod 9` alignment (`B189 → B190..B197 → B198`), matching `decfloatAlign9`.
3. Upscale 29-bit left-shift loop (`B198..B212 → B213`), matching `decfloatShiftLeftFuel`.
4. Downscale 1/9-bit right-shift loop (`B213..B236 → B254`), matching `decfloatShiftRightFuel`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Floatscan

open Arm64 Arm64.Process AtomSep ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.Generated.FloatscanFloatscanV4

/-! ## Private Separation-Logic Focusing, Loop Wrapper, & Bitvector Glue -/

private theorem pure_sep_intro {φ : Prop} {P : SepProp} (h : φ) : P ⊢ ⌜φ⌝ ∗ P :=
  Entails.trans (by sep_perm : P ⊢ emp ∗ P) (sepConj_mono (pure_intro h) (Entails.refl P))

private theorem wpBlk_args_eq {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {P : SepProp} {blk : BlockId} {args₁ args₂ : List Val}
    (heq : args₁ = args₂)
    (h : P ⊢ FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post blk args₂ tailPost) :
    P ⊢ FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post blk args₁ tailPost :=
  heq ▸ h

private theorem floatscan_loop_nat {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (loopBlk : BlockId) (inv : Nat → List Val → SepProp)
    (hStep : ∀ (n : Nat) (args : List Val),
      (∀ m args', m < n →
        inv m args' ⊢ FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post loopBlk args' tailPost) →
      inv n args ⊢ FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post loopBlk args tailPost) :
    ∀ (n : Nat) (args : List Val),
      inv n args ⊢ FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post loopBlk args tailPost :=
  wpBlockTerm_loop_gen
    (A := arm64V4Arch)
    (lm := .erased) (envCtx := floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab)
    (cfg := { tlsBase := 0#64 }) (fn := floatscan_l2) (ab := ab)
    (post := post) (tailPost := tailPost) (onExit := fun o _ => onExit o)
    loopBlk inv hStep

private theorem with_ring_ro {base addr : BitVec 64} {arr : List (BitVec 32)} {i : Nat}
    {F Q : SepProp} (hlen : arr.length = 2048)
    (haddr : addr = base + BitVec.ofNat 64 (4 * (i % 2048)))
    (h : ptsToU32 addr .full (ringGet arr i) ∗
         ((ptsToU32 addr .full (ringGet arr i) -∗ ptsToWords32 base arr) ∗ F) ⊢ Q) :
    ptsToWords32 base arr ∗ F ⊢ Q :=
  Entails.trans (sepConj_mono (ptsToWords32_ring_focus_ro hlen i haddr) (Entails.refl F))
    (Entails.trans (by sep_perm) h)

private theorem unfocus_ring_ro {base addr : BitVec 64} {arr : List (BitVec 32)} {i : Nat}
    {F Q : SepProp}
    (h : ptsToWords32 base arr ∗ F ⊢ Q) :
    ptsToU32 addr .full (ringGet arr i) ∗
      ((ptsToU32 addr .full (ringGet arr i) -∗ ptsToWords32 base arr) ∗ F) ⊢ Q := by
  have h1 : ptsToU32 addr .full (ringGet arr i) ∗
      ((ptsToU32 addr .full (ringGet arr i) -∗ ptsToWords32 base arr) ∗ F) ⊢
      ((ptsToU32 addr .full (ringGet arr i) -∗ ptsToWords32 base arr) ∗
        ptsToU32 addr .full (ringGet arr i)) ∗ F := by sep_perm
  have h2 : ((ptsToU32 addr .full (ringGet arr i) -∗ ptsToWords32 base arr) ∗
      ptsToU32 addr .full (ringGet arr i)) ∗ F ⊢
      ptsToWords32 base arr ∗ F :=
    sepConj_mono (sepImp_elim (Entails.refl _)) (Entails.refl F)
  exact Entails.trans h1 (Entails.trans h2 h)

private theorem with_ring_rw {base addr : BitVec 64} {arr : List (BitVec 32)} {i : Nat}
    {F Q : SepProp} (hlen : arr.length = 2048)
    (haddr : addr = base + BitVec.ofNat 64 (4 * (i % 2048)))
    (h : ptsToU32 addr .full (ringGet arr i) ∗
         ((∀ₛ v : BitVec 32, ptsToU32 addr .full v -∗ ptsToWords32 base (ringSet arr i v)) ∗ F) ⊢ Q) :
    ptsToWords32 base arr ∗ F ⊢ Q :=
  Entails.trans (sepConj_mono (ptsToWords32_ring_focus_rw hlen i haddr) (Entails.refl F))
    (Entails.trans (by sep_perm) h)

private theorem unfocus_ring_rw {base addr : BitVec 64} {arr : List (BitVec 32)} {i : Nat}
    {v : BitVec 32} {F Q : SepProp}
    (h : ptsToWords32 base (ringSet arr i v) ∗ F ⊢ Q) :
    ptsToU32 addr .full v ∗
      ((∀ₛ w : BitVec 32, ptsToU32 addr .full w -∗ ptsToWords32 base (ringSet arr i w)) ∗ F) ⊢ Q := by
  have hspec : (∀ₛ w : BitVec 32, ptsToU32 addr .full w -∗ ptsToWords32 base (ringSet arr i w)) ⊢
      (ptsToU32 addr .full v -∗ ptsToWords32 base (ringSet arr i v)) :=
    sepForall_elim _ v
  have h1 : ptsToU32 addr .full v ∗
      ((∀ₛ w : BitVec 32, ptsToU32 addr .full w -∗ ptsToWords32 base (ringSet arr i w)) ∗ F) ⊢
      ((ptsToU32 addr .full v -∗ ptsToWords32 base (ringSet arr i v)) ∗
        ptsToU32 addr .full v) ∗ F :=
    Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono hspec (Entails.refl F))) (by sep_perm)
  exact Entails.trans h1 (Entails.trans (sepConj_mono (sepImp_elim (Entails.refl _)) (Entails.refl F)) h)

private theorem with_p10s_ro {base addr : BitVec 64} {i : Nat} {F Q : SepProp}
    (hi : i < 8) (haddr : addr = base + BitVec.ofNat 64 (4 * i))
    (h : ptsToU32 addr .discarded (decfloatP10s i) ∗
         (ptsTo base .discarded decfloatP10sCanonAtom.bytes ∗ F) ⊢ Q) :
    ptsTo base .discarded decfloatP10sCanonAtom.bytes ∗ F ⊢ Q := by
  have hdup : ptsTo base .discarded decfloatP10sCanonAtom.bytes ⊢
      ptsToU32 addr .discarded (decfloatP10s i) ∗
        ptsTo base .discarded decfloatP10sCanonAtom.bytes := by
    rw [haddr]
    have h1 : ptsTo base .discarded decfloatP10sCanonAtom.bytes ⊢
        ptsTo base .discarded decfloatP10sCanonAtom.bytes ∗ emp := by sep_perm
    have h2 : ptsTo base .discarded decfloatP10sCanonAtom.bytes ∗ emp ⊢
        ptsTo base .discarded decfloatP10sCanonAtom.bytes ∗
        ptsTo base .discarded decfloatP10sCanonAtom.bytes ∗ emp := by
      rw [← pers_dup_left (ptsTo base .discarded decfloatP10sCanonAtom.bytes) emp]
      exact Entails.refl _
    exact Entails.trans h1 (Entails.trans h2
      (Entails.trans (by sep_perm) (sepConj_mono (ptsTo_p10s_elem base hi) (Entails.refl _))))
  exact Entails.trans (sepConj_mono hdup (Entails.refl F)) (Entails.trans (by sep_perm) h)

private theorem drop_head_ro {P F Q : SepProp} (h : F ⊢ Q) : P ∗ F ⊢ Q :=
  Entails.trans (sepConj_elim_right P F) h

private theorem bv64_shl32_ashr32_ofNat {k64 : BitVec 64} {k : Nat}
    (ht : k64.truncate 32 = BitVec.ofNat 32 k) (hk : k < 2 ^ 31) :
    (k64 <<< 32).sshiftRight 32 = BitVec.ofNat 64 k := by
  have hsh : (k64 <<< 32).sshiftRight 32 = (k64.truncate 32).signExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend]
    have hnot : ¬ (64 ≤ i) := by omega
    simp only [hi, decide_true, Bool.true_and, hnot, decide_false, Bool.not_false]
    by_cases hlt : i < 32
    · have h1 : 32 + i < 64 := by omega
      have h2 : ¬ (32 + i < 32) := by omega
      rw [ite_eq_left h1, ite_eq_left hlt, BitVec.getLsbD_shiftLeft]
      simp only [h1, h2, decide_true, Bool.true_and, 
        show 32 + i - 32 = i by omega, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hlt]
      simp
    · have h1 : ¬ (32 + i < 64) := by omega
      rw [ite_eq_right h1, ite_eq_right hlt, BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
      rw [BitVec.getLsbD_shiftLeft]
      simp only [show ¬ (64 - 1 < 32) by omega, show 64 - 1 < 64 by omega, decide_true,
        Bool.true_and, show 64 - 1 - 32 = 31 by omega, BitVec.truncate_eq_setWidth,
        BitVec.getLsbD_setWidth, show (31 : Nat) < 32 by omega]
      simp
  rw [hsh, ht]
  exact bv64_sext32_ofNat hk

private theorem bv64_add_ofNat_sub_8 (base : BitVec 64) {z : Nat} (hz1 : 1 ≤ z) (hz : z ≤ 2047) :
    base + BitVec.ofNat 64 (4 * (z + 1)) + 0xfffffffffffffff8#64 =
      base + BitVec.ofNat 64 (4 * ((z - 1) % 2048)) := by
  have hm : (z - 1) % 2048 = z - 1 := Nat.mod_eq_of_lt (by omega)
  have hsplit : BitVec.ofNat 64 (4 * (z + 1)) = BitVec.ofNat 64 (4 * (z - 1)) + 8#64 := by
    rw [show 4 * (z + 1) = 4 * (z - 1) + 8 by omega, BitVec.ofNat_add]
  rw [hm, hsplit, BitVec.add_assoc, BitVec.add_assoc,
      show (8#64 : BitVec 64) + 0xfffffffffffffff8#64 = 0#64 by rfl, BitVec.add_zero]

private theorem bv64_sub_4_step (base : BitVec 64) {z : Nat} :
    base + BitVec.ofNat 64 (4 * (z + 1)) - 4#64 = base + BitVec.ofNat 64 (4 * z) := by
  have hsplit : BitVec.ofNat 64 (4 * (z + 1)) = BitVec.ofNat 64 (4 * z) + 4#64 := by
    rw [show 4 * (z + 1) = 4 * z + 4 by omega, BitVec.ofNat_add]
  rw [hsplit, ← BitVec.add_assoc, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      show (4#64 : BitVec 64) + -4#64 = 0#64 by rfl, BitVec.add_zero]

private theorem bv64_ofNat_sub_one {z : Nat} (hz1 : 1 ≤ z) :
    BitVec.ofNat 64 z - 1#64 = BitVec.ofNat 64 (z - 1) := by
  have hsplit : BitVec.ofNat 64 z = BitVec.ofNat 64 (z - 1) + 1#64 := by
    rw [show z = (z - 1) + 1 by omega, BitVec.ofNat_add]
    rfl
  rw [hsplit, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      show (1#64 : BitVec 64) + -1#64 = 0#64 by rfl, BitVec.add_zero]

private theorem bv64_add_scale4_nat (base : BitVec 64) (k : Nat) :
    base + (BitVec.ofNat 64 k <<< 2) = base + BitVec.ofNat 64 (4 * k) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  change (k % 2 ^ 64 * 4) % 2 ^ 64 = (4 * k) % 2 ^ 64
  rw [Nat.mul_comm (k % 2 ^ 64) 4, Nat.mul_mod_mod]

/-! ## Stage 1: Trailing Zero-Limb Strip (`B187 → B188 → B189`) -/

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
      prog_branch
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

private theorem stage1_stripZeros_wp {onExit : ProcessOutcome → Prop}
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

private theorem bv32_trunc_ofNat64 {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hn]

private theorem bv32_trunc_zext64_eq (x : BitVec 32) :
    (x.zeroExtend 64).truncate 32 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_setWidth]
  have hx := x.isLt
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64), Nat.mod_eq_of_lt hx]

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
  prog_branch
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
    prog_branch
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

private theorem stage2_align9_wp {onExit : ProcessOutcome → Prop}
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
  have hmagic := bv32_div9_magic_comm hrpLo hrpHi
  prog_enter
  prog_pure_n 2
  prog_load
  prog_steps_block
  prog_branch
  · -- rp32 == 9 * q -> remSigned = 0 -> B195 -> B198
    rename_i hEq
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

private abbrev b213Args (e2_64 rp64 : BitVec 64) (z : Nat) (bits : BitVec 32) (a : Nat) : List Val :=
  [Val.int .w64 e2_64,
   Val.int .w64 rp64,
   Val.int .w64 1000000000#64,
   Val.int .w64 (BitVec.ofNat 64 z),
   Val.int .w64 (bits.zeroExtend 64),
   Val.int .w64 (BitVec.ofNat 64 a),
   Val.int .w64 10384593#64]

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
  prog_branch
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
    prog_branch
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
  prog_branch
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

private theorem stage3_shiftLeft_wp {onExit : ProcessOutcome → Prop}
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

private theorem stage4_shiftRight_wp {onExit : ProcessOutcome → Prop}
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

/-! ## Top-Level Exported Phase 2 Theorem (`bStripZeros` → `bAssemble4`) -/

private theorem decfloatScale_wp_gen {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {arr : List (BitVec 32)} {kP fuelL fuelR : Nat}
    {rp64 k64 : BitVec 64} {rp32 bits emin sign : BitVec 32}
    (hPre : DecfloatPhase2Pre arr kP rp32 bits emin sign)
    (hfL : 3728 ≤ fuelL) (hfR : 3710 ≤ fuelR)
    (hrp64 : rp64.truncate 32 = rp32)
    (hrpMsb : rp64.msb = rp32.msb)
    (hk64 : k64.truncate 32 = BitVec.ofNat 32 kP)
    (hCont :
      let zStrip := decfloatStripZeros arr kP
      let (arrA, aA, zA, rpA) := decfloatAlign9 arr zStrip rp32
      let (arrL, aL, zL, rpL, e2L) := decfloatShiftLeftFuel arrA aA zA rpA 0#32 fuelL
      let (arrR, aR, zR, _rpR, e2R) := decfloatShiftRightFuel arrL aL zL rpL e2L fuelR
      DecfloatPhase3Pre arrR aR zR bits emin sign e2R →
      decfloatScaleStack (ab 0) bits arrR ∗
        ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗ F ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post bAssemble4
          [Val.int .w64 (e2R.zeroExtend 64),
           Val.int .w64 ((ringGet arrR aR).zeroExtend 64),
           Val.int .w64 (BitVec.ofNat 64 zR),
           Val.int .w64 (bits.zeroExtend 64),
           Val.int .w64 (BitVec.ofNat 64 aR)] tailPost) :
    decfloatScaleStack (ab 0) bits arr ∗
      ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗ F ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post bStripZeros
        [Val.int .w64 rp64, Val.int .w64 k64] tailPost := by
  have hPhase3 := decfloatScale_phase3Pre_gen hPre hfL hfR
  dsimp only at hCont hPhase3
  rcases hPre with ⟨hlen, hk1, hk2, h0, hlt, hvalid, hrplo, hrphi⟩
  have hemin := hexfloatArgsValid_emin_bounds hvalid
  have hmaxLrp := hexfloatArgsValid_maxLrp_le hvalid
  rcases decfloatStripZeros_props arr kP hk1 h0 with ⟨hz1, hz2, _⟩
  have halign := decfloatAlign9_props (rp32 := rp32) hlen hz1 (by omega) h0
    (fun i hi => hlt i (by omega)) (by omega) (by omega)
  generalize hA : decfloatAlign9 arr (decfloatStripZeros arr kP) rp32 = resA
  rcases resA with ⟨arrA, aA, zA, rpA⟩
  rw [hA] at halign hCont hPhase3
  rcases halign with ⟨hlenA, haA1, haAzA, hzA, hnzA, hltA, hrpAmod, hrpAlo, hrpAhi⟩
  have hlmA : shiftLeftMeasure arrA aA rpA ≤ 3728 := by
    unfold shiftLeftMeasure
    split
    · omega
    · split <;> omega
  have hL0 : LeftInv arrA aA zA rpA 0#32 := by
    refine ⟨hlenA, by omega, by omega, by omega, hnzA, hltA, fun h => by omega,
            hrpAmod, hrpAlo, hrpAhi, fun h => by omega, ?_, by decide⟩
    have : (0#32 : BitVec 32).toInt = 0 := by decide
    omega
  have hLProps := decfloatShiftLeftFuel_props fuelL arrA aA zA rpA 0#32 hL0 (by omega)
  generalize hL : decfloatShiftLeftFuel arrA aA zA rpA 0#32 fuelL = resL
  rcases resL with ⟨arrL, aL, zL, rpL, e2L⟩
  rw [hL] at hLProps hCont hPhase3
  have hR0 : RightInv arrL aL zL rpL e2L := leftInv_to_rightInv hLProps.1 hLProps.2
  have hrmL : shiftRightMeasure arrL aL rpL ≤ 3710 := by
    rcases hR0 with ⟨_, haL, hzL, hazL, _, hltL, _, _, _, hrpLhi, _, _⟩
    have hx0 : (ringGet arrL aL).toNat < 2 ^ 30 := by
      have := hltL 0 (by unfold ringLen; omega); simpa using this
    have hlog : Nat.log2 (ringGet arrL aL).toNat ≤ 29 := by
      by_cases h0' : (ringGet arrL aL).toNat = 0
      · simp [h0']
      · have hlt30 : Nat.log2 (ringGet arrL aL).toNat < 30 := (Nat.log2_lt h0').2 hx0; omega
    have hsr : sub9Rank (ringGet arrL aL).toNat ≤ 3 := by
      unfold sub9Rank
      by_cases h1 : (ringGet arrL aL).toNat < 512 <;> simp [h1]
      by_cases h2 : (ringGet arrL aL).toNat < 512 * 512 <;> simp [h2]
      by_cases h3 : (ringGet arrL aL).toNat < 512 * 512 * 512 <;> simp [h3]
    unfold shiftRightMeasure
    by_cases h45 : 45 < rpL.toInt
    · simp only [h45, ↓reduceIte]; omega
    · simp only [h45, ↓reduceIte]
      by_cases heq45 : rpL.toInt = 45 <;> simp only [heq45, ↓reduceIte] <;> omega
  generalize hR : decfloatShiftRightFuel arrL aL zL rpL e2L fuelR = resR
  rcases resR with ⟨arrR, aR, zR, rpR, e2R⟩
  rw [hR] at hCont hPhase3
  dsimp only at hCont hPhase3
  unfold decfloatScaleStack at hCont ⊢
  refine Entails.trans (by sep_perm :
    (ptsToU32 (ab 0 + 12#64) .full bits ∗ ptsToWords32 (ab 0 + 72#64) arr) ∗
      ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗ F ⊢
    ptsToWords32 (ab 0 + 72#64) arr ∗
      (ptsToU32 (ab 0 + 12#64) .full bits ∗
        (ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗ F))) ?_
  refine stage1_stripZeros_wp hlen hk1 hk2 h0 hk64 ?_
  refine Entails.trans (by sep_perm :
    ptsToWords32 (ab 0 + 72#64) arr ∗
      (ptsToU32 (ab 0 + 12#64) .full bits ∗
        (ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗ F)) ⊢
    ptsToU32 (ab 0 + 12#64) .full bits ∗
      (ptsToWords32 (ab 0 + 72#64) arr ∗
        (ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗ F))) ?_
  refine stage2_align9_wp hlen hz1 (by omega) (by omega) (by omega) hrp64 hrpMsb ?_
  rw [hA]
  dsimp only
  intro rpA64 hrpA64
  refine stage3_shiftLeft_wp (fuelL := fuelL) hL0 (by omega) hrpA64 ?_
  rw [hL]
  dsimp only
  intro rpL64 hrpL64
  refine stage4_shiftRight_wp (fuelR := fuelR) hR0 (by omega) hrpL64 ?_
  rw [hR]
  dsimp only
  refine Entails.trans (by sep_perm :
    ptsToWords32 (ab 0 + 72#64) arrR ∗
      (ptsToU32 (ab 0 + 12#64) .full bits ∗
        (ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗ F)) ⊢
    (ptsToU32 (ab 0 + 12#64) .full bits ∗ ptsToWords32 (ab 0 + 72#64) arrR) ∗
      ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗ F) ?_
  exact hCont hPhase3.1

public section

/-- **Phase 2 (`DecfloatScale`, blocks `b187..b251`) machine-code correctness theorem.**

    Starting from `bStripZeros` (`187`) under `DecfloatPhase2Pre arr kP rp32 bits emin sign`
    (with `rp64.truncate 32 = rp32`, `rp64.msb = rp32.msb`, and `k64.truncate 32 = BitVec.ofNat 32 kP`),
    executes zero-call ring-buffer trailing-zero stripping (`decfloatStripZeros`), radix-point mod-9
    alignment (`decfloatAlign9`), 29-bit left-shift upscaling (`decfloatShiftLeftFuel ... 6000`),
    and 1/9-bit right-shift downscaling (`decfloatShiftRightFuel ... 60000`) to arrive at
    `bAssemble4` (`254`) with `DecfloatPhase3Pre arrR aR zR bits emin sign e2R` and exact
    register arguments `[e2R.zeroExtend 64, (ringGet arrR aR).zeroExtend 64, zR, bits, aR]`.
    Touches only `decfloatScaleStack (ab 0) bits arr` and read-only `symP10s`, framing `F`. -/
theorem decfloatScale_wp {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {arr : List (BitVec 32)} {kP : Nat}
    {rp64 k64 : BitVec 64} {rp32 bits emin sign : BitVec 32}
    (hPre : DecfloatPhase2Pre arr kP rp32 bits emin sign)
    (hrp64 : rp64.truncate 32 = rp32)
    (hrpMsb : rp64.msb = rp32.msb)
    (hk64 : k64.truncate 32 = BitVec.ofNat 32 kP)
    (hCont :
      let zStrip := decfloatStripZeros arr kP
      let (arrA, aA, zA, rpA) := decfloatAlign9 arr zStrip rp32
      let (arrL, aL, zL, rpL, e2L) := decfloatShiftLeftFuel arrA aA zA rpA 0#32 6000
      let (arrR, aR, zR, _rpR, e2R) := decfloatShiftRightFuel arrL aL zL rpL e2L 60000
      DecfloatPhase3Pre arrR aR zR bits emin sign e2R →
      decfloatScaleStack (ab 0) bits arrR ∗
        ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗ F ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post bAssemble4
          [Val.int .w64 (e2R.zeroExtend 64),
           Val.int .w64 ((ringGet arrR aR).zeroExtend 64),
           Val.int .w64 (BitVec.ofNat 64 zR),
           Val.int .w64 (bits.zeroExtend 64),
           Val.int .w64 (BitVec.ofNat 64 aR)] tailPost) :
    decfloatScaleStack (ab 0) bits arr ∗
      ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗ F ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post bStripZeros
        [Val.int .w64 rp64, Val.int .w64 k64] tailPost :=
  decfloatScale_wp_gen (fuelL := 6000) (fuelR := 60000) hPre (by omega) (by omega) hrp64 hrpMsb hk64 hCont

end

end VerifiedLibraries.Musl.Floatscan

