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
# Shared Helpers for `DecfloatScale` Stages (`DecfloatScale.Base`)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Musl.Floatscan

open Arm64 Arm64.Process AtomSep ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.Generated.FloatscanFloatscanV4

/-! ## Private Separation-Logic Focusing, Loop Wrapper, & Bitvector Glue -/

theorem pure_sep_intro {φ : Prop} {P : SepProp} (h : φ) : P ⊢ ⌜φ⌝ ∗ P :=
  Entails.trans (by sep_perm : P ⊢ emp ∗ P) (sepConj_mono (pure_intro h) (Entails.refl P))

theorem wpBlk_args_eq {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {P : SepProp} {blk : BlockId} {args₁ args₂ : List Val}
    (heq : args₁ = args₂)
    (h : P ⊢ FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post blk args₂ tailPost) :
    P ⊢ FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post blk args₁ tailPost :=
  heq ▸ h

theorem floatscan_loop_nat {onExit : ProcessOutcome → Prop}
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

theorem with_ring_ro {base addr : BitVec 64} {arr : List (BitVec 32)} {i : Nat}
    {F Q : SepProp} (hlen : arr.length = 2048)
    (haddr : addr = base + BitVec.ofNat 64 (4 * (i % 2048)))
    (h : ptsToU32 addr .full (ringGet arr i) ∗
         ((ptsToU32 addr .full (ringGet arr i) -∗ ptsToWords32 base arr) ∗ F) ⊢ Q) :
    ptsToWords32 base arr ∗ F ⊢ Q :=
  Entails.trans (sepConj_mono (ptsToWords32_ring_focus_ro hlen i haddr) (Entails.refl F))
    (Entails.trans (by sep_perm) h)

theorem unfocus_ring_ro {base addr : BitVec 64} {arr : List (BitVec 32)} {i : Nat}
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

theorem with_ring_rw {base addr : BitVec 64} {arr : List (BitVec 32)} {i : Nat}
    {F Q : SepProp} (hlen : arr.length = 2048)
    (haddr : addr = base + BitVec.ofNat 64 (4 * (i % 2048)))
    (h : ptsToU32 addr .full (ringGet arr i) ∗
         ((∀ₛ v : BitVec 32, ptsToU32 addr .full v -∗ ptsToWords32 base (ringSet arr i v)) ∗ F) ⊢ Q) :
    ptsToWords32 base arr ∗ F ⊢ Q :=
  Entails.trans (sepConj_mono (ptsToWords32_ring_focus_rw hlen i haddr) (Entails.refl F))
    (Entails.trans (by sep_perm) h)

theorem unfocus_ring_rw {base addr : BitVec 64} {arr : List (BitVec 32)} {i : Nat}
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

theorem with_p10s_ro {base addr : BitVec 64} {i : Nat} {F Q : SepProp}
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

theorem drop_head_ro {P F Q : SepProp} (h : F ⊢ Q) : P ∗ F ⊢ Q :=
  Entails.trans (sepConj_elim_right P F) h

theorem bv64_shl32_ashr32_ofNat {k64 : BitVec 64} {k : Nat}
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

theorem bv64_add_ofNat_sub_8 (base : BitVec 64) {z : Nat} (hz1 : 1 ≤ z) (hz : z ≤ 2047) :
    base + BitVec.ofNat 64 (4 * (z + 1)) + 0xfffffffffffffff8#64 =
      base + BitVec.ofNat 64 (4 * ((z - 1) % 2048)) := by
  have hm : (z - 1) % 2048 = z - 1 := Nat.mod_eq_of_lt (by omega)
  have hsplit : BitVec.ofNat 64 (4 * (z + 1)) = BitVec.ofNat 64 (4 * (z - 1)) + 8#64 := by
    rw [show 4 * (z + 1) = 4 * (z - 1) + 8 by omega, BitVec.ofNat_add]
  rw [hm, hsplit, BitVec.add_assoc, BitVec.add_assoc,
      show (8#64 : BitVec 64) + 0xfffffffffffffff8#64 = 0#64 by rfl, BitVec.add_zero]

theorem bv64_sub_4_step (base : BitVec 64) {z : Nat} :
    base + BitVec.ofNat 64 (4 * (z + 1)) - 4#64 = base + BitVec.ofNat 64 (4 * z) := by
  have hsplit : BitVec.ofNat 64 (4 * (z + 1)) = BitVec.ofNat 64 (4 * z) + 4#64 := by
    rw [show 4 * (z + 1) = 4 * z + 4 by omega, BitVec.ofNat_add]
  rw [hsplit, ← BitVec.add_assoc, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      show (4#64 : BitVec 64) + -4#64 = 0#64 by rfl, BitVec.add_zero]

theorem bv64_ofNat_sub_one {z : Nat} (hz1 : 1 ≤ z) :
    BitVec.ofNat 64 z - 1#64 = BitVec.ofNat 64 (z - 1) := by
  have hsplit : BitVec.ofNat 64 z = BitVec.ofNat 64 (z - 1) + 1#64 := by
    rw [show z = (z - 1) + 1 by omega, BitVec.ofNat_add]
    rfl
  rw [hsplit, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      show (1#64 : BitVec 64) + -1#64 = 0#64 by rfl, BitVec.add_zero]

theorem bv64_add_scale4_nat (base : BitVec 64) (k : Nat) :
    base + (BitVec.ofNat 64 k <<< 2) = base + BitVec.ofNat 64 (4 * k) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  change (k % 2 ^ 64 * 4) % 2 ^ 64 = (4 * k) % 2 ^ 64
  rw [Nat.mul_comm (k % 2 ^ 64) 4, Nat.mul_mod_mod]

/-! ## Stage 1: Trailing Zero-Limb Strip (`B187 → B188 → B189`) -/

theorem bv32_trunc_ofNat64 {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hn]

theorem bv32_trunc_zext64_eq (x : BitVec 32) :
    (x.zeroExtend 64).truncate 32 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_setWidth]
  have hx := x.isLt
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64), Nat.mod_eq_of_lt hx]

abbrev b213Args (e2_64 rp64 : BitVec 64) (z : Nat) (bits : BitVec 32) (a : Nat) : List Val :=
  [Val.int .w64 e2_64,
   Val.int .w64 rp64,
   Val.int .w64 1000000000#64,
   Val.int .w64 (BitVec.ofNat 64 z),
   Val.int .w64 (bits.zeroExtend 64),
   Val.int .w64 (BitVec.ofNat 64 a),
   Val.int .w64 10384593#64]


end VerifiedLibraries.Musl.Floatscan
