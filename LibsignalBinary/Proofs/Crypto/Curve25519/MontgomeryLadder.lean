/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
import GeneratedLean.VDec.C25519V5MontRefMulDecomp
import GeneratedLean.VDec.C25519V5MontMulClampedDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec
import ProofLib.Arm64.V5

/-!
# Verification of `MontgomeryPoint::{mul, mul_clamped}` (`MontgomeryLadder`)

Proves `0-sorry` `AbiCallOk` contracts for the RFC 7748 255-bit constant-time Kummer-line
Montgomery ladder (`<&MontgomeryPoint as Mul<&Scalar>>::mul` and `MontgomeryPoint::mul_clamped`)
in `LibsignalBinary` using ProofLib V5 (`ProofLib.Arm64.V5`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryLadder

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiSpec AbiCallOk
  ptsTo ptsToUninit ptsToU64 ptsToU128 ptsTo_uninit_of_full emp Entails
  ptsTo_append)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open VerifiedLibraries.Common (p25519 fpMul fpInv clampScalarBytes clampScalar leBytesToNat natToLeBytes)
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open GeneratedLean.VDec.C25519V5MontRefMulDecomp (
  c25519MontRefMul_cc c25519MontRefMul_ccTable c25519MontRefMul_hints
  c25519MontRefMul_l1)
open GeneratedLean.VDec.C25519V5MontMulClampedDecomp (
  c25519MontMulClamped_ccTable c25519MontMulClamped_hints
  c25519MontMulClamped_l2 c25519MontMulClamped_lowerSoundWith)
open LibsignalBinary.Generated.Crypto (
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom
  rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom
  rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom
  lanon_77ec82538d828664b8f09b792e1c0ea0_5Atom cst16_off880Atom)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (Fe51 fe51Bytes fe51PtsTo
  ptsTo_fe51Bytes_eq fe51ToFp Fe51Tight Fe51Wide fe51Zero fe51Zero_tight fe51One
  fe51One_tight fe51FromBytes fe51FromBytes_tight fe51ToFp_fe51FromBytes
  subtleBlackBoxU8Sym subtleBlackBoxU8Spec)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (decodeU255 montDiffAddAndDoublePure
  montLadderLoopPure x25519LadderPure x25519Pure MontProj51 montProj51Bytes MontProj51Valid
  MontProj51Wide ptsTo_montProj51Bytes_split montProjectiveAsAffineSym montDiffAddAndDoubleSym
  montgomeryMulSym montgomeryMulCallOffsets montProjectiveAsAffineSpec montDiffAddAndDoubleSpec
  montgomeryMulSpec montgomeryMulClampedSpec)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (subtle_black_box_u8_atom_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode (scalarBitsLeRevNthSpec scalar_bits_le_rev_nth_atom_ok)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec (leBytesToNat_cons)

/-! ## 1. Shared 32-Byte SIMD Helpers, Callee Environment, & Bitvector Lemmas -/

theorem ptsTo_32_split_u128 (ptr : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)}
    (hlen : bs.length = 32) :
    ptsTo ptr dq bs =
      (ptsToU128 ptr dq (Arm64.word128OfBytesLE bs 0) ∗
       ptsToU128 (ptr + 16#64) dq (Arm64.word128OfBytesLE bs 16)) := by
  have hbs : bs = (bs.drop 0).take 16 ++ (bs.drop 16).take 16 := by
    simp only [List.drop_zero]
    rw [List.take_of_length_le (by simp [hlen] : (bs.drop 16).length ≤ 16), List.take_append_drop]
  have happ := ptsTo_append (addr := ptr) (dq := dq)
    (bs1 := (bs.drop 0).take 16) (bs2 := (bs.drop 16).take 16) (by simp [hlen])
  rw [← hbs, show ((bs.drop 0).take 16).length = 16 by simp [hlen],
      ← AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega),
      ← AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 16) (by omega)] at happ
  exact happ

theorem leBytes128_pair_of_len32 {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    Arm64.leBytes128 (Arm64.word128OfBytesLE bs 0) ++
      Arm64.leBytes128 (Arm64.word128OfBytesLE bs 16) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
      List.take_of_length_le (by simp [hlen] : (bs.drop 16).length ≤ 16), List.take_append_drop]

theorem clampScalarBytes_len32 {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    (clampScalarBytes bs).length = 32 := by
  unfold clampScalarBytes; simp [hlen]

private abbrev mulAtom :=
  rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom
private abbrev nthAtom :=
  rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom
private abbrev roOneAtom := lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom

private def mulHintsLive : Arm64AtomHints :=
  { c25519MontRefMul_hints with
    blocks := c25519MontRefMul_hints.blocks.modify 9 fun b => { b with dead := true } }

private def mulFnLive : V4Fn :=
  { c25519MontRefMul_l1 with
    blocks := c25519MontRefMul_l1.blocks.modify 9 fun b => { b with ops := [] } }

private theorem mul_live_atom_ok :
    checkArm64Atom mulAtom c25519MontRefMul_ccTable mulHintsLive mulFnLive = true := by
  decide +kernel

private theorem mul_live_no_tls : fnUsesTlsBase mulFnLive = false := by decide +kernel

private theorem mul_live_relocs_bool :
    mulAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if mulHintsLive.blocks.any (fun b =>
            !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then montgomeryMulCallOffsets.contains r.offset else true
      else true) = true := by
  decide +kernel

private theorem mul_live_relocs_mem :
    ∀ r ∈ mulAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      isLiveAtomOffset mulHintsLive r.offset → r.offset ∈ montgomeryMulCallOffsets := by
  intro r hr hk ⟨b, hb, hdead, hlo, hhi⟩
  have hall := List.all_eq_true.mp mul_live_relocs_bool r hr
  have hk' : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hk with h | h <;> simp [h]
  have hany : mulHintsLive.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
    List.any_eq_true.mpr ⟨b, hb, by simp [hdead, hlo, hhi]⟩
  simp only [hk', hany, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq] at hall
  exact hall

private theorem ro_cst880_bytes : cst16_off880Atom.bytes = Arm64.leBytes128 (256#64 ++ 0#64) := by decide +kernel
private theorem ro_lanon0_bytes :
    roOneAtom.bytes = (Arm64.leBytes128 1#128 ++ Arm64.leBytes128 0#128) ++ Arm64.leBytes64 0#64 := by decide +kernel
private theorem ab_slot_bnd {base : BitVec 64} (hab : base.toNat + 272 ≤ 2 ^ 64) {off sz : Nat}
    (hle : off + sz ≤ 272 := by decide) : (base + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
private theorem bupd_ptsTo_uninit (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := h ▸ ptsTo_uninit_of_full p bs

private theorem ptsToU128_pair64_eq (ptr : BitVec 64) (dq : Dfrac) (lo hi : BitVec 64) :
    ptsToU128 ptr dq (hi ++ lo) = (ptsToU64 ptr dq lo ∗ ptsToU64 (ptr + 8#64) dq hi) := by
  rw [AtomSep.ptsToU128_split64 ptr,
      show (hi ++ lo : BitVec 128).extractLsb' 0 64 = lo by bv_bits,
      show (hi ++ lo : BitVec 128).extractLsb' 64 64 = hi by bv_bits]

private theorem fe51Bytes_ptsToU128_eq (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo ptr dq (fe51Bytes fe) = (ptsToU128 ptr dq (fe.l1 ++ fe.l0) ∗
      ptsToU128 (ptr + 16#64) dq (fe.l3 ++ fe.l2) ∗ ptsToU64 (ptr + 32#64) dq fe.l4) := by
  rw [ptsTo_fe51Bytes_eq, ptsToU128_pair64_eq, ptsToU128_pair64_eq]
  dsimp only [fe51PtsTo]; simp only [BitVec.add_assoc]; sep_perm

private theorem montProj51Bytes_ptsToU64_eq (ptr : BitVec 64) (dq : Dfrac) (pt : MontProj51) :
    ptsTo ptr dq (montProj51Bytes pt) =
      (ptsToU64 ptr dq pt.u.l0 ∗ ptsToU64 (ptr + 8#64) dq pt.u.l1 ∗
       ptsToU64 (ptr + 16#64) dq pt.u.l2 ∗ ptsToU64 (ptr + 24#64) dq pt.u.l3 ∗
       ptsToU64 (ptr + 32#64) dq pt.u.l4 ∗ ptsToU64 (ptr + 40#64) dq pt.w.l0 ∗
       ptsToU64 (ptr + 48#64) dq pt.w.l1 ∗ ptsToU64 (ptr + 56#64) dq pt.w.l2 ∗
       ptsToU64 (ptr + 64#64) dq pt.w.l3 ∗ ptsToU64 (ptr + 72#64) dq pt.w.l4) := by
  rw [ptsTo_montProj51Bytes_split, ptsTo_fe51Bytes_eq, ptsTo_fe51Bytes_eq]
  dsimp only [fe51PtsTo]; simp only [BitVec.add_assoc]; sep_perm

private theorem montProj51Bytes_ptsToU128_eq (ptr : BitVec 64) (dq : Dfrac) (pt : MontProj51) :
    ptsTo ptr dq (montProj51Bytes pt) =
      (ptsToU128 ptr dq (pt.u.l1 ++ pt.u.l0) ∗ ptsToU128 (ptr + 16#64) dq (pt.u.l3 ++ pt.u.l2) ∗
       ptsToU128 (ptr + 32#64) dq (pt.w.l0 ++ pt.u.l4) ∗ ptsToU128 (ptr + 48#64) dq (pt.w.l2 ++ pt.w.l1) ∗
       ptsToU128 (ptr + 64#64) dq (pt.w.l4 ++ pt.w.l3)) := by
  rw [montProj51Bytes_ptsToU64_eq, ptsToU128_pair64_eq, ptsToU128_pair64_eq,
      ptsToU128_pair64_eq, ptsToU128_pair64_eq, ptsToU128_pair64_eq]
  simp only [BitVec.add_assoc]; sep_perm

private theorem ptsTo_split_at_idx (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (i : Nat) (hi : i < bs.length) (hbnd : p.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo p dq bs =
      (ptsTo p dq (bs.take i) ∗ ptsTo (p + BitVec.ofNat 64 i) dq [bs[i]'hi] ∗
       ptsTo (p + BitVec.ofNat 64 (i + 1)) dq (bs.drop (i + 1))) := by
  have hlen : (bs.take i).length = i := List.length_take_of_le (by omega)
  conv => lhs; rw [show bs = bs.take i ++ ([bs[i]'hi] ++ bs.drop (i + 1)) by
    rw [List.singleton_append, ← List.drop_eq_getElem_cons hi, List.take_append_drop]]
  rw [ptsTo_append (by simp [hlen]; omega), hlen, ptsTo_append (by simp; omega),
      List.length_singleton, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bit_of_byte_eq_leBytesToNat {bs : List (BitVec 8)} {k : Nat}
    (hlen : bs.length = 32) (hk : k < 256) :
    ((bs[k / 8]'(by omega)).toNat / 2 ^ (k % 8)) % 2 = (leBytesToNat bs / 2 ^ k) % 2 := by
  have hget : ∀ (l : List (BitVec 8)) (i : Nat) (hi : i < l.length),
      (l[i]'hi).toNat = (leBytesToNat l / 256 ^ i) % 256 := by
    intro l; induction l with
    | nil => intro i hi; contradiction
    | cons b r ih =>
      intro i hi; cases i with
      | zero => rw [List.getElem_cons_zero, leBytesToNat_cons, Nat.pow_zero, Nat.div_one]; have := b.isLt; omega
      | succ j =>
        rw [List.getElem_cons_succ, ih j (Nat.lt_of_succ_lt_succ hi), leBytesToNat_cons,
            Nat.pow_succ', ← Nat.div_div_eq_div_mul]
        have := b.isLt; rw [show (leBytesToNat r * 256 + b.toNat) / 256 = leBytesToNat r by omega]
  rw [hget bs (k / 8) (by omega),
      show (256 : Nat) ^ (k / 8) = 2 ^ (8 * (k / 8)) by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]]
  have hmod : ∀ (m r : Nat), r < 8 → ((m % 256) / 2 ^ r) % 2 = (m / 2 ^ r) % 2 := by
    intro m r hr; rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rw [hmod _ (k % 8) (by omega), Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.div_add_mod k 8]

private theorem shift32_lsr_and1_eq (b : BitVec 8) {r : Nat} (hr : r < 256) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 b) >>> ((BitVec.truncate 32 (BitVec.ofNat 64 r &&& 7#64)).toNat % 32) &&& 1#32) =
      BitVec.ofNat 64 ((b.toNat / 2 ^ (r % 8)) % 2) := by
  rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 b) = BitVec.zeroExtend 32 b by bv_bits]
  have hsh : (BitVec.truncate 32 (BitVec.ofNat 64 r &&& 7#64)).toNat % 32 = r % 8 := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
    change ((r % 2 ^ 64 &&& 7) % 4294967296) % 32 = r % 8
    rw [Nat.mod_eq_of_lt (by omega : r < 2 ^ 64), show (7 : Nat) = 2 ^ 3 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]; omega
  rw [hsh]; apply BitVec.eq_of_toNat_eq; have hb := b.isLt
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32), Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32),
      show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem montLadderLoopPure_step_swap (rem k u1Val swap : Nat) (x0 x1 : Nat × Nat)
    (hswap : swap < 2) :
    let curBit := (k / 2 ^ rem) % 2
    let dd := montDiffAddAndDoublePure u1Val (if swap == curBit then x0 else x1) (if swap == curBit then x1 else x0)
    montLadderLoopPure (rem + 1) k u1Val (if swap == 1 then x1 else x0) (if swap == 1 then x0 else x1) =
      montLadderLoopPure rem k u1Val (if curBit == 1 then dd.2 else dd.1) (if curBit == 1 then dd.1 else dd.2) := by
  dsimp only [montLadderLoopPure]
  have hcur : (k / 2 ^ rem) % 2 < 2 := Nat.mod_lt _ (by omega)
  rcases (by omega : swap = 0 ∨ swap = 1) with rfl | rfl <;>
    rcases (by omega : (k / 2 ^ rem) % 2 = 0 ∨ (k / 2 ^ rem) % 2 = 1) with hc | hc <;> simp [hc]

private theorem xor_swap_1_l (p q : BitVec 64) : (q ^^^ p) &&& BitVec.allOnes 64 ^^^ p = q := by bv_bits
private theorem xor_swap_1_r (p q : BitVec 64) : (q ^^^ p) &&& BitVec.allOnes 64 ^^^ q = p := by bv_bits

private theorem sep_pure_elim {φ : Prop} {P Q : SepProp} (h : φ → (P ⊢ Q)) : ⌜φ⌝ ∗ P ⊢ Q :=
  ProofLib.Core.V5.entails_pull_pure_elim arm64V4Arch.logic _ _ _ _ rfl h

private theorem sep_pure_intro_l {φ : Prop} {P : SepProp} (h : φ) : P ⊢ ⌜φ⌝ ∗ P :=
  ProofLib.Core.V5.entails_pure_sepConj_left arm64V4Arch.logic P h

private theorem sep_drop_l {P Q : SepProp} : P ∗ Q ⊢ Q := by sep_cancel

private theorem mapSimdLanes_dup2d (x : BitVec 64) :
    Arm64.mapSimdLanes true 64 0#128 (fun _ => x.zeroExtend 128 &&& ((1#128 <<< 64) - 1#128)) = x ++ x := by
  unfold Arm64.mapSimdLanes
  simp [Std.Legacy.Range.forIn_eq_forIn_range', List.range', List.foldl]
  bv_bits

private theorem bif128_0 (vd vn : BitVec 128) : vd ^^^ (vd ^^^ vn) &&& ~~~0#128 = vn := by bv_bits
private theorem bif128_1 (vd vn : BitVec 128) :
    vd ^^^ (vd ^^^ vn) &&& ~~~(0xffffffffffffffff#64 ++ 0xffffffffffffffff#64) = vd := by bv_bits
private theorem bit128_0 (vd vn : BitVec 128) : vd ^^^ (vd ^^^ vn) &&& 0#128 = vd := by bv_bits
private theorem bit128_1 (vd vn : BitVec 128) :
    vd ^^^ (vd ^^^ vn) &&& (0xffffffffffffffff#64 ++ 0xffffffffffffffff#64) = vn := by bv_bits
private theorem bsl128_0 (vn vm : BitVec 128) : ((vn ^^^ vm) &&& 0#128) ^^^ vm = vm := by bv_bits
private theorem bsl128_1 (vn vm : BitVec 128) :
    ((vn ^^^ vm) &&& (0xffffffffffffffff#64 ++ 0xffffffffffffffff#64)) ^^^ vm = vn := by bv_bits

/-! ## 2. ProofLib V5 External Environment, Linking, & Ladder Blocks -/

private def mulSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr roOneAtom.id
  | 1 => pl.atomAddr cst16_off880Atom.id
  | 2 => pl.symAddr subtleBlackBoxU8Sym
  | 3 => pl.symAddr montDiffAddAndDoubleSym
  | 4 => pl.atomAddr nthAtom.id
  | 5 => pl.symAddr montProjectiveAsAffineSym
  | 6 => pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_5Atom.id
  | 7 => pl.symAddr "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check"
  | 10 => pl.atomAddr mulAtom.id
  | _ => 0#64

private def mulStackOf : SymId → Nat
  | 2 => 16
  | 3 => 1056
  | 4 => 16
  | 5 => 1312
  | 10 => 1680
  | _ => 0

private abbrev MulDiffAddArg :=
  BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × MontProj51 × MontProj51 × (Nat × Nat) × (Nat × Nat) × Fe51

private abbrev MulNthArg :=
  BitVec 64 × BitVec 64 × Dfrac × Dfrac × Nat × Nat × Nat × List (BitVec 8)

private abbrev MulAsAffineArg :=
  BitVec 64 × BitVec 64 × Dfrac × MontProj51

private def mulDiffAddPre (p : MulDiffAddArg) (xs : List (BitVec 64)) : SepProp :=
  let (pPtr, qPtr, u1Ptr, dqU1, ptP, ptQ, P, Q, u1) := p
  ⌜xs = [pPtr, qPtr, u1Ptr] ∧ MontProj51Valid ptP P ∧ MontProj51Valid ptQ Q ∧ Fe51Wide u1 ∧
    pPtr.toNat + 80 ≤ 2 ^ 64 ∧ qPtr.toNat + 80 ≤ 2 ^ 64 ∧ u1Ptr.toNat + 40 ≤ 2 ^ 64⌝ ∗
  ptsTo pPtr .full (montProj51Bytes ptP) ∗ ptsTo qPtr .full (montProj51Bytes ptQ) ∗
  ptsTo u1Ptr dqU1 (fe51Bytes u1)

private def mulDiffAddPost (p : MulDiffAddArg) (_ _ : List (BitVec 64)) : SepProp :=
  let (pPtr, qPtr, u1Ptr, dqU1, _, _, P, Q, u1) := p
  let res := montDiffAddAndDoublePure (fe51ToFp u1) P Q
  (AtomSep.sepExists fun ptP' : MontProj51 => AtomSep.sepExists fun ptQ' : MontProj51 =>
    ⌜MontProj51Valid ptP' res.1 ∧ MontProj51Valid ptQ' res.2⌝ ∗
    ptsTo pPtr .full (montProj51Bytes ptP') ∗ ptsTo qPtr .full (montProj51Bytes ptQ')) ∗
  ptsTo u1Ptr dqU1 (fe51Bytes u1)

private def mulNthPre (p : MulNthArg) (xs : List (BitVec 64)) : SepProp :=
  let (iterPtr, scP, dq0, dqBs, sIdx, eIdx, n, bs) := p
  ⌜xs = [iterPtr, BitVec.ofNat 64 n] ∧ 1 ≤ n ∧ sIdx + n < eIdx ∧ eIdx ≤ 256 ∧ bs.length = 32 ∧
    iterPtr.toNat + 24 ≤ 2 ^ 64 ∧ scP.toNat + 32 ≤ 2 ^ 64⌝ ∗
  ptsToU64 iterPtr dq0 scP ∗ ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 sIdx) ∗
  ptsToU64 (iterPtr + 16#64) .full (BitVec.ofNat 64 eIdx) ∗ ptsTo scP dqBs bs

private def mulNthPost (p : MulNthArg) (_ rs : List (BitVec 64)) : SepProp :=
  let (iterPtr, scP, dq0, dqBs, sIdx, eIdx, n, bs) := p
  ⌜rs = [BitVec.ofNat 64 ((leBytesToNat bs / 2 ^ (eIdx - (n + 1))) % 2)]⌝ ∗
  ptsToU64 iterPtr dq0 scP ∗ ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 sIdx) ∗
  ptsToU64 (iterPtr + 16#64) .full (BitVec.ofNat 64 (eIdx - (n + 1))) ∗ ptsTo scP dqBs bs

private def mulAsAffinePre (p : MulAsAffineArg) (sret : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  let (dst, self, dSelf, pt) := p
  ⌜sret = dst ∧ xs = [self] ∧ MontProj51Wide pt ∧ dst.toNat + 32 ≤ 2 ^ 64 ∧ self.toNat + 80 ≤ 2 ^ 64⌝ ∗
  ptsToUninit dst 32 ∗ ptsTo self dSelf (montProj51Bytes pt)

private def mulAsAffinePost (p : MulAsAffineArg) (_ : BitVec 64) (_ : List (BitVec 64)) : SepProp :=
  let (dst, self, dSelf, pt) := p
  ptsTo dst .full (natToLeBytes 32 (fpMul (fe51ToFp pt.u) (fpInv (fe51ToFp pt.w)))) ∗
  ptsTo self dSelf (montProj51Bytes pt)

private def mulExt (pl : LinkPlacement) : Arm64EnvCtx :=
  ((((Arm64EnvCtx.empty (mulSymAddr pl) c25519MontRefMul_ccTable).withCall 2 1
      (mkV4GprSpec 1 1 1
        (fun _ => emp)
        (fun xs rs => ⌜rs.headD 0#64 = ((xs.headD 0#64).truncate 8).zeroExtend 64⌝))).withCallFam
      3 2 (fun p => mkV4GprSpec 2 3 0 (mulDiffAddPre p) (mulDiffAddPost p))).withCallFam
      4 3 (fun p => mkV4GprSpec 3 2 1 (mulNthPre p) (mulNthPost p))).withCallFam
      5 4 (fun p => mkV4SretSpec 4 1 (mulAsAffinePre p) (mulAsAffinePost p))

private def mulProg : MidProg :=
  MidProg.add MidProg.empty 10
    { fn := mulFnLive, cc := 0,
      abPred := FrameChunksAbLayout c25519MontRefMul_hints.frameSize c25519MontRefMul_hints.chunks }

private abbrev mulBlockCtx (pl : LinkPlacement) (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) : MidBlockCtx arm64V4Arch .erased :=
  { prog := mulProg, ext := mulExt pl, cfg := { tlsBase := 0#64 },
    onExit := fun o _ => onExit o, fn := mulFnLive, ab := ab, post := post }

private theorem mulExt_blackBox (pl : LinkPlacement) :
    (mulExt pl).calls 2 1
      (mkV4GprSpec 1 1 1 (fun _ => emp)
        (fun xs rs => ⌜rs.headD 0#64 = ((xs.headD 0#64).truncate 8).zeroExtend 64⌝)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCall_self _ 2 1 _)))

private theorem mulExt_diffAdd (pl : LinkPlacement) (p : MulDiffAddArg) :
    (mulExt pl).calls 3 2 (mkV4GprSpec 2 3 0 (mulDiffAddPre p) (mulDiffAddPost p)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 3 2 _ p))

private theorem mulExt_nth (pl : LinkPlacement) (p : MulNthArg) :
    (mulExt pl).calls 4 3 (mkV4GprSpec 3 2 1 (mulNthPre p) (mulNthPost p)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 4 3 _ p)

private theorem mulExt_asAffine (pl : LinkPlacement) (p : MulAsAffineArg) :
    (mulExt pl).calls 5 4 (mkV4SretSpec 4 1 (mulAsAffinePre p) (mulAsAffinePost p)) :=
  Arm64EnvCtx.withCallFam_self _ 5 4 _ p

private theorem sep_exists_elim {α : Type} {Φ : α → SepProp} {R Q : SepProp}
    (h : ∀ x : α, Φ x ∗ R ⊢ Q) : (AtomSep.sepExists Φ) ∗ R ⊢ Q :=
  ProofLib.Core.V5.entails_unpack_exists_left (L := arm64V4Arch.logic) h

private abbrev mulTailFrame (ab0 outPtr uPtr scalarPtr : BitVec 64) (dqU dqSc : Dfrac)
    (uBytes scalarBytes : List (BitVec 8)) (iterStart iterEnd spill248 : BitVec 64) : SepProp :=
  ptsToU64 ab0 .full outPtr ∗
  ptsToUninit (ab0 + 208#64) 12 ∗ ptsToUninit (ab0 + 221#64) 3 ∗
  ptsToU64 (ab0 + 224#64) .full scalarPtr ∗ ptsToU64 (ab0 + 232#64) .full iterStart ∗
  ptsToU64 (ab0 + 240#64) .full iterEnd ∗ ptsToU64 (ab0 + 248#64) .full spill248 ∗
  ptsToUninit (ab0 + 256#64) 16 ∗
  ptsToUninit outPtr 32 ∗ ptsTo uPtr dqU uBytes ∗ ptsTo scalarPtr dqSc scalarBytes

private theorem mul_b8_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ab : AllocaId → BitVec 64) (hab : (ab 0).toNat + 272 ≤ 2 ^ 64)
    (outPtr uPtr scalarPtr : BitVec 64) (dqU dqSc : Dfrac) (uBytes scalarBytes : List (BitVec 8))
    (u1 : Fe51) (ptP ptQ : MontProj51) (x0 x1 : Nat × Nat) (swap : Nat)
    (hswap : swap < 2) (hP : MontProj51Valid ptP x0) (hQ : MontProj51Valid ptQ x1)
    (hout_bnd : outPtr.toNat + 32 ≤ 2 ^ 64)
    (swapByte : BitVec 8) (iterStart iterEnd spill248 : BitVec 64)
    (post : List Val → SepProp)
    (hPost : post [] =
      |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep mulFnLive.allocas ab ∗
        matchGprList 0 [] (fun _ =>
          let res := if swap == 1 then x1 else x0
          ptsTo outPtr .full (natToLeBytes 32 (fpMul res.1 (fpInv res.2))) ∗
          ptsTo uPtr dqU uBytes ∗ ptsTo scalarPtr dqSc scalarBytes))) :
    (ptsTo (ab 0 + 8#64) .full (fe51Bytes u1) ∗
     ptsTo (ab 0 + 48#64) .full (montProj51Bytes ptP) ∗
     ptsTo (ab 0 + 128#64) .full (montProj51Bytes ptQ) ∗
     ptsTo (ab 0 + 220#64) .full [swapByte] ∗
     mulTailFrame (ab 0) outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes iterStart iterEnd spill248) ⊢
      (mulBlockCtx pl onExit ab post).wpBlk 8
        [.int .w64 (BitVec.ofNat 64 swap), .int .w64 (ab 0 + 128#64), .int .w64 (ab 0 + 272#64)] := by
  dsimp only [mulTailFrame]
  prog_enter
  prog_ext_call! (mulExt_blackBox pl) => r0
  apply sep_pure_elim; intro hr0
  dsimp only [List.headD] at hr0
  rw [montProj51Bytes_ptsToU128_eq (ab 0 + 48#64) .full ptP,
      montProj51Bytes_ptsToU128_eq (ab 0 + 128#64) .full ptQ]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  let ptSel : MontProj51 := if swap == 1 then ptQ else ptP
  let xSel : Nat × Nat := if swap == 1 then x1 else x0
  have hSel : MontProj51Valid ptSel xSel := by
    rcases (by omega : swap = 0 ∨ swap = 1) with rfl | rfl <;> assumption
  have hre48 (pt : MontProj51) :
      (ptsToU128 (ab 0 + 48#64) .full (pt.u.l1 ++ pt.u.l0) ∗
       ptsToU128 (ab 0 + 64#64) .full (pt.u.l3 ++ pt.u.l2) ∗
       ptsToU128 (ab 0 + 80#64) .full (pt.w.l0 ++ pt.u.l4) ∗
       ptsToU128 (ab 0 + 96#64) .full (pt.w.l2 ++ pt.w.l1) ∗
       ptsToU128 (ab 0 + 112#64) .full (pt.w.l4 ++ pt.w.l3)) =
      ptsTo (ab 0 + 48#64) .full (montProj51Bytes pt) := by
    have h := (montProj51Bytes_ptsToU128_eq (ab 0 + 48#64) .full pt).symm
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  have hre128 (pt : MontProj51) :
      (ptsToU128 (ab 0 + 128#64) .full (pt.u.l1 ++ pt.u.l0) ∗
       ptsToU128 (ab 0 + 144#64) .full (pt.u.l3 ++ pt.u.l2) ∗
       ptsToU128 (ab 0 + 160#64) .full (pt.w.l0 ++ pt.u.l4) ∗
       ptsToU128 (ab 0 + 176#64) .full (pt.w.l2 ++ pt.w.l1) ∗
       ptsToU128 (ab 0 + 192#64) .full (pt.w.l4 ++ pt.w.l3)) =
      ptsTo (ab 0 + 128#64) .full (montProj51Bytes pt) := by
    have h := (montProj51Bytes_ptsToU128_eq (ab 0 + 128#64) .full pt).symm
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  refine Entails.trans (Q :=
    ptsTo (ab 0 + 48#64) .full (montProj51Bytes ptSel) ∗
    ptsTo (ab 0 + 128#64) .full (montProj51Bytes ptQ) ∗
    ptsTo (ab 0 + 8#64) .full (fe51Bytes u1) ∗
    ptsTo (ab 0 + 220#64) .full [0#8] ∗
    mulTailFrame (ab 0) outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes iterStart iterEnd spill248)
    (by
      rcases (by omega : swap = 0 ∨ swap = 1) with rfl | rfl <;> (
        have hr0' : r0 = BitVec.ofNat 64 (if r0 == 0#64 then 0 else 1) := by
          rw [hr0]; decide
        dsimp only [ptSel, mulTailFrame]
        simp only [hr0, mapSimdLanes_dup2d,
          show ((0 == 1) = false) from rfl, show ((1 == 1) = true) from rfl, Bool.false_eq_true, ↓reduceIte,
          show (0#64 : BitVec 64) - BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 8 0#64))) = 0#64 from rfl,
          show (0#64 : BitVec 64) - BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 8 1#64))) = 0xffffffffffffffff#64 from rfl,
          show (0#64 ++ 0#64 : BitVec 128) = 0#128 from rfl,
          bif128_0, bif128_1, bit128_0, bit128_1, bsl128_0, bsl128_1]
        change (ptsTo (ab 0 + 220#64) .full [0#8] ∗
          ptsToU128 (ab 0 + 112#64) .full _ ∗ ptsToU128 (ab 0 + 96#64) .full _ ∗
          ptsToU128 (ab 0 + 80#64) .full _ ∗ ptsToU128 (ab 0 + 64#64) .full _ ∗
          ptsToU128 (ab 0 + 48#64) .full _ ∗ _) ⊢ _
        first | sep_rw [hre48 ptP, hre128 ptQ] | sep_rw [hre48 ptQ, hre128 ptQ]
        sep_cancel)) ?_
  dsimp only [mulTailFrame]
  prog_ext_call! (mulExt_asAffine pl (outPtr, ab 0 + 48#64, .full, ptSel)) => _
  · exact ⟨rfl, rfl, ⟨hSel.1.1.toWide, hSel.1.2.toWide⟩, hout_bnd, ab_slot_bnd hab (off := 48) (sz := 80)⟩
  · prog_steps_block
    rw [hPost]
    have hlu1 : (fe51Bytes u1).length = 40 := by simp [fe51Bytes]
    have hlp1 : (montProj51Bytes ptSel).length = 80 := by simp
    have hlp2 : (montProj51Bytes ptQ).length = 80 := by simp
    have hres : natToLeBytes 32 (fpMul (fe51ToFp ptSel.u) (fpInv (fe51ToFp ptSel.w))) =
        natToLeBytes 32 (fpMul xSel.1 (fpInv xSel.2)) := by
      rw [← hSel.2]; rfl
    rw [hres]
    refine Entails.trans (sep_pure_intro_l hab) ?_
    prog_alloca_reclaim

private theorem mul_b4_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ab : AllocaId → BitVec 64) (hab : (ab 0).toNat + 272 ≤ 2 ^ 64)
    (u1 : Fe51) (hu1 : Fe51Wide u1)
    (ptP ptQ : MontProj51) (x0 x1 : Nat × Nat) (swap curBit : Nat)
    (hswap : swap < 2) (hcur : curBit < 2)
    (hP : MontProj51Valid ptP x0) (hQ : MontProj51Valid ptQ x1)
    (R : SepProp) (post : List Val → SepProp)
    (hnext : ∀ ptP' ptQ',
      MontProj51Valid ptP' (montDiffAddAndDoublePure (fe51ToFp u1)
        (if swap == curBit then x0 else x1) (if swap == curBit then x1 else x0)).1 →
      MontProj51Valid ptQ' (montDiffAddAndDoublePure (fe51ToFp u1)
        (if swap == curBit then x0 else x1) (if swap == curBit then x1 else x0)).2 →
      (ptsTo (ab 0 + 8#64) .full (fe51Bytes u1) ∗
       ptsTo (ab 0 + 48#64) .full (montProj51Bytes ptP') ∗
       ptsTo (ab 0 + 128#64) .full (montProj51Bytes ptQ') ∗
       ptsTo (ab 0 + 220#64) .full [(BitVec.ofNat 64 curBit).truncate 8] ∗ R) ⊢
        (mulBlockCtx pl onExit ab post).wpBlk 1
          [.int .w64 (BitVec.ofNat 64 curBit), .int .w64 0#64, .int .w64 (ab 0 + 128#64), .int .w64 (ab 0 + 272#64)]) :
    (ptsTo (ab 0 + 8#64) .full (fe51Bytes u1) ∗
     ptsTo (ab 0 + 48#64) .full (montProj51Bytes ptP) ∗
     ptsTo (ab 0 + 128#64) .full (montProj51Bytes ptQ) ∗
     ptsToUninit (ab 0 + 220#64) 1 ∗ R) ⊢
      (mulBlockCtx pl onExit ab post).wpBlk 4
        [.int .w64 (BitVec.ofNat 64 swap), .int .w64 0#64, .int .w64 0#64,
         .int .w64 (ab 0 + 128#64), .int .w64 (ab 0 + 272#64), .int .w64 (BitVec.ofNat 64 curBit)] := by
  prog_enter; prog_steps_block
  prog_ext_call! (mulExt_blackBox pl) => r0
  apply sep_pure_elim; intro hr0
  dsimp only [List.headD] at hr0
  rw [montProj51Bytes_ptsToU64_eq (ab 0 + 48#64) .full ptP,
      montProj51Bytes_ptsToU64_eq (ab 0 + 128#64) .full ptQ]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  prog_enter; prog_steps_block
  have hcur_eq : ((BitVec.ofNat 64 curBit).truncate 32).zeroExtend 64 = BitVec.ofNat 64 curBit := by
    rcases (by omega : curBit = 0 ∨ curBit = 1) with rfl | rfl <;> decide
  have hre48 (pt : MontProj51) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (montProj51Bytes_ptsToU64_eq (ab 0 + 48#64) .full pt).symm
  have hre128 (pt : MontProj51) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (montProj51Bytes_ptsToU64_eq (ab 0 + 128#64) .full pt).symm
  let ptA := if swap == curBit then ptP else ptQ
  let ptB := if swap == curBit then ptQ else ptP
  let xA := if swap == curBit then x0 else x1
  let xB := if swap == curBit then x1 else x0
  have hAB : MontProj51Valid ptA xA ∧ MontProj51Valid ptB xB := by
    rcases (by omega : swap = 0 ∨ swap = 1) with rfl | rfl <;>
      rcases (by omega : curBit = 0 ∨ curBit = 1) with rfl | rfl <;>
      (dsimp only [ptA, ptB, xA, xB]; first | exact ⟨hP, hQ⟩ | exact ⟨hQ, hP⟩)
  refine Entails.trans (Q :=
    ptsTo (ab 0 + 8#64) .full (fe51Bytes u1) ∗
    ptsTo (ab 0 + 48#64) .full (montProj51Bytes ptA) ∗
    ptsTo (ab 0 + 128#64) .full (montProj51Bytes ptB) ∗
    ptsToUninit (ab 0 + 220#64) 1 ∗ R)
    (by
      rcases (by omega : swap = 0 ∨ swap = 1) with rfl | rfl <;>
        rcases (by omega : curBit = 0 ∨ curBit = 1) with rfl | rfl <;> (
          dsimp only [ptA, ptB]
          first
          | (have hr0' : r0 = 0#64 := by rw [hr0]; decide
             simp only [hr0', show ((0 == 0) = true) from rfl, show ((1 == 1) = true) from rfl, ↓reduceIte,
               show (0#64 : BitVec 64) - BitVec.zeroExtend 64 (BitVec.truncate 8 0#64) = 0#64 from rfl,
               BitVec.and_zero, BitVec.zero_xor]
             change (ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗
               ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗
               ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗
               ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗
               ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗ _) ⊢ _
             sep_rw [hre48 ptP, hre128 ptQ]; sep_cancel)
          | (have hr0' : r0 = 1#64 := by rw [hr0]; decide
             simp only [hr0', show ((0 == 1) = false) from rfl, show ((1 == 0) = false) from rfl,
               Bool.false_eq_true, ↓reduceIte,
               show (0#64 : BitVec 64) - BitVec.zeroExtend 64 (BitVec.truncate 8 1#64) = BitVec.allOnes 64 from rfl,
               xor_swap_1_l, xor_swap_1_r]
             change (ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗
               ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗
               ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗
               ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗
               ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗ ptsToU64 _ .full _ ∗ _) ⊢ _
             sep_rw [hre48 ptQ, hre128 ptP]; sep_cancel))) ?_
  prog_ext_call! (mulExt_diffAdd pl (ab 0 + 48#64, ab 0 + 128#64, ab 0 + 8#64, .full, ptA, ptB, xA, xB, u1)) => _
  · exact ⟨rfl, hAB.1, hAB.2, hu1, ab_slot_bnd hab (off := 48) (sz := 80),
      ab_slot_bnd hab (off := 128) (sz := 80), ab_slot_bnd hab (off := 8) (sz := 40)⟩
  · rw [AtomSep.sepConj_assoc]
    apply sep_exists_elim; intro ptP'
    apply sep_exists_elim; intro ptQ'
    rw [AtomSep.sepConj_assoc]
    apply sep_pure_elim; rintro ⟨hP', hQ'⟩
    prog_steps_block
    rw [hcur_eq]
    dsimp only [Val.encodeLE]
    exact Entails.trans (by sep_cancel) (hnext ptP' ptQ' hP' hQ')

private theorem mul_b1_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ab : AllocaId → BitVec 64) (hab : (ab 0).toNat + 272 ≤ 2 ^ 64)
    (outPtr uPtr scalarPtr : BitVec 64) (dqU dqSc : Dfrac) (uBytes scalarBytes : List (BitVec 8))
    (u1 : Fe51) (hu1 : Fe51Wide u1) (hlenSc : scalarBytes.length = 32)
    (hout_bnd : outPtr.toNat + 32 ≤ 2 ^ 64) (hsc_bnd : scalarPtr.toNat + 32 ≤ 2 ^ 64)
    (post : List Val → SepProp) :
    ∀ (rem : Nat) (ptP ptQ : MontProj51) (x0 x1 : Nat × Nat) (swap : Nat)
      (swapByte : BitVec 8) (spill248 : BitVec 64),
      rem ≤ 254 → swap < 2 → MontProj51Valid ptP x0 → MontProj51Valid ptQ x1 →
      (post [] =
        |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep mulFnLive.allocas ab ∗
          matchGprList 0 [] (fun _ =>
            let res := montLadderLoopPure rem (leBytesToNat scalarBytes) (fe51ToFp u1)
              (if swap == 1 then x1 else x0) (if swap == 1 then x0 else x1)
            ptsTo outPtr .full (natToLeBytes 32 (fpMul res.1 (fpInv res.2))) ∗
            ptsTo uPtr dqU uBytes ∗ ptsTo scalarPtr dqSc scalarBytes))) →
      (ptsTo (ab 0 + 8#64) .full (fe51Bytes u1) ∗
       ptsTo (ab 0 + 48#64) .full (montProj51Bytes ptP) ∗
       ptsTo (ab 0 + 128#64) .full (montProj51Bytes ptQ) ∗
       ptsTo (ab 0 + 220#64) .full [swapByte] ∗
       mulTailFrame (ab 0) outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes 0#64 (BitVec.ofNat 64 rem) spill248) ⊢
        (mulBlockCtx pl onExit ab post).wpBlk 1
          [.int .w64 (BitVec.ofNat 64 swap), .int .w64 0#64, .int .w64 (ab 0 + 128#64), .int .w64 (ab 0 + 272#64)] := by
  intro rem; induction rem with
  | zero =>
    intro ptP ptQ x0 x1 swap swapByte spill248 _ hswap hP hQ hPost
    dsimp only [mulTailFrame]
    prog_enter; prog_steps_block
    exact Entails.trans (by dsimp only [mulTailFrame]; sep_cancel)
      (mul_b8_ok ab hab outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes u1 ptP ptQ x0 x1 swap
        hswap hP hQ hout_bnd swapByte 0#64 0#64 spill248 post (by simpa [montLadderLoopPure] using hPost))
  | succ rem' ih =>
    intro ptP ptQ x0 x1 swap swapByte spill248 hrem hswap hP hQ hPost
    have hsub1 : BitVec.ofNat 64 (rem' + 1) - 1#64 = BitVec.ofNat 64 rem' := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    have hshr3 : (BitVec.ofNat 64 rem' >>> 3) = BitVec.ofNat 64 (rem' / 8) := by
      apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]; omega
    have hule0 : (BitVec.ofNat 64 (rem' + 1)).ule 0#64 = false := by
      simp [BitVec.ule]; omega
    have hule257 : (257#64 : BitVec 64).ule (BitVec.ofNat 64 (rem' + 1)) = false := by
      simp [BitVec.ule]; omega
    dsimp only [mulTailFrame]
    prog_enter; prog_steps_block
    simp only [hule0, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    rw [hsub1]
    simp only [hule257, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    rw [hshr3]
    have hidx : rem' / 8 < scalarBytes.length := by omega
    have hsplit := ptsTo_split_at_idx scalarPtr dqSc scalarBytes (rem' / 8) hidx (by rw [hlenSc]; exact hsc_bnd)
    sep_rw [hsplit]
    prog_steps_block
    sep_rw [← hsplit]
    rw [shift32_lsr_and1_eq (scalarBytes[rem' / 8]'hidx) (by omega), bit_of_byte_eq_leBytesToNat hlenSc (by omega)]
    let curBit := (leBytesToNat scalarBytes / 2 ^ rem') % 2
    have hcur : curBit < 2 := Nat.mod_lt _ (by omega)
    let R_loop := mulTailFrame (ab 0) outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes 0#64 (BitVec.ofNat 64 rem') spill248
    refine Entails.trans (Q :=
      |==> (ptsTo (ab 0 + 8#64) .full (fe51Bytes u1) ∗
            ptsTo (ab 0 + 48#64) .full (montProj51Bytes ptP) ∗
            ptsTo (ab 0 + 128#64) .full (montProj51Bytes ptQ) ∗
            ptsToUninit (ab 0 + 220#64) 1 ∗ R_loop))
      (by
        dsimp only [R_loop, mulTailFrame, Val.encodeLE]
        have hu := bupd_ptsTo_uninit (ab 0 + 220#64) [swapByte] 1 rfl
        sep_apply hu; sep_cancel) ?_
    have hAbs : blockAbsorbsBupd mulFnLive 16 4 false = true := by decide +kernel
    refine Entails.trans (AtomSep.bupd_mono ?_)
      (ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (A := arm64V4Arch) hAbs)
    refine mul_b4_step ab hab u1 hu1 ptP ptQ x0 x1 swap curBit hswap hcur hP hQ R_loop post fun ptP' ptQ' hP' hQ' => ?_
    have hPost' := hPost.trans (by
      rw [montLadderLoopPure_step_swap rem' (leBytesToNat scalarBytes) (fe51ToFp u1) swap x0 x1 hswap])
    exact Entails.trans (by dsimp only [R_loop, mulTailFrame]; sep_cancel)
      (ih ptP' ptQ' _ _ curBit ((BitVec.ofNat 64 curBit).truncate 8) spill248 (by omega) hcur hP' hQ' hPost')

/-! ## 3. Top-Level `MontgomeryPoint::{mul, mul_clamped}` -/

theorem montgomery_mul_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr uPtr scalarPtr : BitVec 64) (dqU dqSc : Dfrac)
    (uBytes scalarBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom pl)
    (hbb_code : ctx ⊢ CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl)
    (hnth_code : ctx ⊢ CodeAtomLoaded rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom pl)
    (hro_one : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl)
    (hro_cst : ctx ⊢ RODataAtomLoaded cst16_off880Atom pl)
    (hven : ∀ off ∈ montgomeryMulCallOffsets,
      pl.veneerAt rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id off = none)
    (hsym_bb : pl.symAddr subtleBlackBoxU8Sym =
      pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id)
    (hdd_ok : ∀ pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1,
      AbiCallOk onExit (pl.symAddr montDiffAddAndDoubleSym) ctx
        (montDiffAddAndDoubleSpec pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1))
    (has_aff_ok : ∀ dst self dSelf pt,
      AbiCallOk onExit (pl.symAddr montProjectiveAsAffineSym) ctx
        (montProjectiveAsAffineSpec dst self dSelf pt)) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id)
      ctx (montgomeryMulSpec outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes) := by
  have hbb_ctx : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec := by
    rw [hsym_bb]; exact AbiCallOk.mono_ctx hbb_code (subtle_black_box_u8_atom_ok onExit pl)
  have hExtSound : Arm64ExtSound onExit ctx (mulExt pl) mulStackOf .sysv := by
    dsimp only [mulExt]
    refine arm64ExtSound_withCallFam_sret (nArgs := 1)
      (abiSpec := fun p => montProjectiveAsAffineSpec p.1 p.2.1 p.2.2.1 p.2.2.2)
      (arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 2) (nRets := 1)
        (abiSpec := fun p => scalarBitsLeRevNthSpec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2)
        (arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 3) (nRets := 0)
          (abiSpec := fun p => montDiffAddAndDoubleSpec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2)
          (arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 1) (nRets := 1)
            (abiSpec := subtleBlackBoxU8Spec)
            (arm64ExtSound_empty (mulSymAddr pl) c25519MontRefMul_ccTable mulStackOf)
            rfl (by change 16 ≤ 16; omega)
            (fun _ => Entails.refl _)
            (fun rb rb' => by
              dsimp only [subtleBlackBoxU8Spec, aapcs64GprVals, List.headD]
              exact Entails.refl _)
            hbb_ctx)
          rfl (fun _ => by change 1056 ≤ 1056; omega)
          (fun p rb => by
            rcases p with ⟨pPtr, qPtr, u1Ptr, dqU1, ptP, ptQ, P, Q, u1⟩
            dsimp only [mulDiffAddPre, montDiffAddAndDoubleSpec, aapcs64GprVals]
            apply sep_pure_elim; rintro ⟨hxs, hP, hQ, hu1, hp, hq, hu⟩
            injection hxs with hx0 hxs'; injection hxs' with hx1 hxs''; injection hxs'' with hx2
            exact sep_pure_intro_l ⟨hx0, hx1, hx2, hP, hQ, hu1, hp, hq, hu⟩)
          (fun _ _ _ => by dsimp only [mulDiffAddPost, montDiffAddAndDoubleSpec]; exact Entails.refl _)
          (fun p => by
            rcases p with ⟨pPtr, qPtr, u1Ptr, dqU1, ptP, ptQ, P, Q, u1⟩
            exact hdd_ok pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1))
        rfl (fun _ => by change 16 ≤ 16; omega)
        (fun p rb => by
          rcases p with ⟨iterPtr, scP, dq0, dqBs, sIdx, eIdx, n, bs⟩
          dsimp only [mulNthPre, scalarBitsLeRevNthSpec, aapcs64GprVals]
          apply sep_pure_elim; rintro ⟨hxs, h1, h2, h3, h4, h5, h6⟩
          injection hxs with hx0 hxs'; injection hxs' with hx1
          exact sep_pure_intro_l ⟨hx0, hx1, h1, h2, h3, h4, h5, h6⟩)
        (fun p _ rb' => by
          rcases p with ⟨iterPtr, scP, dq0, dqBs, sIdx, eIdx, n, bs⟩
          dsimp only [mulNthPost, scalarBitsLeRevNthSpec]
          apply sep_pure_elim; intro hr
          exact sep_pure_intro_l (show [rb'.x0] = _ by rw [hr]))
        (fun p => by
          rcases p with ⟨iterPtr, scP, dq0, dqBs, sIdx, eIdx, n, bs⟩
          exact AbiCallOk.mono_ctx hnth_code (scalar_bits_le_rev_nth_atom_ok onExit pl iterPtr scP dq0 dqBs sIdx eIdx n bs)))
      rfl (fun _ => by change 1312 ≤ 1312; omega)
      (fun p rb => by
        rcases p with ⟨dst, self, dSelf, pt⟩
        dsimp only [mulAsAffinePre, montProjectiveAsAffineSpec, aapcs64GprVals]
        apply sep_pure_elim; rintro ⟨hx8, hxs, hw, hd, hs⟩
        injection hxs with hx0
        exact sep_pure_intro_l ⟨hx8, hx0, hw, hd, hs⟩)
      (fun _ _ _ => by dsimp only [mulAsAffinePost, montProjectiveAsAffineSpec]; exact Entails.refl _)
      (fun p => by
        rcases p with ⟨dst, self, dSelf, pt⟩
        exact has_aff_ok dst self dSelf pt)
  have hVenLoaded : ctx ⊢ AtomLiveVeneersLoaded mulAtom mulHintsLive pl :=
    Entails.trans (by sep_cancel)
      (atomLiveVeneersLoaded_of_relocs fun r hr hk hl => hven r.offset (mul_live_relocs_mem r hr hk hl))
  have hLinked : Arm64ProgLinked onExit ctx mulProg (mulExt pl) mulStackOf .sysv :=
    (arm64ProgLinked_empty hExtSound).add rfl fun envCtx hSym _ _ hCalls => by
      refine arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
        onExit mulAtom pl ctx c25519MontRefMul_ccTable c25519MontRefMul_cc mulHintsLive mulFnLive
        envCtx 1312 (fun d => mulStackOf d.sym) rfl (fun _ h => h) mul_live_no_tls
        hcode hVenLoaded mul_live_atom_ok
        (fun d hd => by
          simp only [mulHintsLive, c25519MontRefMul_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide)
        (fun desc calleeCc sig spec hMem hLk hSig hCall => by
          simp only [mulHintsLive, c25519MontRefMul_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl | rfl | rfl
          · refine ⟨rfl, ?_⟩
            have h := hCalls 2 1 calleeCc sig spec hLk hSig hCall
            simpa only [mulExt, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.withCall_symAddr,
              Arm64EnvCtx.empty, mulSymAddr, LinkPlacement.resolveTarget_sym_zero, subtleBlackBoxU8Sym] using h
          · refine ⟨rfl, ?_⟩
            have h := hCalls 3 2 calleeCc sig spec hLk hSig hCall
            simpa only [mulExt, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.withCall_symAddr,
              Arm64EnvCtx.empty, mulSymAddr, LinkPlacement.resolveTarget_sym_zero, montDiffAddAndDoubleSym] using h
          · refine ⟨rfl, ?_⟩
            have h := hCalls 4 3 calleeCc sig spec hLk hSig hCall
            have hAddr :
                pl.resolveTarget (AtomSep.ObjLink.TargetRef.atom
                  Generated.Crypto.rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtomId 0) 0 =
                  (mulExt pl).symAddr 4 := by
              simp [mulExt]; rfl
            simpa only [hAddr] using h
          · refine ⟨rfl, ?_⟩
            have h := hCalls 5 4 calleeCc sig spec hLk hSig hCall
            simpa only [mulExt, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.withCall_symAddr,
              Arm64EnvCtx.empty, mulSymAddr, LinkPlacement.resolveTarget_sym_zero, montProjectiveAsAffineSym] using h
          · refine ⟨rfl, ?_⟩
            have h := hCalls 7 5 calleeCc sig spec hLk hSig hCall
            simpa only [mulExt, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.withCall_symAddr,
              Arm64EnvCtx.empty, mulSymAddr, LinkPlacement.resolveTarget_sym_zero] using h)
        (hDataRefs := fun desc hd => by
          simp only [mulHintsLive, c25519MontRefMul_hints, List.mem_singleton] at hd
          subst hd
          rw [hSym]; simp [mulExt]; rfl)
        (hSyms := fun desc hd => by
          simp only [mulHintsLive, c25519MontRefMul_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;> (rw [hSym]; simp [mulExt]; rfl))
  refine abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 2) hLinked rfl
    (by change 1680 ≤ 1680; omega)
    (fun sret xs =>
      ⌜sret = outPtr ∧ xs = [uPtr, scalarPtr] ∧ uBytes.length = 32 ∧ scalarBytes.length = 32 ∧
        outPtr.toNat + 32 ≤ 2 ^ 64 ∧ uPtr.toNat + 32 ≤ 2 ^ 64 ∧ scalarPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 32 ∗ ptsTo uPtr dqU uBytes ∗ ptsTo scalarPtr dqSc scalarBytes)
    (fun _ _ =>
      ptsTo outPtr .full (natToLeBytes 32 (x25519LadderPure (leBytesToNat scalarBytes) (decodeU255 uBytes))) ∗
      ptsTo uPtr dqU uBytes ∗ ptsTo scalarPtr dqSc scalarBytes)
    (fun rb => by
      dsimp only [montgomeryMulSpec]
      apply sep_pure_elim; rintro ⟨hx8, hx0, hx1, hlu, hlsc, ho, hu, hsc⟩
      exact sep_pure_intro_l ⟨hx8, show [rb.x0, rb.x1] = _ by rw [hx0, hx1], hlu, hlsc, ho, hu, hsc⟩)
    (fun _ _ => Entails.refl _)
    (fun sretPtr xs hLen => by
      rcases xs with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩
      · simp at hLen
      · simp at hLen
      · have hctx_ro : ctx ⊢
            ptsToU128 (pl.atomAddr roOneAtom.id) .discarded 1#128 ∗
            ptsToU128 (pl.atomAddr roOneAtom.id + 16#64) .discarded 0#128 ∗
            ptsToU128 (pl.atomAddr cst16_off880Atom.id) .discarded (256#64 ++ 0#64) := by
          have hro1 : ctx ⊢ ptsTo (pl.atomAddr roOneAtom.id) .discarded roOneAtom.bytes :=
            Entails.trans hro_one (AtomSep.ObjLink.roDataAtomLoaded_noRelocs (by decide +kernel) (by decide +kernel))
          have hro2 : ctx ⊢ ptsTo (pl.atomAddr cst16_off880Atom.id) .discarded cst16_off880Atom.bytes :=
            Entails.trans hro_cst (AtomSep.ObjLink.roDataAtomLoaded_noRelocs (by decide +kernel) (by decide +kernel))
          rw [ro_lanon0_bytes, ptsTo_append (by simp [Arm64.leBytes128, Arm64.leBytes64]),
              ptsTo_append (by simp [Arm64.leBytes128, Arm64.leBytes64])] at hro1
          simp only [Arm64.leBytes128, Arm64.leBytes64, List.length_append, List.length_cons, List.length_nil] at hro1
          rw [ro_cst880_bytes] at hro2
          rw [AtomSep.pers_dup ctx]
          refine Entails.trans (AtomSep.sepConj_mono hro1 hro2) ?_
          change ((ptsToU128 _ .discarded 1#128 ∗ ptsToU128 _ .discarded 0#128) ∗ _) ∗ ptsToU128 _ .discarded _ ⊢ _
          sep_cancel
        rw [AtomSep.sepConj_comm ctx, AtomSep.sepConj_assoc]
        apply sep_pure_elim; rintro ⟨rfl, hxs, hlenU, hlenSc, hout_bnd, hu_bnd, hsc_bnd⟩
        injection hxs with ha0 hxs'; injection hxs' with ha1; subst a0; subst a1
        refine Entails.trans (AtomSep.sepConj_mono (Entails.refl _) hctx_ro) ?_
        prog_inline; intro ab _
        prog_alloca_split (ab 0) into
          [8, 8, 8, 8, 8, 8, 16, 16, 8, 16, 16, 8, 16, 16, 8, 16, 16, 8, 12, 1, 3, 8, 16, 8, 16]
        rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc]
        apply sep_pure_elim; intro hab
        change (ab 0).toNat + 272 ≤ 2 ^ 64 at hab
        prog_enter; prog_steps_block
        simp only [MemW.bytes, ProofLib.Core.V5.val_decodeLE_w64_slice, evalCorePureOp, evalBinOp, Val.encodeLE]
        sep_rw [← ptsToU128_pair64_eq (ab 0 + 8#64) .full]
        prog_steps_block
        simp only [Val.encodeLE]
        sep_rw [← ptsToU128_pair64_eq (ab 0 + 24#64) .full]
        prog_steps_block
        dsimp only [Val.encodeLE, Val.as64, Val.as128]
        sep_rw [ptsToU128_pair64_eq (ab 0 + 232#64) .full 0#64 256#64]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        prog_enter; prog_steps_block
        dsimp only [Val.encodeLE, Val.as64, Val.as128]
        have h224 : ptsTo (ab 0 + 224#64) .full (Arm64.leBytes64 scalarPtr) = ptsToU64 (ab 0 + 224#64) .full scalarPtr := rfl
        sep_rw [h224]
        rw [show ab 0 + 232#64 = ab 0 + 224#64 + 8#64 by rw [BitVec.add_assoc]; rfl,
            show ab 0 + 240#64 = ab 0 + 224#64 + 16#64 by rw [BitVec.add_assoc]; rfl]
        prog_ext_call! (mulExt_nth pl (ab 0 + 224#64, scalarPtr, .full, dqSc, 0, 256, 1, scalarBytes)) => r0_nth
        · exact ⟨rfl, by omega, by omega, by omega, hlenSc, ab_slot_bnd hab (off := 224) (sz := 24), hsc_bnd⟩
        · rw [AtomSep.sepConj_assoc]
          apply sep_pure_elim; intro hr0_nth
          injection hr0_nth with hr0_nth; subst r0_nth
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          prog_steps_block
          let bit254 : Nat := (leBytesToNat scalarBytes / 2 ^ 254) % 2
          have hbit254 : bit254 < 2 := Nat.mod_lt _ (by omega)
          have hne2 : (((BitVec.truncate 32 (BitVec.ofNat 64 bit254) &&& 255#32) - 2#32) == 0#32) = false := by
            rcases (by omega : bit254 = 0 ∨ bit254 = 1) with h | h <;> rw [h] <;> decide
          have hbit_eq : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 bit254) &&& 255#32) = BitVec.ofNat 64 bit254 := by
            rcases (by omega : bit254 = 0 ∨ bit254 = 1) with h | h <;> rw [h] <;> decide
          change _ ⊢ if (((BitVec.truncate 32 (BitVec.ofNat 64 bit254) &&& 255#32) - 2#32) == 0#32) = true then _ else _
          simp only [hne2, Bool.false_eq_true, ↓reduceIte]
          prog_enter; prog_steps_block
          change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 4 [_, _, _, _, _, .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 bit254) &&& 255#32))]
          rw [hbit_eq]
          let u1 : Fe51 := fe51FromBytes uBytes
          let ptP0 : MontProj51 := ⟨fe51One, fe51Zero⟩
          let ptQ0 : MontProj51 := ⟨u1, fe51One⟩
          have hu1_t : Fe51Tight u1 := fe51FromBytes_tight uBytes
          have hu1_w : Fe51Wide u1 := hu1_t.toWide
          have hP0 : MontProj51Valid ptP0 (1, 0) :=
            ⟨⟨fe51One_tight, fe51Zero_tight⟩, by simp [ptP0, MontgomeryDefs.montProj51ToPure]⟩
          have hQ0 : MontProj51Valid ptQ0 (fe51ToFp u1, 1) :=
            ⟨⟨hu1_t, fe51One_tight⟩, by simp [ptQ0, MontgomeryDefs.montProj51ToPure]⟩
          have hu1_fp : fe51ToFp u1 = decodeU255 uBytes % p25519 := by
            unfold decodeU255
            rw [List.take_of_length_le (by omega)]
            exact fe51ToFp_fe51FromBytes hlenU
          let post : List Val → SepProp := fun rets =>
            |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep mulFnLive.allocas ab ∗
              matchGprList 0 rets fun _ =>
                ptsTo sretPtr .full (natToLeBytes 32 (x25519LadderPure (leBytesToNat scalarBytes) (decodeU255 uBytes))) ∗
                ptsTo uPtr dqU uBytes ∗ ptsTo scalarPtr dqSc scalarBytes)
          let R0 := mulTailFrame (ab 0) sretPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes 0#64 (BitVec.ofNat 64 254) 0#64
          have hpack_u1 :
              ptsToU128 (ab 0 + 8#64) .full (u1.l1 ++ u1.l0) ∗
              ptsToU128 (ab 0 + 24#64) .full (u1.l3 ++ u1.l2) ∗
              ptsToU64 (ab 0 + 40#64) .full u1.l4 = ptsTo (ab 0 + 8#64) .full (fe51Bytes u1) := by
            simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (fe51Bytes_ptsToU128_eq (ab 0 + 8#64) .full u1).symm
          have hpack_P0 :
              ptsToU128 (ab 0 + 48#64) .full 1#128 ∗ ptsToU128 (ab 0 + 64#64) .full 0#128 ∗ ptsToU64 (ab 0 + 80#64) .full 0#64 ∗
              ptsToU128 (ab 0 + 88#64) .full 0#128 ∗ ptsToU128 (ab 0 + 104#64) .full 0#128 ∗ ptsToU64 (ab 0 + 120#64) .full 0#64 =
              ptsTo (ab 0 + 48#64) .full (montProj51Bytes ptP0) := by
            rw [ptsTo_montProj51Bytes_split, fe51Bytes_ptsToU128_eq, fe51Bytes_ptsToU128_eq]
            simp only [ptP0, fe51One, fe51Zero, BitVec.add_assoc, BitVec.reduceAdd]
            have h1 : (0#64 ++ 1#64 : BitVec 128) = 1#128 := rfl
            have h0 : (0#64 ++ 0#64 : BitVec 128) = 0#128 := rfl
            rw [h1, h0]; sep_perm
          have hpack_Q0 :
              ptsToU128 (ab 0 + 128#64) .full (u1.l1 ++ u1.l0) ∗ ptsToU128 (ab 0 + 144#64) .full (u1.l3 ++ u1.l2) ∗ ptsToU64 (ab 0 + 160#64) .full u1.l4 ∗
              ptsToU128 (ab 0 + 168#64) .full 1#128 ∗ ptsToU128 (ab 0 + 184#64) .full 0#128 ∗ ptsToU64 (ab 0 + 200#64) .full 0#64 =
              ptsTo (ab 0 + 128#64) .full (montProj51Bytes ptQ0) := by
            rw [ptsTo_montProj51Bytes_split, fe51Bytes_ptsToU128_eq, fe51Bytes_ptsToU128_eq]
            simp only [ptQ0, fe51One, BitVec.add_assoc, BitVec.reduceAdd]
            have h1 : (0#64 ++ 1#64 : BitVec 128) = 1#128 := rfl
            have h0 : (0#64 ++ 0#64 : BitVec 128) = 0#128 := rfl
            rw [h1, h0]; sep_perm
          refine Entails.trans (Q :=
            ptsTo (ab 0 + 8#64) .full (fe51Bytes u1) ∗
            ptsTo (ab 0 + 48#64) .full (montProj51Bytes ptP0) ∗
            ptsTo (ab 0 + 128#64) .full (montProj51Bytes ptQ0) ∗
            ptsToUninit (ab 0 + 220#64) 1 ∗ R0)
            (by
              dsimp only [R0, mulTailFrame, Val.encodeLE, ptsToU128, ptsToU64]
              dsimp only [ptsToU128, ptsToU64] at hpack_u1 hpack_P0 hpack_Q0
              simp only [show ((1#64).toNat % W.w64.bits) = 1 from rfl,
                show ((6#64).toNat % W.w64.bits) = 6 from rfl,
                show ((3#64).toNat % W.w64.bits) = 3 from rfl,
                show (256 - (1 + 1)) = 254 from rfl]
              sep_rw [hpack_u1, hpack_P0, hpack_Q0]
              sep_cancel) ?_
          refine mul_b4_step ab hab u1 hu1_w ptP0 ptQ0 (1, 0) (fe51ToFp u1, 1) 0 bit254 (by omega) hbit254 hP0 hQ0 R0 post
            fun ptP1 ptQ1 hP1 hQ1 => ?_
          have hPost1 :
              post [] =
                |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep mulFnLive.allocas ab ∗
                  matchGprList 0 [] (fun _ =>
                    let res := montLadderLoopPure 254 (leBytesToNat scalarBytes) (fe51ToFp u1)
                      (if bit254 == 1 then (montDiffAddAndDoublePure (fe51ToFp u1)
                          (if 0 == bit254 then (1, 0) else (fe51ToFp u1, 1))
                          (if 0 == bit254 then (fe51ToFp u1, 1) else (1, 0))).2
                        else (montDiffAddAndDoublePure (fe51ToFp u1)
                          (if 0 == bit254 then (1, 0) else (fe51ToFp u1, 1))
                          (if 0 == bit254 then (fe51ToFp u1, 1) else (1, 0))).1)
                      (if bit254 == 1 then (montDiffAddAndDoublePure (fe51ToFp u1)
                          (if 0 == bit254 then (1, 0) else (fe51ToFp u1, 1))
                          (if 0 == bit254 then (fe51ToFp u1, 1) else (1, 0))).1
                        else (montDiffAddAndDoublePure (fe51ToFp u1)
                          (if 0 == bit254 then (1, 0) else (fe51ToFp u1, 1))
                          (if 0 == bit254 then (fe51ToFp u1, 1) else (1, 0))).2)
                    ptsTo sretPtr .full (natToLeBytes 32 (fpMul res.1 (fpInv res.2))) ∗
                    ptsTo uPtr dqU uBytes ∗ ptsTo scalarPtr dqSc scalarBytes)) := by
            dsimp only [post, x25519LadderPure]
            rw [← hu1_fp]
            have hstep := montLadderLoopPure_step_swap 254 (leBytesToNat scalarBytes) (fe51ToFp u1) 0 (1, 0) (fe51ToFp u1, 1) (by omega)
            simp only [show ((0 == 1) = false) from rfl, Bool.false_eq_true, ↓reduceIte] at hstep
            rw [show (255 : Nat) = 254 + 1 from rfl, hstep]
          exact mul_b1_loop ab hab sretPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes u1 hu1_w hlenSc hout_bnd hsc_bnd post
            254 ptP1 ptQ1 _ _ bit254 ((BitVec.ofNat 64 bit254).truncate 8) 0#64 (by omega) hbit254 hP1 hQ1 hPost1
      · simp at hLen)

/-! ## 4. `MontgomeryPoint::mul_clamped` (`montgomery_mul_clamped_atom_ok`) -/

private theorem ptsTo_ends32 (p : BitVec 64) (dq : Dfrac) (b0 b31 : BitVec 8) {mid : List (BitVec 8)}
    (hmid : mid.length = 30) :
    ptsTo p dq ([b0] ++ mid ++ [b31]) =
      (ptsTo p dq [b0] ∗ ptsTo (p + 1#64) dq mid ∗ ptsTo (p + 31#64) dq [b31]) := by
  rw [List.append_assoc, ptsTo_append (by simp [hmid]), ptsTo_append (by simp [hmid])]
  simp only [List.length_singleton, hmid, BitVec.add_assoc]; rfl

private theorem len32_ends {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    bs = [bs.getD 0 0#8] ++ (bs.drop 1).take 30 ++ [bs.getD 31 0#8] := by
  apply List.ext_getElem (by simp [hlen]); intro i hi _
  simp only [List.append_assoc, List.getElem_append, List.length_singleton, List.length_take, List.length_drop, hlen]
  by_cases h0 : i = 0
  · subst h0; simp [List.getD_eq_getElem?_getD, hlen]
  · by_cases h31 : i = 31
    · subst h31; simp [List.getD_eq_getElem?_getD, hlen]
    · simp [show ¬(i < 1) by omega, show i - 1 < 30 by omega]; congr 1; omega

private theorem clamp_b0_eq (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 32 b &&& 248#32) = (b &&& 0xf8#8) := by
  bv_bits

private theorem clamp_b31_insertBits (b : BitVec 8) :
    BitVec.truncate 8 (bvInsertBits 0 6 64#32 (BitVec.zeroExtend 32 b)) =
      ((b &&& 0x7f#8) ||| 0x40#8) := by
  unfold bvInsertBits; bv_bits

private theorem clamped_relocs_eq :
    ∀ r ∈ rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x34 := by
  decide +kernel

private def clampedSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr montgomeryMulSym
  | 1 => pl.atomAddr rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom.id
  | _ => 0#64

private def clampedStackOf : SymId → Nat
  | 0 => 1680
  | 1 => 1728
  | _ => 0

private def clampedMulPre (outPtr uPtr : BitVec 64) (dqU : Dfrac) (uBytes clampedSc : List (BitVec 8))
    (scP : BitVec 64) : BitVec 64 → List (BitVec 64) → SepProp :=
  fun sret args =>
    ⌜sret = outPtr ∧ args = [uPtr, scP] ∧ uBytes.length = 32 ∧ clampedSc.length = 32 ∧
      outPtr.toNat + 32 ≤ 2 ^ 64 ∧ uPtr.toNat + 32 ≤ 2 ^ 64 ∧ scP.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 32 ∗ ptsTo uPtr dqU uBytes ∗ ptsTo scP .full clampedSc

private def clampedMulPost (outPtr uPtr : BitVec 64) (dqU : Dfrac) (uBytes clampedSc : List (BitVec 8))
    (scP : BitVec 64) : BitVec 64 → List (BitVec 64) → SepProp :=
  fun _ _ =>
    ptsTo outPtr .full (natToLeBytes 32 (x25519LadderPure (leBytesToNat clampedSc) (decodeU255 uBytes))) ∗
    ptsTo uPtr dqU uBytes ∗ ptsTo scP .full clampedSc

theorem montgomery_mul_clamped_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr uPtr scalarPtr : BitVec 64) (dqU : Dfrac)
    (uBytes scalarBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom pl)
    (hven : pl.veneerAt rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom.id 0x34 = none)
    (hmul_ok : ∀ dst uP scP dU dSc uBs scBs,
      AbiCallOk onExit (pl.symAddr montgomeryMulSym) ctx
        (montgomeryMulSpec dst uP scP dU dSc uBs scBs)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom.id)
      ctx (montgomeryMulClampedSpec outPtr uPtr scalarPtr dqU uBytes scalarBytes) := by
  let clampedSc := clampScalarBytes scalarBytes
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty (clampedSymAddr pl) c25519MontMulClamped_ccTable).withCallFam 0 1
      (fun scP : BitVec 64 =>
        mkV4SretSpec 1 2
          (clampedMulPre outPtr uPtr dqU uBytes clampedSc scP)
          (clampedMulPost outPtr uPtr dqU uBytes clampedSc scP))
  have hExtSound : Arm64ExtSound onExit ctx ext clampedStackOf .sysv :=
    arm64ExtSound_withCallFam_sret (nArgs := 2)
      (arm64ExtSound_empty (clampedSymAddr pl) c25519MontMulClamped_ccTable clampedStackOf)
      rfl
      (fun _ => by change 1680 ≤ 1680; omega)
      (fun scP rb => by
        dsimp only [clampedMulPre, montgomeryMulSpec, aapcs64GprVals]
        apply sep_pure_elim; rintro ⟨hx8, hxs, hlu, hlsc, ho, hu, hsc⟩
        injection hxs with hx0 hxs'; injection hxs' with hx1
        exact sep_pure_intro_l ⟨hx8, hx0, hx1, hlu, hlsc, ho, hu, hsc⟩)
      (fun scP _ _ => by dsimp only [clampedMulPost, montgomeryMulSpec]; exact Entails.refl _)
      (fun scP => hmul_ok outPtr uPtr scP dqU .full uBytes clampedSc)
  have hVenLoaded : ctx ⊢ AtomVeneersLoaded rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom pl :=
    Entails.trans (by sep_cancel)
      (atomVeneersLoaded_of_relocs fun r hr hk => by rw [clamped_relocs_eq r hr hk]; exact hven)
  let P : MidProg :=
    MidProg.add MidProg.empty 1
      { fn := c25519MontMulClamped_l2, cc := 0,
        abPred := FrameChunksAbLayout c25519MontMulClamped_hints.frameSize c25519MontMulClamped_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx P ext clampedStackOf .sysv :=
    (arm64ProgLinked_empty hExtSound).add rfl fun envCtx _ _ _ hCalls => by
      refine c25519MontMulClamped_lowerSoundWith onExit pl ctx envCtx 1680 (fun _ => 1680)
        hcode hVenLoaded (fun _ _ => Nat.le_refl _) fun desc calleeCc sig spec hMem hLk hSig hCall => ?_
      simp only [c25519MontMulClamped_hints, List.mem_singleton] at hMem
      subst hMem
      refine ⟨rfl, ?_⟩
      have hCall' := hCalls 0 1 calleeCc sig spec hLk hSig hCall
      dsimp only [ext] at hCall'
      simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, clampedSymAddr,
        LinkPlacement.resolveTarget_sym_zero, montgomeryMulSym] using hCall'
  refine abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 2) hLinked rfl
    (by change 1728 ≤ 1728; omega)
    (fun sret xs =>
      ⌜sret = outPtr ∧ xs = [uPtr, scalarPtr] ∧ uBytes.length = 32 ∧ scalarBytes.length = 32 ∧
        outPtr.toNat + 32 ≤ 2 ^ 64 ∧ uPtr.toNat + 32 ≤ 2 ^ 64 ∧ scalarPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 32 ∗ ptsTo uPtr dqU uBytes ∗ ptsTo scalarPtr .full scalarBytes)
    (fun _ _ =>
      ptsTo outPtr .full (x25519Pure scalarBytes uBytes) ∗
      ptsTo uPtr dqU uBytes ∗ ptsTo scalarPtr .full clampedSc)
    (fun rb => by
      dsimp only [montgomeryMulClampedSpec]
      apply sep_pure_elim; rintro ⟨hx8, hx0, hx1, hlu, hlsc, ho, hu, hsc⟩
      exact sep_pure_intro_l ⟨hx8, show [rb.x0, rb.x1] = _ by rw [hx0, hx1], hlu, hlsc, ho, hu, hsc⟩)
    (fun _ _ => by dsimp only [montgomeryMulClampedSpec, clampedSc]; exact Entails.refl _)
    (fun sretPtr xs hLen => by
      match xs with
      | [a0, a1] =>
        refine Entails.trans sep_drop_l ?_
        apply sep_pure_elim; rintro ⟨rfl, hEq, hlenU, hlenSc, hout_bnd, hu_bnd, hsc_bnd⟩
        injection hEq with ha0 hEq'; injection hEq' with ha1; subst a0; subst a1
        prog_inline; intro ab _
        have hmid : ((scalarBytes.drop 1).take 30).length = 30 := by simp [hlenSc]
        have hcl_len : clampedSc.length = 32 := clampScalarBytes_len32 hlenSc
        have hsc_split : ptsTo scalarPtr .full scalarBytes =
            (ptsTo scalarPtr .full [scalarBytes.getD 0 0#8] ∗
             ptsTo (scalarPtr + 1#64) .full ((scalarBytes.drop 1).take 30) ∗
             ptsTo (scalarPtr + 31#64) .full [scalarBytes.getD 31 0#8]) := by
          conv => lhs; rw [len32_ends hlenSc]
          exact ptsTo_ends32 scalarPtr .full _ _ hmid
        rw [hsc_split]
        prog_alloca_split (ab 0) into [16, 16]
        prog_enter; prog_steps_block
        rw [clamp_b0_eq, clamp_b31_insertBits]
        have hsc_u128 :
            (ptsTo scalarPtr .full [(scalarBytes.getD 0 0#8) &&& 0xf8#8] ∗
             ptsTo (scalarPtr + 1#64) .full ((scalarBytes.drop 1).take 30) ∗
             ptsTo (scalarPtr + 31#64) .full [((scalarBytes.getD 31 0#8) &&& 0x7f#8) ||| 0x40#8]) =
            (ptsToU128 scalarPtr .full (Arm64.word128OfBytesLE clampedSc 0) ∗
             ptsToU128 (scalarPtr + 16#64) .full (Arm64.word128OfBytesLE clampedSc 16)) := by
          rw [← ptsTo_ends32 scalarPtr .full _ _ hmid]
          change ptsTo scalarPtr .full clampedSc = _
          exact ptsTo_32_split_u128 scalarPtr .full hcl_len
        refine Entails.trans (Q :=
          ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
          ptsToU128 scalarPtr .full (Arm64.word128OfBytesLE clampedSc 0) ∗
          ptsToU128 (scalarPtr + 16#64) .full (Arm64.word128OfBytesLE clampedSc 16) ∗
          ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
          ptsToUninit sretPtr 32 ∗ ptsTo uPtr dqU uBytes)
          (by
            change (ptsTo (scalarPtr + 31#64) .full [_] ∗ ptsTo scalarPtr .full [_] ∗ _) ⊢ _
            sep_rw [hsc_u128]; sep_cancel) ?_
        apply sep_pure_elim; intro hab_bnd
        prog_steps_block
        have hab_clamped :
            (ptsTo (ab 0) .full (Val.encodeLE .w128 (Val.v128 (Arm64.word128OfBytesLE clampedSc 0))) ∗
             ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (Val.v128 (Arm64.word128OfBytesLE clampedSc 16)))) =
            ptsTo (ab 0) .full clampedSc := by
          change (ptsToU128 (ab 0) .full _ ∗ ptsToU128 (ab 0 + 16#64) .full _) = _
          exact (ptsTo_32_split_u128 (ab 0) .full hcl_len).symm
        refine Entails.trans (Q :=
          ptsToUninit sretPtr 32 ∗ ptsTo uPtr dqU uBytes ∗
          ptsTo (ab 0) .full clampedSc ∗ ptsTo scalarPtr .full clampedSc)
          (by
            sep_rw [hab_clamped, (ptsTo_32_split_u128 scalarPtr .full hcl_len).symm]
            sep_cancel) ?_
        prog_ext_call! (Arm64EnvCtx.withCallFam_self _ 0 1 _ (ab 0)) => _
        prog_steps_block
        have hxp : natToLeBytes 32 (x25519LadderPure (leBytesToNat clampedSc) (decodeU255 uBytes)) =
            x25519Pure scalarBytes uBytes := by
          unfold x25519Pure clampScalar; rw [List.take_of_length_le (by omega)]
        rw [hxp]
        refine Entails.trans (sep_pure_intro_l hab_bnd) ?_
        prog_alloca_reclaim; dsimp only [matchGprList]; sep_cancel
      | [] | [_] | _ :: _ :: _ :: _ => simp at hLen)

end LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryLadder
