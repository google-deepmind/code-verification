/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.MuslRust.Proofs.Scan.ScanIntPure
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Generated.IntscanDecomp

import ProofLib.Arm64.Sep.Tactics

/-!
# Shared ProofLib V5 Tier-0 (`MidProg`) Helpers for Musl `__intscan`

Private helper module imported by `VerifiedLibraries.MuslRust.Proofs.Scan.ScanInt` so that
`ProofLib.Arm64.V5` and `IntscanDecomp` stay out of downstream callers' public `.olean` cones.

Provides:
1. Shared `MidProg`, `Arm64EnvCtx`, `MidBlockCtx`, and `intscanState` / `intscanRodata` bundles.
2. Pure bitvector, lookup-table, and overflow-arithmetic lemmas.
3. Tier-0 `MidProg` WP proofs for the shared exit/clamping (`B92..B106`), overflow-drain (`B83`),
   base-10 (`B38`, `B43`), power-of-2 (`B50`, `B53`, `B59`), and general-base (`B67`, `B73`) loops.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.ScanIntV5

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.MuslRust.Generated.IntscanDecomp


/-! ## 1. Shared V5 `MidProg` & `Arm64EnvCtx` Definitions -/

/-- Symbol-address table for `intscan_l2`:
    `0 ↦ ___errno_location`, `1 ↦ tableAtomId`, `2 ↦ __shlim`,
    `3 ↦ intscan_rodata_s4AtomId`, `_ ↦ intscanAtom.id`. -/
@[expose] public def intscanSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "___errno_location"
  | 1 => pl.atomAddr tableAtomId
  | 2 => pl.symAddr "__shlim"
  | 3 => pl.atomAddr intscan_rodata_s4AtomId
  | _ => pl.atomAddr intscanAtom.id

/-- V4/V5 external-call spec for `___errno_location()` returning `tp - 0xa4#64`. -/
@[expose] public def errnoV4Spec (tp : BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec 1 0 1
    (fun _ => tpidrOwn .discarded tp)
    (fun _ rs =>
      match rs with
      | [r0] => ⌜r0 = tp - 0xa4#64⌝ ∗ tpidrOwn .discarded tp
      | _ => ⌜False⌝)

/-- V4/V5 external-call spec for `__shlim(f, 0)` existential over the current unread offset `idx`. -/
@[expose] public def shlimV4Spec (f rpos shend shlim : BitVec 64)
    (dqShend dqShlim : Dfrac) (PSh QSh : SepProp) : V4CallSpec SepProp :=
  mkV4GprSpec 2 2 0
    (fun xs =>
      match xs with
      | [a0, a1] =>
        ⌜a0 = f ∧ a1 = 0#64⌝ ∗
        (∃ₛ idx : Nat, ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx))) ∗
        ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
        ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh
      | _ => ⌜False⌝)
    (fun _ _ => QSh)

/-- External environment context for `intscan_l2` with `___errno_location` and `__shlim`. -/
@[expose] public def intscanExt (pl : LinkPlacement) (tp f rpos shend shlim : BitVec 64)
    (dqShend dqShlim : Dfrac) (PSh QSh : SepProp) : arm64V4Arch.EnvCtx :=
  ((Arm64EnvCtx.empty (intscanSymAddr pl) intscan_ccTable).withCall 0 1 (errnoV4Spec tp)).withCall 2 2
    (shlimV4Spec f rpos shend shlim dqShend dqShlim PSh QSh)

/-- Single-function `MidProg` holding `intscan_l2` at `sym := 4`, `cc := 0`. -/
@[expose] public def intscanProg : MidProg :=
  MidProg.add MidProg.empty 4 { fn := intscan_l2, cc := 0 }

/-- GPR-list postcondition body for `__intscan` matching `intscanSpec.post`. -/
@[expose] public def intscanPostBody (f rpos shend shlim : BitVec 64)
    (dqBuf dqShend dqShlim : Dfrac) (bs : List (BitVec 8))
    (tp : BitVec 64) (oldErrno : BitVec 32) (PSh QSh : SepProp)
    (res : IntscanResult) (rs : List (BitVec 64)) : SepProp :=
  match rs with
  | [r0] =>
    ⌜r0 = res.retVal⌝ ∗
    (if res.didResetShlim then QSh
     else ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 res.consumed)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh) ∗
    ptsTo rpos dqBuf bs ∗
    tpidrOwn .discarded tp ∗
    ptsTo (tp - 0xa4#64) .full (leBytes32 (res.errnoOpt.getD oldErrno))
  | _ => ⌜False⌝

/-- Shared `CallCfg` typed directly as `arm64V4Arch.CallCfg` for `implicit`-transparency `rw`. -/
@[expose] public def intscanCfg : arm64V4Arch.CallCfg := ({ tlsBase := 0#64 } : Arm64CallCfg)

/-- Shared `MidBlockCtx` for `intscan_l2` blocks. -/
@[expose] public def intscanBlkCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (tp f rpos shend shlim : BitVec 64) (dqBuf dqShend dqShlim : Dfrac)
    (bs : List (BitVec 8)) (oldErrno : BitVec 32) (PSh QSh : SepProp)
    (res : IntscanResult) (ab : AllocaId → BitVec 64) : MidBlockCtx arm64V4Arch .erased where
  prog := intscanProg
  ext := intscanExt pl tp f rpos shend shlim dqShend dqShlim PSh QSh
  cfg := intscanCfg
  onExit := fun o _ => onExit o
  fn := intscan_l2
  ab := ab
  post := fun rets =>
    matchGprList 1 rets
      (intscanPostBody f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh QSh res)

/-- Persistent `.rodata` slices for `tableAtom` (257B) and `intscan_rodata_s4Atom` (9B). -/
@[expose] public def scanRodataPts (pl : LinkPlacement) : SepProp :=
  ptsTo (pl.atomAddr tableAtomId) .discarded tableAtom.bytes ∗
  ptsTo (pl.atomAddr intscan_rodata_s4AtomId) .discarded intscan_rodata_s4Atom.bytes

public instance instSepPersistentScanRodataPts (pl : LinkPlacement) :
    SepPersistent (scanRodataPts pl) := by
  unfold scanRodataPts; infer_instance

/-- Active memory state during `__intscan` execution at unread offset `pos` and errno `curErrno`. -/
@[expose] public def scanState (pl : LinkPlacement) (f rpos shend shlim : BitVec 64)
    (dqBuf dqShend dqShlim : Dfrac) (bs : List (BitVec 8))
    (tp : BitVec 64) (curErrno : BitVec 32) (PSh : SepProp) (pos : Nat) : SepProp :=
  ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 pos)) ∗
  ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
  ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
  ptsTo rpos dqBuf bs ∗
  tpidrOwn .discarded tp ∗
  ptsTo (tp - 0xa4#64) .full (leBytes32 curErrno) ∗
  PSh ∗
  scanRodataPts pl

/-! ## 2. Pure Arithmetic & Rodata Table Lemmas -/

theorem tableAtom_ro_meta :
    tableAtom.relocs = [] ∧ tableAtom.bytes.length = tableAtom.size ∧ tableAtom.size = 257 := by
  decide +kernel

theorem shiftAtom_ro_meta :
    intscan_rodata_s4Atom.relocs = [] ∧
    intscan_rodata_s4Atom.bytes.length = intscan_rodata_s4Atom.size ∧
    intscan_rodata_s4Atom.size = 9 := by
  decide +kernel

public theorem tableAtom_bytes_len : tableAtom.bytes.length = 257 := tableAtom_ro_meta.2.1.trans tableAtom_ro_meta.2.2

theorem shiftAtom_bytes_len : intscan_rodata_s4Atom.bytes.length = 9 :=
  shiftAtom_ro_meta.2.1.trans shiftAtom_ro_meta.2.2

public theorem tableAtom_getElem (b : BitVec 8) :
    tableAtom.bytes[b.toNat + 1]'(by rw [tableAtom_bytes_len]; omega) =
      BitVec.ofNat 8 (intscanDigitVal b) := by
  revert b; decide +kernel

theorem shiftAtom_getElem (base : Nat)
    (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32) :
    intscan_rodata_s4Atom.bytes[((0x17 * base) >>> 5) &&& 7]'(by
      rw [shiftAtom_bytes_len]
      rcases hPow with rfl | rfl | rfl | rfl | rfl <;> decide) =
      BitVec.ofNat 8 (intscanPow2Shift base) := by
  rcases hPow with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

public theorem rodata_to_scanRodataPts (pl : LinkPlacement) :
    (RODataAtomLoaded tableAtom pl ∗ RODataAtomLoaded intscan_rodata_s4Atom pl) ⊢
      scanRodataPts pl := by
  have ⟨hrel1, hlen1, _⟩ := tableAtom_ro_meta
  have ⟨hrel2, hlen2, _⟩ := shiftAtom_ro_meta
  unfold scanRodataPts
  exact sepConj_mono (roDataAtomLoaded_noRelocs hrel1 hlen1) (roDataAtomLoaded_noRelocs hrel2 hlen2)

theorem page_add_lo12 (a : BitVec 64) :
    (a &&& 18446744073709547520#64) + (a &&& 4095#64) = a :=
  AtomSep.Pure.pageOf_add_lo12Of a

public theorem mem_zero_drop_lt (bs : List (BitVec 8)) (i : Nat)
    (hZero : 0#8 ∈ bs.drop i) : i < bs.length := by
  by_cases h : i < bs.length
  · exact h
  · rw [List.drop_eq_nil_of_le (by omega)] at hZero; cases hZero

public theorem mem_zero_drop_succ (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length)
    (hNe : bs[i] ≠ 0#8) (hZero : 0#8 ∈ bs.drop i) : 0#8 ∈ bs.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons hi] at hZero
  rcases List.mem_cons.mp hZero with h0 | hmem
  · exact absurd h0.symm hNe
  · exact hmem

theorem intscanAccum_ovf_step (base acc : Nat) (b : BitVec 8) (rest : List (BitVec 8))
    (hDig : intscanDigitVal b < base) (hOvf : ¬ acc * base + intscanDigitVal b < 2 ^ 64) :
    intscanAccum base acc false (b :: rest) = intscanAccum base acc true (b :: rest) := by
  simp only [intscanAccum, hDig, ↓reduceIte, Bool.not_false, true_and, hOvf,
    Bool.not_true, Bool.false_eq_true, false_and]

theorem intscanAccum_true_ovf (base acc : Nat) (bs : List (BitVec 8)) :
    (intscanAccum base acc true bs).2.1 = true :=
  intscanAccum_ovf_true base acc bs

theorem intscanFinish_ovf_eq (val : Nat) (neg : Bool) (lim : BitVec 64) (oldErrno : BitVec 32) :
    let neg' := if lim.getLsbD 0 then false else neg
    let fin' := intscanFinish lim.toNat false neg' lim
    let finOvf := intscanFinish val true neg lim
    fin'.1 = finOvf.1 ∧ fin'.2.getD 34#32 = finOvf.2.getD oldErrno := by
  dsimp only [intscanFinish]
  have hOf : BitVec.ofNat 64 lim.toNat = lim := by bv_omega
  have hNlt : ¬ (lim < lim) := BitVec.lt_irrefl lim
  cases lim.getLsbD 0
  · cases neg <;> simp [hOf, hNlt]
  · simp [hOf, hNlt]

theorem eor_sub_neg_mask (neg : Bool) (v : BitVec 64) :
    let mask : BitVec 64 := if neg then 0xffffffffffffffff#64 else 0#64
    (mask ^^^ v) - mask = if neg then -v else v := by
  cases neg
  · simp
  · simp only [↓reduceIte]
    have h1 : (0xffffffffffffffff#64 : BitVec 64) ^^^ v = ~~~v := by
      have hall : (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 := rfl
      rw [hall, BitVec.allOnes_xor]
    have h2 : ~~~v - 0xffffffffffffffff#64 = ~~~v + 1#64 := by bv_omega
    rw [h1, h2]
    exact (BitVec.neg_eq_not_add v).symm

theorem negMask_sext (neg : Bool) :
    (((if neg then (0xffffffff#64 : BitVec 64) else 0#64) <<< 32).sshiftRight 32) =
      if neg then 0xffffffffffffffff#64 else 0#64 := by
  cases neg <;> decide

theorem signExtend64_zeroExtend32_u8 (b : BitVec 8) :
    BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b)) = BitVec.ofNat 64 b.toNat := by
  revert b; decide

theorem base10_digit_le_iff (b : BitVec 8) :
    (BitVec.zeroExtend 32 b - 0x30#32 ≤ 9#32) ↔ intscanDigitVal b < 10 := by
  revert b; decide +kernel

theorem base10_digit_val_eq (b : BitVec 8) (h : intscanDigitVal b < 10) :
    (BitVec.zeroExtend 32 b - 0x30#32).toNat = intscanDigitVal b := by
  revert b h; decide +kernel

theorem shlim_msb_test (shlim : BitVec 64) (h : shlim.msb = false) :
    (shlim &&& 9223372036854775808#64 == 0#64) = true := by
  rw [beq_iff_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases h63 : i = 63
  · subst h63
    have hmsb : shlim.getLsbD 63 = false := by simpa [BitVec.msb_eq_getLsbD_last] using h
    rw [hmsb]; decide
  · have hmask : (9223372036854775808#64 : BitVec 64).getLsbD i = false := by
      have : ∀ j : Fin 64, j.val ≠ 63 → (9223372036854775808#64 : BitVec 64).getLsbD j.val = false := by
        decide
      exact this ⟨i, hi⟩ h63
    rw [hmask]; simp

public theorem shlim_msb_ne_zero_false (shlim : BitVec 64) (h : shlim.msb = false) :
    ((shlim &&& 9223372036854775808#64) != 0#64) = false := by
  simp [bne, shlim_msb_test shlim h]

theorem lim_lsb0_test (lim : BitVec 64) :
    ((lim &&& 1#64) != 0#64) = lim.getLsbD 0 := by
  cases h : lim.getLsbD 0
  · have h0 : lim &&& 1#64 = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      cases i with
      | zero => rw [h]; simp
      | succ k =>
        have hm : (1#64 : BitVec 64).getLsbD (k + 1) = false := by
          have : ∀ j : Fin 64, j.val ≠ 0 → (1#64 : BitVec 64).getLsbD j.val = false := by decide
          exact this ⟨k + 1, hi⟩ (Nat.succ_ne_zero k)
        rw [hm]; simp
    simp [h0]
  · have h1 : lim &&& 1#64 ≠ 0#64 := by
      intro heq
      have := congrArg (fun x => x.getLsbD 0) heq
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, h] at this
      exact absurd this (by decide)
    simp [bne, beq_eq_false_iff_ne.mpr h1]

theorem bic_neg_lim_lsb0 (neg : Bool) (lim : BitVec 64) :
    let negW : BitVec 64 := if neg then 0xffffffff#64 else 0#64
    ((((BitVec.zeroExtend 64 (BitVec.truncate 32 negW + 1#32)) &&& ~~~lim) &&& 1#64) != 0#64) =
      (!neg && !lim.getLsbD 0) := by
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
    have h1 : BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 : BitVec 64) + 1#32) = 1#64 := rfl
    rw [h1]
    cases h : lim.getLsbD 0
    · have hne : (1#64 &&& ~~~lim) &&& 1#64 ≠ 0#64 := by
        intro heq
        have := congrArg (fun x => x.getLsbD 0) heq
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, h] at this
        exact absurd this (by decide)
      simp [bne, beq_eq_false_iff_ne.mpr hne]
    · have h0 : (1#64 &&& ~~~lim) &&& 1#64 = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero]
        cases i with
        | zero => rw [h]; decide
        | succ k =>
          have hm : (1#64 : BitVec 64).getLsbD (k + 1) = false := by
            have : ∀ j : Fin 64, j.val ≠ 0 → (1#64 : BitVec 64).getLsbD j.val = false := by decide
            exact this ⟨k + 1, hi⟩ (Nat.succ_ne_zero k)
          rw [hm]; simp
      simp [h0]
  · simp only [↓reduceIte, Bool.not_true, Bool.false_and]
    have h0 : BitVec.zeroExtend 64 (BitVec.truncate 32 (0xffffffff#64 : BitVec 64) + 1#32) = 0#64 := rfl
    rw [h0]; simp

theorem nat_mul_pow2_or_eq_add (a d k : Nat) (hd : d < 2 ^ k) :
    (a * 2 ^ k) ||| d = a * 2 ^ k + d := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi : i < k
  · have h1 : (a * 2 ^ k).testBit i = false := by
      rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]; simp [Nat.not_le.mpr hi]
    have h2 : (a * 2 ^ k + d).testBit i = d.testBit i := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have hdiv : (a * 2 ^ k + d) / 2 ^ i = a * 2 ^ (k - i) + d / 2 ^ i := by
        rw [hpow, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), Nat.add_comm]
      rw [hdiv]
      obtain ⟨m, hm⟩ : 2 ∣ 2 ^ (k - i) := by
        rw [show k - i = (k - i - 1) + 1 by omega, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
      have hmod : (1 &&& (a * 2 ^ (k - i) + d / 2 ^ i)) = (1 &&& (d / 2 ^ i)) := by
        rw [hm, ← Nat.mul_assoc]
        simp only [Nat.one_and_eq_mod_two]
        rw [show a * 2 * m = 2 * (a * m) by rw [Nat.mul_comm a 2, Nat.mul_assoc]]; omega
      rw [hmod]
    rw [h1, Bool.false_or, h2]
  · have hge : k ≤ i := Nat.le_of_not_lt hi
    have h1 : d.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hd (Nat.pow_le_pow_right (by omega) hge))
    have h2 : (a * 2 ^ k).testBit i = (a * 2 ^ k + d).testBit i := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
      have hdiv1 : (a * 2 ^ k + d) / 2 ^ i = (a * 2 ^ k + d) / 2 ^ k / 2 ^ (i - k) := by
        rw [hpow, Nat.div_div_eq_div_mul]
      have hdiv2 : (a * 2 ^ k) / 2 ^ i = a / 2 ^ (i - k) := by
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.pow_pos (by omega : 0 < 2))]
      have hdiv3 : (a * 2 ^ k + d) / 2 ^ k = a := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega : 0 < 2)), Nat.div_eq_of_lt hd, Nat.zero_add]
      rw [hdiv1, hdiv2, hdiv3]
    rw [h1, Bool.or_false, h2]

theorem pow2_orr_eq_mul_add_32 (base acc d : Nat)
    (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32)
    (hd : d < base) (hacc : acc ≤ 0x7ffffff) :
    BitVec.zeroExtend 64
      (((BitVec.ofNat 32 acc) <<< (intscanPow2Shift base)) ||| BitVec.ofNat 32 d) =
      BitVec.ofNat 64 (acc * base + d) := by
  have h1 := nat_mul_pow2_or_eq_add acc d (intscanPow2Shift base)
    (by rw [pow2_two_pow_shift base hPow]; exact hd)
  rcases hPow with rfl | rfl | rfl | rfl | rfl <;> (
    apply BitVec.eq_of_toNat_eq
    simp only [intscanPow2Shift, BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq] at h1 ⊢
    rw [Nat.mod_eq_of_lt (by omega : acc < 2 ^ 32), Nat.mod_eq_of_lt (by omega : d < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : acc * _ < 2 ^ 32), h1, Nat.mod_eq_of_lt (by omega)])

theorem pow2_orr_eq_mul_add_64 (base acc d : Nat)
    (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32)
    (hd : d < base)
    (hacc : acc ≤ ((0xffffffffffffffff#64 : BitVec 64) >>> intscanPow2Shift base).toNat) :
    (BitVec.ofNat 64 d ||| ((BitVec.ofNat 64 acc) <<< intscanPow2Shift base)) =
      BitVec.ofNat 64 (acc * base + d) ∧ acc * base + d < 2 ^ 64 := by
  have hlt64 : acc * base + d < 2 ^ 64 := by
    rcases hPow with rfl | rfl | rfl | rfl | rfl <;> (dsimp only [intscanPow2Shift] at hacc; bv_omega)
  refine ⟨?_, hlt64⟩
  have h1 := nat_mul_pow2_or_eq_add acc d (intscanPow2Shift base)
    (by rw [pow2_two_pow_shift base hPow]; exact hd)
  rcases hPow with rfl | rfl | rfl | rfl | rfl <;> (
    apply BitVec.eq_of_toNat_eq
    simp only [intscanPow2Shift, BitVec.toNat_or, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq] at h1 ⊢
    rw [Nat.mod_eq_of_lt (by omega : acc < 2 ^ 64), Nat.mod_eq_of_lt (by omega : d < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : acc * _ < 2 ^ 64), Nat.mod_eq_of_lt hlt64, Nat.or_comm]
    exact h1)

theorem pow2_ovf_of_gt (base acc d : Nat)
    (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32)
    (hacc : ((0xffffffffffffffff#64 : BitVec 64) >>> intscanPow2Shift base).toNat < acc) :
    ¬ acc * base + d < 2 ^ 64 := by
  rcases hPow with rfl | rfl | rfl | rfl | rfl <;> (dsimp only [intscanPow2Shift] at hacc; bv_omega)

/-! ## 3. Shared Exit, Clamping (`B96`, `B93`, `B92`), & Overflow-Drain (`B83`) Proofs -/

public theorem val_encodeLE_w64 (x : BitVec 64) : Val.encodeLE .w64 (.int .w64 x) = leBytes64 x := rfl

public theorem val_encodeLE_w32 (x : BitVec 32) : Val.encodeLE .w32 (.int .w32 x) = leBytes32 x := rfl

/-- Return epilogue at `B96` (`+05a4`): returns `retVal` with `didResetShlim = false`. -/
public theorem wp_ret_96_normal {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tp f rpos shend shlim : BitVec 64} {dqBuf dqShend dqShlim : Dfrac}
    {bs : List (BitVec 8)} {oldErrno curErrno : BitVec 32} {PSh QSh : SepProp}
    {res : IntscanResult} {ab : AllocaId → BitVec 64} {pos : Nat} {retVal : BitVec 64}
    (hRet : retVal = res.retVal) (hPos : pos = res.consumed)
    (hErr : curErrno = res.errnoOpt.getD oldErrno) (hReset : res.didResetShlim = false) :
    scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp curErrno PSh pos ⊢
      (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).wpBlk
        96 [.int .w64 retVal] := by
  subst hRet hPos hErr
  unfold scanState intscanBlkCtx
  prog_steps_block
  dsimp only [matchGprList, intscanPostBody]
  simp only [hReset, Bool.false_eq_true, ↓reduceIte]
  exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
    (sepConj_mono (pure_intro trivial) (by sep_perm))

/-- Return epilogue at `B96` (`+05a4`): returns `retVal` after `__shlim(f, 0)` (`didResetShlim = true`). -/
public theorem wp_ret_96_reset {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tp f rpos shend shlim : BitVec 64} {dqBuf dqShend dqShlim : Dfrac}
    {bs : List (BitVec 8)} {oldErrno curErrno : BitVec 32} {PSh QSh : SepProp}
    {res : IntscanResult} {ab : AllocaId → BitVec 64} {retVal : BitVec 64}
    (hRet : retVal = res.retVal) (hErr : curErrno = res.errnoOpt.getD oldErrno)
    (hReset : res.didResetShlim = true) :
    (QSh ∗ ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
      ptsTo (tp - 0xa4#64) .full (leBytes32 curErrno)) ⊢
      (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).wpBlk
        96 [.int .w64 retVal] := by
  subst hRet hErr
  unfold intscanBlkCtx
  prog_steps_block
  dsimp only [matchGprList, intscanPostBody]
  simp only [hReset, ↓reduceIte]
  exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
    (sepConj_mono (pure_intro trivial) (by sep_perm))

/-- Shared finish path from `B93` (`+0578`): `shunget(f)` + range check against `lim` + optional `ERANGE`. -/
theorem wp_finish_93 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tp f rpos shend shlim lim v : BitVec 64} {dqBuf dqShend dqShlim : Dfrac}
    {bs : List (BitVec 8)} {oldErrno curErrno : BitVec 32} {PSh QSh : SepProp}
    {res : IntscanResult} {ab : AllocaId → BitVec 64}
    {val : Nat} {neg : Bool} {idx : Nat}
    (hV : v = BitVec.ofNat 64 val)
    (hRet : (intscanFinish val false neg lim).1 = res.retVal)
    (hPos : idx = res.consumed)
    (hErr : (intscanFinish val false neg lim).2.getD curErrno = res.errnoOpt.getD oldErrno)
    (hReset : res.didResetShlim = false) :
    scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp curErrno PSh (idx + 1) ⊢
      (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).wpBlk
        93 [.int .w64 f, .int .w64 v, .int .w64 lim,
            .int .w64 (if neg then 0xffffffff#64 else 0#64)] := by
  subst hV
  unfold scanState intscanBlkCtx
  prog_steps_block
  have hSub : rpos + BitVec.ofNat 64 (idx + 1) - 1#64 = rpos + BitVec.ofNat 64 idx := by bv_omega
  rw [val_encodeLE_w64, hSub]
  prog_steps_block
  prog_branch
  · -- `lim ≤ BitVec.ofNat 64 val`: B98
    rename_i hLimLe
    prog_steps_block
    rw [bic_neg_lim_lsb0 neg lim]
    prog_branch
    · -- `!neg && !lim.getLsbD 0 = true`: B102 -> ___errno_location -> B103 -> B101 -> B96
      rename_i hClampM1
      prog_steps_block
      prog_ext_call! => errPtr
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hErrPtr => ?_; subst hErrPtr
      prog_steps_block; prog_steps_block
      prog_steps_block
      rw [val_encodeLE_w32]
      have hFin : intscanFinish val false neg lim = (lim - 1#64, some 34#32) := by
        have hNegF : neg = false := by revert hClampM1; cases neg <;> simp
        have hLsbF : lim.getLsbD 0 = false := by revert hClampM1; cases lim.getLsbD 0 <;> simp
        unfold intscanFinish
        rw [hNegF, hLsbF]
        by_cases hLt : lim < BitVec.ofNat 64 val
        · simp [hLt]
        · have hEq : BitVec.ofNat 64 val = lim := by
            have hle : lim.toNat ≤ (BitVec.ofNat 64 val).toNat := by simpa [BitVec.ule] using hLimLe
            have hnlt : ¬ (lim.toNat < (BitVec.ofNat 64 val).toNat) := fun h => hLt (BitVec.lt_def.mpr h)
            apply BitVec.eq_of_toNat_eq; omega
          simp [hEq]
      rw [hFin] at hRet hErr
      refine Entails.trans ?_ (wp_ret_96_normal (curErrno := 34#32) hRet hPos (by simpa using hErr) hReset)
      unfold scanState; sep_perm
    · -- `!(!neg && !lim.getLsbD 0)`: B99
      rename_i hNoClampM1
      prog_steps_block
      prog_branch
      · -- `BitVec.ofNat 64 val ≤ lim`: B95 -> B96
        rename_i hValLe
        prog_steps_block
        rw [negMask_sext neg, eor_sub_neg_mask neg (BitVec.ofNat 64 val)]
        have hFin : intscanFinish val false neg lim = (if neg then -BitVec.ofNat 64 val else BitVec.ofNat 64 val, none) := by
          have hNlt : ¬ (lim < BitVec.ofNat 64 val) := by
            have hle : (BitVec.ofNat 64 val).toNat ≤ lim.toNat := by simpa [BitVec.ule] using hValLe
            intro hlt; have := BitVec.lt_def.mp hlt; omega
          have hNotCond : ¬ (BitVec.ofNat 64 val = lim ∧ (!neg = true) ∧ (!lim.getLsbD 0 = true)) := by
            intro ⟨_, h1, h2⟩
            revert h1 h2 hNoClampM1; cases neg <;> cases lim.getLsbD 0 <;> simp
          unfold intscanFinish
          simp only [Bool.false_eq_true, ↓reduceIte, hNlt]
          split
          · rename_i hc; exact absurd hc hNotCond
          · rfl
        rw [hFin] at hRet hErr
        refine Entails.trans ?_ (wp_ret_96_normal (curErrno := curErrno) hRet hPos (by simpa using hErr) hReset)
        unfold scanState; sep_perm
      · -- `lim < BitVec.ofNat 64 val`: B100 -> ___errno_location -> B101 -> B96
        rename_i hValGt
        prog_steps_block
        prog_ext_call! => errPtr
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hErrPtr => ?_; subst hErrPtr
        prog_steps_block; prog_steps_block
        rw [val_encodeLE_w32]
        have hFin : intscanFinish val false neg lim = (lim, some 34#32) := by
          have hLt : lim < BitVec.ofNat 64 val := by
            have hgt : ¬ ((BitVec.ofNat 64 val).toNat ≤ lim.toNat) := by simpa [BitVec.ule] using hValGt
            exact BitVec.lt_def.mpr (by omega)
          have hBoolF : (!neg && !lim.getLsbD 0) = false := Bool.eq_false_iff.mpr hNoClampM1
          unfold intscanFinish
          simp only [Bool.false_eq_true, ↓reduceIte, hLt, hBoolF]
        rw [hFin] at hRet hErr
        refine Entails.trans ?_ (wp_ret_96_normal (curErrno := 34#32) hRet hPos (by simpa using hErr) hReset)
        unfold scanState; sep_perm
  · -- `BitVec.ofNat 64 val < lim`: B95 -> B96
    rename_i hLimGt
    prog_steps_block
    rw [negMask_sext neg, eor_sub_neg_mask neg (BitVec.ofNat 64 val)]
    have hFin : intscanFinish val false neg lim = (if neg then -BitVec.ofNat 64 val else BitVec.ofNat 64 val, none) := by
      have hLt : (BitVec.ofNat 64 val).toNat < lim.toNat := by
        have hnot : ¬ (lim.toNat ≤ (BitVec.ofNat 64 val).toNat) := by simpa [BitVec.ule] using hLimGt
        omega
      have hNlt : ¬ (lim < BitVec.ofNat 64 val) := fun h => by have := BitVec.lt_def.mp h; omega
      have hNe : BitVec.ofNat 64 val ≠ lim := fun h => by have := congrArg BitVec.toNat h; omega
      unfold intscanFinish
      simp [hNlt, hNe]
    rw [hFin] at hRet hErr
    refine Entails.trans ?_ (wp_ret_96_normal (curErrno := curErrno) hRet hPos (by simpa using hErr) hReset)
    unfold scanState; sep_perm

/-- Finish entry at `B92` (`+0570`): checks `shlim.msb = false` then jumps to `B93`. -/
theorem wp_finish_92 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tp f rpos shend shlim lim v : BitVec 64} {dqBuf dqShend dqShlim : Dfrac}
    {bs : List (BitVec 8)} {oldErrno curErrno : BitVec 32} {PSh QSh : SepProp}
    {res : IntscanResult} {ab : AllocaId → BitVec 64}
    {val : Nat} {neg : Bool} {idx : Nat}
    (hshlim : shlim.msb = false) (hV : v = BitVec.ofNat 64 val)
    (hRet : (intscanFinish val false neg lim).1 = res.retVal)
    (hPos : idx = res.consumed)
    (hErr : (intscanFinish val false neg lim).2.getD curErrno = res.errnoOpt.getD oldErrno)
    (hReset : res.didResetShlim = false) :
    scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp curErrno PSh (idx + 1) ⊢
      (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).wpBlk
        92 [.int .w64 f, .int .w64 v, .int .w64 lim,
            .int .w64 (if neg then 0xffffffff#64 else 0#64)] := by
  unfold scanState intscanBlkCtx
  prog_steps_block
  rw [shlim_msb_ne_zero_false shlim hshlim]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact Entails.trans (by unfold scanState; sep_perm)
    (wp_finish_93 hV hRet hPos hErr hReset)

/-- Overflow finish at `B87` (`+0540`): sets `errno := ERANGE (34)`, clamps via `B88`/`B106` -> `B93`. -/
theorem wp_ovf_finish_87 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tp f rpos shend shlim lim : BitVec 64} {dqBuf dqShend dqShlim : Dfrac}
    {bs : List (BitVec 8)} {oldErrno : BitVec 32} {PSh QSh : SepProp}
    {res : IntscanResult} {ab : AllocaId → BitVec 64}
    {val : Nat} {neg : Bool} {idx : Nat}
    (hshlim : shlim.msb = false)
    (hRet : (intscanFinish val true neg lim).1 = res.retVal)
    (hPos : idx = res.consumed)
    (hErr : (intscanFinish val true neg lim).2.getD oldErrno = res.errnoOpt.getD oldErrno)
    (hReset : res.didResetShlim = false) :
    scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh (idx + 1) ⊢
      (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).wpBlk
        87 [.int .w64 f, .int .w64 lim, .int .w64 (if neg then 0xffffffff#64 else 0#64)] := by
  unfold scanState intscanBlkCtx
  prog_steps_block
  prog_ext_call! => errPtr
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hErrPtr => ?_; subst hErrPtr
  prog_steps_block
  rw [val_encodeLE_w32, lim_lsb0_test lim]
  have ⟨hFinRet, hFinErr⟩ := intscanFinish_ovf_eq val neg lim oldErrno
  have hLimOf : lim = BitVec.ofNat 64 lim.toNat := by bv_omega
  cases hOdd : lim.getLsbD 0
  · rw [hOdd] at hFinRet hFinErr
    simp only [Bool.false_eq_true, ↓reduceIte] at hFinRet hFinErr ⊢
    prog_steps_block
    rw [shlim_msb_test shlim hshlim]
    simp only [↓reduceIte]
    exact Entails.trans (by unfold scanState; sep_perm)
      (wp_finish_93 (v := lim) (val := lim.toNat) (neg := neg) (curErrno := 34#32)
        hLimOf (hFinRet.trans hRet) hPos (hFinErr.trans hErr) hReset)
  · rw [hOdd] at hFinRet hFinErr
    simp only [↓reduceIte] at hFinRet hFinErr ⊢
    prog_steps_block
    rw [shlim_msb_test shlim hshlim]
    simp only [↓reduceIte]
    exact Entails.trans (by unfold scanState; sep_perm)
      (wp_finish_93 (v := lim) (val := lim.toNat) (neg := false) (curErrno := 34#32)
        hLimOf (hFinRet.trans hRet) hPos (hFinErr.trans hErr) hReset)

/-! ## 4. Overflow Digit-Drain Loop (`B83`, `B64`) -/

public theorem progArch_intscanExt_symAddr (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (tp f rpos shend shlim : BitVec 64) (dqShend dqShlim : Dfrac) (PSh QSh : SepProp) (s : SymId) :
    (progArch arm64V4Arch .erased intscanProg
      (intscanExt pl tp f rpos shend shlim dqShend dqShlim PSh QSh) intscanCfg (fun o _ => onExit o)).symAddr
      (intscanExt pl tp f rpos shend shlim dqShend dqShlim PSh QSh) s = intscanSymAddr pl s := rfl

public theorem bv64_sext_u8_add_one (a : BitVec 64) (b : BitVec 8) :
    a + BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b)) + 1#64 =
      a + BitVec.ofNat 64 (b.toNat + 1) := by
  rw [signExtend64_zeroExtend32_u8]; bv_omega

public theorem bv64_zext_u8_eq_ofNat (b : BitVec 8) :
    BitVec.zeroExtend 64 b = BitVec.ofNat 64 b.toNat := by
  revert b; decide

/-- Overflow digit drain loop at `B83` (`+0510..+0534`): drains all remaining digits `< base`,
    then exits via `B87` (`ERANGE` + clamp). -/
theorem wp_ovf_drain_83 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tp f rpos shend shlim lim : BitVec 64} {dqBuf dqShend dqShlim : Dfrac}
    {bs : List (BitVec 8)} {oldErrno : BitVec 32} {PSh QSh : SepProp}
    {res : IntscanResult} {ab : AllocaId → BitVec 64}
    {base acc : Nat} {neg : Bool}
    (hBaseLo : 2 ≤ base) (hBaseHi : base ≤ 36)
    (hshlim : shlim.msb = false)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (hReset : res.didResetShlim = false)
    (idx : Nat) (hlt : idx < bs.length) (hZero : 0#8 ∈ bs.drop idx)
    (hRet : (intscanFinish (intscanAccum base acc true (bs.drop idx)).1 true neg lim).1 = res.retVal)
    (hPos : idx + (intscanAccum base acc true (bs.drop idx)).2.2 = res.consumed)
    (hErr : (intscanFinish (intscanAccum base acc true (bs.drop idx)).1 true neg lim).2.getD oldErrno = res.errnoOpt.getD oldErrno) :
    scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh (idx + 1) ⊢
      (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).wpBlk
        83 [.int .w64 f, .int .w64 (BitVec.ofNat 64 base), .int .w64 lim,
            .int .w64 (BitVec.ofNat 64 (intscanDigitVal bs[idx])),
            .int .w64 (if neg then 0xffffffff#64 else 0#64),
            .int .w64 (pl.atomAddr tableAtomId)] := by
  let inv : Nat → List Val → SepProp := fun fuel args =>
    ∃ₛ (idx' : Nat) (hi' : idx' < bs.length),
      ⌜fuel = bs.length - idx' ∧ 0#8 ∈ bs.drop idx' ∧
        (intscanFinish (intscanAccum base acc true (bs.drop idx')).1 true neg lim).1 = res.retVal ∧
        idx' + (intscanAccum base acc true (bs.drop idx')).2.2 = res.consumed ∧
        (intscanFinish (intscanAccum base acc true (bs.drop idx')).1 true neg lim).2.getD oldErrno = res.errnoOpt.getD oldErrno ∧
        args = [.int .w64 f, .int .w64 (BitVec.ofNat 64 base), .int .w64 lim,
                .int .w64 (BitVec.ofNat 64 (intscanDigitVal (bs[idx']'hi'))),
                .int .w64 (if neg then 0xffffffff#64 else 0#64),
                .int .w64 (pl.atomAddr tableAtomId)]⌝ ∗
      scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh (idx' + 1)
  have hLoop := wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased intscanProg
      (intscanExt pl tp f rpos shend shlim dqShend dqShlim PSh QSh) intscanCfg (fun o _ => onExit o))
    (lm := .erased) (envCtx := intscanExt pl tp f rpos shend shlim dqShend dqShlim PSh QSh)
    (cfg := intscanCfg) (fn := intscan_l2) (ab := ab)
    (post := (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).post)
    (tailPost := (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).tailPost)
    (onExit := fun o _ => onExit o) (loopBlk := 83) (inv := inv) (by
      intro fuel args ih
      dsimp only [inv]
      refine sepExists_elim fun i => sepExists_elim fun hi =>
        pure_sepConj_elim_left fun ⟨hFuel, hZi, hRi, hPi, hEi, hArgs⟩ => ?_
      subst hArgs
      unfold scanState scanRodataPts
      prog_steps_block
      prog_branch
      · -- `digit ≥ base`: stop draining, jump to B87
        rename_i hGe
        have hNotDig : ¬ intscanDigitVal bs[i] < base := by
          have := intscanDigitVal_le_255 bs[i]
          have h1 : (BitVec.ofNat 32 base).toNat ≤ (BitVec.ofNat 32 (intscanDigitVal bs[i])).toNat := by
            simpa [BitVec.ule] using hGe
          simp only [BitVec.toNat_ofNat] at h1
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
          omega
        rw [List.drop_eq_getElem_cons hi, intscanAccum_cons_stop base acc true bs[i] _ hNotDig] at hRi hPi hEi
        refine Entails.trans ?_ (wp_ovf_finish_87 (val := acc) (neg := neg) (idx := i) hshlim hRi (by simpa using hPi) hEi hReset)
        unfold scanState scanRodataPts; sep_perm
      · -- `digit < base`: advance to `i + 1`
        rename_i hLt
        have hDig : intscanDigitVal bs[i] < base := by
          have := intscanDigitVal_le_255 bs[i]
          have h1 : ¬ ((BitVec.ofNat 32 base).toNat ≤ (BitVec.ofNat 32 (intscanDigitVal bs[i])).toNat) := by
            simpa [BitVec.ule] using hLt
          simp only [BitVec.toNat_ofNat] at h1
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
          omega
        have hNe0 : bs[i] ≠ 0#8 := by
          intro h0; rw [h0, intscanDigitVal_zero] at hDig; omega
        have hZ1 : 0#8 ∈ bs.drop (i + 1) := mem_zero_drop_succ bs i hi hNe0 hZi
        have hi1 : i + 1 < bs.length := mem_zero_drop_lt bs (i + 1) hZ1
        have hNeShend : rpos + BitVec.ofNat 64 (i + 1) ≠ shend := hNoShend (i + 1) hi1
        prog_steps_block
        simp only [beq_eq_false_iff_ne.mpr hNeShend, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        have hAdd1 : rpos + BitVec.ofNat 64 (i + 1) + 1#64 = rpos + BitVec.ofNat 64 (i + 2) := by bv_omega
        simp only [val_encodeLE_w64, hAdd1]
        prog_steps_block
        have hTblLen : (bs[i + 1]'hi1).toNat + 1 < tableAtom.bytes.length := by
          rw [tableAtom_bytes_len]; omega
        simp only [bv64_sext_u8_add_one]
        prog_steps 3
        simp only [tableAtom_getElem, bv64_zext_u8_eq_ofNat, BitVec.toNat_ofNat]
        have hDigMod : intscanDigitVal (bs[i + 1]'hi1) % 2 ^ 8 = intscanDigitVal (bs[i + 1]'hi1) := by
          have := intscanDigitVal_le_255 (bs[i + 1]'hi1); omega
        simp only [hDigMod]
        rw [List.drop_eq_getElem_cons hi, intscanAccum_cons_digit base acc true bs[i] _ hDig] at hRi hPi hEi
        simp only [Bool.not_true, Bool.false_eq_true, false_and, ↓reduceIte] at hRi hPi hEi
        refine Entails.trans ?_ (ih (bs.length - (i + 1)) _ (by omega))
        dsimp only [inv]
        refine Entails.trans ?_ (sepExists_intro _ (i + 1))
        refine Entails.trans ?_ (sepExists_intro _ hi1)
        refine pure_sepConj_intro_left ⟨rfl, hZ1, hRi, ?_, hEi, rfl⟩ ?_
        · have hPi' : i + ((intscanAccum base acc true (bs.drop (i + 1))).2.2 + 1) = res.consumed := hPi
          omega
        · unfold scanState scanRodataPts; sep_perm)
  refine Entails.trans ?_ (hLoop (bs.length - idx) _)
  dsimp only [inv]
  refine Entails.trans ?_ (sepExists_intro _ idx)
  refine Entails.trans ?_ (sepExists_intro _ hlt)
  exact pure_sepConj_intro_left ⟨rfl, hZero, hRet, hPos, hErr, rfl⟩ (Entails.refl _)

/-- Entry to overflow drain loop from `B64` (`+0434`, where `x24 = pageOf tableAddr`). -/
theorem wp_ovf_drain_64 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tp f rpos shend shlim lim : BitVec 64} {dqBuf dqShend dqShlim : Dfrac}
    {bs : List (BitVec 8)} {oldErrno : BitVec 32} {PSh QSh : SepProp}
    {res : IntscanResult} {ab : AllocaId → BitVec 64}
    {base acc : Nat} {neg : Bool}
    (hBaseLo : 2 ≤ base) (hBaseHi : base ≤ 36)
    (hshlim : shlim.msb = false)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (hReset : res.didResetShlim = false)
    (idx : Nat) (hlt : idx < bs.length) (hZero : 0#8 ∈ bs.drop idx)
    (hRet : (intscanFinish (intscanAccum base acc true (bs.drop idx)).1 true neg lim).1 = res.retVal)
    (hPos : idx + (intscanAccum base acc true (bs.drop idx)).2.2 = res.consumed)
    (hErr : (intscanFinish (intscanAccum base acc true (bs.drop idx)).1 true neg lim).2.getD oldErrno = res.errnoOpt.getD oldErrno) :
    scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh (idx + 1) ⊢
      (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).wpBlk
        64 [.int .w64 f, .int .w64 (BitVec.ofNat 64 base), .int .w64 lim,
            .int .w64 (BitVec.ofNat 64 (intscanDigitVal bs[idx])),
            .int .w64 (if neg then 0xffffffff#64 else 0#64),
            .int .w64 (pl.atomAddr tableAtomId &&& 18446744073709547520#64)] := by
  unfold scanState intscanBlkCtx
  prog_steps_block
  simp only [progArch_intscanExt_symAddr, intscanSymAddr, page_add_lo12]
  exact Entails.trans (by unfold scanState; sep_perm)
    (wp_ovf_drain_83 hBaseLo hBaseHi hshlim hNoShend hReset idx hlt hZero hRet hPos hErr)

/-! ## 5. Base-10 Accumulation Loops (`B43`, `B38`) -/

public theorem trunc32_zext64_u8 (b : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 b) = BitVec.zeroExtend 32 b := by
  revert b; decide

theorem base10_sxtw_sub30 (b : BitVec 8) (h : intscanDigitVal b < 10) :
    ((BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b - 48#32) <<< 32).sshiftRight 32) =
      BitVec.ofNat 64 (intscanDigitVal b) := by
  revert b h; decide +kernel

theorem base10_trunc32_sub30_le9_iff (b : BitVec 8) :
    ((BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b - 48#32))).ule 9#32 = true) ↔
      intscanDigitVal b < 10 := by
  revert b; decide +kernel

theorem base10_mul10_no_ovf_64 (acc d : Nat) (hacc : acc ≤ 1844674407370955161) (hd : d < 10) :
    let x1 : BitVec 64 := (BitVec.ofNat 64 acc + (BitVec.ofNat 64 acc <<< 2)) <<< 1
    let x4 : BitVec 64 := ~~~(BitVec.ofNat 64 d)
    (x4.ult x1 = true ↔ ¬ acc * 10 + d < 2 ^ 64) ∧
    (acc * 10 + d < 2 ^ 64 → x1 + BitVec.ofNat 64 d = BitVec.ofNat 64 (acc * 10 + d)) := by
  have h10 : (BitVec.ofNat 64 acc + (BitVec.ofNat 64 acc <<< 2)) <<< 1 =
      BitVec.ofNat 64 (acc * 10) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : acc < 2 ^ 64), Nat.mod_eq_of_lt (by omega : acc * 2 ^ 2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : acc + acc * 2 ^ 2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (acc + acc * 2 ^ 2) * 2 ^ 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : acc * 10 < 2 ^ 64)]
    omega
  have hnot : (~~~(BitVec.ofNat 64 d)).toNat = 2 ^ 64 - 1 - d := by
    rw [BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_⟩
  · rw [h10, BitVec.ult, hnot, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : acc * 10 < 2 ^ 64)]
    simp only [decide_eq_true_eq]; omega
  · intro hlt; rw [h10]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : acc * 10 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : d < 2 ^ 64),
      Nat.mod_eq_of_lt hlt]

theorem base10_mul10_32 (acc : Nat) (b : BitVec 8)
    (hacc : acc ≤ 0x19999998) (hd : intscanDigitVal b < 10) :
    BitVec.zeroExtend 64
      ((BitVec.truncate 32 (BitVec.zeroExtend 64 b) +
          (BitVec.truncate 32 (BitVec.ofNat 64 acc) +
            BitVec.truncate 32 (BitVec.ofNat 64 acc) <<< 2) <<< 1) - 48#32) =
      BitVec.ofNat 64 (acc * 10 + intscanDigitVal b) := by
  have hb : b.toNat = intscanDigitVal b + 48 := by
    have := base10_digit_val_eq b hd; revert b hd this; decide
  have hInner :
      (BitVec.truncate 32 (BitVec.zeroExtend 64 b) +
        (BitVec.truncate 32 (BitVec.ofNat 64 acc) +
          BitVec.truncate 32 (BitVec.ofNat 64 acc) <<< 2) <<< 1) - 48#32 =
      BitVec.ofNat 32 (acc * 10 + intscanDigitVal b) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : acc < 2 ^ 64), Nat.mod_eq_of_lt (by omega : acc < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : acc * 2 ^ 2 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : acc + acc * 2 ^ 2 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : (acc + acc * 2 ^ 2) * 2 ^ 1 < 2 ^ 32)]
    omega
  rw [hInner]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Shared base-10 overflow trampoline from `B78`/`B48` into `B79 -> B80 -> B64` (`wp_ovf_drain_64`). -/
theorem wp_base10_ovf_79 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tp f rpos shend shlim lim : BitVec 64} {dqBuf dqShend dqShlim : Dfrac}
    {bs : List (BitVec 8)} {oldErrno : BitVec 32} {PSh QSh : SepProp}
    {res : IntscanResult} {ab : AllocaId → BitVec 64}
    {acc : Nat} {neg : Bool}
    (hshlim : shlim.msb = false)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (hReset : res.didResetShlim = false)
    (idx : Nat) (hlt : idx < bs.length) (hZero : 0#8 ∈ bs.drop idx)
    (hDig : intscanDigitVal bs[idx] < 10)
    (hRet : (intscanFinish (intscanAccum 10 acc true (bs.drop idx)).1 true neg lim).1 = res.retVal)
    (hPos : idx + (intscanAccum 10 acc true (bs.drop idx)).2.2 = res.consumed)
    (hErr : (intscanFinish (intscanAccum 10 acc true (bs.drop idx)).1 true neg lim).2.getD oldErrno = res.errnoOpt.getD oldErrno) :
    scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh (idx + 1) ⊢
      (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).wpBlk
        79 [.int .w64 f, .int .w64 (BitVec.ofNat 64 acc), .int .w64 lim,
            .int .w64 (BitVec.ofNat 64 (intscanDigitVal bs[idx])),
            .int .w64 (if neg then 0xffffffff#64 else 0#64),
            .int .w64 (pl.atomAddr tableAtomId &&& 18446744073709547520#64)] := by
  unfold scanState intscanBlkCtx
  prog_steps_block
  have hLe9 : ((9#32 : BitVec 32).ult (BitVec.truncate 32 (BitVec.ofNat 64 (intscanDigitVal bs[idx])))) = false := by
    simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by omega)
  simp only [hLe9, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  exact Entails.trans (by unfold scanState; sep_perm)
    (wp_ovf_drain_64 (base := 10) (acc := acc) (by omega) (by omega) hshlim hNoShend hReset
      idx hlt hZero hRet hPos hErr)

/-- 64-bit base-10 accumulation loop at `B43` (`+0300..+035c`, `+04e0..+04fc`). -/
theorem wp_base10_64 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tp f rpos shend shlim lim : BitVec 64} {dqBuf dqShend dqShlim : Dfrac}
    {bs : List (BitVec 8)} {oldErrno : BitVec 32} {PSh QSh : SepProp}
    {res : IntscanResult} {ab : AllocaId → BitVec 64}
    {neg : Bool}
    (hshlim : shlim.msb = false)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (hReset : res.didResetShlim = false)
    (idx acc : Nat) (hacc : acc < 2 ^ 64) (hlt : idx < bs.length) (hZero : 0#8 ∈ bs.drop idx)
    (hRet : (intscanFinish (intscanAccum 10 acc false (bs.drop idx)).1
              (intscanAccum 10 acc false (bs.drop idx)).2.1 neg lim).1 = res.retVal)
    (hPos : idx + (intscanAccum 10 acc false (bs.drop idx)).2.2 = res.consumed)
    (hErr : (intscanFinish (intscanAccum 10 acc false (bs.drop idx)).1
              (intscanAccum 10 acc false (bs.drop idx)).2.1 neg lim).2.getD oldErrno = res.errnoOpt.getD oldErrno) :
    scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh (idx + 1) ⊢
      (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).wpBlk
        43 [.int .w64 (BitVec.zeroExtend 64 bs[idx]),
            .int .w64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 bs[idx] - 48#32)),
            .int .w64 f, .int .w64 (BitVec.ofNat 64 acc),
            .int .w64 1844674407370955161#64, .int .w64 lim,
            .int .w64 (if neg then 0xffffffff#64 else 0#64)] := by
  let inv : Nat → List Val → SepProp := fun fuel args =>
    ∃ₛ (i : Nat) (hi : i < bs.length) (a : Nat),
      ⌜fuel = bs.length - i ∧ a < 2 ^ 64 ∧ 0#8 ∈ bs.drop i ∧
        (intscanFinish (intscanAccum 10 a false (bs.drop i)).1
          (intscanAccum 10 a false (bs.drop i)).2.1 neg lim).1 = res.retVal ∧
        i + (intscanAccum 10 a false (bs.drop i)).2.2 = res.consumed ∧
        (intscanFinish (intscanAccum 10 a false (bs.drop i)).1
          (intscanAccum 10 a false (bs.drop i)).2.1 neg lim).2.getD oldErrno = res.errnoOpt.getD oldErrno ∧
        args = [.int .w64 (BitVec.zeroExtend 64 (bs[i]'hi)),
                .int .w64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (bs[i]'hi) - 48#32)),
                .int .w64 f, .int .w64 (BitVec.ofNat 64 a),
                .int .w64 1844674407370955161#64, .int .w64 lim,
                .int .w64 (if neg then 0xffffffff#64 else 0#64)]⌝ ∗
      scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh (i + 1)
  have hLoop := wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased intscanProg
      (intscanExt pl tp f rpos shend shlim dqShend dqShlim PSh QSh) intscanCfg (fun o _ => onExit o))
    (lm := .erased) (envCtx := intscanExt pl tp f rpos shend shlim dqShend dqShlim PSh QSh)
    (cfg := intscanCfg) (fn := intscan_l2) (ab := ab)
    (post := (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).post)
    (tailPost := (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).tailPost)
    (onExit := fun o _ => onExit o) (loopBlk := 43) (inv := inv) (by
      intro fuel args ih
      dsimp only [inv]
      refine sepExists_elim fun i => sepExists_elim fun hi => sepExists_elim fun a =>
        pure_sepConj_elim_left fun ⟨hFuel, ha, hZi, hRi, hPi, hEi, hArgs⟩ => ?_
      subst hArgs
      unfold scanState scanRodataPts
      prog_steps_block
      split
      · -- `digit > 9`: stop, jump to B92
        rename_i hGt9
        have hNotDig : ¬ intscanDigitVal bs[i] < 10 := by
          intro hDig
          have hle := (base10_trunc32_sub30_le9_iff bs[i]).mpr hDig
          have h1 : (9#32 : BitVec 32).toNat < (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 bs[i] - 48#32))).toNat := by
            simpa [BitVec.ult] using hGt9
          have h2 : (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 bs[i] - 48#32))).toNat ≤ (9#32 : BitVec 32).toNat := by
            simpa [BitVec.ule] using hle
          omega
        rw [List.drop_eq_getElem_cons hi, intscanAccum_cons_stop 10 a false bs[i] _ hNotDig] at hRi hPi hEi
        refine Entails.trans ?_ (wp_finish_92 (v := BitVec.ofNat 64 a) (val := a) (neg := neg) (idx := i)
          hshlim rfl hRi (by simpa using hPi) hEi hReset)
        unfold scanState scanRodataPts; sep_perm
      · -- `digit < 10`: enter B44 (`cmp a, 0x1999999999999999`)
        rename_i hLe9
        have hDig : intscanDigitVal bs[i] < 10 := by
          rw [← base10_trunc32_sub30_le9_iff]
          have h1 : ¬ ((9#32 : BitVec 32).toNat < (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 bs[i] - 48#32))).toNat) := by
            simpa [BitVec.ult] using hLe9
          simp only [BitVec.ule, decide_eq_true_eq]; omega
        prog_steps_block
        split
        · -- `a > (2^64 - 1) / 10`: overflow -> B78 -> B79
          rename_i hOvfA
          have hOvf : ¬ a * 10 + intscanDigitVal bs[i] < 2 ^ 64 := by
            have h1 : (1844674407370955161#64 : BitVec 64).toNat < (BitVec.ofNat 64 a).toNat := by
              simpa [BitVec.ult] using hOvfA
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at h1; omega
          rw [List.drop_eq_getElem_cons hi, intscanAccum_ovf_step 10 a bs[i] _ hDig hOvf,
            ← List.drop_eq_getElem_cons hi] at hRi hPi hEi
          rw [intscanAccum_true_ovf 10 a (bs.drop i)] at hRi hEi
          prog_steps_block
          simp only [progArch_intscanExt_symAddr, intscanSymAddr, bv64_sext_u8_add_one]
          have hTblLen : bs[i].toNat + 1 < tableAtom.bytes.length := by rw [tableAtom_bytes_len]; omega
          prog_steps 3
          simp only [tableAtom_getElem, bv64_zext_u8_eq_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show intscanDigitVal bs[i] < 2 ^ 8 by have := intscanDigitVal_le_255 bs[i]; omega)]
          refine Entails.trans ?_ (wp_base10_ovf_79 (acc := a) (neg := neg) hshlim hNoShend hReset i hi hZi hDig hRi hPi hEi)
          unfold scanState scanRodataPts; sep_perm
        · -- `a ≤ (2^64 - 1) / 10`: B45 (`cmp ~~~d, a * 10`)
          rename_i hLeMax
          have haLe : a ≤ 1844674407370955161 := by
            have h1 : ¬ ((1844674407370955161#64 : BitVec 64).toNat < (BitVec.ofNat 64 a).toNat) := by
              simpa [BitVec.ult] using hLeMax
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at h1; omega
          have ⟨hOvfIff, hMulEq⟩ := base10_mul10_no_ovf_64 a (intscanDigitVal bs[i]) haLe hDig
          prog_steps_block
          simp only [base10_sxtw_sub30 bs[i] hDig]
          wp_erased_split
          · -- `~~~d < a * 10`: overflow -> B48 -> B79
            intro hOvf2
            have hOvf : ¬ a * 10 + intscanDigitVal bs[i] < 2 ^ 64 := hOvfIff.mp hOvf2
            rw [List.drop_eq_getElem_cons hi, intscanAccum_ovf_step 10 a bs[i] _ hDig hOvf,
              ← List.drop_eq_getElem_cons hi] at hRi hPi hEi
            rw [intscanAccum_true_ovf 10 a (bs.drop i)] at hRi hEi
            prog_steps_block
            simp only [progArch_intscanExt_symAddr, intscanSymAddr, bv64_sext_u8_add_one]
            have hTblLen : bs[i].toNat + 1 < tableAtom.bytes.length := by rw [tableAtom_bytes_len]; omega
            prog_steps 3
            simp only [tableAtom_getElem, bv64_zext_u8_eq_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (show intscanDigitVal bs[i] < 2 ^ 8 by have := intscanDigitVal_le_255 bs[i]; omega)]
            refine Entails.trans ?_ (wp_base10_ovf_79 (acc := a) (neg := neg) hshlim hNoShend hReset i hi hZi hDig hRi hPi hEi)
            unfold scanState scanRodataPts; sep_perm
          · -- no overflow: B46 -> B42 -> B43
            intro hNoOvf2
            have hNoOvf : a * 10 + intscanDigitVal bs[i] < 2 ^ 64 := by
              by_cases hC : a * 10 + intscanDigitVal bs[i] < 2 ^ 64
              · exact hC
              · have hT := hOvfIff.mpr hC; rw [hT] at hNoOvf2; cases hNoOvf2
            have hNe0 : bs[i] ≠ 0#8 := by
              intro h0; rw [h0, intscanDigitVal_zero] at hDig; omega
            have hZ1 : 0#8 ∈ bs.drop (i + 1) := mem_zero_drop_succ bs i hi hNe0 hZi
            have hi1 : i + 1 < bs.length := mem_zero_drop_lt bs (i + 1) hZ1
            have hNeShend : rpos + BitVec.ofNat 64 (i + 1) ≠ shend := hNoShend (i + 1) hi1
            prog_steps_block
            simp only [bne, beq_eq_false_iff_ne.mpr hNeShend, Bool.not_false, ↓reduceIte]
            prog_enter; prog_pure_n 2; prog_store; prog_steps 3
            have hAdd1 : rpos + BitVec.ofNat 64 (i + 1) + 1#64 = rpos + BitVec.ofNat 64 (i + 2) := by bv_omega
            simp only [val_encodeLE_w64, hAdd1, hMulEq hNoOvf]
            rw [List.drop_eq_getElem_cons hi, intscanAccum_cons_digit 10 a false bs[i] _ hDig] at hRi hPi hEi
            simp only [Bool.not_false, true_and, hNoOvf, ↓reduceIte] at hRi hPi hEi
            refine Entails.trans ?_ (ih (bs.length - (i + 1)) _ (by omega))
            dsimp only [inv]
            refine Entails.trans ?_ (sepExists_intro _ (i + 1))
            refine Entails.trans ?_ (sepExists_intro _ hi1)
            refine Entails.trans ?_ (sepExists_intro _ (a * 10 + intscanDigitVal bs[i]))
            refine pure_sepConj_intro_left ⟨rfl, hNoOvf, hZ1, hRi, ?_, hEi, rfl⟩ ?_
            · have hPi' : i + ((intscanAccum 10 (a * 10 + intscanDigitVal bs[i]) false (bs.drop (i + 1))).2.2 + 1) = res.consumed := hPi
              omega
            · unfold scanState scanRodataPts; sep_perm)
  refine Entails.trans ?_ (hLoop (bs.length - idx) _)
  dsimp only [inv]
  refine Entails.trans ?_ (sepExists_intro _ idx)
  refine Entails.trans ?_ (sepExists_intro _ hlt)
  refine Entails.trans ?_ (sepExists_intro _ acc)
  exact pure_sepConj_intro_left ⟨rfl, hacc, hZero, hRet, hPos, hErr, rfl⟩ (Entails.refl _)

/-- 32-bit fast base-10 accumulation loop at `B38` (`+02ac..+02e8`). -/
public theorem wp_base10_32 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tp f rpos shend shlim lim : BitVec 64} {dqBuf dqShend dqShlim : Dfrac}
    {bs : List (BitVec 8)} {oldErrno : BitVec 32} {PSh QSh : SepProp}
    {res : IntscanResult} {ab : AllocaId → BitVec 64}
    {neg : Bool}
    (hshlim : shlim.msb = false)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (hReset : res.didResetShlim = false)
    (idx acc : Nat) (hacc : acc < 2 ^ 32) (hlt : idx < bs.length) (hZero : 0#8 ∈ bs.drop idx)
    (hRet : (intscanFinish (intscanAccum 10 acc false (bs.drop idx)).1
              (intscanAccum 10 acc false (bs.drop idx)).2.1 neg lim).1 = res.retVal)
    (hPos : idx + (intscanAccum 10 acc false (bs.drop idx)).2.2 = res.consumed)
    (hErr : (intscanFinish (intscanAccum 10 acc false (bs.drop idx)).1
              (intscanAccum 10 acc false (bs.drop idx)).2.1 neg lim).2.getD oldErrno = res.errnoOpt.getD oldErrno) :
    scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh (idx + 1) ⊢
      (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).wpBlk
        38 [.int .w64 (BitVec.zeroExtend 64 bs[idx]),
            .int .w64 f, .int .w64 (BitVec.ofNat 64 acc),
            .int .w64 429496728#64, .int .w64 lim,
            .int .w64 (if neg then 0xffffffff#64 else 0#64)] := by
  let inv : Nat → List Val → SepProp := fun fuel args =>
    ∃ₛ (i : Nat) (hi : i < bs.length) (a : Nat),
      ⌜fuel = bs.length - i ∧ a < 2 ^ 32 ∧ 0#8 ∈ bs.drop i ∧
        (intscanFinish (intscanAccum 10 a false (bs.drop i)).1
          (intscanAccum 10 a false (bs.drop i)).2.1 neg lim).1 = res.retVal ∧
        i + (intscanAccum 10 a false (bs.drop i)).2.2 = res.consumed ∧
        (intscanFinish (intscanAccum 10 a false (bs.drop i)).1
          (intscanAccum 10 a false (bs.drop i)).2.1 neg lim).2.getD oldErrno = res.errnoOpt.getD oldErrno ∧
        args = [.int .w64 (BitVec.zeroExtend 64 (bs[i]'hi)),
                .int .w64 f, .int .w64 (BitVec.ofNat 64 a),
                .int .w64 429496728#64, .int .w64 lim,
                .int .w64 (if neg then 0xffffffff#64 else 0#64)]⌝ ∗
      scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh (i + 1)
  have hLoop := wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased intscanProg
      (intscanExt pl tp f rpos shend shlim dqShend dqShlim PSh QSh) intscanCfg (fun o _ => onExit o))
    (lm := .erased) (envCtx := intscanExt pl tp f rpos shend shlim dqShend dqShlim PSh QSh)
    (cfg := intscanCfg) (fn := intscan_l2) (ab := ab)
    (post := (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).post)
    (tailPost := (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).tailPost)
    (onExit := fun o _ => onExit o) (loopBlk := 38) (inv := inv) (by
      intro fuel args ih
      dsimp only [inv]
      refine sepExists_elim fun i => sepExists_elim fun hi => sepExists_elim fun a =>
        pure_sepConj_elim_left fun ⟨hFuel, ha, hZi, hRi, hPi, hEi, hArgs⟩ => ?_
      subst hArgs
      unfold scanState scanRodataPts
      prog_steps_block
      wp_erased_split
      · -- exit 32-bit loop -> B41 -> B43 (`wp_base10_64`)
        intro _
        prog_enter; prog_pure_n 5; prog_term
        simp only [trunc32_zext64_u8]
        refine Entails.trans ?_ (wp_base10_64 (neg := neg) hshlim hNoShend hReset i a (by omega) hi hZi hRi hPi hEi)
        unfold scanState scanRodataPts; sep_perm
      · -- stay in 32-bit loop: `digit < 10 ∧ a ≤ 0x19999998`
        intro hStay
        simp only [trunc32_zext64_u8] at hStay
        have ⟨hDig, haLe⟩ : intscanDigitVal bs[i] < 10 ∧ a ≤ 0x19999998 := by
          have hCond : (BitVec.zeroExtend 32 bs[i] - 48#32 ≤ 9#32) ∧ a ≤ 0x19999998 := by
            by_cases hd9 : (BitVec.zeroExtend 32 bs[i] - 48#32).ule 9#32 = true
            · refine ⟨by simpa [BitVec.ule, BitVec.le_def] using hd9, ?_⟩
              simp only [hd9, ↓reduceIte] at hStay
              by_cases hle : 429496728 < a
              · exfalso
                have hUle : (429496728#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 a)) = true := by
                  simp only [BitVec.ule, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt ha, decide_eq_true_eq]
                  omega
                have hNe : (BitVec.truncate 32 (BitVec.ofNat 64 a) == 429496728#32) = false := by
                  rw [beq_eq_false_iff_ne]
                  intro heq
                  have := congrArg BitVec.toNat heq
                  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt ha] at this
                  omega
                rw [hUle, hNe] at hStay; cases hStay
              · omega
            · simp [hd9] at hStay
          exact ⟨(base10_digit_le_iff bs[i]).mp hCond.1, hCond.2⟩
        have hNe0 : bs[i] ≠ 0#8 := by
          intro h0; rw [h0, intscanDigitVal_zero] at hDig; omega
        have hZ1 : 0#8 ∈ bs.drop (i + 1) := mem_zero_drop_succ bs i hi hNe0 hZi
        have hi1 : i + 1 < bs.length := mem_zero_drop_lt bs (i + 1) hZ1
        have hNeShend : rpos + BitVec.ofNat 64 (i + 1) ≠ shend := hNoShend (i + 1) hi1
        prog_steps_block
        simp only [bne, beq_eq_false_iff_ne.mpr hNeShend, Bool.not_false, ↓reduceIte]
        prog_enter; prog_pure_n 2; prog_store; prog_steps 3
        have hAdd1 : rpos + BitVec.ofNat 64 (i + 1) + 1#64 = rpos + BitVec.ofNat 64 (i + 2) := by bv_omega
        have hNoOvf : a * 10 + intscanDigitVal bs[i] < 2 ^ 64 := by omega
        have hLt32 : a * 10 + intscanDigitVal bs[i] < 2 ^ 32 := by omega
        simp only [val_encodeLE_w64, hAdd1, base10_mul10_32 a bs[i] haLe hDig]
        rw [List.drop_eq_getElem_cons hi, intscanAccum_cons_digit 10 a false bs[i] _ hDig] at hRi hPi hEi
        simp only [Bool.not_false, true_and, hNoOvf, ↓reduceIte] at hRi hPi hEi
        refine Entails.trans ?_ (ih (bs.length - (i + 1)) _ (by omega))
        dsimp only [inv]
        refine Entails.trans ?_ (sepExists_intro _ (i + 1))
        refine Entails.trans ?_ (sepExists_intro _ hi1)
        refine Entails.trans ?_ (sepExists_intro _ (a * 10 + intscanDigitVal bs[i]))
        refine pure_sepConj_intro_left ⟨rfl, hLt32, hZ1, hRi, ?_, hEi, rfl⟩ ?_
        · have hPi' : i + ((intscanAccum 10 (a * 10 + intscanDigitVal bs[i]) false (bs.drop (i + 1))).2.2 + 1) = res.consumed := hPi
          omega
        · unfold scanState scanRodataPts; sep_perm)
  refine Entails.trans ?_ (hLoop (bs.length - idx) _)
  dsimp only [inv]
  refine Entails.trans ?_ (sepExists_intro _ idx)
  refine Entails.trans ?_ (sepExists_intro _ hlt)
  refine Entails.trans ?_ (sepExists_intro _ acc)
  exact pure_sepConj_intro_left ⟨rfl, hacc, hZero, hRet, hPos, hErr, rfl⟩ (Entails.refl _)

/-! ## 6. Power-of-2 Accumulation Loops (`B59`, `B53`, `B50`, `B49`) -/

theorem pow2_shift_mod64 (base : Nat)
    (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32) :
    (BitVec.ofNat 64 (intscanPow2Shift base)).toNat % 64 = intscanPow2Shift base := by
  rcases hPow with rfl | rfl | rfl | rfl | rfl <;> decide

theorem pow2_shift_trunc32_mod32 (base : Nat)
    (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32) :
    (BitVec.truncate 32 (BitVec.ofNat 64 (intscanPow2Shift base))).toNat % 32 = intscanPow2Shift base := by
  rcases hPow with rfl | rfl | rfl | rfl | rfl <;> decide

theorem digit_and_255 (b : BitVec 8) :
    BitVec.ofNat 64 (intscanDigitVal b) &&& 255#64 = BitVec.ofNat 64 (intscanDigitVal b) := by
  have hd : intscanDigitVal b ≤ 255 := intscanDigitVal_le_255 b
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : intscanDigitVal b < 2 ^ 64)]
  change intscanDigitVal b &&& (2 ^ 8 - 1) = intscanDigitVal b
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

theorem pow2_orr_32_shape (base acc d : Nat)
    (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32)
    (hd : d < base) (hacc : acc ≤ 0x7ffffff) :
    BitVec.zeroExtend 64
      ((BitVec.truncate 32 (BitVec.ofNat 64 acc) <<<
          ((BitVec.truncate 32 (BitVec.ofNat 64 (intscanPow2Shift base))).toNat % 32)) |||
        BitVec.truncate 32 (BitVec.ofNat 64 d)) =
      BitVec.ofNat 64 (acc * base + d) := by
  rw [pow2_shift_trunc32_mod32 base hPow]
  have hta : BitVec.truncate 32 (BitVec.ofNat 64 acc) = BitVec.ofNat 32 acc := by
    apply BitVec.eq_of_toNat_eq; simp
  have htd : BitVec.truncate 32 (BitVec.ofNat 64 d) = BitVec.ofNat 32 d := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hta, htd]
  exact pow2_orr_eq_mul_add_32 base acc d hPow hd hacc

theorem pow2_shift_idx_64 (base : Nat)
    (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32) :
    ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 base) * 23#32)) >>> 5) &&& 7#64 =
      BitVec.ofNat 64 (((0x17 * base) >>> 5) &&& 7) := by
  rcases hPow with rfl | rfl | rfl | rfl | rfl <;> decide

theorem pow2_shift_idx_zext32 (base : Nat)
    (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (((0x17 * base) >>> 5) &&& 7))) =
      BitVec.ofNat 64 (((0x17 * base) >>> 5) &&& 7) := by
  rcases hPow with rfl | rfl | rfl | rfl | rfl <;> decide

theorem pow2_shift_idx_lt9 (base : Nat)
    (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32) :
    ((0x17 * base) >>> 5) &&& 7 < intscan_rodata_s4Atom.bytes.length := by
  rw [shiftAtom_bytes_len]
  rcases hPow with rfl | rfl | rfl | rfl | rfl <;> decide

/-- 64-bit power-of-2 accumulation loop at `B59` (`+03f0..+042c`). -/
theorem wp_pow2_64 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tp f rpos shend shlim lim : BitVec 64} {dqBuf dqShend dqShlim : Dfrac}
    {bs : List (BitVec 8)} {oldErrno : BitVec 32} {PSh QSh : SepProp}
    {res : IntscanResult} {ab : AllocaId → BitVec 64}
    {base : Nat} {neg : Bool}
    (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32)
    (hshlim : shlim.msb = false)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (hReset : res.didResetShlim = false)
    (idx acc : Nat) (hacc : acc < 2 ^ 64) (hlt : idx < bs.length) (hZero : 0#8 ∈ bs.drop idx)
    (hRet : (intscanFinish (intscanAccum base acc false (bs.drop idx)).1
              (intscanAccum base acc false (bs.drop idx)).2.1 neg lim).1 = res.retVal)
    (hPos : idx + (intscanAccum base acc false (bs.drop idx)).2.2 = res.consumed)
    (hErr : (intscanFinish (intscanAccum base acc false (bs.drop idx)).1
              (intscanAccum base acc false (bs.drop idx)).2.1 neg lim).2.getD oldErrno = res.errnoOpt.getD oldErrno) :
    scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh (idx + 1) ⊢
      (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).wpBlk
        59 [.int .w64 f, .int .w64 (BitVec.ofNat 64 acc), .int .w64 (BitVec.ofNat 64 base),
            .int .w64 lim, .int .w64 (BitVec.ofNat 64 (intscanDigitVal bs[idx])),
            .int .w64 (if neg then 0xffffffff#64 else 0#64),
            .int .w64 (pl.atomAddr tableAtomId &&& 18446744073709547520#64),
            .int .w64 (BitVec.ofNat 64 (intscanPow2Shift base)),
            .int .w64 ((0xffffffffffffffff#64 : BitVec 64) >>> intscanPow2Shift base),
            .int .w64 (pl.atomAddr tableAtomId)] := by
  have hBaseLo : 2 ≤ base := by rcases hPow with rfl | rfl | rfl | rfl | rfl <;> omega
  have hBaseHi : base ≤ 36 := by rcases hPow with rfl | rfl | rfl | rfl | rfl <;> omega
  let inv : Nat → List Val → SepProp := fun fuel args =>
    ∃ₛ (i : Nat) (hi : i < bs.length) (a : Nat),
      ⌜fuel = bs.length - i ∧ a < 2 ^ 64 ∧ 0#8 ∈ bs.drop i ∧
        (intscanFinish (intscanAccum base a false (bs.drop i)).1
          (intscanAccum base a false (bs.drop i)).2.1 neg lim).1 = res.retVal ∧
        i + (intscanAccum base a false (bs.drop i)).2.2 = res.consumed ∧
        (intscanFinish (intscanAccum base a false (bs.drop i)).1
          (intscanAccum base a false (bs.drop i)).2.1 neg lim).2.getD oldErrno = res.errnoOpt.getD oldErrno ∧
        args = [.int .w64 f, .int .w64 (BitVec.ofNat 64 a), .int .w64 (BitVec.ofNat 64 base),
                .int .w64 lim, .int .w64 (BitVec.ofNat 64 (intscanDigitVal (bs[i]'hi))),
                .int .w64 (if neg then 0xffffffff#64 else 0#64),
                .int .w64 (pl.atomAddr tableAtomId &&& 18446744073709547520#64),
                .int .w64 (BitVec.ofNat 64 (intscanPow2Shift base)),
                .int .w64 ((0xffffffffffffffff#64 : BitVec 64) >>> intscanPow2Shift base),
                .int .w64 (pl.atomAddr tableAtomId)]⌝ ∗
      scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh (i + 1)
  have hLoop := wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased intscanProg
      (intscanExt pl tp f rpos shend shlim dqShend dqShlim PSh QSh) intscanCfg (fun o _ => onExit o))
    (lm := .erased) (envCtx := intscanExt pl tp f rpos shend shlim dqShend dqShlim PSh QSh)
    (cfg := intscanCfg) (fn := intscan_l2) (ab := ab)
    (post := (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).post)
    (tailPost := (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).tailPost)
    (onExit := fun o _ => onExit o) (loopBlk := 59) (inv := inv) (by
      intro fuel args ih
      dsimp only [inv]
      refine sepExists_elim fun i => sepExists_elim fun hi => sepExists_elim fun a =>
        pure_sepConj_elim_left fun ⟨hFuel, ha, hZi, hRi, hPi, hEi, hArgs⟩ => ?_
      subst hArgs
      unfold scanState scanRodataPts
      prog_steps_block
      wp_erased_split
      · -- `base ≤ d`: stop -> B91 -> B92 (`wp_finish_92`)
        intro hGeBase
        have hNotDig : ¬ intscanDigitVal bs[i] < base := by
          have hd255 : intscanDigitVal bs[i] ≤ 255 := intscanDigitVal_le_255 bs[i]
          simp only [BitVec.ule, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : base < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : intscanDigitVal bs[i] < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : intscanDigitVal bs[i] < 2 ^ 32), decide_eq_true_eq] at hGeBase
          omega
        rw [List.drop_eq_getElem_cons hi, intscanAccum_cons_stop base a false bs[i] _ hNotDig] at hRi hPi hEi
        prog_steps_block
        refine Entails.trans ?_ (wp_finish_92 (v := BitVec.ofNat 64 a) (val := a) (neg := neg) (idx := i)
          hshlim rfl hRi (by simpa using hPi) hEi hReset)
        unfold scanState scanRodataPts; sep_perm
      · -- `d < base`: B60 (`cmp max64, a`)
        intro hLtBase
        have hDig : intscanDigitVal bs[i] < base := by
          have hd255 : intscanDigitVal bs[i] ≤ 255 := intscanDigitVal_le_255 bs[i]
          simp only [BitVec.ule, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : base < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : intscanDigitVal bs[i] < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : intscanDigitVal bs[i] < 2 ^ 32), decide_eq_false_iff_not] at hLtBase
          omega
        prog_steps_block
        wp_erased_split
        · -- `max64 < a`: overflow -> B63 -> B64 (`wp_ovf_drain_64`)
          intro hOvfA
          have hGtMax : ((0xffffffffffffffff#64 : BitVec 64) >>> intscanPow2Shift base).toNat < a := by
            simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, decide_eq_true_eq] at hOvfA
            exact hOvfA
          have hOvf : ¬ a * base + intscanDigitVal bs[i] < 2 ^ 64 :=
            pow2_ovf_of_gt base a (intscanDigitVal bs[i]) hPow hGtMax
          rw [List.drop_eq_getElem_cons hi, intscanAccum_ovf_step base a bs[i] _ hDig hOvf,
            ← List.drop_eq_getElem_cons hi] at hRi hPi hEi
          rw [intscanAccum_true_ovf base a (bs.drop i)] at hRi hEi
          prog_steps_block
          refine Entails.trans ?_ (wp_ovf_drain_64 (acc := a) (neg := neg)
            hBaseLo hBaseHi hshlim hNoShend hReset i hi hZi hRi hPi hEi)
          unfold scanState scanRodataPts; sep_perm
        · -- `a ≤ max64`: B61 -> B62 -> B58 -> B59
          intro hNoOvfA
          have hLeMax : a ≤ ((0xffffffffffffffff#64 : BitVec 64) >>> intscanPow2Shift base).toNat := by
            simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
              decide_eq_false_iff_not] at hNoOvfA
            omega
          have ⟨hOrrEq, hNoOvf⟩ := pow2_orr_eq_mul_add_64 base a (intscanDigitVal bs[i]) hPow hDig hLeMax
          have hNe0 : bs[i] ≠ 0#8 := by
            intro h0; rw [h0, intscanDigitVal_zero] at hDig; omega
          have hZ1 : 0#8 ∈ bs.drop (i + 1) := mem_zero_drop_succ bs i hi hNe0 hZi
          have hi1 : i + 1 < bs.length := mem_zero_drop_lt bs (i + 1) hZ1
          have hNeShend : rpos + BitVec.ofNat 64 (i + 1) ≠ shend := hNoShend (i + 1) hi1
          prog_steps_block
          simp only [beq_eq_false_iff_ne.mpr hNeShend, Bool.false_eq_true, ↓reduceIte]
          prog_enter; prog_pure_n 2; prog_store; prog_steps 3
          prog_steps_block
          simp only [bv64_sext_u8_add_one]
          have hTblLen : bs[i + 1].toNat + 1 < tableAtom.bytes.length := by rw [tableAtom_bytes_len]; omega
          prog_steps 3
          have hAdd1 : rpos + BitVec.ofNat 64 (i + 1) + 1#64 = rpos + BitVec.ofNat 64 (i + 2) := by bv_omega
          simp only [val_encodeLE_w64, hAdd1, digit_and_255, pow2_shift_mod64 base hPow, hOrrEq,
            tableAtom_getElem, bv64_zext_u8_eq_ofNat]
          simp only [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show intscanDigitVal bs[i + 1] < 2 ^ 8 by have := intscanDigitVal_le_255 bs[i + 1]; omega)]
          rw [List.drop_eq_getElem_cons hi, intscanAccum_cons_digit base a false bs[i] _ hDig] at hRi hPi hEi
          simp only [Bool.not_false, true_and, hNoOvf, ↓reduceIte] at hRi hPi hEi
          refine Entails.trans ?_ (ih (bs.length - (i + 1)) _ (by omega))
          dsimp only [inv]
          refine Entails.trans ?_ (sepExists_intro _ (i + 1))
          refine Entails.trans ?_ (sepExists_intro _ hi1)
          refine Entails.trans ?_ (sepExists_intro _ (a * base + intscanDigitVal bs[i]))
          refine pure_sepConj_intro_left ⟨rfl, hNoOvf, hZ1, hRi, ?_, hEi, rfl⟩ ?_
          · have hPi' : i + ((intscanAccum base (a * base + intscanDigitVal bs[i]) false (bs.drop (i + 1))).2.2 + 1) = res.consumed := hPi
            omega
          · unfold scanState scanRodataPts; sep_perm)
  refine Entails.trans ?_ (hLoop (bs.length - idx) _)
  dsimp only [inv]
  refine Entails.trans ?_ (sepExists_intro _ idx)
  refine Entails.trans ?_ (sepExists_intro _ hlt)
  refine Entails.trans ?_ (sepExists_intro _ acc)
  exact pure_sepConj_intro_left ⟨rfl, hacc, hZero, hRet, hPos, hErr, rfl⟩ (Entails.refl _)

/-- 32-bit fast power-of-2 accumulation loop at `B53` (`+039c..+03d0`). -/
theorem wp_pow2_32 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tp f rpos shend shlim lim : BitVec 64} {dqBuf dqShend dqShlim : Dfrac}
    {bs : List (BitVec 8)} {oldErrno : BitVec 32} {PSh QSh : SepProp}
    {res : IntscanResult} {ab : AllocaId → BitVec 64}
    {base : Nat} {neg : Bool}
    (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32)
    (hshlim : shlim.msb = false)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (hReset : res.didResetShlim = false)
    (idx acc : Nat) (hacc : acc < 2 ^ 32) (hlt : idx < bs.length) (hZero : 0#8 ∈ bs.drop idx)
    (hRet : (intscanFinish (intscanAccum base acc false (bs.drop idx)).1
              (intscanAccum base acc false (bs.drop idx)).2.1 neg lim).1 = res.retVal)
    (hPos : idx + (intscanAccum base acc false (bs.drop idx)).2.2 = res.consumed)
    (hErr : (intscanFinish (intscanAccum base acc false (bs.drop idx)).1
              (intscanAccum base acc false (bs.drop idx)).2.1 neg lim).2.getD oldErrno = res.errnoOpt.getD oldErrno) :
    scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh (idx + 1) ⊢
      (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).wpBlk
        53 [.int .w64 f, .int .w64 (BitVec.ofNat 64 acc), .int .w64 (BitVec.ofNat 64 base),
            .int .w64 lim, .int .w64 (BitVec.ofNat 64 (intscanDigitVal bs[idx])),
            .int .w64 (if neg then 0xffffffff#64 else 0#64),
            .int .w64 (pl.atomAddr tableAtomId &&& 18446744073709547520#64),
            .int .w64 (BitVec.ofNat 64 (intscanPow2Shift base)),
            .int .w64 134217727#64, .int .w64 (pl.atomAddr tableAtomId)] := by
  have hBaseLo : 2 ≤ base := by rcases hPow with rfl | rfl | rfl | rfl | rfl <;> omega
  have hBaseHi : base ≤ 32 := by rcases hPow with rfl | rfl | rfl | rfl | rfl <;> omega
  let inv : Nat → List Val → SepProp := fun fuel args =>
    ∃ₛ (i : Nat) (hi : i < bs.length) (a : Nat),
      ⌜fuel = bs.length - i ∧ a < 2 ^ 32 ∧ 0#8 ∈ bs.drop i ∧
        (intscanFinish (intscanAccum base a false (bs.drop i)).1
          (intscanAccum base a false (bs.drop i)).2.1 neg lim).1 = res.retVal ∧
        i + (intscanAccum base a false (bs.drop i)).2.2 = res.consumed ∧
        (intscanFinish (intscanAccum base a false (bs.drop i)).1
          (intscanAccum base a false (bs.drop i)).2.1 neg lim).2.getD oldErrno = res.errnoOpt.getD oldErrno ∧
        args = [.int .w64 f, .int .w64 (BitVec.ofNat 64 a), .int .w64 (BitVec.ofNat 64 base),
                .int .w64 lim, .int .w64 (BitVec.ofNat 64 (intscanDigitVal (bs[i]'hi))),
                .int .w64 (if neg then 0xffffffff#64 else 0#64),
                .int .w64 (pl.atomAddr tableAtomId &&& 18446744073709547520#64),
                .int .w64 (BitVec.ofNat 64 (intscanPow2Shift base)),
                .int .w64 134217727#64, .int .w64 (pl.atomAddr tableAtomId)]⌝ ∗
      scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh (i + 1)
  have hLoop := wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased intscanProg
      (intscanExt pl tp f rpos shend shlim dqShend dqShlim PSh QSh) intscanCfg (fun o _ => onExit o))
    (lm := .erased) (envCtx := intscanExt pl tp f rpos shend shlim dqShend dqShlim PSh QSh)
    (cfg := intscanCfg) (fn := intscan_l2) (ab := ab)
    (post := (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).post)
    (tailPost := (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).tailPost)
    (onExit := fun o _ => onExit o) (loopBlk := 53) (inv := inv) (by
      intro fuel args ih
      dsimp only [inv]
      refine sepExists_elim fun i => sepExists_elim fun hi => sepExists_elim fun a =>
        pure_sepConj_elim_left fun ⟨hFuel, ha, hZi, hRi, hPi, hEi, hArgs⟩ => ?_
      subst hArgs
      unfold scanState scanRodataPts
      prog_steps_block
      wp_erased_split
      · -- exit 32-bit loop -> B56 -> B59 (`wp_pow2_64`)
        intro _
        prog_steps_block
        simp only [progArch_intscanExt_symAddr, intscanSymAddr, page_add_lo12,
          pow2_shift_mod64 base hPow]
        refine Entails.trans ?_ (wp_pow2_64 (neg := neg) hPow hshlim hNoShend hReset i a (by omega) hi hZi hRi hPi hEi)
        unfold scanState scanRodataPts; sep_perm
      · -- stay in 32-bit loop: `d < base ∧ a ≤ 0x7ffffff`
        intro hStay
        have hd255 : intscanDigitVal bs[i] ≤ 255 := intscanDigitVal_le_255 bs[i]
        have ⟨hDig, haLe⟩ : intscanDigitVal bs[i] < base ∧ a ≤ 0x7ffffff := by
          by_cases hcc : (BitVec.truncate 32 (BitVec.ofNat 64 (intscanDigitVal bs[i]))).ult
              (BitVec.truncate 32 (BitVec.ofNat 64 base)) = true
          · have hD : intscanDigitVal bs[i] < base := by
              simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : base < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base < 2 ^ 32),
                Nat.mod_eq_of_lt (by omega : intscanDigitVal bs[i] < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : intscanDigitVal bs[i] < 2 ^ 32),
                decide_eq_true_eq] at hcc
              exact hcc
            refine ⟨hD, ?_⟩
            simp only [hcc, ↓reduceIte] at hStay
            by_cases hgt : 134217727 < a
            · exfalso
              have hUle : (134217727#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 a)) = true := by
                simp only [BitVec.ule, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt ha, decide_eq_true_eq]
                omega
              have hNe : (BitVec.truncate 32 (BitVec.ofNat 64 a) == 134217727#32) = false := by
                rw [beq_eq_false_iff_ne]; intro heq
                have := congrArg BitVec.toNat heq
                simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt ha] at this
                omega
              rw [hUle, hNe] at hStay; cases hStay
            · omega
          · exfalso; simp only [hcc] at hStay; cases hStay
        have hNe0 : bs[i] ≠ 0#8 := by
          intro h0; rw [h0, intscanDigitVal_zero] at hDig; omega
        have hZ1 : 0#8 ∈ bs.drop (i + 1) := mem_zero_drop_succ bs i hi hNe0 hZi
        have hi1 : i + 1 < bs.length := mem_zero_drop_lt bs (i + 1) hZ1
        have hNeShend : rpos + BitVec.ofNat 64 (i + 1) ≠ shend := hNoShend (i + 1) hi1
        prog_steps_block
        simp only [beq_eq_false_iff_ne.mpr hNeShend, Bool.false_eq_true, ↓reduceIte]
        prog_enter; prog_pure_n 2; prog_store; prog_steps 3
        prog_steps_block
        simp only [bv64_sext_u8_add_one]
        have hTblLen : bs[i + 1].toNat + 1 < tableAtom.bytes.length := by rw [tableAtom_bytes_len]; omega
        prog_steps 3
        have hAdd1 : rpos + BitVec.ofNat 64 (i + 1) + 1#64 = rpos + BitVec.ofNat 64 (i + 2) := by bv_omega
        have hMulLe : a * base ≤ 0x7ffffff * 32 := Nat.mul_le_mul haLe hBaseHi
        have hNoOvf : a * base + intscanDigitVal bs[i] < 2 ^ 64 := by omega
        have hLt32 : a * base + intscanDigitVal bs[i] < 2 ^ 32 := by omega
        simp only [val_encodeLE_w64, hAdd1, pow2_orr_32_shape base a (intscanDigitVal bs[i]) hPow hDig haLe,
          tableAtom_getElem, bv64_zext_u8_eq_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show intscanDigitVal bs[i + 1] < 2 ^ 8 by have := intscanDigitVal_le_255 bs[i + 1]; omega)]
        rw [List.drop_eq_getElem_cons hi, intscanAccum_cons_digit base a false bs[i] _ hDig] at hRi hPi hEi
        simp only [Bool.not_false, true_and, hNoOvf, ↓reduceIte] at hRi hPi hEi
        refine Entails.trans ?_ (ih (bs.length - (i + 1)) _ (by omega))
        dsimp only [inv]
        refine Entails.trans ?_ (sepExists_intro _ (i + 1))
        refine Entails.trans ?_ (sepExists_intro _ hi1)
        refine Entails.trans ?_ (sepExists_intro _ (a * base + intscanDigitVal bs[i]))
        refine pure_sepConj_intro_left ⟨rfl, hLt32, hZ1, hRi, ?_, hEi, rfl⟩ ?_
        · have hPi' : i + ((intscanAccum base (a * base + intscanDigitVal bs[i]) false (bs.drop (i + 1))).2.2 + 1) = res.consumed := hPi
          omega
        · unfold scanState scanRodataPts; sep_perm)
  refine Entails.trans ?_ (hLoop (bs.length - idx) _)
  dsimp only [inv]
  refine Entails.trans ?_ (sepExists_intro _ idx)
  refine Entails.trans ?_ (sepExists_intro _ hlt)
  refine Entails.trans ?_ (sepExists_intro _ acc)
  exact pure_sepConj_intro_left ⟨rfl, hacc, hZero, hRet, hPos, hErr, rfl⟩ (Entails.refl _)

/-- Power-of-2 shift-table lookup entry at `B50` (`+0370..+0394`). -/
public theorem wp_pow2_370 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tp f rpos shend shlim lim : BitVec 64} {dqBuf dqShend dqShlim : Dfrac}
    {bs : List (BitVec 8)} {oldErrno : BitVec 32} {PSh QSh : SepProp}
    {res : IntscanResult} {ab : AllocaId → BitVec 64}
    {base : Nat} {neg : Bool}
    (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32)
    (hshlim : shlim.msb = false)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (hReset : res.didResetShlim = false)
    (idx : Nat) (hlt : idx < bs.length) (hZero : 0#8 ∈ bs.drop idx)
    (hRet : (intscanFinish (intscanAccum base 0 false (bs.drop idx)).1
              (intscanAccum base 0 false (bs.drop idx)).2.1 neg lim).1 = res.retVal)
    (hPos : idx + (intscanAccum base 0 false (bs.drop idx)).2.2 = res.consumed)
    (hErr : (intscanFinish (intscanAccum base 0 false (bs.drop idx)).1
              (intscanAccum base 0 false (bs.drop idx)).2.1 neg lim).2.getD oldErrno = res.errnoOpt.getD oldErrno) :
    scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh (idx + 1) ⊢
      (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).wpBlk
        50 [.int .w64 (BitVec.ofNat 64 (((0x17 * base) >>> 5) &&& 7)),
            .int .w64 f, .int .w64 (BitVec.ofNat 64 base), .int .w64 lim,
            .int .w64 (BitVec.ofNat 64 (intscanDigitVal bs[idx])),
            .int .w64 (if neg then 0xffffffff#64 else 0#64),
            .int .w64 (pl.atomAddr tableAtomId &&& 18446744073709547520#64)] := by
  unfold scanState scanRodataPts intscanBlkCtx
  prog_steps_block
  simp only [progArch_intscanExt_symAddr, intscanSymAddr, page_add_lo12, pow2_shift_idx_zext32 base hPow]
  have hShLen : ((0x17 * base) >>> 5) &&& 7 < intscan_rodata_s4Atom.bytes.length :=
    pow2_shift_idx_lt9 base hPow
  prog_steps 3
  simp only [shiftAtom_getElem base hPow, bv64_zext_u8_eq_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show intscanPow2Shift base < 2 ^ 8 by rcases hPow with rfl | rfl | rfl | rfl | rfl <;> decide)]
  refine Entails.trans ?_ (wp_pow2_32 (neg := neg) hPow hshlim hNoShend hReset idx 0 (by omega) hlt hZero hRet hPos hErr)
  unfold scanState scanRodataPts; sep_perm

/-- Power-of-2 shift-index entry at `B49` (`+0360..+0370`). -/
public theorem wp_pow2_49 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tp f rpos shend shlim lim : BitVec 64} {dqBuf dqShend dqShlim : Dfrac}
    {bs : List (BitVec 8)} {oldErrno : BitVec 32} {PSh QSh : SepProp}
    {res : IntscanResult} {ab : AllocaId → BitVec 64}
    {base : Nat} {neg : Bool}
    (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32)
    (hshlim : shlim.msb = false)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (hReset : res.didResetShlim = false)
    (idx : Nat) (hlt : idx < bs.length) (hZero : 0#8 ∈ bs.drop idx)
    (hRet : (intscanFinish (intscanAccum base 0 false (bs.drop idx)).1
              (intscanAccum base 0 false (bs.drop idx)).2.1 neg lim).1 = res.retVal)
    (hPos : idx + (intscanAccum base 0 false (bs.drop idx)).2.2 = res.consumed)
    (hErr : (intscanFinish (intscanAccum base 0 false (bs.drop idx)).1
              (intscanAccum base 0 false (bs.drop idx)).2.1 neg lim).2.getD oldErrno = res.errnoOpt.getD oldErrno) :
    scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh (idx + 1) ⊢
      (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).wpBlk
        49 [.int .w64 f, .int .w64 (BitVec.ofNat 64 base), .int .w64 lim,
            .int .w64 (BitVec.ofNat 64 (intscanDigitVal bs[idx])),
            .int .w64 (if neg then 0xffffffff#64 else 0#64),
            .int .w64 (pl.atomAddr tableAtomId &&& 18446744073709547520#64)] := by
  unfold intscanBlkCtx
  prog_steps_block
  simp only [pow2_shift_idx_64 base hPow]
  exact wp_pow2_370 hPow hshlim hNoShend hReset idx hlt hZero hRet hPos hErr

/-! ## 7. General-Base Accumulation Loops (`B73`, `B67`) -/

theorem general_mul_add_32 (base acc d : Nat)
    (hBaseHi : base ≤ 36) (hacc : acc ≤ 0x071c71c6) (hd : d < base) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.ofNat 64 d) +
        BitVec.truncate 32 (BitVec.ofNat 64 acc) * BitVec.truncate 32 (BitVec.ofNat 64 base)) =
      BitVec.ofNat 64 (acc * base + d) := by
  have hMulLe : acc * base ≤ 0x071c71c6 * 36 := Nat.mul_le_mul hacc hBaseHi
  have hlt32 : acc * base + d < 2 ^ 32 := by omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : d < 2 ^ 64), Nat.mod_eq_of_lt (by omega : d < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : acc < 2 ^ 64), Nat.mod_eq_of_lt (by omega : acc < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : base < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : acc * base < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : d + acc * base < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : d + acc * base < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : acc * base + d < 2 ^ 64)]
  omega

theorem general_mul_add_64_eq (base acc d : Nat) (hacc : acc < 2 ^ 64) (hbase : base < 2 ^ 64)
    (hd : d < 2 ^ 64) (hNoOvf : acc * base + d < 2 ^ 64) :
    BitVec.ofNat 64 base * BitVec.ofNat 64 acc + BitVec.ofNat 64 d =
      BitVec.ofNat 64 (acc * base + d) := by
  have hba : base * acc = acc * base := Nat.mul_comm base acc
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hacc, Nat.mod_eq_of_lt hbase, Nat.mod_eq_of_lt hd, hba,
    Nat.mod_eq_of_lt (by omega : acc * base < 2 ^ 64),
    Nat.mod_eq_of_lt hNoOvf]

theorem general_base_zext32 (base : Nat) (hBaseHi : base ≤ 36) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 base)) =
      BitVec.ofNat 64 base := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : base < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)]

/-- 64-bit general-base accumulation loop at `B73` (`+0498..+04e0`). -/
theorem wp_general_64 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tp f rpos shend shlim lim : BitVec 64} {dqBuf dqShend dqShlim : Dfrac}
    {bs : List (BitVec 8)} {oldErrno : BitVec 32} {PSh QSh : SepProp}
    {res : IntscanResult} {ab : AllocaId → BitVec 64}
    {base : Nat} {neg : Bool}
    (hBaseLo : 2 ≤ base) (hBaseHi : base ≤ 36)
    (hshlim : shlim.msb = false)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (hReset : res.didResetShlim = false)
    (idx acc : Nat) (hacc : acc < 2 ^ 64) (hlt : idx < bs.length) (hZero : 0#8 ∈ bs.drop idx)
    (hRet : (intscanFinish (intscanAccum base acc false (bs.drop idx)).1
              (intscanAccum base acc false (bs.drop idx)).2.1 neg lim).1 = res.retVal)
    (hPos : idx + (intscanAccum base acc false (bs.drop idx)).2.2 = res.consumed)
    (hErr : (intscanFinish (intscanAccum base acc false (bs.drop idx)).1
              (intscanAccum base acc false (bs.drop idx)).2.1 neg lim).2.getD oldErrno = res.errnoOpt.getD oldErrno) :
    scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh (idx + 1) ⊢
      (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).wpBlk
        73 [.int .w64 f, .int .w64 (BitVec.ofNat 64 acc), .int .w64 (BitVec.ofNat 64 base),
            .int .w64 lim, .int .w64 (BitVec.ofNat 64 (intscanDigitVal bs[idx])),
            .int .w64 (if neg then 0xffffffff#64 else 0#64),
            .int .w64 (pl.atomAddr tableAtomId &&& 18446744073709547520#64),
            .int .w64 (BitVec.ofNat 64 base), .int .w64 (pl.atomAddr tableAtomId)] := by
  let inv : Nat → List Val → SepProp := fun fuel args =>
    ∃ₛ (i : Nat) (hi : i < bs.length) (a : Nat),
      ⌜fuel = bs.length - i ∧ a < 2 ^ 64 ∧ 0#8 ∈ bs.drop i ∧
        (intscanFinish (intscanAccum base a false (bs.drop i)).1
          (intscanAccum base a false (bs.drop i)).2.1 neg lim).1 = res.retVal ∧
        i + (intscanAccum base a false (bs.drop i)).2.2 = res.consumed ∧
        (intscanFinish (intscanAccum base a false (bs.drop i)).1
          (intscanAccum base a false (bs.drop i)).2.1 neg lim).2.getD oldErrno = res.errnoOpt.getD oldErrno ∧
        args = [.int .w64 f, .int .w64 (BitVec.ofNat 64 a), .int .w64 (BitVec.ofNat 64 base),
                .int .w64 lim, .int .w64 (BitVec.ofNat 64 (intscanDigitVal (bs[i]'hi))),
                .int .w64 (if neg then 0xffffffff#64 else 0#64),
                .int .w64 (pl.atomAddr tableAtomId &&& 18446744073709547520#64),
                .int .w64 (BitVec.ofNat 64 base), .int .w64 (pl.atomAddr tableAtomId)]⌝ ∗
      scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh (i + 1)
  have hLoop := wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased intscanProg
      (intscanExt pl tp f rpos shend shlim dqShend dqShlim PSh QSh) intscanCfg (fun o _ => onExit o))
    (lm := .erased) (envCtx := intscanExt pl tp f rpos shend shlim dqShend dqShlim PSh QSh)
    (cfg := intscanCfg) (fn := intscan_l2) (ab := ab)
    (post := (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).post)
    (tailPost := (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).tailPost)
    (onExit := fun o _ => onExit o) (loopBlk := 73) (inv := inv) (by
      intro fuel args ih
      dsimp only [inv]
      refine sepExists_elim fun i => sepExists_elim fun hi => sepExists_elim fun a =>
        pure_sepConj_elim_left fun ⟨hFuel, ha, hZi, hRi, hPi, hEi, hArgs⟩ => ?_
      subst hArgs
      unfold scanState scanRodataPts
      prog_steps_block
      wp_erased_split
      · -- `base ≤ d`: stop -> B97 -> B92 (`wp_finish_92`)
        intro hGeBase
        have hNotDig : ¬ intscanDigitVal bs[i] < base := by
          have hd255 : intscanDigitVal bs[i] ≤ 255 := intscanDigitVal_le_255 bs[i]
          simp only [BitVec.ule, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : base < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : intscanDigitVal bs[i] < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : intscanDigitVal bs[i] < 2 ^ 32), decide_eq_true_eq] at hGeBase
          omega
        rw [List.drop_eq_getElem_cons hi, intscanAccum_cons_stop base a false bs[i] _ hNotDig] at hRi hPi hEi
        prog_steps_block
        refine Entails.trans ?_ (wp_finish_92 (v := BitVec.ofNat 64 a) (val := a) (neg := neg) (idx := i)
          hshlim rfl hRi (by simpa using hPi) hEi hReset)
        unfold scanState scanRodataPts; sep_perm
      · -- `d < base`: B74 (`cbnz umulh -> B86`)
        intro hLtBase
        have hDig : intscanDigitVal bs[i] < base := by
          have hd255 : intscanDigitVal bs[i] ≤ 255 := intscanDigitVal_le_255 bs[i]
          simp only [BitVec.ule, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : base < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : intscanDigitVal bs[i] < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : intscanDigitVal bs[i] < 2 ^ 32), decide_eq_false_iff_not] at hLtBase
          omega
        prog_steps_block
        simp only [digit_and_255]
        have hHiToNat :
            (BitVec.ofNat W.w64.bits
              ((BitVec.ofNat 64 a).toNat * (BitVec.ofNat 64 base).toNat / 2 ^ W.w64.bits)).toNat =
            a * base / 2 ^ 64 := by
          have hdiv : a * base / 2 ^ 64 < 2 ^ 64 := by
            have := Nat.mul_lt_mul'' ha (show base < 2 ^ 64 by omega)
            exact Nat.div_lt_of_lt_mul (by simpa using this)
          simp only [W.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
            Nat.mod_eq_of_lt (by omega : base < 2 ^ 64), Nat.mod_eq_of_lt hdiv]
        wp_erased_split
        · -- `umulh ≠ 0`: overflow -> B86 -> B64 (`wp_ovf_drain_64`)
          intro hHiNe0
          have hDivPos : a * base / 2 ^ 64 ≠ 0 := by
            intro hz
            have heq : BitVec.ofNat W.w64.bits
                ((BitVec.ofNat 64 a).toNat * (BitVec.ofNat 64 base).toNat / 2 ^ W.w64.bits) = 0#64 := by
              apply BitVec.eq_of_toNat_eq; rw [hHiToNat, hz]; rfl
            rw [heq] at hHiNe0; cases hHiNe0
          have hOvf : ¬ a * base + intscanDigitVal bs[i] < 2 ^ 64 := by
            intro hlt64
            exact hDivPos ((mul_add_no_ovf_iff a base (intscanDigitVal bs[i]) (by omega)).mp hlt64).1
          rw [List.drop_eq_getElem_cons hi, intscanAccum_ovf_step base a bs[i] _ hDig hOvf,
            ← List.drop_eq_getElem_cons hi] at hRi hPi hEi
          rw [intscanAccum_true_ovf base a (bs.drop i)] at hRi hEi
          prog_steps_block
          refine Entails.trans ?_ (wp_ovf_drain_64 (acc := a) (neg := neg)
            hBaseLo hBaseHi hshlim hNoShend hReset i hi hZi hRi hPi hEi)
          unfold scanState scanRodataPts; sep_perm
        · -- `umulh = 0`: B75 (`b.hi -> B86`)
          intro hHiEq0
          have hDiv0 : a * base / 2 ^ 64 = 0 := by
            simp only [bne, Bool.not_eq_false', beq_iff_eq] at hHiEq0
            have := congrArg BitVec.toNat hHiEq0
            rw [hHiToNat] at this; exact this
          have hLoToNat : (BitVec.ofNat 64 base * BitVec.ofNat 64 a).toNat = (a * base) % 2 ^ 64 := by
            simp only [BitVec.toNat_mul, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : base < 2 ^ 64), Nat.mul_comm]
          have hNotDToNat : (~~~BitVec.ofNat 64 (intscanDigitVal bs[i])).toNat =
              2 ^ 64 - 1 - intscanDigitVal bs[i] := by
            simp only [BitVec.toNat_not, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : intscanDigitVal bs[i] < 2 ^ 64)]
          prog_steps_block
          wp_erased_split
          · -- `~~~d < lo`: overflow -> B86 -> B64 (`wp_ovf_drain_64`)
            intro hLoGt
            have hGtNat : 2 ^ 64 - 1 - intscanDigitVal bs[i] < (a * base) % 2 ^ 64 := by
              simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.ule, decide_eq_true_eq,
                hLoToNat, hNotDToNat] at hLoGt
              have hNe : BitVec.ofNat 64 base * BitVec.ofNat 64 a ≠
                  ~~~BitVec.ofNat 64 (intscanDigitVal bs[i]) :=
                beq_eq_false_iff_ne.mp hLoGt.2
              have hNeNat : (a * base) % 2 ^ 64 ≠ 2 ^ 64 - 1 - intscanDigitVal bs[i] := by
                intro heq; apply hNe; apply BitVec.eq_of_toNat_eq; rw [hLoToNat, hNotDToNat, heq]
              omega
            have hOvf : ¬ a * base + intscanDigitVal bs[i] < 2 ^ 64 := by
              intro hlt64
              have hle := ((mul_add_no_ovf_iff a base (intscanDigitVal bs[i]) (by omega)).mp hlt64).2
              omega
            rw [List.drop_eq_getElem_cons hi, intscanAccum_ovf_step base a bs[i] _ hDig hOvf,
              ← List.drop_eq_getElem_cons hi] at hRi hPi hEi
            rw [intscanAccum_true_ovf base a (bs.drop i)] at hRi hEi
            prog_steps_block
            refine Entails.trans ?_ (wp_ovf_drain_64 (acc := a) (neg := neg)
              hBaseLo hBaseHi hshlim hNoShend hReset i hi hZi hRi hPi hEi)
            unfold scanState scanRodataPts; sep_perm
          · -- `lo ≤ ~~~d`: no overflow -> B76 -> B77 -> B72 -> B73
            intro hLoLe
            have hLeNat : (a * base) % 2 ^ 64 ≤ 2 ^ 64 - 1 - intscanDigitVal bs[i] := by
              by_cases hC : (a * base) % 2 ^ 64 ≤ 2 ^ 64 - 1 - intscanDigitVal bs[i]
              · exact hC
              · exfalso
                have hUle : (~~~BitVec.ofNat 64 (intscanDigitVal bs[i])).ule
                    (BitVec.ofNat 64 base * BitVec.ofNat 64 a) = true := by
                  simp only [BitVec.ule, hLoToNat, hNotDToNat, decide_eq_true_eq]; omega
                have hNe : (BitVec.ofNat 64 base * BitVec.ofNat 64 a ==
                    ~~~BitVec.ofNat 64 (intscanDigitVal bs[i])) = false := by
                  rw [beq_eq_false_iff_ne]; intro heq
                  have := congrArg BitVec.toNat heq
                  rw [hLoToNat, hNotDToNat] at this; omega
                rw [hUle, hNe] at hLoLe; cases hLoLe
            have hNoOvf : a * base + intscanDigitVal bs[i] < 2 ^ 64 :=
              (mul_add_no_ovf_iff a base (intscanDigitVal bs[i]) (by omega)).mpr ⟨hDiv0, hLeNat⟩
            have hNe0 : bs[i] ≠ 0#8 := by
              intro h0; rw [h0, intscanDigitVal_zero] at hDig; omega
            have hZ1 : 0#8 ∈ bs.drop (i + 1) := mem_zero_drop_succ bs i hi hNe0 hZi
            have hi1 : i + 1 < bs.length := mem_zero_drop_lt bs (i + 1) hZ1
            have hNeShend : rpos + BitVec.ofNat 64 (i + 1) ≠ shend := hNoShend (i + 1) hi1
            prog_steps_block
            simp only [beq_eq_false_iff_ne.mpr hNeShend, Bool.false_eq_true, ↓reduceIte]
            prog_enter; prog_pure_n 2; prog_store; prog_steps 3
            prog_steps_block
            simp only [bv64_sext_u8_add_one]
            have hTblLen : bs[i + 1].toNat + 1 < tableAtom.bytes.length := by rw [tableAtom_bytes_len]; omega
            prog_steps 3
            have hAdd1 : rpos + BitVec.ofNat 64 (i + 1) + 1#64 = rpos + BitVec.ofNat 64 (i + 2) := by bv_omega
            simp only [val_encodeLE_w64, hAdd1,
              general_mul_add_64_eq base a (intscanDigitVal bs[i]) ha (by omega) (by omega) hNoOvf,
              tableAtom_getElem, bv64_zext_u8_eq_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (show intscanDigitVal bs[i + 1] < 2 ^ 8 by have := intscanDigitVal_le_255 bs[i + 1]; omega)]
            rw [List.drop_eq_getElem_cons hi, intscanAccum_cons_digit base a false bs[i] _ hDig] at hRi hPi hEi
            simp only [Bool.not_false, true_and, hNoOvf, ↓reduceIte] at hRi hPi hEi
            refine Entails.trans ?_ (ih (bs.length - (i + 1)) _ (by omega))
            dsimp only [inv]
            refine Entails.trans ?_ (sepExists_intro _ (i + 1))
            refine Entails.trans ?_ (sepExists_intro _ hi1)
            refine Entails.trans ?_ (sepExists_intro _ (a * base + intscanDigitVal bs[i]))
            refine pure_sepConj_intro_left ⟨rfl, hNoOvf, hZ1, hRi, ?_, hEi, rfl⟩ ?_
            · have hPi' : i + ((intscanAccum base (a * base + intscanDigitVal bs[i]) false (bs.drop (i + 1))).2.2 + 1) = res.consumed := hPi
              omega
            · unfold scanState scanRodataPts; sep_perm)
  refine Entails.trans ?_ (hLoop (bs.length - idx) _)
  dsimp only [inv]
  refine Entails.trans ?_ (sepExists_intro _ idx)
  refine Entails.trans ?_ (sepExists_intro _ hlt)
  refine Entails.trans ?_ (sepExists_intro _ acc)
  exact pure_sepConj_intro_left ⟨rfl, hacc, hZero, hRet, hPos, hErr, rfl⟩ (Entails.refl _)

/-- 32-bit fast general-base accumulation loop at `B67` (`+044c..+047c`). -/
public theorem wp_general_32 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tp f rpos shend shlim lim : BitVec 64} {dqBuf dqShend dqShlim : Dfrac}
    {bs : List (BitVec 8)} {oldErrno : BitVec 32} {PSh QSh : SepProp}
    {res : IntscanResult} {ab : AllocaId → BitVec 64}
    {base : Nat} {neg : Bool}
    (hBaseLo : 2 ≤ base) (hBaseHi : base ≤ 36)
    (hshlim : shlim.msb = false)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (hReset : res.didResetShlim = false)
    (idx acc : Nat) (hacc : acc < 2 ^ 32) (hlt : idx < bs.length) (hZero : 0#8 ∈ bs.drop idx)
    (hRet : (intscanFinish (intscanAccum base acc false (bs.drop idx)).1
              (intscanAccum base acc false (bs.drop idx)).2.1 neg lim).1 = res.retVal)
    (hPos : idx + (intscanAccum base acc false (bs.drop idx)).2.2 = res.consumed)
    (hErr : (intscanFinish (intscanAccum base acc false (bs.drop idx)).1
              (intscanAccum base acc false (bs.drop idx)).2.1 neg lim).2.getD oldErrno = res.errnoOpt.getD oldErrno) :
    scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh (idx + 1) ⊢
      (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).wpBlk
        67 [.int .w64 f, .int .w64 (BitVec.ofNat 64 acc), .int .w64 (BitVec.ofNat 64 base),
            .int .w64 lim, .int .w64 (BitVec.ofNat 64 (intscanDigitVal bs[idx])),
            .int .w64 (if neg then 0xffffffff#64 else 0#64),
            .int .w64 (pl.atomAddr tableAtomId &&& 18446744073709547520#64),
            .int .w64 (pl.atomAddr tableAtomId), .int .w64 119304646#64] := by
  let inv : Nat → List Val → SepProp := fun fuel args =>
    ∃ₛ (i : Nat) (hi : i < bs.length) (a : Nat),
      ⌜fuel = bs.length - i ∧ a < 2 ^ 32 ∧ 0#8 ∈ bs.drop i ∧
        (intscanFinish (intscanAccum base a false (bs.drop i)).1
          (intscanAccum base a false (bs.drop i)).2.1 neg lim).1 = res.retVal ∧
        i + (intscanAccum base a false (bs.drop i)).2.2 = res.consumed ∧
        (intscanFinish (intscanAccum base a false (bs.drop i)).1
          (intscanAccum base a false (bs.drop i)).2.1 neg lim).2.getD oldErrno = res.errnoOpt.getD oldErrno ∧
        args = [.int .w64 f, .int .w64 (BitVec.ofNat 64 a), .int .w64 (BitVec.ofNat 64 base),
                .int .w64 lim, .int .w64 (BitVec.ofNat 64 (intscanDigitVal (bs[i]'hi))),
                .int .w64 (if neg then 0xffffffff#64 else 0#64),
                .int .w64 (pl.atomAddr tableAtomId &&& 18446744073709547520#64),
                .int .w64 (pl.atomAddr tableAtomId), .int .w64 119304646#64]⌝ ∗
      scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh (i + 1)
  have hLoop := wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased intscanProg
      (intscanExt pl tp f rpos shend shlim dqShend dqShlim PSh QSh) intscanCfg (fun o _ => onExit o))
    (lm := .erased) (envCtx := intscanExt pl tp f rpos shend shlim dqShend dqShlim PSh QSh)
    (cfg := intscanCfg) (fn := intscan_l2) (ab := ab)
    (post := (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).post)
    (tailPost := (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).tailPost)
    (onExit := fun o _ => onExit o) (loopBlk := 67) (inv := inv) (by
      intro fuel args ih
      dsimp only [inv]
      refine sepExists_elim fun i => sepExists_elim fun hi => sepExists_elim fun a =>
        pure_sepConj_elim_left fun ⟨hFuel, ha, hZi, hRi, hPi, hEi, hArgs⟩ => ?_
      subst hArgs
      unfold scanState scanRodataPts
      prog_steps_block
      wp_erased_split
      · -- exit 32-bit loop -> B70 -> B73 (`wp_general_64`)
        intro _
        prog_steps_block
        simp only [progArch_intscanExt_symAddr, intscanSymAddr, page_add_lo12,
          general_base_zext32 base hBaseHi]
        refine Entails.trans ?_ (wp_general_64 (neg := neg) hBaseLo hBaseHi hshlim hNoShend hReset i a (by omega) hi hZi hRi hPi hEi)
        unfold scanState scanRodataPts; sep_perm
      · -- stay in 32-bit loop: `d < base ∧ a ≤ 0x071c71c6`
        intro hStay
        have hd255 : intscanDigitVal bs[i] ≤ 255 := intscanDigitVal_le_255 bs[i]
        have ⟨hDig, haLe⟩ : intscanDigitVal bs[i] < base ∧ a ≤ 0x071c71c6 := by
          by_cases hcc : (BitVec.truncate 32 (BitVec.ofNat 64 (intscanDigitVal bs[i]))).ult
              (BitVec.truncate 32 (BitVec.ofNat 64 base)) = true
          · have hD : intscanDigitVal bs[i] < base := by
              simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : base < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base < 2 ^ 32),
                Nat.mod_eq_of_lt (by omega : intscanDigitVal bs[i] < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : intscanDigitVal bs[i] < 2 ^ 32),
                decide_eq_true_eq] at hcc
              exact hcc
            refine ⟨hD, ?_⟩
            simp only [hcc, ↓reduceIte] at hStay
            by_cases hgt : 119304646 < a
            · exfalso
              have hUle : (119304646#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 a)) = true := by
                simp only [BitVec.ule, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt ha, decide_eq_true_eq]
                omega
              have hNe : (BitVec.truncate 32 (BitVec.ofNat 64 a) == 119304646#32) = false := by
                rw [beq_eq_false_iff_ne]; intro heq
                have := congrArg BitVec.toNat heq
                simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt ha] at this
                omega
              rw [hUle, hNe] at hStay; cases hStay
            · omega
          · exfalso; simp only [hcc] at hStay; cases hStay
        have hNe0 : bs[i] ≠ 0#8 := by
          intro h0; rw [h0, intscanDigitVal_zero] at hDig; omega
        have hZ1 : 0#8 ∈ bs.drop (i + 1) := mem_zero_drop_succ bs i hi hNe0 hZi
        have hi1 : i + 1 < bs.length := mem_zero_drop_lt bs (i + 1) hZ1
        have hNeShend : rpos + BitVec.ofNat 64 (i + 1) ≠ shend := hNoShend (i + 1) hi1
        prog_steps_block
        simp only [beq_eq_false_iff_ne.mpr hNeShend, Bool.false_eq_true, ↓reduceIte]
        prog_enter; prog_pure_n 2; prog_store; prog_steps 3
        prog_steps_block
        simp only [bv64_sext_u8_add_one]
        have hTblLen : bs[i + 1].toNat + 1 < tableAtom.bytes.length := by rw [tableAtom_bytes_len]; omega
        prog_steps 3
        have hAdd1 : rpos + BitVec.ofNat 64 (i + 1) + 1#64 = rpos + BitVec.ofNat 64 (i + 2) := by bv_omega
        have hMulLe : a * base ≤ 0x071c71c6 * 36 := Nat.mul_le_mul haLe hBaseHi
        have hNoOvf : a * base + intscanDigitVal bs[i] < 2 ^ 64 := by omega
        have hLt32 : a * base + intscanDigitVal bs[i] < 2 ^ 32 := by omega
        simp only [val_encodeLE_w64, hAdd1, general_mul_add_32 base a (intscanDigitVal bs[i]) hBaseHi haLe hDig,
          tableAtom_getElem, bv64_zext_u8_eq_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show intscanDigitVal bs[i + 1] < 2 ^ 8 by have := intscanDigitVal_le_255 bs[i + 1]; omega)]
        rw [List.drop_eq_getElem_cons hi, intscanAccum_cons_digit base a false bs[i] _ hDig] at hRi hPi hEi
        simp only [Bool.not_false, true_and, hNoOvf, ↓reduceIte] at hRi hPi hEi
        refine Entails.trans ?_ (ih (bs.length - (i + 1)) _ (by omega))
        dsimp only [inv]
        refine Entails.trans ?_ (sepExists_intro _ (i + 1))
        refine Entails.trans ?_ (sepExists_intro _ hi1)
        refine Entails.trans ?_ (sepExists_intro _ (a * base + intscanDigitVal bs[i]))
        refine pure_sepConj_intro_left ⟨rfl, hLt32, hZ1, hRi, ?_, hEi, rfl⟩ ?_
        · have hPi' : i + ((intscanAccum base (a * base + intscanDigitVal bs[i]) false (bs.drop (i + 1))).2.2 + 1) = res.consumed := hPi
          omega
        · unfold scanState scanRodataPts; sep_perm)
  refine Entails.trans ?_ (hLoop (bs.length - idx) _)
  dsimp only [inv]
  refine Entails.trans ?_ (sepExists_intro _ idx)
  refine Entails.trans ?_ (sepExists_intro _ hlt)
  refine Entails.trans ?_ (sepExists_intro _ acc)
  exact pure_sepConj_intro_left ⟨rfl, hacc, hZero, hRet, hPos, hErr, rfl⟩ (Entails.refl _)


end VerifiedLibraries.MuslRust.ScanIntV5
