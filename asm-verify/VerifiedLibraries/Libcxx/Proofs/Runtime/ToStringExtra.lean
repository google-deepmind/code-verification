/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms
public import VerifiedLibraries.Libcxx.Proofs.Pure.DecimalFormat
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.ToString
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy

import ProofLib.Arm64.ABI.DeriveFnSpecs
import ProofLib.Arm64.V5
import ProofLib.Arm64.Object.PlacementTransport
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.ToStringUintDecomp
import VerifiedLibraries.Libcxx.Generated.ToStringLongLongDecomp

/-!
# LLVM `libc++` `std::__1::to_string` Extra Integer Overload Proofs (`VerifiedLibraries.Libcxx.Proofs.Runtime.ToStringExtra`)

Placement-generic ProofLib V5 Tier 0 (`MidProg`) machine-code proofs (`CallSpec`, `FnSpecAt`,
`AbiCallOk`, and `@[fn_spec]` symbol theorems) for the four additional integer `std::__1::to_string`
overloads in `VerifiedLibraries.Libcxx.Generated.LibcxxAtoms`:

1. `std::__1::to_string(unsigned int)` (`string_std_1_to_string_s136Atom`, `40` insns, `sret` `x8`)
2. `std::__1::to_string(long long)` (`string_std_1_to_string_s135Atom`, `126` insns, `sret` `x8`)
3. `std::__1::to_string(long)` (`string_std_1_to_stringAtom`, `126` insns, transported via `pullPlacement0`)
4. `std::__1::to_string(unsigned long long)` (`string_std_1_to_string_s138Atom`, `105` insns, transported via `pullPlacement0`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx.Generated.ToStringUintDecomp
open VerifiedLibraries.Libcxx.Generated.ToStringLongLongDecomp

/-! ## 1. Pure `int64_t` Decimal Formatting Model & Public Specifications -/

public section

/-- Canonical signed base-10 ASCII representation of a 64-bit two's-complement integer
    (matching `std::__1::to_string(long long)` and `std::__1::to_string(long)`). -/
@[expose] def decimalBytesInt64 (val : BitVec 64) : List (BitVec 8) :=
  if val.toInt < 0 then
    0x2d#8 :: decimalBytesNat (-val.toInt).toNat
  else
    decimalBytesNat val.toNat

theorem decimalBytesInt64_nonneg {val : BitVec 64} (h : 0 ≤ val.toInt) :
    decimalBytesInt64 val = decimalBytesNat val.toNat := by
  simp [decimalBytesInt64, show ¬ (val.toInt < 0) by omega]

theorem decimalBytesInt64_neg {val : BitVec 64} (h : val.toInt < 0) :
    decimalBytesInt64 val = 0x2d#8 :: decimalBytesNat (-val).toNat := by
  have hge : 2 ^ 63 ≤ val.toNat := by
    rw [BitVec.toInt_eq_toNat_cond] at h
    split at h <;> omega
  have h1 : val.toInt = (val.toNat : Int) - 2 ^ 64 := by
    rw [BitVec.toInt_eq_toNat_cond]
    split
    · omega
    · rfl
  have hbv : (-val).toNat = 2 ^ 64 - val.toNat := by
    rw [BitVec.toNat_neg]
    have hlt64 : val.toNat < 2 ^ 64 := val.isLt
    exact Nat.mod_eq_of_lt (by omega)
  have hneg : (-val.toInt).toNat = (-val).toNat := by omega
  simp [decimalBytesInt64, h, hneg]

theorem decimalBytesInt64_length_ge_1 (val : BitVec 64) :
    1 ≤ (decimalBytesInt64 val).length := by
  unfold decimalBytesInt64
  split
  · simp
  · exact decimalBytesNat_length_ge_one val.toNat

theorem decimalBytesInt64_length_le_20 (val : BitVec 64) :
    (decimalBytesInt64 val).length ≤ 20 := by
  unfold decimalBytesInt64
  split
  · next h =>
    have hge : 2 ^ 63 ≤ val.toNat := by
      rw [BitVec.toInt_eq_toNat_cond] at h
      split at h <;> omega
    have h1 : val.toInt = (val.toNat : Int) - 2 ^ 64 := by
      rw [BitVec.toInt_eq_toNat_cond]
      split
      · omega
      · rfl
    have hlt64 : val.toNat < 2 ^ 64 := val.isLt
    have hpos : 0 < (-val.toInt).toNat := by omega
    have hlt19 : (-val.toInt).toNat < 10 ^ 19 := by omega
    have hlen : (decimalBytesNat (-val.toInt).toNat).length ≤ 19 := by
      rw [decimalBytesNat_pos_eq hpos]
      exact decimalBytesPos_length_le_pow 19 _ hlt19 (by omega)
    simp only [List.length_cons]
    omega
  · next h =>
    have hlt : val.toNat < 2 ^ 63 := by
      rw [BitVec.toInt_eq_toNat_cond] at h
      split at h
      · omega
      · exfalso; omega
    have hlt19 : val.toNat < 10 ^ 19 := by omega
    by_cases hz : val.toNat = 0
    · simp [decimalBytesNat, hz]
    · rw [decimalBytesNat_pos_eq (by omega)]
      have := decimalBytesPos_length_le_pow 19 _ hlt19 (by omega)
      omega

theorem decimalBytesInt64_length_le_sso (val : BitVec 64) :
    (decimalBytesInt64 val).length ≤ 22 :=
  Nat.le_trans (decimalBytesInt64_length_le_20 val) (by omega)

theorem decimalBytesInt64_no_nul (val : BitVec 64) :
    (0#8 : BitVec 8) ∉ decimalBytesInt64 val := by
  unfold decimalBytesInt64
  split
  · simp only [List.mem_cons, not_or]
    exact ⟨by decide, decimalBytesNat_no_nul _⟩
  · exact decimalBytesNat_no_nul _

/-- V2 `CallSpec` for `std::__1::to_string(unsigned int)` (`string_std_1_to_string_s136Atom`,
    `stackNeed := 64`, indirect `sret` return in `x8`). Always constructs an SSO
    `LibcxxStringSsoAt` (`1..10` bytes) with zero heap allocation. -/
@[expose] def toStringUintSpec (val : BitVec 32) : CallSpec :=
  .sret1 (stackNeed := 64)
    (pre := fun sretPtr x0 =>
      ⌜x0.truncate 32 = val ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      ptsToUninit sretPtr 24)
    (post := fun sretPtr _ =>
      LibcxxStringSsoAt sretPtr (decimalBytesNat val.toNat))

/-- V2 `CallSpec` for `std::__1::to_string(long long)` (`string_std_1_to_string_s135Atom`) and
    `std::__1::to_string(long)` (`string_std_1_to_stringAtom`, `stackNeed := 80`, indirect `sret`
    return in `x8`). Always constructs an SSO `LibcxxStringSsoAt` (`1..20` bytes) with zero heap
    allocation. -/
@[expose] def toStringLongLongSpec (val : BitVec 64) : CallSpec :=
  .sret1 (stackNeed := 80)
    (pre := fun sretPtr x0 =>
      ⌜x0 = val ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      ptsToUninit sretPtr 24)
    (post := fun sretPtr _ =>
      LibcxxStringSsoAt sretPtr (decimalBytesInt64 val))

end -- public section

/-! ## 2. Shared Pure & V5 Callee Helpers -/

private def pow10_64Val (i : Nat) : BitVec 64 :=
  if i = 0 then 0#64 else BitVec.ofNat 64 (10 ^ i)

private def pow10_64Bytes : List (BitVec 8) :=
  ((List.range 20).map pow10_64Val).flatMap AsmCore.leBytes64

private theorem pow10_64Atom_bytes_eq : std_1_itoa_pow10_64Atom.bytes = pow10_64Bytes := by
  decide +kernel

private theorem pow10_64Bytes_length : pow10_64Bytes.length = 160 := by
  decide +kernel

private theorem pow10_64Bytes_slice (i : Nat) (hi : i < 20) :
    (pow10_64Bytes.drop (8 * i)).take 8 = AsmCore.leBytes64 (pow10_64Val i) := by
  have h : ∀ j : Fin 20,
      (pow10_64Bytes.drop (8 * j.val)).take 8 = AsmCore.leBytes64 (pow10_64Val j.val) := by
    decide +kernel
  exact h ⟨i, hi⟩

private theorem digitsBase10Atom_bytes_eq :
    std_1_itoa_digits_base_10Atom.bytes = digitsBase10Table := by
  decide +kernel

private theorem rodata_pow10_64_pts {pl : LinkPlacement} :
    RODataAtomLoaded std_1_itoa_pow10_64Atom pl ⊢
      ptsTo (pl.atomAddr std_1_itoa_pow10_64Atom.id) .discarded pow10_64Bytes := by
  have h := RODataAtomLoaded.to_ptsTo_slice (atom := std_1_itoa_pow10_64Atom) (pl := pl)
    (off := 0) (len := 160) (by decide) (by decide +kernel) (by decide)
  rw [pow10_64Atom_bytes_eq, List.drop_zero, ← pow10_64Bytes_length, List.take_length,
    BitVec.add_zero] at h
  exact h

private theorem rodata_digits_base10_pts {pl : LinkPlacement} :
    RODataAtomLoaded std_1_itoa_digits_base_10Atom pl ⊢
      ptsTo (pl.atomAddr std_1_itoa_digits_base_10Atom.id) .discarded digitsBase10Table := by
  have h := RODataAtomLoaded.to_ptsTo_slice (atom := std_1_itoa_digits_base_10Atom) (pl := pl)
    (off := 0) (len := 200) (by decide) (by decide +kernel) (by decide)
  rw [digitsBase10Atom_bytes_eq, List.drop_zero, ← digitsBase10Table_length, List.take_length,
    BitVec.add_zero] at h
  exact h

private def base10U32V4Spec (ccId : CallConvId) (u : BitVec 32) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 2 1
    (fun xs => match xs with
      | [dst, w] =>
        ⌜w.truncate 32 = u ∧ dst.toNat + 10 ≤ 2 ^ 64⌝ ∗ ptsToUninit dst 10
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [dst, _], [ret] =>
        let bs := decimalBytesNat u.toNat
        ⌜ret = dst + BitVec.ofNat 64 bs.length⌝ ∗
        ptsTo dst .full bs ∗
        ptsToUninit (dst + BitVec.ofNat 64 bs.length) (10 - bs.length)
      | _, _ => ⌜False⌝)

private def memcpyUninitV4Spec (ccId : CallConvId) (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 3 1
    (fun xs => match xs with
      | [dst, src, n] =>
        ⌜bs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst n.toNat ∗ ptsTo src .full bs
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [dst, src, _], [ret] =>
        ptsTo dst .full bs ∗ ptsTo src .full bs ∗ ⌜ret = dst⌝
      | _, _ => ⌜False⌝)

private theorem bv64_add_no_wrap {a : BitVec 64} {n : Nat} (h : a.toNat + n ≤ 2 ^ 64)
    (k : Nat) (hk : k < n) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem bv64_add_no_wrap_le {a : BitVec 64} {n : Nat} (h : a.toNat + n < 2 ^ 64)
    (k : Nat) (hk : k ≤ n) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-! ## 3. `std::__1::to_string(unsigned int)` (`string_std_1_to_string_s136Atom`) -/

private theorem toStringUint_wp
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {val : BitVec 32}
    (hExtBase : ext.calls 0 1 (base10U32V4Spec 1 val))
    (hExtMc : ext.calls 1 2 (memcpyUninitV4Spec 2 (decimalBytesNat val.toNat)))
    (sretPtr x0 : BitVec 64) (hx0 : x0.truncate 32 = val) (hsret : sretPtr.toNat + 24 ≤ 2 ^ 64) :
    ptsToUninit sretPtr 24 ⊢
      wpProgCall arm64V4Arch .erased
        (MidProg.add MidProg.empty 10
          { fn := toStringUint_l2, cc := 0,
            abPred := FrameChunksAbLayout toStringUint_hints.frameSize toStringUint_hints.chunks })
        ext { tlsBase := 0#64 } (fun o _ => onExit o) 10 0
        ([x0, sretPtr].map (Val.int .w64))
        (fun rets => matchGprList 0 rets fun _ => LibcxxStringSsoAt sretPtr (decimalBytesNat val.toNat)) := by
  let bs := decimalBytesNat val.toNat
  have hlen_ge : 1 ≤ bs.length := decimalBytesNat_length_ge_one val.toNat
  have hlen_le : bs.length ≤ 10 := decimalBytesNat_u32_length_le val.toNat val.isLt
  have hsretSplit : ptsToUninit sretPtr 24 ⊢
      ptsToUninit sretPtr 1 ∗
      ptsToUninit (sretPtr + 1#64) bs.length ∗
      ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 1)) 1 ∗
      ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) := by
    have h1 : (24 : Nat) = 1 + (bs.length + (1 + (22 - bs.length))) := by omega
    rw [h1, ptsToUninit_add (by omega), ptsToUninit_add (by omega), ptsToUninit_add (by omega)]
    have ha1 : sretPtr + 1#64 + BitVec.ofNat 64 bs.length = sretPtr + BitVec.ofNat 64 (bs.length + 1) := by
      bv_omega
    have ha2 : sretPtr + BitVec.ofNat 64 (bs.length + 1) + 1#64 = sretPtr + BitVec.ofNat 64 (bs.length + 2) := by
      bv_omega
    rw [ha1, ha2]; sep_perm
  refine Entails.trans hsretSplit ?_
  prog_inline
  intro ab _
  prog_alloca_split (ab 0) into [5, 10, 1]
  dsimp only [AllocaSlot.size]
  change ((ptsToUninit sretPtr 1 ∗ ptsToUninit (sretPtr + 1#64) bs.length ∗
    ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 1)) 1 ∗
    ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ∗
    ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗
    ((ptsToUninit (ab 0) 5 ∗ ptsToUninit (ab 0 + 5#64) 10 ∗ ptsToUninit (ab 0 + 15#64) 1) ∗ emp)) ⊢ _
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗
    (ptsToUninit sretPtr 1 ∗ ptsToUninit (sretPtr + 1#64) bs.length ∗
     ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 1)) 1 ∗
     ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
     ptsToUninit (ab 0) 5 ∗ ptsToUninit (ab 0 + 5#64) 10 ∗ ptsToUninit (ab 0 + 15#64) 1)) ?_
  refine pure_sepConj_elim_left fun hab16 => ?_
  prog_steps_block
  -- Call 1: __base_10_u32(ab 0 + 5, w0)
  prog_ext_call! hExtBase => r0
  · exact ⟨by simpa using hx0, by have := bv64_add_no_wrap hab16 5 (by omega); omega⟩
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜r0 = ab 0 + 5#64 + BitVec.ofNat 64 bs.length⌝ ∗
    (ptsTo (ab 0 + 5#64) .full bs ∗
     ptsToUninit (ab 0 + 5#64 + BitVec.ofNat 64 bs.length) (10 - bs.length) ∗
     ptsToUninit sretPtr 1 ∗ ptsToUninit (sretPtr + 1#64) bs.length ∗
     ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 1)) 1 ∗
     ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
     ptsToUninit (ab 0) 5 ∗ ptsToUninit (ab 0 + 15#64) 1)) ?_
  refine pure_sepConj_elim_left fun hr0 => ?_
  subst hr0
  have hdiff : ab 0 + 5#64 + BitVec.ofNat 64 bs.length - (ab 0 + 5#64) = BitVec.ofNat 64 bs.length := by
    bv_omega
  prog_steps_block
  -- Branch 1: cmn len, #9 (overflow check, always false since len ≤ 10)
  rw [ProofLib.Core.V5.ite_false_branch (by
    rw [hdiff]
    simp only [evalOvfPred, W.bits, BitVec.toNat_ofNat, decide_eq_false_iff_not]
    omega)]
  prog_steps_block
  -- Branch 2: cmp len, #22 (long-string check, always false since len ≤ 10 ≤ 22)
  rw [ProofLib.Core.V5.ite_false_branch (by
    rw [hdiff]
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]
    omega)]
  prog_steps
  -- Simplify `(ab 0 + 5 + bs.length) - (ab 0 + 5)` to `BitVec.ofNat 64 bs.length`
  simp only [hdiff]
  have hlen_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have htag : BitVec.truncate 8 (BitVec.truncate 32 (BitVec.ofNat 64 bs.length) <<< 1) =
      BitVec.ofNat 8 (bs.length * 2) := bv32_sso_tag_lsl1
  rw [htag]
  have hmcLen : ptsToUninit (sretPtr + 1#64) bs.length =
      ptsToUninit (sretPtr + 1#64) (BitVec.ofNat 64 bs.length).toNat := by
    rw [hlen_toNat]
  rw [hmcLen]
  -- Call 2: memcpy(sretPtr + 1, ab 0 + 5, len)
  prog_ext_call! hExtMc => r1
  · refine ⟨hlen_toNat.symm, ?_, ?_⟩
    · have h1 : (sretPtr + 1#64).toNat = sretPtr.toNat + 1 := bv64_add_no_wrap hsret 1 (by omega)
      omega
    · have h5 : (ab 0 + 5#64).toNat = (ab 0).toNat + 5 := bv64_add_no_wrap hab16 5 (by omega)
      omega
  refine Entails.trans (by sep_perm : _ ⊢ ⌜r1 = sretPtr + 1#64⌝ ∗
    (ptsTo (sretPtr + 1#64) .full bs ∗ ptsTo (ab 0 + 5#64) .full bs ∗
     ptsTo sretPtr .full (Val.encodeLE MemW.w8 (Val.int W.w8 (BitVec.ofNat 8 (bs.length * 2)))) ∗
     ptsToUninit (ab 0 + 5#64 + BitVec.ofNat 64 bs.length) (10 - bs.length) ∗
     ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 1)) 1 ∗
     ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
     ptsToUninit (ab 0) 5 ∗ ptsToUninit (ab 0 + 15#64) 1)) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  prog_steps
  -- Reclaim stack buffer: ab 0 [5] + bs [len] + [10 - len] + [1] = 16 bytes
  have hStackReclaim :
      (ptsTo (ab 0 + 5#64) .full bs ∗
       (ptsToUninit (ab 0) 5 ∗
        ptsToUninit (ab 0 + 5#64 + BitVec.ofNat 64 bs.length) (10 - bs.length) ∗
        ptsToUninit (ab 0 + 15#64) 1)) ⊢ |==> ptsToUninit (ab 0) 16 := by
    refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full (ab 0 + 5#64) bs) (bupd_intro _)) ?_
    refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
    have h10 : ptsToUninit (ab 0 + 5#64) bs.length ∗
        ptsToUninit (ab 0 + 5#64 + BitVec.ofNat 64 bs.length) (10 - bs.length) ⊢
        ptsToUninit (ab 0 + 5#64) 10 := by
      have hsum : bs.length + (10 - bs.length) = 10 := by omega
      rw [← ptsToUninit_add (by omega), hsum]; exact Entails.rfl
    have h15 : ptsToUninit (ab 0) 5 ∗ ptsToUninit (ab 0 + 5#64) 10 ⊢ ptsToUninit (ab 0) 15 := by
      rw [show (15 : Nat) = 5 + 10 from rfl, ptsToUninit_add (by omega)]; exact Entails.rfl
    have h16 : ptsToUninit (ab 0) 15 ∗ ptsToUninit (ab 0 + 15#64) 1 ⊢ ptsToUninit (ab 0) 16 := by
      rw [show (16 : Nat) = 15 + 1 from rfl, ptsToUninit_add (by omega)]; exact Entails.rfl
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit (ab 0) 5 ∗
       (ptsToUninit (ab 0 + 5#64) bs.length ∗
        ptsToUninit (ab 0 + 5#64 + BitVec.ofNat 64 bs.length) (10 - bs.length))) ∗
      ptsToUninit (ab 0 + 15#64) 1) ?_
    refine Entails.trans (sepConj_mono (sepConj_mono_right _ h10) Entails.rfl) ?_
    exact Entails.trans (sepConj_mono h15 Entails.rfl) h16
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (ab 0 + 5#64) .full bs ∗
     (ptsToUninit (ab 0) 5 ∗
      ptsToUninit (ab 0 + 5#64 + BitVec.ofNat 64 bs.length) (10 - bs.length) ∗
      ptsToUninit (ab 0 + 15#64) 1)) ∗
    (ptsTo sretPtr .full [BitVec.ofNat 8 (bs.length * 2)] ∗
     ptsTo (sretPtr + 1#64) .full bs ∗
     ptsTo (sretPtr + BitVec.ofNat 64 (bs.length + 1)) .full [0#8] ∗
     ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length))) ?_
  refine Entails.trans (sepConj_mono hStackReclaim (bupd_intro _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
  dsimp only [midAllocaRes, allocaRes, toStringUint_l2, matchGprList, AllocaSlot.size]
  change _ ⊢ (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) ∗
    LibcxxStringSsoAt sretPtr bs
  unfold LibcxxStringSsoAt ptsToU8
  have hle22 : bs.length ≤ 22 := by omega
  refine Entails.trans (by sep_perm : _ ⊢
    (emp ∗ (ptsToUninit (ab 0) 16 ∗ emp)) ∗
    (emp ∗ (ptsTo sretPtr .full [BitVec.ofNat 8 (bs.length * 2)] ∗
            ptsTo (sretPtr + 1#64) .full bs ∗
            ptsTo (sretPtr + BitVec.ofNat 64 (bs.length + 1)) .full [0#8] ∗
            ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)))) ?_
  exact sepConj_mono (sepConj_mono (pure_intro hab16) Entails.rfl)
    (sepConj_mono (pure_intro hle22) Entails.rfl)

public section

/-- `AbiCallOk` contract for `std::__1::to_string(unsigned int)`
    (`string_std_1_to_string_s136Atom`, `stackNeed := 64`), proved on ProofLib V5 Tier 0 (`MidProg`). -/
theorem toStringUint_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_to_string_s136Atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded string_std_1_to_string_s136Atom pl)
    (hnonweak_b10 : pl.undefWeak "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" = false)
    (hsym_b10 : pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" =
      pl.atomAddr std_1_itoa_base_10_u32Atom.id)
    (hcode_b10 : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro_tbl : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 32)
    (hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (decimalBytesNat val.toNat))) :
    AbiCallOk onExit (pl.atomAddr string_std_1_to_string_s136Atom.id) ctx
      (toStringUintSpec val).toAbiSpec := by
  let symAddr : SymId → BitVec 64 := fun s =>
    if s = 10 then pl.atomAddr string_std_1_to_string_s136Atom.id
    else if s = 0 then pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj"
    else if s = 1 then pl.symAddr "memcpy"
    else 0#64
  let stackOf : SymId → Nat := fun s => if s = 10 then 64 else 0
  let ext0 : Arm64EnvCtx := Arm64EnvCtx.empty symAddr toStringUint_ccTable
  let ext1 : Arm64EnvCtx := ProofLib.Arm64.V5.Arm64EnvCtx.withCall ext0 0 1 (base10U32V4Spec 1 val)
  let ext : Arm64EnvCtx := ProofLib.Arm64.V5.Arm64EnvCtx.withCall ext1 1 2 (memcpyUninitV4Spec 2 (decimalBytesNat val.toNat))
  have hb10 : AbiCallOk onExit (pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj") ctx
      (base10U32Spec val) := by
    rw [hsym_b10]
    exact base10U32_abi_ok hcode_b10 hro_tbl hsym_tbl val
  have hExt0 : Arm64ExtSound onExit ctx ext0 stackOf .sysv :=
    arm64ExtSound_empty symAddr toStringUint_ccTable stackOf
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr hExt0 rfl (Nat.le_refl 0)
      (fun rb => by dsimp only [base10U32Spec, aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by dsimp only [base10U32Spec, aapcs64GprVals]; exact Entails.rfl)
      hb10
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr hExt1 rfl (Nat.le_refl 0)
      (fun rb => by dsimp only [memcpyUninitSpec, aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by dsimp only [memcpyUninitSpec, aapcs64GprVals]; exact Entails.rfl)
      hmc
  let prog : MidProg := MidProg.add MidProg.empty 10
    { fn := toStringUint_l2, cc := 0,
      abPred := FrameChunksAbLayout toStringUint_hints.frameSize toStringUint_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExtSound) rfl ?_
    intro envCtx hSym _ hConv hEnv
    have hLo := toStringUint_lowerSoundWith onExit pl ctx envCtx 0 (fun _ => 0)
      hcode hven (fun _ _ => Nat.le_refl 0) ?_
    · exact hLo
    · intro desc calleeCc sig spec hMem hLk hSig hCall
      simp only [toStringUint_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · refine ⟨?_, ?_⟩
        · simp [LinkPlacement.isUndefWeakTarget, hnonweak_b10]
        · have hFn := hEnv 0 1 calleeCc sig spec hLk hSig hCall
          simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ext, ext1, ext0,
            ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr] using hFn
      · refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        have hFn := hEnv 1 2 calleeCc sig spec hLk hSig hCall
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ext, ext1, ext0,
          ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr] using hFn
  have hExtBase : ext.calls 0 1 (base10U32V4Spec 1 val) := Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  have hExtMc : ext.calls 1 2 (memcpyUninitV4Spec 2 (decimalBytesNat val.toNat)) := Or.inl ⟨rfl, rfl, rfl⟩
  have hOk := abiCallOk_of_wpProgCall_sret (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 1)
    (abiSpec := (toStringUintSpec val).toAbiSpec)
    hLinked rfl (Nat.le_refl 64)
    (fun sretPtr xs => match xs with
      | [x0] => ⌜x0.truncate 32 = val ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 24
      | _ => ⌜False⌝)
    (fun sretPtr _ => LibcxxStringSsoAt sretPtr (decimalBytesNat val.toNat))
    (fun rb => by dsimp only [toStringUintSpec, CallSpec.sret1, CallSpec.toAbiSpec, CallSig.readArgs, CallSig.sret, RegLoc.read, aapcs64GprVals]; exact Entails.rfl)
    (fun rb rb' => by dsimp only [toStringUintSpec, CallSpec.sret1, CallSpec.toAbiSpec, CallSig.readArgs, CallSig.readRets, CallSig.sret, RegLoc.read, aapcs64GprVals]; exact Entails.rfl)
    (fun sretPtr xs hLen => by
      match xs, hLen with
      | [x0], _ =>
        refine Entails.trans (sepConj_elim_right _ _) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, hsret⟩ => ?_
        exact toStringUint_wp hExtBase hExtMc sretPtr x0 hx0 hsret)
  exact hOk

/-- V2 `FnSpecAt` contract for `std::__1::to_string(unsigned int)`
    (`string_std_1_to_string_s136Atom`, `stackNeed := 64`). -/
theorem toStringUint_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_to_string_s136Atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded string_std_1_to_string_s136Atom pl)
    (hnonweak_b10 : pl.undefWeak "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" = false)
    (hsym_b10 : pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" =
      pl.atomAddr std_1_itoa_base_10_u32Atom.id)
    (hcode_b10 : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro_tbl : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 32)
    (hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (decimalBytesNat val.toNat))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr string_std_1_to_string_s136Atom.id)
      (toStringUintSpec val) :=
  fnSpecAt_of_abiCallOk
    (toStringUint_abi_ok hcode hven hnonweak_b10 hsym_b10 hcode_b10 hro_tbl hsym_tbl val hmc)

/-- Symbol-addressed `@[fn_spec]` contract for `_ZNSt3__19to_stringEj`. -/
@[fn_spec "_ZNSt3__19to_stringEj"]
theorem toStringUint_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "_ZNSt3__19to_stringEj" = pl.atomAddr string_std_1_to_string_s136Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_to_string_s136Atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded string_std_1_to_string_s136Atom pl)
    (hnonweak_b10 : pl.undefWeak "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" = false)
    (hsym_b10 : pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" =
      pl.atomAddr std_1_itoa_base_10_u32Atom.id)
    (hcode_b10 : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro_tbl : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 32)
    (hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (decimalBytesNat val.toNat))) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__19to_stringEj") ctx
      (toStringUintSpec val).toAbiSpec :=
  hsym ▸ toStringUint_abi_ok hcode hven hnonweak_b10 hsym_b10 hcode_b10 hro_tbl hsym_tbl val hmc

end -- public section

/-! ## 4. `std::__1::to_string(long long)` (`string_std_1_to_string_s135Atom`) -/

private abbrev toStringLongLongProg : MidProg :=
  MidProg.add MidProg.empty 10
    { fn := toStringLongLong_l2, cc := 0,
      abPred := FrameChunksAbLayout toStringLongLong_hints.frameSize toStringLongLong_hints.chunks }

private theorem decodeLE_w64_leBytes64 (v : BitVec 64) :
    Val.decodeLE .w64 (AsmCore.leBytes64 v) = .int .w64 v := by
  simp only [Val.decodeLE, AtomSep.Pure.word64OfBytesLE_leBytes64]

private theorem decodeLE_w16_leBytes16 (v : BitVec 16) :
    Val.decodeLE .w16 (AsmCore.leBytes16 v) = .int .w16 v := by
  simp only [Val.decodeLE, AtomSep.Pure.word16OfBytesLE_leBytes16]

private theorem bvClz_go_le_of_lsb0 {n : Nat} {v : BitVec n} (h0 : v.getLsbD 0 = true) :
    ∀ k, 1 ≤ k → bvClz.go v k ≤ n - 1
  | 0, hk => by omega
  | 1, _ => by simp [bvClz.go, h0]
  | k + 2, _ => by
    unfold bvClz.go
    split
    · omega
    · exact bvClz_go_le_of_lsb0 h0 (k + 1) (by omega)

private theorem bvClz_or_one_le_63 (x : BitVec 64) : bvClz (x ||| 1#64) ≤ 63 :=
  bvClz_go_le_of_lsb0 (by simp) 64 (by omega)

private theorem frameChunksAb_toStringLongLong_align {ab : AllocaId → BitVec 64}
    (hab : FrameChunksAbLayout toStringLongLong_hints.frameSize toStringLongLong_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  rcases hab with ⟨sp0, hspAl, hEq⟩
  have hab0 : ab 0 = sp0 + BitVec.ofInt 64 (-80) := by
    rw [hEq]; rfl
  rw [hab0]
  have h1 : BitVec.ofInt 64 (-80) = BitVec.ofNat 64 (2 ^ 64 - 80) := by decide
  rw [h1, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem bv64_align16_add12_or1 {a : BitVec 64} (h : a.toNat % 16 = 0) :
    ((a + 12#64) ||| 1#64) = a + 13#64 := by
  have h4 : (a + 12#64).toNat % 4 = 0 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  rw [bv64_align4_or_1 h4]; bv_omega

private theorem bv64_msb_iff_toInt_neg (v : BitVec 64) :
    v.toInt < 0 ↔ (v &&& 0x8000000000000000#64 == 0#64) = false := by
  have hmask : (v &&& 0x8000000000000000#64 == 0#64) = !v.msb := by
    cases hm : v.msb
    · have heq : v &&& 0x8000000000000000#64 = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
        by_cases h63 : i = 63
        · have hmsb : v.getLsbD 63 = false := by simpa [BitVec.msb_eq_getLsbD_last] using hm
          rw [h63, hmsb]; rfl
        · have h0 : (0x8000000000000000#64 : BitVec 64).getLsbD i = false := by
            have : ∀ j : Fin 64, j.val ≠ 63 → (0x8000000000000000#64 : BitVec 64).getLsbD j.val = false := by
              decide
            exact this ⟨i, hi⟩ h63
          rw [h0, Bool.and_false]
      simp [heq]
    · have hne : v &&& 0x8000000000000000#64 ≠ 0#64 := by
        intro heq
        have h63 := congrArg (fun x : BitVec 64 => x.getLsbD 63) heq
        have hmsb : v.getLsbD 63 = true := by simpa [BitVec.msb_eq_getLsbD_last] using hm
        have h1 : (0x8000000000000000#64 : BitVec 64).getLsbD 63 = true := by decide
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hmsb, h1, Bool.and_true] at h63
        cases h63
      simp [hne]
  rw [hmask]
  have hneg : v.toInt < 0 ↔ v.msb = true := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.msb_eq_decide]
    split <;> simp <;> omega
  rw [hneg]
  cases v.msb <;> simp

private theorem bv64_pow10_check_not_lt (mag : BitVec 64) (hmag : mag.toNat ≤ 2 ^ 63) :
    let c := bvClz (mag ||| 1#64)
    let t := ((64#32 - (BitVec.ofNat 64 c).truncate 32) * 1233#32) >>> 12
    t.toNat < 20 ∧
    (19#64 : BitVec 64).slt
      ((t - 0#32 - (if mag.ult (pow10_64Val t.toNat) then 1#32 else 0#32) + 1#32).zeroExtend 64) = false := by
  intro c t
  have hc : c ≤ 63 := bvClz_or_one_le_63 mag
  have hb : 64#32 - (BitVec.ofNat 64 c).truncate 32 = BitVec.ofNat 32 (64 - c) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have ht_nat : t.toNat = (64 - c) * 1233 / 4096 := by
    dsimp only [t]; rw [hb]
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  have ht_lt : t.toNat < 20 := by omega
  refine ⟨ht_lt, ?_⟩
  have h19 : t.toNat = 19 → mag.ult (pow10_64Val t.toNat) = true := by
    intro h19eq
    rw [h19eq]
    have hp19 : pow10_64Val 19 = BitVec.ofNat 64 (10 ^ 19) := rfl
    rw [hp19]
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
    omega
  have h0 : t.toNat = 0 → mag.ult (pow10_64Val t.toNat) = false := by
    intro h0eq
    rw [h0eq]
    have hp0 : pow10_64Val 0 = 0#64 := rfl
    rw [hp0]
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]
    omega
  cases hult : mag.ult (pow10_64Val t.toNat)
  · have hne19 : t.toNat ≠ 19 := fun h => by have := h19 h; rw [hult] at this; cases this
    have hres : (t - 0#32 - 0#32 + 1#32).zeroExtend 64 = BitVec.ofNat 64 (t.toNat + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hres]
    have hle : t.toNat + 1 ≤ 19 := by omega
    have hlt64 : t.toNat + 1 < 2 ^ 64 := by omega
    simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt64, decide_eq_false_iff_not]
    intro hlt; split at hlt <;> split at hlt <;> omega
  · have hne0 : t.toNat ≠ 0 := fun h => by have := h0 h; rw [hult] at this; cases this
    have hres : (t - 0#32 - 1#32 + 1#32).zeroExtend 64 = BitVec.ofNat 64 t.toNat := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    simp only [↓reduceIte]
    rw [hres]
    have hlt64 : t.toNat < 2 ^ 64 := by omega
    simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt64, decide_eq_false_iff_not]
    intro hlt; split at hlt <;> split at hlt <;> omega

/-- Block 9 join (`+0x17c`): copy `bs := decimalBytesInt64 val` from `ab 0 + 12` into SSO `sretPtr`,
    write tag byte and trailing NUL, and reclaim the 32-byte local stack buffer. -/
private theorem toStringLongLong_ssoFinish
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {val : BitVec 64}
    {ab : AllocaId → BitVec 64} {sretPtr : BitVec 64}
    (hExtMc : ext.calls 3 2 (memcpyUninitV4Spec 2 (decimalBytesInt64 val)))
    (hsret : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hab32 : (ab 0).toNat + 32 ≤ 2 ^ 64) :
    let bs := decimalBytesInt64 val
    (ptsTo (ab 0 + 12#64) .full bs ∗
     ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 bs.length) (20 - bs.length) ∗
     ptsToUninit (ab 0) 12 ∗
     ptsToUninit sretPtr 1 ∗
     ptsToUninit (sretPtr + 1#64) bs.length ∗
     ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 1)) 1 ∗
     ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased toStringLongLongProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } toStringLongLong_l2 ab
        (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep toStringLongLong_l2.allocas ab ∗
          matchGprList 0 rets fun _ => LibcxxStringSsoAt sretPtr bs))
        (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep toStringLongLong_l2.allocas ab ∗
          matchGprList 0 rets fun _ => LibcxxStringSsoAt sretPtr bs))
        (fun o _ => onExit o) 9
        [Val.int .w64 (ab 0 + 12#64 + BitVec.ofNat 64 bs.length), Val.int .w64 sretPtr] := by
  intro bs
  have hlen_ge : 1 ≤ bs.length := decimalBytesInt64_length_ge_1 val
  have hlen_le : bs.length ≤ 20 := decimalBytesInt64_length_le_20 val
  have hdiff : ab 0 + 12#64 + BitVec.ofNat 64 bs.length - (ab 0 + 12#64) = BitVec.ofNat 64 bs.length := by
    bv_omega
  prog_steps_block
  -- Branch 1: cmn len, #9 (dead, len ≤ 20)
  rw [ProofLib.Core.V5.ite_false_branch (by
    rw [hdiff]
    simp only [evalOvfPred, W.bits, BitVec.toNat_ofNat, decide_eq_false_iff_not]
    omega)]
  prog_steps_block
  -- Branch 2: cmp len, #22 (dead, len ≤ 20 ≤ 22)
  rw [ProofLib.Core.V5.ite_false_branch (by
    rw [hdiff]
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]
    omega)]
  prog_steps
  simp only [hdiff]
  have hlen_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have htag : BitVec.truncate 8 (BitVec.truncate 32 (BitVec.ofNat 64 bs.length) <<< 1) =
      BitVec.ofNat 8 (bs.length * 2) := bv32_sso_tag_lsl1
  rw [htag]
  have hmcLen : ptsToUninit (sretPtr + 1#64) bs.length =
      ptsToUninit (sretPtr + 1#64) (BitVec.ofNat 64 bs.length).toNat := by
    rw [hlen_toNat]
  rw [hmcLen]
  -- Call memcpy(sretPtr + 1, ab 0 + 12, len)
  prog_ext_call! hExtMc => r1
  · refine ⟨hlen_toNat.symm, ?_, ?_⟩
    · have h1 : (sretPtr + 1#64).toNat = sretPtr.toNat + 1 := bv64_add_no_wrap hsret 1 (by omega)
      omega
    · have h12 : (ab 0 + 12#64).toNat = (ab 0).toNat + 12 := bv64_add_no_wrap hab32 12 (by omega)
      omega
  refine Entails.trans (by
    dsimp only [Val.encodeLE]
    sep_perm : _ ⊢ ⌜r1 = sretPtr + 1#64⌝ ∗
    (ptsTo (sretPtr + 1#64) .full bs ∗ ptsTo (ab 0 + 12#64) .full bs ∗
     ptsTo sretPtr .full [BitVec.ofNat 8 (bs.length * 2)] ∗
     ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 bs.length) (20 - bs.length) ∗
     ptsToUninit (ab 0) 12 ∗
     ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 1)) 1 ∗
     ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length))) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  prog_steps
  -- Reclaim 32-byte stack buffer: ab 0 [12] + bs [len] + [20 - len] = 32
  have hStackReclaim :
      (ptsTo (ab 0 + 12#64) .full bs ∗
       (ptsToUninit (ab 0) 12 ∗
        ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 bs.length) (20 - bs.length))) ⊢
      |==> ptsToUninit (ab 0) 32 := by
    refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full (ab 0 + 12#64) bs) (bupd_intro _)) ?_
    refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
    have h20 : ptsToUninit (ab 0 + 12#64) bs.length ∗
        ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 bs.length) (20 - bs.length) ⊢
        ptsToUninit (ab 0 + 12#64) 20 := by
      have hsum : bs.length + (20 - bs.length) = 20 := by omega
      rw [← ptsToUninit_add (by omega), hsum]; exact Entails.rfl
    have h32 : ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 12#64) 20 ⊢ ptsToUninit (ab 0) 32 := by
      rw [show (32 : Nat) = 12 + 20 from rfl, ptsToUninit_add (by omega)]; exact Entails.rfl
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit (ab 0) 12 ∗
      (ptsToUninit (ab 0 + 12#64) bs.length ∗
       ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 bs.length) (20 - bs.length))) ?_
    exact Entails.trans (sepConj_mono_right _ h20) h32
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (ab 0 + 12#64) .full bs ∗
     (ptsToUninit (ab 0) 12 ∗
      ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 bs.length) (20 - bs.length))) ∗
    (ptsTo sretPtr .full [BitVec.ofNat 8 (bs.length * 2)] ∗
     ptsTo (sretPtr + 1#64) .full bs ∗
     ptsTo (sretPtr + BitVec.ofNat 64 (bs.length + 1)) .full [0#8] ∗
     ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length))) ?_
  refine Entails.trans (sepConj_mono hStackReclaim (bupd_intro _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
  dsimp only [midAllocaRes, allocaRes, toStringLongLong_l2, matchGprList, AllocaSlot.size]
  change _ ⊢ (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗ emp) ∗
    LibcxxStringSsoAt sretPtr bs
  unfold LibcxxStringSsoAt ptsToU8
  have hle22 : bs.length ≤ 22 := by omega
  refine Entails.trans (by sep_perm : _ ⊢
    (emp ∗ (ptsToUninit (ab 0) 32 ∗ emp)) ∗
    (emp ∗ (ptsTo sretPtr .full [BitVec.ofNat 8 (bs.length * 2)] ∗
            ptsTo (sretPtr + 1#64) .full bs ∗
            ptsTo (sretPtr + BitVec.ofNat 64 (bs.length + 1)) .full [0#8] ∗
            ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)))) ?_
  exact sepConj_mono (sepConj_mono (pure_intro hab32) Entails.rfl)
    (sepConj_mono (pure_intro hle22) Entails.rfl)

private theorem wpOps_load_digits10
    {P_prog : MidProg} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {digitsAddr : BitVec 64} {d : Nat} {F : SepProp}
    (hd : d < 100)
    (hAddr : (envGet env addrVar).as64 = digitsAddr + BitVec.ofNat 64 (2 * d))
    (hCont : (ptsTo digitsAddr .discarded digitsBase10Table ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P_prog envCtx cfg onExit)
        .erased envCtx cfg ab onExit rest (.int .w16 (twoDigitU16 d) :: env) k) :
    (ptsTo digitsAddr .discarded digitsBase10Table ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P_prog envCtx cfg onExit)
        .erased envCtx cfg ab onExit (.load .w16 addrVar :: rest) env k := by
  refine wpOps_load_slice_erased
    (A := progArch arm64V4Arch .erased P_prog envCtx cfg onExit)
    (w := .w16) (off := 2 * d) hAddr (by dsimp only [MemW.bytes]; rw [digitsBase10Table_length]; omega) ?_
  have hdec : Val.decodeLE .w16 ((digitsBase10Table.drop (2 * d)).take 2) = .int .w16 (twoDigitU16 d) := by
    rw [digitsBase10Table_slice d hd, ← leBytes16_twoDigitU16 d hd, decodeLE_w16_leBytes16]
  rw [show MemW.w16.bytes = 2 from rfl, hdec]
  exact hCont

private theorem wpOps_load_digits10_2
    {P_prog : MidProg} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {digitsAddr : BitVec 64} {d : Nat} {A B : SepProp}
    (hd : d < 100)
    (hAddr : (envGet env addrVar).as64 = digitsAddr + BitVec.ofNat 64 (2 * d))
    (hCont : (ptsTo digitsAddr .discarded digitsBase10Table ∗ (A ∗ B)) ⊢
      wpOps (progArch arm64V4Arch .erased P_prog envCtx cfg onExit)
        .erased envCtx cfg ab onExit rest (.int .w16 (twoDigitU16 d) :: env) k) :
    (A ∗ ptsTo digitsAddr .discarded digitsBase10Table ∗ B) ⊢
      wpOps (progArch arm64V4Arch .erased P_prog envCtx cfg onExit)
        .erased envCtx cfg ab onExit (.load .w16 addrVar :: rest) env k :=
  Entails.trans (by sep_perm) (wpOps_load_digits10 hd hAddr hCont)

private theorem evalBinOp_mulhU_w64 (a b : BitVec 64) :
    evalBinOp BinOp.mulhU W.w64 a b =
      BitVec.truncate 64 ((BitVec.zeroExtend 128 a * BitVec.zeroExtend 128 b) >>> 64) := by
  apply BitVec.eq_of_toNat_eq
  dsimp only [evalBinOp, W.bits]
  simp only [BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat]
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hb : b.toNat < 2 ^ 64 := b.isLt
  have ha128 : a.toNat < 2 ^ 128 := by omega
  have hb128 : b.toNat < 2 ^ 128 := by omega
  have hprod : a.toNat * b.toNat < 2 ^ 128 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt ha hb) (by decide)
  rw [Nat.mod_eq_of_lt ha128, Nat.mod_eq_of_lt hb128, Nat.mod_eq_of_lt hprod,
    Nat.shiftRight_eq_div_pow]

/-- Block 8 join (`+0xd4`): format `rem < 10^10` as 10 ASCII decimal digits into `curPtr`,
    append to `pref`, and finish via `toStringLongLong_ssoFinish`. -/
private theorem toStringLongLong_tenDigits
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {val : BitVec 64}
    {ab : AllocaId → BitVec 64} {sretPtr digitsAddr : BitVec 64}
    (hSymDigits : ext.symAddr 2 = digitsAddr)
    (hExtMc : ext.calls 3 2 (memcpyUninitV4Spec 2 (decimalBytesInt64 val)))
    (hsret : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hab32 : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (pref : List (BitVec 8)) (rem : BitVec 64)
    (hprefLen : pref.length ≤ 10) (hremLt : rem.toNat < 10000000000)
    (hEqBs : pref ++ tenDigitBytes rem.toNat = decimalBytesInt64 val) :
    let bs := decimalBytesInt64 val
    (ptsTo digitsAddr .discarded digitsBase10Table ∗
     ptsTo (ab 0 + 12#64) .full pref ∗
     ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 pref.length) (20 - pref.length) ∗
     ptsToUninit (ab 0) 12 ∗
     ptsToUninit sretPtr 1 ∗
     ptsToUninit (sretPtr + 1#64) bs.length ∗
     ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 1)) 1 ∗
     ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased toStringLongLongProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } toStringLongLong_l2 ab
        (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep toStringLongLong_l2.allocas ab ∗
          matchGprList 0 rets fun _ => LibcxxStringSsoAt sretPtr bs))
        (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep toStringLongLong_l2.allocas ab ∗
          matchGprList 0 rets fun _ => LibcxxStringSsoAt sretPtr bs))
        (fun o _ => onExit o) 8
        [Val.int .w64 (ab 0 + 12#64 + BitVec.ofNat 64 pref.length), Val.int .w64 sretPtr, Val.int .w64 rem] := by
  intro bs
  let curPtr := ab 0 + 12#64 + BitVec.ofNat 64 pref.length
  let m := rem.toNat
  let d0 := m / 100000000
  let m1 := m % 100000000
  let d1 := m1 / 1000000
  let m2 := m1 % 1000000
  let d2 := m2 / 10000
  let m3 := m2 % 10000
  let d3 := m3 / 100
  let d4 := m3 % 100
  have hd0 : d0 < 100 := by omega
  have hm1 : m1 < 100000000 := Nat.mod_lt _ (by omega)
  have hd1 : d1 < 100 := by omega
  have hm2 : m2 < 1000000 := Nat.mod_lt _ (by omega)
  have hd2 : d2 < 100 := by omega
  have hm3 : m3 < 10000 := Nat.mod_lt _ (by omega)
  have hd3 : d3 < 100 := by omega
  have hd4 : d4 < 100 := Nat.mod_lt _ (by omega)
  -- Pre-prove all pure bitvector / arithmetic facts BEFORE `prog_enter` so `omega` / `bv_omega`
  -- never scan `hk_eq` / `toStringLongLong_l2` in the local context.
  have hrem_eq : rem = BitVec.ofNat 64 m := BitVec.eq_of_toNat_eq (by simp [m])
  have hd0_bv : evalBinOp BinOp.mulhU W.w64 rem 0xabcc77118461cefd#64 >>> 26 = BitVec.ofNat 64 d0 := by
    rw [evalBinOp_mulhU_w64, hrem_eq]
    exact bv_umulh_div100m_u34 hremLt
  have hm1_bv : rem.truncate 32 - (BitVec.ofNat 64 d0).truncate 32 * 0x05f5e100#32 = BitVec.ofNat 32 m1 := by
    rw [bv32_trunc64_ofNat (by omega)]
    have hrem32 : rem.truncate 32 = BitVec.ofNat 32 d0 * 0x05f5e100#32 + BitVec.ofNat 32 m1 := by
      have hdiv : rem.toNat = d0 * 100000000 + m1 := by omega
      have h1 : rem.truncate 32 = BitVec.ofNat 32 (d0 * 100000000 + m1) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hdiv]
      rw [h1, BitVec.ofNat_add, BitVec.ofNat_mul]
    rw [hrem32, BitVec.add_comm, BitVec.add_sub_cancel]
  have hm1_zext : (BitVec.ofNat 32 m1).zeroExtend 64 = BitVec.ofNat 64 m1 := bv64_zext32_ofNat (by omega)
  have hd1_bv : (BitVec.ofNat 64 m1 * 0x431bde83#64) >>> 50 = BitVec.ofNat 64 d1 := bv_div1m_v1_64 hm1
  have hm2_bv : BitVec.ofNat 32 m1 - (BitVec.ofNat 64 d1).truncate 32 * 0x000f4240#32 = BitVec.ofNat 32 m2 := by
    rw [bv32_trunc64_ofNat (by omega)]; exact bv32_msub_1000000 (by omega)
  have hm2_zext : (BitVec.ofNat 32 m2).zeroExtend 64 = BitVec.ofNat 64 m2 := bv64_zext32_ofNat (by omega)
  have hd2_bv : (BitVec.ofNat 64 m2 * 0xd1b71759#64) >>> 45 = BitVec.ofNat 64 d2 := bv_div10k_v1_64 hm2
  have hm3_bv : BitVec.ofNat 32 m2 - (BitVec.ofNat 64 d2).truncate 32 * 0x00002710#32 = BitVec.ofNat 32 m3 := by
    rw [bv32_trunc64_ofNat (by omega)]; exact bv32_msub_10000 (by omega)
  have hd3_bv : (((BitVec.ofNat 32 m3 >>> 2) &&& 0x3fff#32) * 0x147b#32) >>> 17 = BitVec.ofNat 32 d3 :=
    bv_div100_ubfx hm3
  have hd4_bv : BitVec.ofNat 32 m3 - BitVec.ofNat 32 d3 * 100#32 = BitVec.ofNat 32 d4 :=
    bv32_msub_100 (by omega)
  have hd3_zext : (BitVec.ofNat 32 d3).zeroExtend 64 = BitVec.ofNat 64 d3 := bv64_zext32_ofNat (by omega)
  have hd4_zext : (BitVec.ofNat 32 d4).zeroExtend 64 = BitVec.ofNat 64 d4 := bv64_zext32_ofNat (by omega)
  have hd4_mask : BitVec.ofNat 64 d4 &&& 0xffff#64 = BitVec.ofNat 64 d4 :=
    bv64_and_ffff_ofNat (by omega : d4 < 65536)
  have hbsLen : bs.length = pref.length + 10 := by
    dsimp only [bs]; rw [← hEqBs, List.length_append, tenDigitBytes_length]
  have hendAddr : curPtr + 10#64 = ab 0 + 12#64 + BitVec.ofNat 64 bs.length := by
    dsimp only [curPtr]; rw [hbsLen]; bv_omega
  have henc : ∀ k, k < 100 → Val.encodeLE MemW.w16 (Val.int W.w16 (twoDigitU16 k)) = twoDigitBytes k := fun k hk => by
    rw [← leBytes16_twoDigitU16 k hk]; rfl
  have hCombine :
      (ptsTo (ab 0 + 12#64) .full pref ∗
       ptsTo curPtr .full (Val.encodeLE MemW.w16 (Val.int W.w16 (twoDigitU16 d0))) ∗
       ptsTo (curPtr + 2#64) .full (Val.encodeLE MemW.w16 (Val.int W.w16 (twoDigitU16 d1))) ∗
       ptsTo (curPtr + 4#64) .full (Val.encodeLE MemW.w16 (Val.int W.w16 (twoDigitU16 d2))) ∗
       ptsTo (curPtr + 6#64) .full (Val.encodeLE MemW.w16 (Val.int W.w16 (twoDigitU16 d3))) ∗
       ptsTo (curPtr + 8#64) .full (Val.encodeLE MemW.w16 (Val.int W.w16 (twoDigitU16 d4)))) ⊢
      ptsTo (ab 0 + 12#64) .full bs := by
    rw [henc d0 hd0, henc d1 hd1, henc d2 hd2, henc d3 hd3, henc d4 hd4]
    have hp1 : ptsTo curPtr .full (twoDigitBytes d0) ∗ ptsTo (curPtr + 2#64) .full (twoDigitBytes d1) =
        ptsTo curPtr .full (twoDigitBytes d0 ++ twoDigitBytes d1) :=
      (ptsTo_append (by simp [twoDigitBytes_length])).symm
    have hp2 : ptsTo curPtr .full (twoDigitBytes d0 ++ twoDigitBytes d1) ∗ ptsTo (curPtr + 4#64) .full (twoDigitBytes d2) =
        ptsTo curPtr .full (twoDigitBytes d0 ++ twoDigitBytes d1 ++ twoDigitBytes d2) :=
      (ptsTo_append (by simp [twoDigitBytes_length])).symm
    have hp3 : ptsTo curPtr .full (twoDigitBytes d0 ++ twoDigitBytes d1 ++ twoDigitBytes d2) ∗
        ptsTo (curPtr + 6#64) .full (twoDigitBytes d3) =
        ptsTo curPtr .full (twoDigitBytes d0 ++ twoDigitBytes d1 ++ twoDigitBytes d2 ++ twoDigitBytes d3) :=
      (ptsTo_append (by simp [twoDigitBytes_length])).symm
    have hp4 : ptsTo curPtr .full (twoDigitBytes d0 ++ twoDigitBytes d1 ++ twoDigitBytes d2 ++ twoDigitBytes d3) ∗
        ptsTo (curPtr + 8#64) .full (twoDigitBytes d4) =
        ptsTo curPtr .full (tenDigitBytes m) := by
      have h : ptsTo curPtr .full (twoDigitBytes d0 ++ twoDigitBytes d1 ++ twoDigitBytes d2 ++ twoDigitBytes d3) ∗
          ptsTo (curPtr + 8#64) .full (twoDigitBytes d4) =
          ptsTo curPtr .full (twoDigitBytes d0 ++ twoDigitBytes d1 ++ twoDigitBytes d2 ++ twoDigitBytes d3 ++ twoDigitBytes d4) :=
        (ptsTo_append (by simp [twoDigitBytes_length])).symm
      simpa [tenDigitBytes, d0, d1, d2, d3, d4, m1, m2, m3, List.append_assoc] using h
    have hp5 : ptsTo (ab 0 + 12#64) .full pref ∗ ptsTo curPtr .full (tenDigitBytes m) =
        ptsTo (ab 0 + 12#64) .full bs := by
      dsimp only [bs, curPtr]; rw [← hEqBs]
      exact (ptsTo_append (by rw [tenDigitBytes_length]; omega)).symm
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (ab 0 + 12#64) .full pref ∗
      ((((ptsTo curPtr .full (twoDigitBytes d0) ∗ ptsTo (curPtr + 2#64) .full (twoDigitBytes d1)) ∗
          ptsTo (curPtr + 4#64) .full (twoDigitBytes d2)) ∗
         ptsTo (curPtr + 6#64) .full (twoDigitBytes d3)) ∗
        ptsTo (curPtr + 8#64) .full (twoDigitBytes d4))) ?_
    rw [hp1, hp2, hp3, hp4, hp5]; exact Entails.rfl
  have hRemUninit : ptsToUninit (curPtr + 10#64) (20 - (pref.length + 10)) =
      ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 bs.length) (20 - bs.length) := by
    rw [hendAddr, hbsLen]
  have hendAddr' : ab 0 + 12#64 + BitVec.ofNat 64 pref.length + 10#64 =
      ab 0 + 12#64 + BitVec.ofNat 64 bs.length := hendAddr
  -- Split the 20 - pref.length uninit bytes into five 2-byte slots + trailing slack
  have hcurSplit : ptsToUninit curPtr (20 - pref.length) ⊢
      ptsToUninit curPtr 2 ∗
      ptsToUninit (curPtr + 2#64) 2 ∗
      ptsToUninit (curPtr + 4#64) 2 ∗
      ptsToUninit (curPtr + 6#64) 2 ∗
      ptsToUninit (curPtr + 8#64) 2 ∗
      ptsToUninit (curPtr + 10#64) (20 - (pref.length + 10)) := by
    have hsum : 20 - pref.length = 2 + (2 + (2 + (2 + (2 + (20 - (pref.length + 10)))))) := by omega
    rw [hsum, ptsToUninit_add (by omega), ptsToUninit_add (by omega), ptsToUninit_add (by omega),
      ptsToUninit_add (by omega), ptsToUninit_add (by omega)]
    have ha4 : curPtr + 2#64 + 2#64 = curPtr + 4#64 := by bv_omega
    have ha6 : curPtr + 4#64 + 2#64 = curPtr + 6#64 := by bv_omega
    have ha8 : curPtr + 6#64 + 2#64 = curPtr + 8#64 := by bv_omega
    have ha10 : curPtr + 8#64 + 2#64 = curPtr + 10#64 := by bv_omega
    rw [ha4, ha6, ha8, ha10]; exact Entails.rfl
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hcurSplit))) ?_
  prog_enter
  -- Abstract `toStringLongLongProg` and the `wpTerm` continuation during the 94-op body
  -- so rewrites never traverse `toStringLongLong_l2` in the kernel.
  generalize hk_eq : (fun env' =>
    wpTerm (progArch arm64V4Arch .erased toStringLongLongProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext 8
      (wpBlockTerm (progArch arm64V4Arch .erased toStringLongLongProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } toStringLongLong_l2 ab
        (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep toStringLongLong_l2.allocas ab ∗
          matchGprList 0 rets fun _ => LibcxxStringSsoAt sretPtr bs))
        (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep toStringLongLong_l2.allocas ab ∗
          matchGprList 0 rets fun _ => LibcxxStringSsoAt sretPtr bs))
        (fun o _ => onExit o))
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep toStringLongLong_l2.allocas ab ∗
        matchGprList 0 rets fun _ => LibcxxStringSsoAt sretPtr bs))
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep toStringLongLong_l2.allocas ab ∗
        matchGprList 0 rets fun _ => LibcxxStringSsoAt sretPtr bs))
      (Term.br 9 [0, 90]) env') = kTerm
  generalize hP_eq : toStringLongLongProg = P_prog
  -- Chunk 1: compute d0 = m / 10^8 and m1 = m % 10^8 (24 pure ops)
  prog_pure_n 24
  rw [hd0_bv, hm1_bv]
  -- Chunk 2: compute d1 = m1 / 10^6, m2 = m1 % 10^6
  prog_pure_n 8
  rw [hm1_zext, hd1_bv, hm2_bv]
  -- Chunk 3: compute d2 = m2 / 10^4, m3 = m2 % 10^4, and addr for d0
  prog_pure_n 15
  have hSym2 : (progArch arm64V4Arch .erased P_prog ext { tlsBase := 0#64 }
      (fun o _ => onExit o)).symAddr ext 2 = digitsAddr := hSymDigits
  rw [hm2_zext, hd2_bv, hm3_bv, hSym2, bv64_shl1_ofNat hd0]
  -- Load 0 (d0) + ubfx + Store 0 (curPtr)
  refine wpOps_load_digits10 hd0 rfl ?_
  prog_pure_n 4
  prog_store
  -- Load 1 (d1) + mul + Store 1 (curPtr + 2)
  prog_pure_n 4
  rw [bv64_shl1_ofNat hd1]
  refine wpOps_load_digits10_2 hd1 rfl ?_
  prog_pure_n 3
  prog_store
  -- Load 2 (d2) + lshr 17 (d3) + Store 2 (curPtr + 4)
  prog_pure_n 3
  rw [bv64_shl1_ofNat hd2]
  refine wpOps_load_digits10_2 hd2 rfl ?_
  prog_pure_n 5
  rw [hd3_bv]
  prog_store
  -- msub (d4) + Load 3 (d3) + Store 3 (curPtr + 6)
  prog_pure_n 7
  rw [hd4_bv, hd3_zext, bv64_shl1_ofNat hd3]
  refine wpOps_load_digits10_2 hd3 rfl ?_
  prog_pure_n 2
  prog_store
  -- and 0xffff + Load 4 (d4) + Store 4 (curPtr + 8)
  prog_pure_n 5
  rw [hd4_zext, hd4_mask, bv64_shl1_ofNat hd4]
  refine wpOps_load_digits10_2 hd4 rfl ?_
  prog_pure_n 2
  prog_store
  -- Jump to Block 9 (curPtr + 10)
  prog_pure_n 2
  dsimp only [wpOps]
  subst hk_eq
  clear hP_eq
  prog_term
  rw [hRemUninit, hendAddr']
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo digitsAddr .discarded digitsBase10Table ∗
    ((ptsTo (ab 0 + 12#64) .full pref ∗
      ptsTo curPtr .full (Val.encodeLE MemW.w16 (Val.int W.w16 (twoDigitU16 d0))) ∗
      ptsTo (curPtr + 2#64) .full (Val.encodeLE MemW.w16 (Val.int W.w16 (twoDigitU16 d1))) ∗
      ptsTo (curPtr + 4#64) .full (Val.encodeLE MemW.w16 (Val.int W.w16 (twoDigitU16 d2))) ∗
      ptsTo (curPtr + 6#64) .full (Val.encodeLE MemW.w16 (Val.int W.w16 (twoDigitU16 d3))) ∗
      ptsTo (curPtr + 8#64) .full (Val.encodeLE MemW.w16 (Val.int W.w16 (twoDigitU16 d4)))) ∗
     (ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 bs.length) (20 - bs.length) ∗
      ptsToUninit (ab 0) 12 ∗
      ptsToUninit sretPtr 1 ∗
      ptsToUninit (sretPtr + 1#64) bs.length ∗
      ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 1)) 1 ∗
      ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)))) ?_
  refine Entails.trans (sepConj_elim_right _ _) ?_
  refine Entails.trans (sepConj_mono hCombine Entails.rfl) ?_
  exact toStringLongLong_ssoFinish hExtMc hsret hab32

/-- Block 4 join (`+0x80`): format `mag ≤ 2^63` into `ab 0 + 12 + pref.length` (after optional `'-'`),
    then jump to Block 8 (`tenDigits`) or Block 9 (`ssoFinish`). -/
private theorem toStringLongLong_formatMag
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {val : BitVec 64}
    {ab : AllocaId → BitVec 64} {sretPtr digitsAddr : BitVec 64}
    (hSymDigits : ext.symAddr 2 = digitsAddr)
    (hExtBase : ∀ u : BitVec 32, ext.calls 1 1 (base10U32V4Spec 1 u))
    (hExtMc : ext.calls 3 2 (memcpyUninitV4Spec 2 (decimalBytesInt64 val)))
    (hsret : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hab32 : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (pref : List (BitVec 8)) (mag : BitVec 64)
    (hprefLen : pref.length ≤ 1) (hmagLe : mag.toNat ≤ 2 ^ 63)
    (hEqBs : pref ++ decimalBytesNat mag.toNat = decimalBytesInt64 val) :
    let bs := decimalBytesInt64 val
    (ptsTo digitsAddr .discarded digitsBase10Table ∗
     ptsTo (ab 0 + 12#64) .full pref ∗
     ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 pref.length) (20 - pref.length) ∗
     ptsToUninit (ab 0) 12 ∗
     ptsToUninit sretPtr 1 ∗
     ptsToUninit (sretPtr + 1#64) bs.length ∗
     ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 1)) 1 ∗
     ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased toStringLongLongProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } toStringLongLong_l2 ab
        (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep toStringLongLong_l2.allocas ab ∗
          matchGprList 0 rets fun _ => LibcxxStringSsoAt sretPtr bs))
        (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep toStringLongLong_l2.allocas ab ∗
          matchGprList 0 rets fun _ => LibcxxStringSsoAt sretPtr bs))
        (fun o _ => onExit o) 4
        [Val.int .w64 (ab 0 + 12#64 + BitVec.ofNat 64 pref.length), Val.int .w64 sretPtr, Val.int .w64 mag] := by
  intro bs
  let curPtr := ab 0 + 12#64 + BitVec.ofNat 64 pref.length
  prog_steps_block
  by_cases hlt32 : mag.toNat < 2 ^ 32
  · -- Small magnitude (< 2^32): call __base_10_u32(curPtr, mag.truncate 32) and jump to Block 9
    have hshr0 : (mag >>> 32 != 0#64) = false := by
      have h0 : mag >>> 32 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
        omega
      simp [h0]
    rw [ProofLib.Core.V5.ite_false_branch hshr0]
    -- Split curPtr [20 - pref.length] into [10, 10 - pref.length]
    have hsplit10 : ptsToUninit curPtr (20 - pref.length) ⊢
        ptsToUninit curPtr 10 ∗ ptsToUninit (curPtr + 10#64) (10 - pref.length) := by
      have hsum : 20 - pref.length = 10 + (10 - pref.length) := by omega
      rw [hsum, ptsToUninit_add (by omega)]; exact Entails.rfl
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hsplit10))) ?_
    prog_steps_block
    let u32 := mag.truncate 32
    have hu32_nat : u32.toNat = mag.toNat := by
      simp only [u32, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt hlt32
    have hCall := hExtBase u32
    prog_ext_call! hCall => r0
    · refine ⟨by simp [u32], ?_⟩
      have hcur : curPtr.toNat = (ab 0).toNat + (12 + pref.length) := by
        have h12 : (ab 0 + 12#64).toNat = (ab 0).toNat + 12 := bv64_add_no_wrap hab32 12 (by omega)
        dsimp only [curPtr]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      change curPtr.toNat + 10 ≤ 2 ^ 64; omega
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜r0 = curPtr + BitVec.ofNat 64 (decimalBytesNat u32.toNat).length⌝ ∗
      (ptsTo digitsAddr .discarded digitsBase10Table ∗
       ptsTo (ab 0 + 12#64) .full pref ∗
       ptsTo curPtr .full (decimalBytesNat u32.toNat) ∗
       ptsToUninit (curPtr + BitVec.ofNat 64 (decimalBytesNat u32.toNat).length) (10 - (decimalBytesNat u32.toNat).length) ∗
       ptsToUninit (curPtr + 10#64) (10 - pref.length) ∗
       ptsToUninit (ab 0) 12 ∗
       ptsToUninit sretPtr 1 ∗
       ptsToUninit (sretPtr + 1#64) bs.length ∗
       ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 1)) 1 ∗
       ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length))) ?_
    refine pure_sepConj_elim_left fun hr0 => ?_
    subst hr0
    prog_pure_n 2
    dsimp only [wpOps]
    prog_term
    have hdecLen : (decimalBytesNat u32.toNat).length ≤ 10 := decimalBytesNat_u32_length_le u32.toNat u32.isLt
    have hbsLen : bs.length = pref.length + (decimalBytesNat u32.toNat).length := by
      dsimp only [bs]; rw [← hEqBs, hu32_nat, List.length_append]
    have hendAddr : curPtr + BitVec.ofNat 64 (decimalBytesNat u32.toNat).length =
        ab 0 + 12#64 + BitVec.ofNat 64 bs.length := by
      dsimp only [curPtr]; rw [hbsLen]; bv_omega
    have hCombBs : ptsTo (ab 0 + 12#64) .full pref ∗ ptsTo curPtr .full (decimalBytesNat u32.toNat) =
        ptsTo (ab 0 + 12#64) .full bs := by
      dsimp only [bs, curPtr]; rw [← hEqBs, hu32_nat]
      have hmagLen : (decimalBytesNat mag.toNat).length ≤ 10 := hu32_nat ▸ hdecLen
      exact (ptsTo_append (by omega)).symm
    have hCombUninit :
        ptsToUninit (curPtr + BitVec.ofNat 64 (decimalBytesNat u32.toNat).length) (10 - (decimalBytesNat u32.toNat).length) ∗
        ptsToUninit (curPtr + 10#64) (10 - pref.length) =
        ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 bs.length) (20 - bs.length) := by
      have ha : curPtr + BitVec.ofNat 64 (decimalBytesNat u32.toNat).length +
          BitVec.ofNat 64 (10 - (decimalBytesNat u32.toNat).length) = curPtr + 10#64 := by
        bv_omega
      have hsum : (10 - (decimalBytesNat u32.toNat).length) + (10 - pref.length) = 20 - bs.length := by
        omega
      rw [← ha, ← ptsToUninit_add (by omega), hsum, hendAddr]
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ab 0 + 12#64) .full pref ∗ ptsTo curPtr .full (decimalBytesNat u32.toNat)) ∗
      (ptsToUninit (curPtr + BitVec.ofNat 64 (decimalBytesNat u32.toNat).length) (10 - (decimalBytesNat u32.toNat).length) ∗
       ptsToUninit (curPtr + 10#64) (10 - pref.length)) ∗
      ptsToUninit (ab 0) 12 ∗
      ptsToUninit sretPtr 1 ∗
      ptsToUninit (sretPtr + 1#64) bs.length ∗
      ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 1)) 1 ∗
      ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ?_
    rw [hCombBs, hCombUninit, hendAddr]
    exact toStringLongLong_ssoFinish hExtMc hsret hab32
  · -- Large magnitude (2^32 ≤ mag ≤ 2^63): Block 6
    have hge32 : 2 ^ 32 ≤ mag.toNat := by omega
    have hshr1 : (mag >>> 32 != 0#64) = true := by
      have hne : mag >>> 32 ≠ 0#64 := by
        intro heq
        have h0 := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat] at h0
        omega
      simp [hne]
    rw [ProofLib.Core.V5.ite_true_branch hshr1]
    prog_steps_block
    by_cases hlt10 : mag.toNat < 10000000000
    · -- 2^32 ≤ mag < 10^10: jump straight to Block 8 (tenDigits)
      have hule : mag.ule 9999999999#64 = true := by
        simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
      rw [ProofLib.Core.V5.ite_true_branch hule]
      have h10 : decimalBytesNat mag.toNat = tenDigitBytes mag.toNat :=
        decimalBytesNat_10 (by omega) hlt10
      exact toStringLongLong_tenDigits hSymDigits hExtMc hsret hab32 pref mag (by omega) hlt10
        (by rw [← h10, hEqBs])
    · -- 10^10 ≤ mag ≤ 2^63: Block 7 computes hi = mag / 10^10, calls __base_10_u32, then Block 8
      have hge10 : 10000000000 ≤ mag.toNat := by omega
      have hule : mag.ule 9999999999#64 = false := by
        simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
      rw [ProofLib.Core.V5.ite_false_branch hule]
      -- Split curPtr [20 - pref.length] into [10, 10 - pref.length]
      have hsplit10 : ptsToUninit curPtr (20 - pref.length) ⊢
          ptsToUninit curPtr 10 ∗ ptsToUninit (curPtr + 10#64) (10 - pref.length) := by
        have hsum : 20 - pref.length = 10 + (10 - pref.length) := by omega
        rw [hsum, ptsToUninit_add (by omega)]; exact Entails.rfl
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hsplit10))) ?_
      prog_steps_block
      have hhi_bv : evalBinOp BinOp.mulhU W.w64 mag 0xdbe6fecebdedd5bf#64 >>> 33 =
          BitVec.ofNat 64 (mag.toNat / 10000000000) := by
        rw [evalBinOp_mulhU_w64]; exact bv_umulh_div10e10 mag
      rw [hhi_bv]
      let hiNat := mag.toNat / 10000000000
      have hhi_pos : 1 ≤ hiNat := by omega
      have hhi_lt9 : hiNat < 1000000000 := by omega
      have hhi_lt32 : hiNat < 2 ^ 32 := by omega
      let hi32 := (BitVec.ofNat 64 hiNat).truncate 32
      have hhi32_nat : hi32.toNat = hiNat := by
        dsimp only [hi32]; rw [bv32_trunc64_ofNat hhi_lt32, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt hhi_lt32
      have hCall := hExtBase hi32
      prog_ext_call! hCall => r0
      · refine ⟨by apply BitVec.eq_of_toNat_eq; simp [hi32, hiNat], ?_⟩
        have hcur : curPtr.toNat = (ab 0).toNat + (12 + pref.length) := by
          have h12 : (ab 0 + 12#64).toNat = (ab 0).toNat + 12 := bv64_add_no_wrap hab32 12 (by omega)
          dsimp only [curPtr]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        change curPtr.toNat + 10 ≤ 2 ^ 64; omega
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜r0 = curPtr + BitVec.ofNat 64 (decimalBytesNat hi32.toNat).length⌝ ∗
        (ptsTo digitsAddr .discarded digitsBase10Table ∗
         ptsTo (ab 0 + 12#64) .full pref ∗
         ptsTo curPtr .full (decimalBytesNat hi32.toNat) ∗
         ptsToUninit (curPtr + BitVec.ofNat 64 (decimalBytesNat hi32.toNat).length) (10 - (decimalBytesNat hi32.toNat).length) ∗
         ptsToUninit (curPtr + 10#64) (10 - pref.length) ∗
         ptsToUninit (ab 0) 12 ∗
         ptsToUninit sretPtr 1 ∗
         ptsToUninit (sretPtr + 1#64) bs.length ∗
         ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 1)) 1 ∗
         ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length))) ?_
      refine pure_sepConj_elim_left fun hr0 => ?_
      subst hr0
      prog_pure_n 4
      prog_term
      have hrem_bv : mag - (BitVec.ofNat 64 hiNat + BitVec.ofNat 64 hiNat * 9999999999#64) =
          BitVec.ofNat 64 (mag.toNat % 10000000000) := bv_madd_sub_10e10 mag
      have hrem_bv' : mag - (BitVec.ofNat 64 hiNat * 9999999999#64 + BitVec.ofNat 64 hiNat) =
          BitVec.ofNat 64 (mag.toNat % 10000000000) := by
        rw [BitVec.add_comm]; exact hrem_bv
      have hhiLen9 : (decimalBytesNat hiNat).length ≤ 9 := by
        rw [decimalBytesNat_pos_eq hhi_pos]
        exact decimalBytesPos_length_le_pow 9 hiNat hhi_lt9 (by omega)
      let pref' := pref ++ decimalBytesNat hiNat
      have hpref'Len : pref'.length ≤ 10 := by
        simp only [pref', List.length_append]; omega
      have hremLt : (BitVec.ofNat 64 (mag.toNat % 10000000000)).toNat < 10000000000 := by
        rw [BitVec.toNat_ofNat]
        have hm : mag.toNat % 10000000000 < 10000000000 := Nat.mod_lt _ (by omega)
        rw [Nat.mod_eq_of_lt (by omega)]; exact hm
      have hremNat : (BitVec.ofNat 64 (mag.toNat % 10000000000)).toNat = mag.toNat % 10000000000 := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hEqBs' : pref' ++ tenDigitBytes (BitVec.ofNat 64 (mag.toNat % 10000000000)).toNat =
          decimalBytesInt64 val := by
        rw [hremNat]
        dsimp only [pref', hiNat]
        rw [List.append_assoc, ← decimalBytesNat_div10e10 hge10, hEqBs]
      have hcur' : curPtr + BitVec.ofNat 64 (decimalBytesNat hi32.toNat).length =
          ab 0 + 12#64 + BitVec.ofNat 64 pref'.length := by
        dsimp only [curPtr, pref']; rw [hhi32_nat, List.length_append]; bv_omega
      have hCombPref : ptsTo (ab 0 + 12#64) .full pref ∗ ptsTo curPtr .full (decimalBytesNat hi32.toNat) =
          ptsTo (ab 0 + 12#64) .full pref' := by
        dsimp only [curPtr, pref']; rw [hhi32_nat]
        exact (ptsTo_append (by omega)).symm
      have hCombUninit :
          ptsToUninit (curPtr + BitVec.ofNat 64 (decimalBytesNat hi32.toNat).length) (10 - (decimalBytesNat hi32.toNat).length) ∗
          ptsToUninit (curPtr + 10#64) (10 - pref.length) =
          ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 pref'.length) (20 - pref'.length) := by
        have hlen10 : (decimalBytesNat hi32.toNat).length ≤ 10 := by rw [hhi32_nat]; omega
        have ha : curPtr + BitVec.ofNat 64 (decimalBytesNat hi32.toNat).length +
            BitVec.ofNat 64 (10 - (decimalBytesNat hi32.toNat).length) = curPtr + 10#64 := by
          bv_omega
        have hsum : (10 - (decimalBytesNat hi32.toNat).length) + (10 - pref.length) = 20 - pref'.length := by
          dsimp only [pref']; rw [hhi32_nat, List.length_append]; omega
        rw [← ha, ← ptsToUninit_add (by omega), hsum, hcur']
      refine Entails.trans (by sep_perm : _ ⊢
        ptsTo digitsAddr .discarded digitsBase10Table ∗
        (ptsTo (ab 0 + 12#64) .full pref ∗ ptsTo curPtr .full (decimalBytesNat hi32.toNat)) ∗
        (ptsToUninit (curPtr + BitVec.ofNat 64 (decimalBytesNat hi32.toNat).length) (10 - (decimalBytesNat hi32.toNat).length) ∗
         ptsToUninit (curPtr + 10#64) (10 - pref.length)) ∗
        ptsToUninit (ab 0) 12 ∗
        ptsToUninit sretPtr 1 ∗
        ptsToUninit (sretPtr + 1#64) bs.length ∗
        ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 1)) 1 ∗
        ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ?_
      rw [hCombPref, hCombUninit]
      try rw [hrem_bv]
      try rw [hrem_bv']
      rw [hcur']
      exact toStringLongLong_tenDigits hSymDigits hExtMc hsret hab32 pref'
        (BitVec.ofNat 64 (mag.toNat % 10000000000)) hpref'Len hremLt hEqBs'

private theorem toStringLongLong_wp
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {val : BitVec 64}
    {pow10Addr digitsAddr : BitVec 64}
    (hSymPow10 : ext.symAddr 0 = pow10Addr)
    (hSymDigits : ext.symAddr 2 = digitsAddr)
    (hExtBase : ∀ u : BitVec 32, ext.calls 1 1 (base10U32V4Spec 1 u))
    (hExtMc : ext.calls 3 2 (memcpyUninitV4Spec 2 (decimalBytesInt64 val)))
    (sretPtr : BitVec 64) (hsret : sretPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo pow10Addr .discarded pow10_64Bytes ∗
     ptsTo digitsAddr .discarded digitsBase10Table ∗
     ptsToUninit sretPtr 24) ⊢
      wpProgCall arm64V4Arch .erased toStringLongLongProg ext { tlsBase := 0#64 }
        (fun o _ => onExit o) 10 0
        ([val, sretPtr].map (Val.int .w64))
        (fun rets => matchGprList 0 rets fun _ => LibcxxStringSsoAt sretPtr (decimalBytesInt64 val)) := by
  let bs := decimalBytesInt64 val
  have hlen_le : bs.length ≤ 20 := decimalBytesInt64_length_le_20 val
  have hsretSplit : ptsToUninit sretPtr 24 ⊢
      ptsToUninit sretPtr 1 ∗
      ptsToUninit (sretPtr + 1#64) bs.length ∗
      ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 1)) 1 ∗
      ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) := by
    have h1 : (24 : Nat) = 1 + (bs.length + (1 + (22 - bs.length))) := by omega
    rw [h1, ptsToUninit_add (by omega), ptsToUninit_add (by omega), ptsToUninit_add (by omega)]
    have ha1 : sretPtr + 1#64 + BitVec.ofNat 64 bs.length = sretPtr + BitVec.ofNat 64 (bs.length + 1) := by
      bv_omega
    have ha2 : sretPtr + BitVec.ofNat 64 (bs.length + 1) + 1#64 = sretPtr + BitVec.ofNat 64 (bs.length + 2) := by
      bv_omega
    rw [ha1, ha2]; sep_perm
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hsretSplit)) ?_
  prog_inline
  intro ab hab
  have habAl : (ab 0).toNat % 16 = 0 := frameChunksAb_toStringLongLong_align hab
  prog_alloca_split (ab 0) into [12, 1, 19]
  dsimp only [AllocaSlot.size]
  change ((ptsTo pow10Addr .discarded pow10_64Bytes ∗
    ptsTo digitsAddr .discarded digitsBase10Table ∗
    (ptsToUninit sretPtr 1 ∗ ptsToUninit (sretPtr + 1#64) bs.length ∗
     ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 1)) 1 ∗
     ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length))) ∗
    ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
    ((ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 12#64) 1 ∗ ptsToUninit (ab 0 + 13#64) 19) ∗ emp)) ⊢ _
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
    (ptsTo pow10Addr .discarded pow10_64Bytes ∗
     ptsTo digitsAddr .discarded digitsBase10Table ∗
     ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 12#64) 1 ∗ ptsToUninit (ab 0 + 13#64) 19 ∗
     ptsToUninit sretPtr 1 ∗ ptsToUninit (sretPtr + 1#64) bs.length ∗
     ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 1)) 1 ∗
     ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length))) ?_
  refine pure_sepConj_elim_left fun hab32 => ?_
  prog_steps_block
  by_cases hneg : val.toInt < 0
  · -- Negative branch: val.toInt < 0 → Block 1 → Block 2 → Block 3 → Block 4
    have hmsb : (val &&& 0x8000000000000000#64 == 0#64) = false :=
      (bv64_msb_iff_toInt_neg val).mp hneg
    rw [ProofLib.Core.V5.ite_false_branch hmsb]
    prog_steps_block
    have hor1 : ((ab 0 + 12#64) ||| 1#64) = ab 0 + 13#64 := bv64_align16_add12_or1 habAl
    rw [hor1]
    prog_steps_block
    have hdiff19 : ab 0 + 32#64 - (ab 0 + 13#64) = 19#64 := by bv_omega
    rw [hdiff19]
    -- Block 2: cmp 19, 19; b.gt 4 is false → Block 3
    rw [ProofLib.Core.V5.ite_false_branch (by decide)]
    -- Block 3: pow10_64 digit count check
    prog_enter
    prog_pure_n 15
    have hSym0 : (progArch arm64V4Arch .erased toStringLongLongProg ext { tlsBase := 0#64 }
        (fun o _ => onExit o)).symAddr ext 0 = pow10Addr := hSymPow10
    rw [hSym0]
    have hmagLe : (0#64 - val).toNat ≤ 2 ^ 63 := by
      have hge : 2 ^ 63 ≤ val.toNat := by
        rw [BitVec.toInt_eq_toNat_cond] at hneg; split at hneg <;> omega
      have hlt64 : val.toNat < 2 ^ 64 := val.isLt
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    have hpow := bv64_pow10_check_not_lt (0#64 - val) hmagLe
    rcases hpow with ⟨htLt, hNotLt⟩
    let c := bvClz ((0#64 - val) ||| 1#64)
    let t := ((64#32 - (BitVec.ofNat 64 c).truncate 32) * 1233#32) >>> 12
    have hshl3 : t.zeroExtend 64 <<< 3 = BitVec.ofNat 64 (8 * t.toNat) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have : t.toNat < 20 := htLt
      omega
    -- Pull pow10Addr to the front for load_slice_erased
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo pow10Addr .discarded pow10_64Bytes ∗
      (ptsTo (ab 0 + 12#64) .full (Val.encodeLE MemW.w8 (Val.int W.w8 45#8)) ∗
       ptsTo digitsAddr .discarded digitsBase10Table ∗
       ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 13#64) 19 ∗
       ptsToUninit sretPtr 1 ∗ ptsToUninit (sretPtr + 1#64) bs.length ∗
       ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 1)) 1 ∗
       ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length))) ?_
    refine wpOps_load_slice_erased
      (A := progArch arm64V4Arch .erased toStringLongLongProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
      (w := .w64) (off := 8 * t.toNat)
      (by
        change pow10Addr + (BitVec.zeroExtend 64 t <<< 3) = pow10Addr + BitVec.ofNat 64 (8 * t.toNat)
        rw [hshl3])
      (by have : t.toNat < 20 := htLt; dsimp only [MemW.bytes]; rw [pow10_64Bytes_length]; omega) ?_
    have hdec64 : Val.decodeLE .w64 ((pow10_64Bytes.drop (8 * t.toNat)).take 8) =
        .int .w64 (pow10_64Val t.toNat) := by
      rw [pow10_64Bytes_slice t.toNat htLt, decodeLE_w64_leBytes64]
    rw [show MemW.w64.bytes = 8 from rfl, hdec64]
    prog_pure_n 7
    dsimp only [wpOps]
    prog_term
    dsimp only [evalSbb]
    have hCond : (19#64).slt (BitVec.zeroExtend 64
        ((((64#32 - BitVec.truncate 32 (BitVec.ofNat 64 (bvClz (0#64 - val ||| 1#64)))) * 1233#32) >>> 12 - 0#32 -
            BitVec.ofNat W.w32.bits (if (0#64 - val).ult (pow10_64Val t.toNat) = true then 1 else 0)) + 1#32)) = false := by
      have hsbb : ∀ b : Bool, BitVec.ofNat W.w32.bits (if b = true then 1 else 0) =
          if b = true then 1#32 else 0#32 := by intro b; cases b <;> rfl
      rw [hsbb]; exact hNotLt
    refine Eq.mpr (congrArg (_ ⊢ ·) (ProofLib.Core.V5.ite_false_branch hCond)) ?_
    -- Drop pow10_64Bytes and jump to Block 4 with pref = [0x2d#8], mag = -val
    refine Entails.trans (sepConj_elim_right _ _) ?_
    have hEqNeg : [0x2d#8] ++ decimalBytesNat (0#64 - val).toNat = decimalBytesInt64 val := by
      have h0sub : (0#64 - val) = -val := by bv_omega
      rw [h0sub, decimalBytesInt64_neg hneg]; rfl
    have hMinusByte : Val.encodeLE MemW.w8 (Val.int W.w8 45#8) = [0x2d#8] := rfl
    rw [hMinusByte]
    have h13 : ab 0 + 13#64 = ab 0 + 12#64 + BitVec.ofNat 64 ([0x2d#8] : List (BitVec 8)).length := by
      simp only [List.length_singleton]; bv_omega
    rw [h13]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo digitsAddr .discarded digitsBase10Table ∗
      ptsTo (ab 0 + 12#64) .full [0x2d#8] ∗
      ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 ([0x2d#8] : List (BitVec 8)).length) (20 - ([0x2d#8] : List (BitVec 8)).length) ∗
      ptsToUninit (ab 0) 12 ∗
      ptsToUninit sretPtr 1 ∗
      ptsToUninit (sretPtr + 1#64) bs.length ∗
      ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 1)) 1 ∗
      ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ?_
    exact toStringLongLong_formatMag hSymDigits hExtBase hExtMc hsret hab32 [0x2d#8] (0#64 - val)
      (by simp) hmagLe hEqNeg
  · -- Non-negative branch: 0 ≤ val.toInt → Block 2 → Block 4 directly!
    have hmsb : (val &&& 0x8000000000000000#64 == 0#64) = true := by
      cases h : (val &&& 0x8000000000000000#64 == 0#64)
      · exact absurd ((bv64_msb_iff_toInt_neg val).mpr h) hneg
      · rfl
    rw [ProofLib.Core.V5.ite_true_branch hmsb]
    prog_steps_block
    have hdiff20 : ab 0 + 32#64 - (ab 0 + 12#64) = 20#64 := by bv_omega
    rw [hdiff20]
    -- Block 2: cmp 20, 19; b.gt 4 is true → Block 4
    rw [ProofLib.Core.V5.ite_true_branch (by decide)]
    -- Drop pow10_64Bytes, recombine [1, 19] → 20 uninit bytes, introduce empty pref []
    refine Entails.trans (sepConj_elim_right _ _) ?_
    have h20 : ptsToUninit (ab 0 + 12#64) 1 ∗ ptsToUninit (ab 0 + 13#64) 19 =
        ptsToUninit (ab 0 + 12#64) 20 := by
      have ha : ab 0 + 12#64 + 1#64 = ab 0 + 13#64 := by bv_omega
      rw [show (20 : Nat) = 1 + 19 from rfl, ptsToUninit_add (by omega), ha]
    have hEmpty : (emp : SepProp) = ptsTo (ab 0 + 12#64) .full [] := (ptsTo_nil _ _).symm
    have hmagLe : val.toNat ≤ 2 ^ 63 := by
      rw [BitVec.toInt_eq_toNat_cond] at hneg; split at hneg <;> omega
    have hEqPos : [] ++ decimalBytesNat val.toNat = decimalBytesInt64 val := by
      rw [List.nil_append, decimalBytesInt64_nonneg (by omega)]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo digitsAddr .discarded digitsBase10Table ∗
      emp ∗
      (ptsToUninit (ab 0 + 12#64) 1 ∗ ptsToUninit (ab 0 + 13#64) 19) ∗
      ptsToUninit (ab 0) 12 ∗
      ptsToUninit sretPtr 1 ∗
      ptsToUninit (sretPtr + 1#64) bs.length ∗
      ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 1)) 1 ∗
      ptsToUninit (sretPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ?_
    rw [hEmpty, h20]
    have hfm := toStringLongLong_formatMag (onExit := onExit) hSymDigits hExtBase hExtMc hsret hab32 [] val
      (by simp) hmagLe hEqPos
    simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero] at hfm
    exact hfm

public section

/-- `AbiCallOk` contract for `std::__1::to_string(long long)`
    (`string_std_1_to_string_s135Atom`, `stackNeed := 80`), proved on ProofLib V5 Tier 0 (`MidProg`). -/
theorem toStringLongLong_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_to_string_s135Atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded string_std_1_to_string_s135Atom pl)
    (hnonweak_b10 : pl.undefWeak "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" = false)
    (hsym_b10 : pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" =
      pl.atomAddr std_1_itoa_base_10_u32Atom.id)
    (hcode_b10 : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro_pow10 : ctx ⊢ RODataAtomLoaded std_1_itoa_pow10_64Atom pl)
    (hsym_pow10 : pl.symAddr "_ZNSt3__16__itoa10__pow10_64E" =
      pl.atomAddr std_1_itoa_pow10_64Atom.id)
    (hro_tbl : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 64)
    (hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (decimalBytesInt64 val))) :
    AbiCallOk onExit (pl.atomAddr string_std_1_to_string_s135Atom.id) ctx
      (toStringLongLongSpec val).toAbiSpec := by
  let pow10Addr := pl.atomAddr std_1_itoa_pow10_64Atom.id
  let digitsAddr := pl.atomAddr std_1_itoa_digits_base_10Atom.id
  let symAddr : SymId → BitVec 64 := fun s =>
    if s = 10 then pl.atomAddr string_std_1_to_string_s135Atom.id
    else if s = 0 then pow10Addr
    else if s = 1 then pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj"
    else if s = 2 then digitsAddr
    else if s = 3 then pl.symAddr "memcpy"
    else 0#64
  let stackOf : SymId → Nat := fun s => if s = 10 then 80 else 0
  let ext0 : Arm64EnvCtx := Arm64EnvCtx.empty symAddr toStringLongLong_ccTable
  let ext1 : Arm64EnvCtx := ext0.withCallFam 1 1 (base10U32V4Spec 1)
  let ext : Arm64EnvCtx := ProofLib.Arm64.V5.Arm64EnvCtx.withCall ext1 3 2 (memcpyUninitV4Spec 2 (decimalBytesInt64 val))
  have hb10 : ∀ u : BitVec 32, AbiCallOk onExit (pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj") ctx
      (base10U32Spec u) := fun u => by
    rw [hsym_b10]
    exact base10U32_abi_ok hcode_b10 hro_tbl hsym_tbl u
  have hExt0 : Arm64ExtSound onExit ctx ext0 stackOf .sysv :=
    arm64ExtSound_empty symAddr toStringLongLong_ccTable stackOf
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr hExt0 rfl (fun _ => Nat.le_refl 0)
      (fun _ rb => by dsimp only [base10U32Spec, aapcs64GprVals]; exact Entails.rfl)
      (fun _ rb rb' => by dsimp only [base10U32Spec, aapcs64GprVals]; exact Entails.rfl)
      hb10
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr hExt1 rfl (Nat.le_refl 0)
      (fun rb => by dsimp only [memcpyUninitSpec, aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by dsimp only [memcpyUninitSpec, aapcs64GprVals]; exact Entails.rfl)
      hmc
  have hLinked : Arm64ProgLinked onExit ctx toStringLongLongProg ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExtSound) rfl ?_
    intro envCtx hSym _ _ hEnv
    have hLo := toStringLongLong_lowerSoundWith onExit pl ctx envCtx 0 (fun _ => 0)
      hcode hven (fun _ _ => Nat.le_refl 0) ?_ ?_
    · exact hLo
    · intro desc calleeCc sig spec hMem hLk hSig hCall
      simp only [toStringLongLong_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · refine ⟨?_, ?_⟩
        · simp [LinkPlacement.isUndefWeakTarget, hnonweak_b10]
        · have hFn := hEnv 1 1 calleeCc sig spec hLk hSig hCall
          simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ext, ext1, ext0,
            ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, symAddr] using hFn
      · refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        have hFn := hEnv 3 2 calleeCc sig spec hLk hSig hCall
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ext, ext1, ext0,
          ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, symAddr] using hFn
    · intro desc hMem
      simp only [toStringLongLong_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · rw [hSym]; simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ext, ext1, ext0,
          ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, symAddr, hsym_pow10, pow10Addr]
      · rw [hSym]; simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ext, ext1, ext0,
          ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, symAddr, hsym_tbl, digitsAddr]
  have hExtBase : ∀ u : BitVec 32, ext.calls 1 1 (base10U32V4Spec 1 u) :=
    fun u => Or.inr (Or.inl ⟨rfl, rfl, u, rfl⟩)
  have hExtMc : ext.calls 3 2 (memcpyUninitV4Spec 2 (decimalBytesInt64 val)) :=
    Or.inl ⟨rfl, rfl, rfl⟩
  have hCtxRo : ctx ⊢ ptsTo pow10Addr .discarded pow10_64Bytes ∗
      ptsTo digitsAddr .discarded digitsBase10Table := by
    have hp1 : ctx ⊢ ptsTo pow10Addr .discarded pow10_64Bytes :=
      Entails.trans hro_pow10 rodata_pow10_64_pts
    have hp2 : ctx ⊢ ptsTo digitsAddr .discarded digitsBase10Table :=
      Entails.trans hro_tbl rodata_digits_base10_pts
    refine Entails.trans SepPersistent.persistent ?_
    rw [pers_dup_box]
    exact sepConj_mono (Entails.trans (pers_elim _) hp1) (Entails.trans (pers_elim _) hp2)
  have hOk := abiCallOk_of_wpProgCall_sret (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 1)
    (abiSpec := (toStringLongLongSpec val).toAbiSpec)
    hLinked rfl (Nat.le_refl 80)
    (fun sretPtr xs => match xs with
      | [x0] => ⌜x0 = val ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 24
      | _ => ⌜False⌝)
    (fun sretPtr _ => LibcxxStringSsoAt sretPtr (decimalBytesInt64 val))
    (fun rb => by dsimp only [toStringLongLongSpec, CallSpec.sret1, CallSpec.toAbiSpec, CallSig.readArgs, CallSig.sret, RegLoc.read, aapcs64GprVals]; exact Entails.rfl)
    (fun rb rb' => by dsimp only [toStringLongLongSpec, CallSpec.sret1, CallSpec.toAbiSpec, CallSig.readArgs, CallSig.readRets, CallSig.sret, RegLoc.read, aapcs64GprVals]; exact Entails.rfl)
    (fun sretPtr xs hLen => by
      match xs, hLen with
      | [x0], _ =>
        dsimp only
        refine Entails.trans (sepConj_mono hCtxRo Entails.rfl) ?_
        refine Entails.trans (by sep_perm : _ ⊢ ⌜x0 = val ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
          (ptsTo pow10Addr .discarded pow10_64Bytes ∗
           ptsTo digitsAddr .discarded digitsBase10Table ∗
           ptsToUninit sretPtr 24)) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, hsret⟩ => ?_
        subst hx0
        exact toStringLongLong_wp rfl rfl hExtBase hExtMc sretPtr hsret)
  exact hOk

/-- V2 `FnSpecAt` contract for `std::__1::to_string(long long)`
    (`string_std_1_to_string_s135Atom`, `stackNeed := 80`). -/
theorem toStringLongLong_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_to_string_s135Atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded string_std_1_to_string_s135Atom pl)
    (hnonweak_b10 : pl.undefWeak "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" = false)
    (hsym_b10 : pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" =
      pl.atomAddr std_1_itoa_base_10_u32Atom.id)
    (hcode_b10 : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro_pow10 : ctx ⊢ RODataAtomLoaded std_1_itoa_pow10_64Atom pl)
    (hsym_pow10 : pl.symAddr "_ZNSt3__16__itoa10__pow10_64E" =
      pl.atomAddr std_1_itoa_pow10_64Atom.id)
    (hro_tbl : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 64)
    (hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (decimalBytesInt64 val))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr string_std_1_to_string_s135Atom.id)
      (toStringLongLongSpec val) :=
  fnSpecAt_of_abiCallOk
    (toStringLongLong_abi_ok hcode hven hnonweak_b10 hsym_b10 hcode_b10 hro_pow10 hsym_pow10 hro_tbl hsym_tbl val hmc)

/-- Symbol-addressed `@[fn_spec]` contract for `_ZNSt3__19to_stringEx`. -/
@[fn_spec "_ZNSt3__19to_stringEx"]
theorem toStringLongLong_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "_ZNSt3__19to_stringEx" = pl.atomAddr string_std_1_to_string_s135Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_to_string_s135Atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded string_std_1_to_string_s135Atom pl)
    (hnonweak_b10 : pl.undefWeak "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" = false)
    (hsym_b10 : pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" =
      pl.atomAddr std_1_itoa_base_10_u32Atom.id)
    (hcode_b10 : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro_pow10 : ctx ⊢ RODataAtomLoaded std_1_itoa_pow10_64Atom pl)
    (hsym_pow10 : pl.symAddr "_ZNSt3__16__itoa10__pow10_64E" =
      pl.atomAddr std_1_itoa_pow10_64Atom.id)
    (hro_tbl : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 64)
    (hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (decimalBytesInt64 val))) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__19to_stringEx") ctx
      (toStringLongLongSpec val).toAbiSpec :=
  hsym ▸ toStringLongLong_abi_ok hcode hven hnonweak_b10 hsym_b10 hcode_b10 hro_pow10 hsym_pow10 hro_tbl hsym_tbl val hmc

end -- public section

/-! ## 5. Placement-Transported Overloads: `to_string(long)` & `to_string(unsigned long long)` -/

/-- Retag `AtomVeneersLoaded` across `pullPlacement0 pl idMap id` when `real` and `canon` share
    identical symbol-only relocations. -/
private theorem atomVeneersLoaded_retag0_symOnly
    {real canon : CodeAtom} {pl : LinkPlacement} {idMap : AtomId → AtomId}
    (hid : real.id = idMap canon.id)
    (hrels : real.relocs = canon.relocs)
    (hsymOnly : ∀ r ∈ canon.relocs, remapTarget idMap id r.target = r.target) :
    AtomVeneersLoaded real pl ⊢ AtomVeneersLoaded canon (pullPlacement0 pl idMap id) := by
  refine Entails.trans SepPersistent.persistent (pers_mono ?_)
  refine sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜r ∈ canon.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
     (pullPlacement0 pl idMap id).veneerAt canon.id r.offset = some v⌝ ∗
    AtomVeneersLoaded real pl) ?_
  refine pure_sepConj_elim_left fun ⟨hmem, hkind, hven⟩ => ?_
  simp only [pullPlacement0_veneerAt, ← hid] at hven
  simp only [pullPlacement0_resolveTarget, hsymOnly r hmem]
  exact AtomVeneersLoaded.get (hrels ▸ hmem) hkind hven

/-- Atom-ID remapping for transporting `to_string(long long)` (`string_std_1_to_string_s135Atom`)
    to the byte- and relocation-identical `to_string(long)` (`string_std_1_to_stringAtom`). -/
private def toStringLongIdMap (id : AtomId) : AtomId :=
  if id = string_std_1_to_string_s135Atom.id then string_std_1_to_stringAtom.id else id

private theorem toStringLong_bytes_eq :
    string_std_1_to_stringAtom.bytes = string_std_1_to_string_s135Atom.bytes := by decide +kernel

private theorem toStringLong_relocs_eq :
    string_std_1_to_stringAtom.relocs = string_std_1_to_string_s135Atom.relocs := by decide +kernel

private theorem toStringLong_relocs_remap :
    string_std_1_to_stringAtom.relocs =
      string_std_1_to_string_s135Atom.relocs.map (remapReloc0 toStringLongIdMap id) := by
  decide +kernel

private theorem toStringLong_pairs_agree :
    relocPairTargetsAgree string_std_1_to_stringAtom.relocs string_std_1_to_string_s135Atom.relocs = true := by
  decide +kernel

private theorem toStringLong_relocs_symOnly :
    ∀ r ∈ string_std_1_to_string_s135Atom.relocs,
      remapTarget toStringLongIdMap id r.target = r.target := by
  have h : string_std_1_to_string_s135Atom.relocs.all
      (fun r => decide (remapTarget toStringLongIdMap id r.target = r.target)) = true := by
    decide +kernel
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

private theorem base10_u32_relocs_fixed_long :
    ∀ r ∈ std_1_itoa_base_10_u32Atom.relocs,
      (∀ id' secOff, r.target = .atom id' secOff → toStringLongIdMap id' = id') ∧
      (∀ name weak, r.target = .sym name weak → id name = name) := by
  have h : std_1_itoa_base_10_u32Atom.relocs.all
      (fun r => match r.target with | .atom _ _ => false | .sym _ _ => true) = true := by
    decide +kernel
  intro r hr
  have hsym := List.all_eq_true.mp h r hr
  refine ⟨fun id' secOff ht => by simp [ht] at hsym, fun _ _ _ => rfl⟩

/-- Atom-ID remapping for transporting `to_string(unsigned long)` (`string_std_1_to_string_s137Atom`)
    to the byte- and relocation-identical `to_string(unsigned long long)` (`string_std_1_to_string_s138Atom`). -/
private def toStringUllIdMap (id : AtomId) : AtomId :=
  if id = string_std_1_to_string_s137Atom.id then string_std_1_to_string_s138Atom.id else id

private theorem toStringUll_bytes_eq :
    string_std_1_to_string_s138Atom.bytes = string_std_1_to_string_s137Atom.bytes := by decide +kernel

private theorem toStringUll_relocs_remap :
    string_std_1_to_string_s138Atom.relocs =
      string_std_1_to_string_s137Atom.relocs.map (remapReloc0 toStringUllIdMap id) := by
  decide +kernel

private theorem toStringUll_pairs_agree :
    relocPairTargetsAgree string_std_1_to_string_s138Atom.relocs string_std_1_to_string_s137Atom.relocs = true := by
  decide +kernel

private theorem base10_u32_relocs_fixed_ull :
    ∀ r ∈ std_1_itoa_base_10_u32Atom.relocs,
      (∀ id' secOff, r.target = .atom id' secOff → toStringUllIdMap id' = id') ∧
      (∀ name weak, r.target = .sym name weak → id name = name) := by
  have h : std_1_itoa_base_10_u32Atom.relocs.all
      (fun r => match r.target with | .atom _ _ => false | .sym _ _ => true) = true := by
    decide +kernel
  intro r hr
  have hsym := List.all_eq_true.mp h r hr
  refine ⟨fun id' secOff ht => by simp [ht] at hsym, fun _ _ _ => rfl⟩

public section

/-- `AbiCallOk` contract for `std::__1::to_string(long)` (`string_std_1_to_stringAtom`,
    `stackNeed := 80`), transported via `pullPlacement0` from `toStringLongLong_abi_ok`. -/
theorem toStringLong_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_to_stringAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded string_std_1_to_stringAtom pl)
    (hnonweak_b10 : pl.undefWeak "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" = false)
    (hsym_b10 : pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" =
      pl.atomAddr std_1_itoa_base_10_u32Atom.id)
    (hcode_b10 : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro_pow10 : ctx ⊢ RODataAtomLoaded std_1_itoa_pow10_64Atom pl)
    (hsym_pow10 : pl.symAddr "_ZNSt3__16__itoa10__pow10_64E" =
      pl.atomAddr std_1_itoa_pow10_64Atom.id)
    (hro_tbl : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 64)
    (hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (decimalBytesInt64 val))) :
    AbiCallOk onExit (pl.atomAddr string_std_1_to_stringAtom.id) ctx
      (toStringLongLongSpec val).toAbiSpec := by
  let pl' := pullPlacement0 pl toStringLongIdMap id
  have hidSelf : string_std_1_to_stringAtom.id = toStringLongIdMap string_std_1_to_string_s135Atom.id := by
    decide
  have hidB10 : toStringLongIdMap std_1_itoa_base_10_u32Atom.id = std_1_itoa_base_10_u32Atom.id := by
    decide
  have hidPow10 : toStringLongIdMap std_1_itoa_pow10_64Atom.id = std_1_itoa_pow10_64Atom.id := by
    decide
  have hidTbl : toStringLongIdMap std_1_itoa_digits_base_10Atom.id = std_1_itoa_digits_base_10Atom.id := by
    decide
  have hcode' : ctx ⊢ CodeAtomLoaded string_std_1_to_string_s135Atom pl' :=
    Entails.trans hcode
      (CodeAtomLoaded.retag0 (idMap := toStringLongIdMap) (symMap := id)
        hidSelf (by decide) toStringLong_bytes_eq toStringLong_relocs_remap toStringLong_pairs_agree)
  have hven' : ctx ⊢ AtomVeneersLoaded string_std_1_to_string_s135Atom pl' :=
    Entails.trans hven
      (atomVeneersLoaded_retag0_symOnly hidSelf toStringLong_relocs_eq toStringLong_relocs_symOnly)
  have hcode_b10' : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl' := by
    rw [← CodeAtomLoaded.pull0_unchanged hidB10 base10_u32_relocs_fixed_long]
    exact hcode_b10
  have hro_pow10' : ctx ⊢ RODataAtomLoaded std_1_itoa_pow10_64Atom pl' := by
    rw [← RODataAtomLoaded.pull0_unchanged hidPow10 (fun r hr => by simp [std_1_itoa_pow10_64Atom] at hr)]
    exact hro_pow10
  have hro_tbl' : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl' := by
    rw [← RODataAtomLoaded.pull0_unchanged hidTbl (fun r hr => by simp [std_1_itoa_digits_base_10Atom] at hr)]
    exact hro_tbl
  have hres := toStringLongLong_abi_ok (pl := pl')
    hcode' hven'
    (by simp [pl', hnonweak_b10])
    (by simp [pl', hidB10, hsym_b10])
    hcode_b10' hro_pow10'
    (by simp [pl', hidPow10, hsym_pow10])
    hro_tbl'
    (by simp [pl', hidTbl, hsym_tbl])
    val
    (by simpa [pl'] using hmc)
  simpa [pl', ← hidSelf] using hres

/-- V2 `FnSpecAt` contract for `std::__1::to_string(long)` (`string_std_1_to_stringAtom`,
    `stackNeed := 80`). -/
theorem toStringLong_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_to_stringAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded string_std_1_to_stringAtom pl)
    (hnonweak_b10 : pl.undefWeak "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" = false)
    (hsym_b10 : pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" =
      pl.atomAddr std_1_itoa_base_10_u32Atom.id)
    (hcode_b10 : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro_pow10 : ctx ⊢ RODataAtomLoaded std_1_itoa_pow10_64Atom pl)
    (hsym_pow10 : pl.symAddr "_ZNSt3__16__itoa10__pow10_64E" =
      pl.atomAddr std_1_itoa_pow10_64Atom.id)
    (hro_tbl : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 64)
    (hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (decimalBytesInt64 val))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr string_std_1_to_stringAtom.id)
      (toStringLongLongSpec val) :=
  fnSpecAt_of_abiCallOk
    (toStringLong_abi_ok hcode hven hnonweak_b10 hsym_b10 hcode_b10 hro_pow10 hsym_pow10 hro_tbl hsym_tbl val hmc)

/-- Symbol-addressed `@[fn_spec]` contract for `_ZNSt3__19to_stringEl`. -/
@[fn_spec "_ZNSt3__19to_stringEl"]
theorem toStringLong_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "_ZNSt3__19to_stringEl" = pl.atomAddr string_std_1_to_stringAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_to_stringAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded string_std_1_to_stringAtom pl)
    (hnonweak_b10 : pl.undefWeak "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" = false)
    (hsym_b10 : pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" =
      pl.atomAddr std_1_itoa_base_10_u32Atom.id)
    (hcode_b10 : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro_pow10 : ctx ⊢ RODataAtomLoaded std_1_itoa_pow10_64Atom pl)
    (hsym_pow10 : pl.symAddr "_ZNSt3__16__itoa10__pow10_64E" =
      pl.atomAddr std_1_itoa_pow10_64Atom.id)
    (hro_tbl : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 64)
    (hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (decimalBytesInt64 val))) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__19to_stringEl") ctx
      (toStringLongLongSpec val).toAbiSpec :=
  hsym ▸ toStringLong_abi_ok hcode hven hnonweak_b10 hsym_b10 hcode_b10 hro_pow10 hsym_pow10 hro_tbl hsym_tbl val hmc

/-- `AbiCallOk` contract for `std::__1::to_string(unsigned long long)`
    (`string_std_1_to_string_s138Atom`, `stackNeed := 80`), transported via `pullPlacement0` from
    `toStringSize_abi_ok`. -/
theorem toStringUll_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_to_string_s138Atom pl)
    (hven_b10_1 : pl.veneerAt string_std_1_to_string_s138Atom.id 0x2c = none)
    (hven_b10_2 : pl.veneerAt string_std_1_to_string_s138Atom.id 0x68 = none)
    (hven_mc : pl.veneerAt string_std_1_to_string_s138Atom.id 0x184 = none)
    (hnonweak_b10 : pl.undefWeak "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" = false)
    (hsym_b10 : pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" =
      pl.atomAddr std_1_itoa_base_10_u32Atom.id)
    (hcode_b10 : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro_tbl : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 64)
    (hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (decimalBytesNat val.toNat))) :
    AbiCallOk onExit (pl.atomAddr string_std_1_to_string_s138Atom.id) ctx
      (toStringSizeSpec val).toAbiSpec := by
  let pl' := pullPlacement0 pl toStringUllIdMap id
  have hidSelf : string_std_1_to_string_s138Atom.id = toStringUllIdMap string_std_1_to_string_s137Atom.id := by
    decide
  have hidB10 : toStringUllIdMap std_1_itoa_base_10_u32Atom.id = std_1_itoa_base_10_u32Atom.id := by
    decide
  have hidTbl : toStringUllIdMap std_1_itoa_digits_base_10Atom.id = std_1_itoa_digits_base_10Atom.id := by
    decide
  have hcode' : ctx ⊢ CodeAtomLoaded string_std_1_to_string_s137Atom pl' :=
    Entails.trans hcode
      (CodeAtomLoaded.retag0 (idMap := toStringUllIdMap) (symMap := id)
        hidSelf (by decide) toStringUll_bytes_eq toStringUll_relocs_remap toStringUll_pairs_agree)
  have hcode_b10' : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl' := by
    rw [← CodeAtomLoaded.pull0_unchanged hidB10 base10_u32_relocs_fixed_ull]
    exact hcode_b10
  have hro_tbl' : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl' := by
    rw [← RODataAtomLoaded.pull0_unchanged hidTbl (fun r hr => by simp [std_1_itoa_digits_base_10Atom] at hr)]
    exact hro_tbl
  have hres := toStringSize_abi_ok (pl := pl')
    hcode'
    (by simp [pl', ← hidSelf, hven_b10_1])
    (by simp [pl', ← hidSelf, hven_b10_2])
    (by simp [pl', ← hidSelf, hven_mc])
    (by simp [pl', hnonweak_b10])
    (by simp [pl', hidB10, hsym_b10])
    hcode_b10' hro_tbl'
    (by simp [pl', hidTbl, hsym_tbl])
    val
    (by simpa [pl'] using hmc)
  simpa [pl', ← hidSelf] using hres

/-- V2 `FnSpecAt` contract for `std::__1::to_string(unsigned long long)`
    (`string_std_1_to_string_s138Atom`, `stackNeed := 80`). -/
theorem toStringUll_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_to_string_s138Atom pl)
    (hven_b10_1 : pl.veneerAt string_std_1_to_string_s138Atom.id 0x2c = none)
    (hven_b10_2 : pl.veneerAt string_std_1_to_string_s138Atom.id 0x68 = none)
    (hven_mc : pl.veneerAt string_std_1_to_string_s138Atom.id 0x184 = none)
    (hnonweak_b10 : pl.undefWeak "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" = false)
    (hsym_b10 : pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" =
      pl.atomAddr std_1_itoa_base_10_u32Atom.id)
    (hcode_b10 : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro_tbl : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 64)
    (hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (decimalBytesNat val.toNat))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr string_std_1_to_string_s138Atom.id)
      (toStringSizeSpec val) :=
  fnSpecAt_of_abiCallOk
    (toStringUll_abi_ok hcode hven_b10_1 hven_b10_2 hven_mc hnonweak_b10 hsym_b10 hcode_b10 hro_tbl hsym_tbl val hmc)

/-- Symbol-addressed `@[fn_spec]` contract for `_ZNSt3__19to_stringEy`. -/
@[fn_spec "_ZNSt3__19to_stringEy"]
theorem toStringUll_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "_ZNSt3__19to_stringEy" = pl.atomAddr string_std_1_to_string_s138Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_to_string_s138Atom pl)
    (hven_b10_1 : pl.veneerAt string_std_1_to_string_s138Atom.id 0x2c = none)
    (hven_b10_2 : pl.veneerAt string_std_1_to_string_s138Atom.id 0x68 = none)
    (hven_mc : pl.veneerAt string_std_1_to_string_s138Atom.id 0x184 = none)
    (hnonweak_b10 : pl.undefWeak "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" = false)
    (hsym_b10 : pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" =
      pl.atomAddr std_1_itoa_base_10_u32Atom.id)
    (hcode_b10 : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro_tbl : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 64)
    (hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (decimalBytesNat val.toNat))) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__19to_stringEy") ctx
      (toStringSizeSpec val).toAbiSpec :=
  hsym ▸ toStringUll_abi_ok hcode hven_b10_1 hven_b10_2 hven_mc hnonweak_b10 hsym_b10 hcode_b10 hro_tbl hsym_tbl val hmc

end -- public section

end VerifiedLibraries.Libcxx
