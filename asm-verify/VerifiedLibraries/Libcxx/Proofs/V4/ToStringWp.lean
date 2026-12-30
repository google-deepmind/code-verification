/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms
public import VerifiedLibraries.Libcxx.Generated.ToStringIntDecomp
public import VerifiedLibraries.Libcxx.Generated.ToStringSizeDecomp
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Proofs.Pure.DecimalFormat

import ProofLib.Core.BV.Solve
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.V4.ToStringBase10Wp

/-!
# ProofLib V5 Tier-0 (`MidProg`) Body WP Proofs for `std::to_string(int)` and `std::to_string(unsigned long)`

Proves the complete V5 Tier-0 (`MidProg` / `wpProgCall`) body theorems `toStringInt_wp`
(`toStringInt_l1`, `std_1_to_stringAtom`, 65 insns, `sret` in `x8`, 16-byte local stack buffer)
and `toStringSize_wp` (`toStringSize_l1`, `string_std_1_to_string_s137Atom`, 105 insns, `sret`
in `x8`, 32-byte local stack buffer, 10-digit RO table formatter over
`std_1_itoa_digits_base_10Atom`). Both functions always produce an SSO `LibcxxStringSsoAt`
(`1..11` or `1..20` bytes ≤ `22` SSO max) with zero heap allocation.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.Libcxx.Generated.ToStringIntDecomp
open VerifiedLibraries.Libcxx.Generated.ToStringSizeDecomp

/-! ## 1. Public V5 Callee Specifications & `MidProg` Definitions -/

public section

/-- V5 call spec for `std::__1::__itoa::__base_10_u32(char* dst, uint32_t val)` (`ccId = 1`). -/
@[expose] def toStringBase10V4Spec (val : BitVec 32) : V4CallSpec SepProp :=
  mkV4GprSpec 1 2 1
    (fun xs => match xs with
      | [dst, x1] => ⌜x1.truncate 32 = val ∧ dst.toNat + 10 ≤ 2 ^ 64⌝ ∗ ptsToUninit dst 10
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [dst, _], [ret] =>
          ⌜ret = dst + BitVec.ofNat 64 (decimalBytesNat val.toNat).length⌝ ∗
          ptsTo dst .full (decimalBytesNat val.toNat) ∗
          ptsToUninit (dst + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)
            (10 - (decimalBytesNat val.toNat).length)
      | _, _ => ⌜False⌝)

/-- V5 call spec for `memcpy(dst, src, n)` into an uninitialized destination (`ccId = 2`). -/
@[expose] def toStringMemcpyV4Spec (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 2 3 1
    (fun xs => match xs with
      | [dst, src, n] =>
          ⌜bs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit dst n.toNat ∗ ptsTo src .full bs
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [dst, src, _], [ret] => ⌜ret = dst⌝ ∗ ptsTo dst .full bs ∗ ptsTo src .full bs
      | _, _ => ⌜False⌝)

/-- Single-function `MidProg` for `std::__1::to_string(int)` (`toStringInt_l1`). -/
@[expose] def toStringIntProg : MidProg :=
  MidProg.add MidProg.empty 10
    { fn := toStringInt_l1, cc := 0,
      abPred := FrameChunksAbLayout toStringInt_hints.frameSize toStringInt_hints.chunks }

/-- Single-function `MidProg` for `std::__1::to_string(unsigned long)` (`toStringSize_l1`). -/
@[expose] def toStringSizeProg : MidProg :=
  MidProg.add MidProg.empty 10
    { fn := toStringSize_l1, cc := 0,
      abPred := FrameChunksAbLayout toStringSize_hints.frameSize toStringSize_hints.chunks }

end -- public section

/-! ## 2. Private Arithmetic, RO Slice-Load, and Stack-Reclamation Helpers -/

private theorem bv8_trunc64_zext32 (x : BitVec 32) : (x.zeroExtend 64).truncate 8 = x.truncate 8 := by bv_omega

private theorem evalBinOp_mulhU_64 (a b : BitVec 64) :
    evalBinOp .mulhU .w64 a b =
      BitVec.truncate 64 ((BitVec.zeroExtend 128 a * BitVec.zeroExtend 128 b) >>> 64) := by
  simp only [evalBinOp, W.bits]
  apply BitVec.eq_of_toNat_eq
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hb : b.toNat < 2 ^ 64 := b.isLt
  have hmul : a.toNat * b.toNat < 2 ^ 128 := by
    calc a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt ha hb
    _ = 2 ^ 128 := by decide
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 128),
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 128),
    Nat.mod_eq_of_lt hmul]

private theorem mulhU64_ofNat_div100m {m : Nat} (hm : m < 10000000000) :
    evalBinOp .mulhU .w64 (BitVec.ofNat 64 m) 0xabcc77118461cefd#64 >>> 26 =
      BitVec.ofNat 64 (m / 100000000) := by
  rw [evalBinOp_mulhU_64]
  exact bv_umulh_div100m_u34 hm

private theorem mulhU64_ofNat_div10e10 (val : BitVec 64) :
    evalBinOp .mulhU .w64 val 0xdbe6fecebdedd5bf#64 >>> 33 =
      BitVec.ofNat 64 (val.toNat / 10000000000) := by
  rw [evalBinOp_mulhU_64]
  exact bv_umulh_div10e10 val

private theorem uninit_split_sso {sretPtr : BitVec 64} {n : Nat} (hn : n ≤ 22) :
    ptsToUninit sretPtr 24 =
      (ptsToUninit sretPtr 1 ∗
       ptsToUninit (sretPtr + 1#64) n ∗
       ptsToUninit (sretPtr + BitVec.ofNat 64 (n + 1)) 1 ∗
       ptsToUninit (sretPtr + BitVec.ofNat 64 (n + 2)) (22 - n)) := by
  have s0 := ptsToUninit_add (addr := sretPtr) (m := 1) (n := 23) (by omega)
  have s1 := ptsToUninit_add (addr := sretPtr + 1#64) (m := n) (n := 23 - n) (by omega)
  have s2 := ptsToUninit_add (addr := sretPtr + 1#64 + BitVec.ofNat 64 n) (m := 1) (n := 22 - n) (by omega)
  have ha1 : sretPtr + 1#64 + BitVec.ofNat 64 n = sretPtr + BitVec.ofNat 64 (n + 1) := by bv_omega
  have ha2 : sretPtr + BitVec.ofNat 64 (n + 1) + 1#64 = sretPtr + BitVec.ofNat 64 (n + 2) := by bv_omega
  rw [ha1] at s2; rw [ha2] at s2
  rw [show (24 : Nat) = 1 + 23 by omega, s0, show (23 : Nat) = n + (23 - n) by omega, s1,
      ha1, show 23 - n = 1 + (22 - n) by omega, s2]

private theorem join_u16_ptsTo {a : BitVec 64} {d : Nat} {bs : List (BitVec 8)}
    (hd : d < 100) (h264 : 2 + bs.length ≤ 2 ^ 64) :
    (ptsTo a .full (AsmCore.leBytes16 (twoDigitU16 d)) ∗ ptsTo (a + 2#64) .full bs) =
      ptsTo a .full (twoDigitBytes d ++ bs) := by
  rw [leBytes16_twoDigitU16 d hd]
  have h := ptsTo_append (addr := a) (dq := .full) (bs1 := twoDigitBytes d) (bs2 := bs)
    (by simp [twoDigitBytes]; omega)
  simpa [twoDigitBytes] using h.symm

private theorem bupd_reclaim_alloca4 {a : BitVec 64} {bs : List (BitVec 8)} {off mid total : Nat}
    (hmid : bs.length ≤ mid) (htot : off + mid + 1 = total) (htot_le : total ≤ 2 ^ 64) :
    (ptsToUninit a off ∗ ptsTo (a + BitVec.ofNat 64 off) .full bs ∗
     ptsToUninit (a + BitVec.ofNat 64 off + BitVec.ofNat 64 bs.length) (mid - bs.length) ∗
     ptsToUninit (a + BitVec.ofNat 64 (off + mid)) 1) ⊢ |==> ptsToUninit a total := by
  refine Entails.trans (sepConj_mono (bupd_intro _)
    (sepConj_mono (ptsTo_uninit_of_full _ _) (bupd_intro _))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
  have hmidMerge :
      ptsToUninit (a + BitVec.ofNat 64 off) bs.length ∗
      ptsToUninit (a + BitVec.ofNat 64 off + BitVec.ofNat 64 bs.length) (mid - bs.length) =
      ptsToUninit (a + BitVec.ofNat 64 off) mid := by
    have s := ptsToUninit_add (addr := a + BitVec.ofNat 64 off)
      (m := bs.length) (n := mid - bs.length) (by omega)
    rw [show bs.length + (mid - bs.length) = mid by omega] at s
    exact s.symm
  have hmid1Merge :
      ptsToUninit (a + BitVec.ofNat 64 off) mid ∗
      ptsToUninit (a + BitVec.ofNat 64 (off + mid)) 1 =
      ptsToUninit (a + BitVec.ofNat 64 off) (mid + 1) := by
    have s := ptsToUninit_add (addr := a + BitVec.ofNat 64 off) (m := mid) (n := 1) (by omega)
    rw [show a + BitVec.ofNat 64 off + BitVec.ofNat 64 mid = a + BitVec.ofNat 64 (off + mid) by bv_omega] at s
    exact s.symm
  have htotMerge :
      ptsToUninit a off ∗ ptsToUninit (a + BitVec.ofNat 64 off) (mid + 1) =
      ptsToUninit a total := by
    have s := ptsToUninit_add (addr := a) (m := off) (n := mid + 1) (by omega)
    rw [show off + (mid + 1) = total by omega] at s
    exact s.symm
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit a off ∗
    ((ptsToUninit (a + BitVec.ofNat 64 off) bs.length ∗
      ptsToUninit (a + BitVec.ofNat 64 off + BitVec.ofNat 64 bs.length) (mid - bs.length)) ∗
     ptsToUninit (a + BitVec.ofNat 64 (off + mid)) 1)) ?_
  rw [hmidMerge, hmid1Merge, htotMerge]
  exact Entails.rfl

private theorem wpProgOps_load_digits
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {tblAddr : BitVec 64} {F : SepProp} {addrVar : VarId} {d : Nat}
    (hd : d < 100)
    (hAddr : (envGet env addrVar).as64 = tblAddr + BitVec.ofNat 64 (2 * d))
    (hCont : (ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit rest
        (.int .w16 (twoDigitU16 d) :: env) k) :
    (ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (Op.load .w16 addrVar :: rest) env k := by
  have hBound : 2 * d + MemW.w16.bytes ≤ std_1_itoa_digits_base_10Atom.bytes.length := by
    rw [digits_base_10_bytes_eq, digitsBase10Table_length]
    dsimp [MemW.bytes]
    omega
  refine wpOps_load_slice_u16_pulled_erased (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (P := ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes ∗ F)
    (F := F) rfl hAddr hBound ?_
  rw [digits_base_10_word16 d hd]
  exact hCont

/-! ## 3. `std::to_string(int)` (`toStringInt_l1`) V5 Tier-0 Body WP Proof -/

private theorem toStringInt_tail
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {sretPtr : BitVec 64} {val : BitVec 32}
    (hcall_mc : ext.calls 1 2 (toStringMemcpyV4Spec (decimalBytesInt32 val)))
    (hab : (ab 0).toNat + 16 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToUninit sretPtr 24 ∗
     ptsToUninit (ab 0) 4 ∗
     ptsTo (ab 0 + 4#64) .full (decimalBytesInt32 val) ∗
     ptsToUninit (ab 0 + 4#64 + BitVec.ofNat 64 (decimalBytesInt32 val).length)
       (11 - (decimalBytesInt32 val).length) ∗
     ptsToUninit (ab 0 + 15#64) 1) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased toStringIntProg ext { tlsBase := 0#64 } (fun out _ => onExit out))
        .erased ext { tlsBase := 0#64 }
        toStringInt_l1 ab
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic toStringInt_l1.allocas ab ∗
          matchGprList 0 rets (fun _ => LibcxxStringSsoAt sretPtr (decimalBytesInt32 val))))
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic toStringInt_l1.allocas ab ∗
          matchGprList 0 rets (fun _ => LibcxxStringSsoAt sretPtr (decimalBytesInt32 val))))
        (fun out _ => onExit out)
        5 [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 (decimalBytesInt32 val).length)] := by
  obtain ⟨hlen_lo, hlen_hi⟩ := decimalBytesInt32_length_bounds val
  have hgt22 : (22#64).ule (BitVec.ofNat 64 (decimalBytesInt32 val).length) = false := by
    simp only [BitVec.ule, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : (decimalBytesInt32 val).length < 2 ^ 64)]
    exact decide_eq_false (by omega)
  have hlen_toNat : (BitVec.ofNat 64 (decimalBytesInt32 val).length).toNat = (decimalBytesInt32 val).length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [uninit_split_sso (sretPtr := sretPtr) (n := (decimalBytesInt32 val).length) (by omega)]
  prog_steps_block
  rw [ProofLib.Core.V5.ite_false_branch (by rw [hgt22]; simp)]
  prog_steps
  -- Block 8: call `memcpy(sretPtr + 1, ab 0 + 4, len)`
  have hmcLen : ptsToUninit (sretPtr + 1#64) (decimalBytesInt32 val).length =
      ptsToUninit (sretPtr + 1#64) (BitVec.ofNat 64 (decimalBytesInt32 val).length).toNat := by
    rw [hlen_toNat]
  rw [hmcLen]
  prog_ext_call! hcall_mc => r1
  · exact ⟨hlen_toNat.symm, by bv_omega, by bv_omega⟩
  refine Entails.trans (by sep_perm : _ ⊢ ⌜r1 = sretPtr + 1#64⌝ ∗ _)
    (pure_sepConj_elim_left fun hr1 => ?_)
  subst hr1
  have hnul_addr : sretPtr + 1#64 + BitVec.ofNat 64 (decimalBytesInt32 val).length =
      sretPtr + BitVec.ofNat 64 ((decimalBytesInt32 val).length + 1) := by bv_omega
  rw [← hnul_addr]
  prog_steps
  simp only [Val.encodeLE, Val.asInt, bv8_trunc64_zext32, bv32_sso_tag_lsl1, hnul_addr]
  have hsso :
      (ptsTo sretPtr .full [BitVec.ofNat 8 ((decimalBytesInt32 val).length * 2)] ∗
       ptsTo (sretPtr + 1#64) .full (decimalBytesInt32 val) ∗
       ptsTo (sretPtr + BitVec.ofNat 64 ((decimalBytesInt32 val).length + 1)) .full [0#8] ∗
       ptsToUninit (sretPtr + BitVec.ofNat 64 ((decimalBytesInt32 val).length + 2))
         (22 - (decimalBytesInt32 val).length)) ⊢
      LibcxxStringSsoAt sretPtr (decimalBytesInt32 val) := by
    unfold LibcxxStringSsoAt ptsToU8
    exact pure_sepConj_intro_left (by omega) Entails.rfl
  refine Entails.trans (Q :=
      (ptsToUninit (ab 0) 4 ∗
       ptsTo (ab 0 + 4#64) .full (decimalBytesInt32 val) ∗
       ptsToUninit (ab 0 + 4#64 + BitVec.ofNat 64 (decimalBytesInt32 val).length)
         (11 - (decimalBytesInt32 val).length) ∗
       ptsToUninit (ab 0 + 15#64) 1) ∗
      LibcxxStringSsoAt sretPtr (decimalBytesInt32 val))
    (Entails.trans (by sep_perm) (sepConj_mono_right _ hsso)) ?_
  refine Entails.trans (sepConj_mono_left _
    (bupd_reclaim_alloca4 (a := ab 0) (off := 4) (mid := 11) (total := 16) (by omega) rfl (by omega))) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  dsimp only [matchGprList, midAllocaRes, midAllocaResAux, toStringInt_l1, allocaRes, allocaResAux, AllocaSlot.size]
  change _ ⊢ (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) ∗
    LibcxxStringSsoAt sretPtr (decimalBytesInt32 val)
  exact Entails.trans (pure_sepConj_intro_left hab Entails.rfl) (by sep_perm)

private theorem toStringInt_b2
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {sretPtr dst : BitVec 64} {val uval : BitVec 32}
    {hd_prefix : List (BitVec 8)}
    (hcall_b10 : ext.calls 0 1 (toStringBase10V4Spec uval))
    (hcall_mc : ext.calls 1 2 (toStringMemcpyV4Spec (decimalBytesInt32 val)))
    (hab : (ab 0).toNat + 16 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hdst_ge : dst = ab 0 + 4#64 + BitVec.ofNat 64 hd_prefix.length)
    (hpref_le : hd_prefix.length ≤ 1)
    (hdec : decimalBytesInt32 val = hd_prefix ++ decimalBytesNat uval.toNat) :
    (ptsToUninit sretPtr 24 ∗
     ptsToUninit (ab 0) 4 ∗
     ptsTo (ab 0 + 4#64) .full hd_prefix ∗
     ptsToUninit dst 10 ∗
     ptsToUninit (dst + 10#64) (1 - hd_prefix.length) ∗
     ptsToUninit (ab 0 + 15#64) 1) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased toStringIntProg ext { tlsBase := 0#64 } (fun out _ => onExit out))
        .erased ext { tlsBase := 0#64 }
        toStringInt_l1 ab
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic toStringInt_l1.allocas ab ∗
          matchGprList 0 rets (fun _ => LibcxxStringSsoAt sretPtr (decimalBytesInt32 val))))
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic toStringInt_l1.allocas ab ∗
          matchGprList 0 rets (fun _ => LibcxxStringSsoAt sretPtr (decimalBytesInt32 val))))
        (fun out _ => onExit out)
        2 [.int .w64 (ab 0 + 15#64), .int .w64 dst,
           .int .w64 (uval.zeroExtend 64), .int .w64 sretPtr] := by
  have hdiff : (ab 0 + 15#64) - dst = BitVec.ofNat 64 (11 - hd_prefix.length) := by
    rw [hdst_ge]; bv_omega
  have hsgt : (!(ab 0 + 15#64 - dst - 9#64 == 0#64) &&
      !((ab 0 + 15#64 - dst - 9#64).slt 0#64 != evalOvfPred .subS .w64 (ab 0 + 15#64 - dst) 9#64)) = true := by
    rw [hdiff]; have : hd_prefix.length = 0 ∨ hd_prefix.length = 1 := by omega
    rcases this with h | h <;> rw [h] <;> decide
  prog_steps_block
  rw [ProofLib.Core.V5.ite_true_branch hsgt]
  prog_steps_block
  -- Block 4: call `__base_10_u32(dst, uval.zeroExtend 64)`
  prog_ext_call! hcall_b10 => r0
  · exact ⟨by bv_omega, by rw [hdst_ge]; bv_omega⟩
  refine Entails.trans (by sep_perm : _ ⊢
      ⌜r0 = dst + BitVec.ofNat 64 (decimalBytesNat uval.toNat).length⌝ ∗ _)
    (pure_sepConj_elim_left fun hr0 => ?_)
  subst hr0
  prog_steps_block
  have hulen_le : (decimalBytesNat uval.toNat).length ≤ 10 :=
    decimalBytesNat_u32_length_le uval.toNat uval.isLt
  have htot_len : (decimalBytesInt32 val).length = hd_prefix.length + (decimalBytesNat uval.toNat).length := by
    rw [hdec, List.length_append]
  have hsub_len : dst + BitVec.ofNat 64 (decimalBytesNat uval.toNat).length - (ab 0 + 4#64) =
      BitVec.ofNat 64 (decimalBytesInt32 val).length := by
    rw [hdst_ge, htot_len]; bv_omega
  rw [ProofLib.Core.V5.ite_false_branch (by
    rw [hsub_len]
    simp only [evalOvfPred, W.bits, BitVec.toNat_ofNat, decide_eq_false_iff_not]
    omega)]
  rw [hsub_len]
  have hjoin_bytes :
      (ptsTo (ab 0 + 4#64) .full hd_prefix ∗ ptsTo dst .full (decimalBytesNat uval.toNat)) =
      ptsTo (ab 0 + 4#64) .full (decimalBytesInt32 val) := by
    rw [hdec, hdst_ge]; exact (ptsTo_append (by omega)).symm
  have hjoin_uninit :
      (ptsToUninit (dst + BitVec.ofNat 64 (decimalBytesNat uval.toNat).length)
          (10 - (decimalBytesNat uval.toNat).length) ∗
       ptsToUninit (dst + 10#64) (1 - hd_prefix.length)) =
      ptsToUninit (ab 0 + 4#64 + BitVec.ofNat 64 (decimalBytesInt32 val).length)
        (11 - (decimalBytesInt32 val).length) := by
    have ha1 : dst + BitVec.ofNat 64 (decimalBytesNat uval.toNat).length =
        ab 0 + 4#64 + BitVec.ofNat 64 (decimalBytesInt32 val).length := by
      rw [hdst_ge, htot_len]; bv_omega
    have ha2 : ab 0 + 4#64 + BitVec.ofNat 64 (decimalBytesInt32 val).length +
        BitVec.ofNat 64 (10 - (decimalBytesNat uval.toNat).length) = dst + 10#64 := by
      rw [hdst_ge, htot_len]; bv_omega
    rw [ha1]
    have s := ptsToUninit_add (addr := ab 0 + 4#64 + BitVec.ofNat 64 (decimalBytesInt32 val).length)
      (m := 10 - (decimalBytesNat uval.toNat).length) (n := 1 - hd_prefix.length) (by omega)
    rw [ha2] at s
    rw [← s, show 10 - (decimalBytesNat uval.toNat).length + (1 - hd_prefix.length) =
      11 - (decimalBytesInt32 val).length by omega]
  refine Entails.trans (Q :=
      ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 4 ∗
      (ptsTo (ab 0 + 4#64) .full hd_prefix ∗ ptsTo dst .full (decimalBytesNat uval.toNat)) ∗
      (ptsToUninit (dst + BitVec.ofNat 64 (decimalBytesNat uval.toNat).length)
          (10 - (decimalBytesNat uval.toNat).length) ∗
        ptsToUninit (dst + 10#64) (1 - hd_prefix.length)) ∗
      ptsToUninit (ab 0 + 15#64) 1) (by sep_perm) ?_
  rw [hjoin_bytes, hjoin_uninit]
  exact toStringInt_tail hcall_mc hab hsret

public section

/-- Complete ProofLib V5 Tier-0 (`MidProg`) body WP theorem for `toStringInt_l1`
    (`std::__1::to_string(int)`). Arguments match `toStringInt_cc`: `[x0, sretPtr]`. -/
theorem toStringInt_wp
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {val : BitVec 32}
    (hcall_b10 : ext.calls 0 1 (toStringBase10V4Spec (if val.msb then 0#32 - val else val)))
    (hcall_mc : ext.calls 1 2 (toStringMemcpyV4Spec (decimalBytesInt32 val)))
    (sretPtr x0 : BitVec 64)
    (hx0 : x0.truncate 32 = val)
    (hsret : sretPtr.toNat + 24 ≤ 2 ^ 64) :
    ptsToUninit sretPtr 24 ⊢
      wpProgCall arm64V4Arch .erased toStringIntProg ext { tlsBase := 0#64 }
        (fun o _ => onExit o) 10 0
        ([x0, sretPtr].map (Val.int .w64))
        (fun rets => matchGprList 0 rets fun _ => LibcxxStringSsoAt sretPtr (decimalBytesInt32 val)) := by
  prog_inline
  intro ab habLayout
  have hab_al : (ab 0).toNat % 16 = 0 := by
    rcases habLayout with ⟨sp0, hsp_al, hsp_ge, rfl⟩
    change (sp0 + BitVec.ofInt 64 (-64)).toNat % 16 = 0
    rw [show sp0 + BitVec.ofInt 64 (-64) = sp0 - 64#64 by bv_omega, BitVec.toNat_sub]; simp; omega
  prog_alloca_split (ab 0) into [4, 11, 1]
  dsimp only [AllocaSlot.size]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗
    (ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 4 ∗
     ptsToUninit (ab 0 + 4#64) 11 ∗ ptsToUninit (ab 0 + 15#64) 1)) ?_
  refine pure_sepConj_elim_left fun hab => ?_
  prog_steps_block
  rw [hx0, bv64_zext32_and_msb_eq_zero]
  by_cases hmsb : val.msb = false
  · -- Non-negative
    rw [hmsb]; simp only [Bool.not_false, ↓reduceIte,
      ]
    have hb10 : ext.calls 0 1 (toStringBase10V4Spec val) := by simpa [hmsb] using hcall_b10
    have hdec_eq : decimalBytesInt32 val = [] ++ decimalBytesNat val.toNat := by
      unfold decimalBytesInt32
      have : ¬ val.toInt < 0 := by rw [bv32_toInt_neg_iff_msb, hmsb]; decide
      simp [this]
    have h11 : ptsToUninit (ab 0 + 4#64) 11 =
        (ptsToUninit (ab 0 + 4#64) 10 ∗ ptsToUninit (ab 0 + 4#64 + 10#64) 1) :=
      ptsToUninit_add (addr := ab 0 + 4#64) (m := 10) (n := 1) (by omega)
    refine Entails.trans (Q :=
        ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 4 ∗ ptsTo (ab 0 + 4#64) .full [] ∗
        ptsToUninit (ab 0 + 4#64) 10 ∗
        ptsToUninit (ab 0 + 4#64 + 10#64) (1 - ([] : List (BitVec 8)).length) ∗
        ptsToUninit (ab 0 + 15#64) 1)
      (by rw [ptsTo_nil, show 1 - ([] : List (BitVec 8)).length = 1 by decide, h11, emp_sepConj]; sep_perm) ?_
    exact toStringInt_b2 hb10 hcall_mc hab hsret (by simp) (by decide) hdec_eq
  · -- Negative
    have hmsbT : val.msb = true := by cases h : val.msb <;> simp_all
    rw [hmsbT]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hb10 : ext.calls 0 1 (toStringBase10V4Spec (0#32 - val)) := by simpa [hmsbT] using hcall_b10
    have h11 : ptsToUninit (ab 0 + 4#64) 11 =
        (ptsToUninit (ab 0 + 4#64) 1 ∗ ptsToUninit (ab 0 + 5#64) 10) := by
      have s := ptsToUninit_add (addr := ab 0 + 4#64) (m := 1) (n := 10) (by omega)
      rw [show ab 0 + 4#64 + 1#64 = ab 0 + 5#64 by bv_omega] at s; exact s
    rw [h11]
    prog_steps_block
    have hor1 : (ab 0 + 4#64 ||| 1#64) = ab 0 + 5#64 := by
      rw [bv64_align4_or_1 (by bv_omega)]; bv_omega
    have hdec_eq : decimalBytesInt32 val = [0x2d#8] ++ decimalBytesNat (0#32 - val).toNat := by
      unfold decimalBytesInt32
      have hlt0 : val.toInt < 0 := (bv32_toInt_neg_iff_msb val).mpr hmsbT
      simp only [hlt0, ↓reduceIte, ← bv32_neg_toNat_of_msb hmsbT, List.singleton_append]
    simp only [hor1]
    refine Entails.trans (Q :=
        ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 4 ∗ ptsTo (ab 0 + 4#64) .full [0x2d#8] ∗
        ptsToUninit (ab 0 + 5#64) 10 ∗
        ptsToUninit (ab 0 + 5#64 + 10#64) (1 - ([0x2d#8] : List (BitVec 8)).length) ∗
        ptsToUninit (ab 0 + 15#64) 1)
      (by rw [show 1 - ([0x2d#8] : List (BitVec 8)).length = 0 by decide, ptsToUninit_zero]; sep_perm) ?_
    exact toStringInt_b2 hb10 hcall_mc hab hsret (by simp; bv_omega) (by decide) hdec_eq

end -- public section

/-! ## 4. `std::to_string(unsigned long)` (`toStringSize_l1`) V5 Tier-0 Body WP Proof -/

private theorem toStringSize_tail
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {sretPtr : BitVec 64} {val : BitVec 64}
    (hcall_mc : ext.calls 2 2 (toStringMemcpyV4Spec (decimalBytesNat val.toNat)))
    (hab : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToUninit sretPtr 24 ∗
     ptsToUninit (ab 0) 11 ∗
     ptsTo (ab 0 + 11#64) .full (decimalBytesNat val.toNat) ∗
     ptsToUninit (ab 0 + 11#64 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)
       (20 - (decimalBytesNat val.toNat).length) ∗
     ptsToUninit (ab 0 + 31#64) 1) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased toStringSizeProg ext { tlsBase := 0#64 } (fun out _ => onExit out))
        .erased ext { tlsBase := 0#64 }
        toStringSize_l1 ab
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic toStringSize_l1.allocas ab ∗
          matchGprList 0 rets (fun _ => LibcxxStringSsoAt sretPtr (decimalBytesNat val.toNat))))
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic toStringSize_l1.allocas ab ∗
          matchGprList 0 rets (fun _ => LibcxxStringSsoAt sretPtr (decimalBytesNat val.toNat))))
        (fun out _ => onExit out)
        6 [.int .w64 (ab 0 + 11#64 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length),
           .int .w64 sretPtr] := by
  have hlen_lo : 1 ≤ (decimalBytesNat val.toNat).length := decimalBytesNat_length_ge_one _
  have hlen_hi : (decimalBytesNat val.toNat).length ≤ 20 := decimalBytesNat_u64_length_le _ val.isLt
  have hdiff : ab 0 + 11#64 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length - (ab 0 + 11#64) =
      BitVec.ofNat 64 (decimalBytesNat val.toNat).length := by bv_omega
  have hgt22 : (22#64).ule (BitVec.ofNat 64 (decimalBytesNat val.toNat).length) = false := by
    simp only [BitVec.ule, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : (decimalBytesNat val.toNat).length < 2 ^ 64)]
    exact decide_eq_false (by omega)
  have hlen_toNat : (BitVec.ofNat 64 (decimalBytesNat val.toNat).length).toNat = (decimalBytesNat val.toNat).length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [uninit_split_sso (sretPtr := sretPtr) (n := (decimalBytesNat val.toNat).length) (by omega)]
  prog_steps_block
  rw [ProofLib.Core.V5.ite_false_branch (by
    rw [hdiff]
    simp only [evalOvfPred, W.bits, BitVec.toNat_ofNat, decide_eq_false_iff_not]
    omega)]
  rw [hdiff]
  prog_steps_block
  rw [ProofLib.Core.V5.ite_false_branch (by rw [hgt22]; simp)]
  prog_steps
  -- Block 10: call `memcpy(sretPtr + 1, ab 0 + 11, len)`
  have hmcLen : ptsToUninit (sretPtr + 1#64) (decimalBytesNat val.toNat).length =
      ptsToUninit (sretPtr + 1#64) (BitVec.ofNat 64 (decimalBytesNat val.toNat).length).toNat := by
    rw [hlen_toNat]
  rw [hmcLen]
  prog_ext_call! hcall_mc => r1
  · exact ⟨hlen_toNat.symm, by bv_omega, by bv_omega⟩
  refine Entails.trans (by sep_perm : _ ⊢ ⌜r1 = sretPtr + 1#64⌝ ∗ _)
    (pure_sepConj_elim_left fun hr1 => ?_)
  subst hr1
  have hnul_addr : sretPtr + 1#64 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length =
      sretPtr + BitVec.ofNat 64 ((decimalBytesNat val.toNat).length + 1) := by bv_omega
  rw [← hnul_addr]
  prog_steps
  simp only [Val.encodeLE, Val.asInt, bv8_trunc64_zext32, bv32_sso_tag_lsl1, hnul_addr]
  have hsso :
      (ptsTo sretPtr .full [BitVec.ofNat 8 ((decimalBytesNat val.toNat).length * 2)] ∗
       ptsTo (sretPtr + 1#64) .full (decimalBytesNat val.toNat) ∗
       ptsTo (sretPtr + BitVec.ofNat 64 ((decimalBytesNat val.toNat).length + 1)) .full [0#8] ∗
       ptsToUninit (sretPtr + BitVec.ofNat 64 ((decimalBytesNat val.toNat).length + 2))
         (22 - (decimalBytesNat val.toNat).length)) ⊢
      LibcxxStringSsoAt sretPtr (decimalBytesNat val.toNat) := by
    unfold LibcxxStringSsoAt ptsToU8
    exact pure_sepConj_intro_left (by omega) Entails.rfl
  refine Entails.trans (Q :=
      (ptsToUninit (ab 0) 11 ∗
       ptsTo (ab 0 + 11#64) .full (decimalBytesNat val.toNat) ∗
       ptsToUninit (ab 0 + 11#64 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)
         (20 - (decimalBytesNat val.toNat).length) ∗
       ptsToUninit (ab 0 + 31#64) 1) ∗
      LibcxxStringSsoAt sretPtr (decimalBytesNat val.toNat))
    (Entails.trans (by sep_perm) (sepConj_mono_right _ hsso)) ?_
  refine Entails.trans (sepConj_mono_left _
    (bupd_reclaim_alloca4 (a := ab 0) (off := 11) (mid := 20) (total := 32) (by omega) rfl (by omega))) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  dsimp only [matchGprList, midAllocaRes, midAllocaResAux, toStringSize_l1, allocaRes, allocaResAux, AllocaSlot.size]
  change _ ⊢ (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗ emp) ∗
    LibcxxStringSsoAt sretPtr (decimalBytesNat val.toNat)
  exact Entails.trans (pure_sepConj_intro_left hab Entails.rfl) (by sep_perm)

private theorem toStringSize_b5
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {tblAddr sretPtr dst : BitVec 64} {val : BitVec 64} {m : Nat} {hd_prefix : List (BitVec 8)}
    (hsym1 : ext.symAddr 1 = tblAddr)
    (hcall_mc : ext.calls 2 2 (toStringMemcpyV4Spec (decimalBytesNat val.toNat)))
    (hab : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hm : m < 10000000000)
    (hdst : dst = ab 0 + 11#64 + BitVec.ofNat 64 hd_prefix.length)
    (hpref_le : hd_prefix.length ≤ 10)
    (hdec : decimalBytesNat val.toNat = hd_prefix ++ tenDigitBytes m) :
    (ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes ∗
     ptsToUninit sretPtr 24 ∗
     ptsToUninit (ab 0) 11 ∗
     ptsTo (ab 0 + 11#64) .full hd_prefix ∗
     ptsToUninit dst 10 ∗
     ptsToUninit (dst + 10#64) (10 - hd_prefix.length) ∗
     ptsToUninit (ab 0 + 31#64) 1) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased toStringSizeProg ext { tlsBase := 0#64 } (fun out _ => onExit out))
        .erased ext { tlsBase := 0#64 }
        toStringSize_l1 ab
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic toStringSize_l1.allocas ab ∗
          matchGprList 0 rets (fun _ => LibcxxStringSsoAt sretPtr (decimalBytesNat val.toNat))))
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic toStringSize_l1.allocas ab ∗
          matchGprList 0 rets (fun _ => LibcxxStringSsoAt sretPtr (decimalBytesNat val.toNat))))
        (fun out _ => onExit out)
        5 [.int .w64 dst, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 m)] := by
  let r1 := m % 100000000
  let r2 := r1 % 1000000
  let r3 := r2 % 10000
  have hr1_lt : r1 < 100000000 := by omega
  have hr2_lt : r2 < 1000000 := by omega
  have hr3_lt : r3 < 10000 := by omega
  have hd0 : m / 100000000 < 100 := by omega
  have hd1 : r1 / 1000000 < 100 := by omega
  have hd2 : r2 / 10000 < 100 := by omega
  have hd3 : r3 / 100 < 100 := by omega
  have hd4 : r3 % 100 < 100 := by omega
  have hdst_wrap : dst.toNat + 10 ≤ 2 ^ 64 := by rw [hdst]; bv_omega
  have hdst_split : ptsToUninit dst 10 =
      (ptsToUninit dst 2 ∗ ptsToUninit (dst + 2#64) 2 ∗ ptsToUninit (dst + 4#64) 2 ∗
       ptsToUninit (dst + 6#64) 2 ∗ ptsToUninit (dst + 8#64) 2) := by
    have s0 := ptsToUninit_add (addr := dst) (m := 2) (n := 8) (by omega)
    have s1 := ptsToUninit_add (addr := dst + 2#64) (m := 2) (n := 6) (by bv_omega)
    have s2 := ptsToUninit_add (addr := dst + 4#64) (m := 2) (n := 4) (by bv_omega)
    have s3 := ptsToUninit_add (addr := dst + 6#64) (m := 2) (n := 2) (by bv_omega)
    rw [show dst + 2#64 + 2#64 = dst + 4#64 by bv_omega] at s1
    rw [show dst + 4#64 + 2#64 = dst + 6#64 by bv_omega] at s2
    rw [show dst + 6#64 + 2#64 = dst + 8#64 by bv_omega] at s3
    change ptsToUninit dst (2 + 8) = _
    rw [s0, show (8 : Nat) = 2 + 6 by omega, s1, show (6 : Nat) = 2 + 4 by omega, s2,
        show (4 : Nat) = 2 + 2 by omega, s3]
  have h100m_sub : BitVec.ofNat 64 m - BitVec.ofNat 64 (m / 100000000) * 100000000#64 =
      BitVec.ofNat 64 r1 := bv_msub64_100m hm
  rw [hdst_split]
  prog_enter
  repeat prog_pure_n 8
  have hsym1' :
      (progArch arm64V4Arch .erased toStringSizeProg ext { tlsBase := 0#64 } (fun out _ => onExit out)).symAddr ext 1 =
      tblAddr := hsym1
  -- Pair 0: `m / 100000000` → `dst + 0`
  simp only [mulhU64_ofNat_div100m hm]
  refine wpProgOps_load_digits hd0
    (by simp only [envGet, List.getD_cons_zero, Val.as64, hsym1', bv64_shl1_ofNat hd0]) ?_
  repeat prog_pure_n 8
  prog_store
  repeat prog_pure_n 8
  -- Pair 1: `r1 / 1000000` → `dst + 2`
  simp (discharger := omega) only [h100m_sub, bv_div1m_v1_64 hr1_lt, bv32_trunc64_ofNat, bv64_zext32_ofNat]
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes ∗ _) ?_
  refine wpProgOps_load_digits hd1
    (by simp only [envGet, List.getD_cons_zero, Val.as64, hsym1', bv64_shl1_ofNat hd1]) ?_
  repeat prog_pure_n 8
  prog_store
  repeat prog_pure_n 8
  -- Pair 2: `r2 / 10000` → `dst + 4`
  simp (discharger := omega) only [bv32_msub_1000000, show r1 % 1000000 = r2 from rfl,
    bv64_zext32_ofNat, bv_div10k_v1_64 hr2_lt, bv32_trunc64_ofNat]
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes ∗ _) ?_
  refine wpProgOps_load_digits hd2
    (by simp only [envGet, List.getD_cons_zero, Val.as64, hsym1', bv64_shl1_ofNat hd2]) ?_
  repeat prog_pure_n 8
  prog_store
  repeat prog_pure_n 8
  -- Pair 3: `r3 / 100` → `dst + 6`
  simp (discharger := omega) only [bv32_msub_10000, show r2 % 10000 = r3 from rfl,
    bv_div100_ubfx hr3_lt, bv64_zext32_ofNat]
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes ∗ _) ?_
  refine wpProgOps_load_digits hd3
    (by simp only [envGet, List.getD_cons_zero, Val.as64, hsym1', bv64_shl1_ofNat hd3]) ?_
  repeat prog_pure_n 8
  prog_store
  repeat prog_pure_n 8
  -- Pair 4: `r3 % 100` → `dst + 8`
  simp (discharger := omega) only [bv32_msub_100, bv64_zext32_ofNat, bv64_and_ffff_ofNat]
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes ∗ _) ?_
  refine wpProgOps_load_digits hd4
    (by simp only [envGet, List.getD_cons_zero, Val.as64, hsym1', bv64_shl1_ofNat hd4]) ?_
  repeat prog_pure_n 8
  prog_store
  repeat prog_pure_n 8
  prog_term
  -- Join the 5 written u16 pairs into `tenDigitBytes m`, merge with `hd_prefix`, and enter block 6
  have htot_len : (decimalBytesNat val.toNat).length = hd_prefix.length + 10 := by
    rw [hdec, List.length_append, tenDigitBytes_length]
  have hdst10 : dst + 10#64 = ab 0 + 11#64 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length := by
    rw [hdst, htot_len]; bv_omega
  rw [hdst10]
  have hjoin10 :
      (ptsTo dst .full (AsmCore.leBytes16 (twoDigitU16 (m / 100000000))) ∗
       ptsTo (dst + 2#64) .full (AsmCore.leBytes16 (twoDigitU16 (r1 / 1000000))) ∗
       ptsTo (dst + 4#64) .full (AsmCore.leBytes16 (twoDigitU16 (r2 / 10000))) ∗
       ptsTo (dst + 6#64) .full (AsmCore.leBytes16 (twoDigitU16 (r3 / 100))) ∗
       ptsTo (dst + 8#64) .full (AsmCore.leBytes16 (twoDigitU16 (r3 % 100)))) =
      ptsTo dst .full (tenDigitBytes m) := by
    unfold tenDigitBytes; simp only [List.append_assoc]
    rw [← join_u16_ptsTo hd0 (by simp [twoDigitBytes]),
        ← join_u16_ptsTo (a := dst + 2#64) hd1 (by simp [twoDigitBytes]),
        show dst + 2#64 + 2#64 = dst + 4#64 by bv_omega,
        ← join_u16_ptsTo (a := dst + 4#64) hd2 (by simp [twoDigitBytes]),
        show dst + 4#64 + 2#64 = dst + 6#64 by bv_omega,
        ← join_u16_ptsTo (a := dst + 6#64) hd3 (by simp [twoDigitBytes]),
        show dst + 6#64 + 2#64 = dst + 8#64 by bv_omega,
        leBytes16_twoDigitU16 _ hd4]
  have hjoin_all :
      (ptsTo (ab 0 + 11#64) .full hd_prefix ∗ ptsTo dst .full (tenDigitBytes m)) =
      ptsTo (ab 0 + 11#64) .full (decimalBytesNat val.toNat) := by
    rw [hdec, hdst]; exact (ptsTo_append (by rw [tenDigitBytes_length]; omega)).symm
  simp only [Val.encodeLE, Val.asInt]
  refine Entails.trans (Q :=
      ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 11 ∗
      (ptsTo (ab 0 + 11#64) .full hd_prefix ∗
       (ptsTo dst .full (AsmCore.leBytes16 (twoDigitU16 (m / 100000000))) ∗
        ptsTo (dst + 2#64) .full (AsmCore.leBytes16 (twoDigitU16 (r1 / 1000000))) ∗
        ptsTo (dst + 4#64) .full (AsmCore.leBytes16 (twoDigitU16 (r2 / 10000))) ∗
        ptsTo (dst + 6#64) .full (AsmCore.leBytes16 (twoDigitU16 (r3 / 100))) ∗
        ptsTo (dst + 8#64) .full (AsmCore.leBytes16 (twoDigitU16 (r3 % 100))))) ∗
      ptsToUninit (ab 0 + 11#64 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length) (10 - hd_prefix.length) ∗
      ptsToUninit (ab 0 + 31#64) 1)
    (by refine Entails.trans (Q := _ ∗ ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes)
          (by sep_perm) (sepConj_elim_left _ _)) ?_
  rw [hjoin10, hjoin_all, show 10 - hd_prefix.length = 20 - (decimalBytesNat val.toNat).length by omega]
  exact toStringSize_tail hcall_mc hab hsret

public section

/-- Complete ProofLib V5 Tier-0 (`MidProg`) body WP theorem for `toStringSize_l1`
    (`std::__1::to_string(unsigned long)`). Arguments match `toStringSize_cc`:
    `[val, sretPtr]`. -/
theorem toStringSize_wp
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {tblAddr val sretPtr : BitVec 64}
    (hsym1 : ext.symAddr 1 = tblAddr)
    (hcall_b10 : ext.calls 0 1 (toStringBase10V4Spec
      (if val.toNat < 2 ^ 32 then val.truncate 32 else BitVec.ofNat 32 (val.toNat / 10000000000))))
    (hcall_mc : ext.calls 2 2 (toStringMemcpyV4Spec (decimalBytesNat val.toNat)))
    (hsret : sretPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes ∗
     ptsToUninit sretPtr 24) ⊢
      wpProgCall arm64V4Arch .erased toStringSizeProg ext { tlsBase := 0#64 }
        (fun o _ => onExit o) 10 0
        ([val, sretPtr].map (Val.int .w64))
        (fun rets => matchGprList 0 rets fun _ => LibcxxStringSsoAt sretPtr (decimalBytesNat val.toNat)) := by
  prog_inline
  intro ab _
  prog_alloca_split (ab 0) into [11, 10, 10, 1]
  dsimp only [AllocaSlot.size]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
    (ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes ∗
     ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 11 ∗
     ptsToUninit (ab 0 + 11#64) 10 ∗ ptsToUninit (ab 0 + 21#64) 10 ∗
     ptsToUninit (ab 0 + 31#64) 1)) ?_
  refine pure_sepConj_elim_left fun hab => ?_
  prog_steps_block
  by_cases hlt32 : val.toNat < 2 ^ 32
  · -- Branch 1: `val < 2^32` → call `__base_10_u32(ab 0 + 11, val)`
    have hsh : val >>> 32 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; omega
    rw [ProofLib.Core.V5.ite_false_branch (by rw [hsh]; decide)]
    have hb10 : ext.calls 0 1 (toStringBase10V4Spec (val.truncate 32)) := by
      simpa [hlt32] using hcall_b10
    have htr_toNat : (val.truncate 32).toNat = val.toNat := by
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt hlt32
    have htr_zext : (val.truncate 32).zeroExtend 64 = val := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, htr_toNat, Nat.mod_eq_of_lt val.isLt]
    prog_steps_block
    prog_ext_call! hb10 => r0
    · exact ⟨by rw [htr_zext], by bv_omega⟩
    rw [htr_toNat]
    refine Entails.trans (by sep_perm : _ ⊢
        ⌜r0 = ab 0 + 11#64 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length⌝ ∗ _)
      (pure_sepConj_elim_left fun hr0 => ?_)
    subst hr0
    repeat prog_pure_n 8
    prog_term
    have hlen_le10 : (decimalBytesNat val.toNat).length ≤ 10 :=
      decimalBytesNat_u32_length_le val.toNat hlt32
    have hmerge :
        (ptsToUninit (ab 0 + 11#64 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)
            (10 - (decimalBytesNat val.toNat).length) ∗
         ptsToUninit (ab 0 + 21#64) 10) =
        ptsToUninit (ab 0 + 11#64 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)
          (20 - (decimalBytesNat val.toNat).length) := by
      have s := ptsToUninit_add
        (addr := ab 0 + 11#64 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)
        (m := 10 - (decimalBytesNat val.toNat).length) (n := 10) (by omega)
      rw [show ab 0 + 11#64 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length +
          BitVec.ofNat 64 (10 - (decimalBytesNat val.toNat).length) = ab 0 + 21#64 by bv_omega] at s
      rw [show 20 - (decimalBytesNat val.toNat).length =
          (10 - (decimalBytesNat val.toNat).length) + 10 by omega, s]
    refine Entails.trans (Q :=
        ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 11 ∗
        ptsTo (ab 0 + 11#64) .full (decimalBytesNat val.toNat) ∗
        (ptsToUninit (ab 0 + 11#64 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)
            (10 - (decimalBytesNat val.toNat).length) ∗
          ptsToUninit (ab 0 + 21#64) 10) ∗
        ptsToUninit (ab 0 + 31#64) 1)
      (by refine Entails.trans (Q := _ ∗ ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes)
            (by sep_perm) (sepConj_elim_left _ _)) ?_
    rw [hmerge]
    exact toStringSize_tail hcall_mc hab hsret
  · -- Branch 2/3: `2^32 ≤ val.toNat`
    have hsh_ne : ((val >>> 32) != 0#64) = true := bne_iff_ne.mpr fun h => by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at this; omega
    rw [ProofLib.Core.V5.ite_true_branch hsh_ne]
    prog_steps_block
    by_cases hle10 : val.toNat ≤ 9999999999
    · -- Branch 2: `2^32 ≤ val ≤ 9999999999` (10 digits directly via block 5)
      have hcond : (!((9999999999#64).ule val && !val - 9999999999#64 == 0#64)) = true := by
        by_cases heq : val = 9999999999#64
        · subst heq; decide
        · have hne : (9999999999#64).ule val = false := by
            simp only [BitVec.ule, BitVec.toNat_ofNat]
            have hlt : val.toNat < 9999999999 := by
              have : val.toNat ≠ 9999999999 := fun h => heq (by apply BitVec.eq_of_toNat_eq; simpa using h)
              omega
            exact decide_eq_false (by omega)
          simp [hne]
      rw [ProofLib.Core.V5.ite_true_branch hcond]
      prog_steps_block
      have hval_ofNat : val = BitVec.ofNat 64 val.toNat := by apply BitVec.eq_of_toNat_eq; simp
      rw [show ([.int .w64 (ab 0 + 11#64), .int .w64 sretPtr, .int .w64 val] : List Val) =
          [.int .w64 (ab 0 + 11#64), .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 val.toNat)] by
        rw [← hval_ofNat]]
      refine Entails.trans (Q :=
          ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes ∗
          ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 11 ∗ ptsTo (ab 0 + 11#64) .full [] ∗
          ptsToUninit (ab 0 + 11#64) 10 ∗
          ptsToUninit (ab 0 + 11#64 + 10#64) (10 - ([] : List (BitVec 8)).length) ∗
          ptsToUninit (ab 0 + 31#64) 1)
        (by rw [ptsTo_nil, show ab 0 + 11#64 + 10#64 = ab 0 + 21#64 by bv_omega, emp_sepConj]; sep_perm) ?_
      exact toStringSize_b5 (m := val.toNat) (hd_prefix := []) hsym1 hcall_mc hab hsret
        (by omega) (by simp) (by decide) (by simpa using decimalBytesNat_10 (by omega) (by omega))
    · -- Branch 3: `10000000000 ≤ val < 2^64` (high digits via `__base_10_u32` + low 10 digits via block 5)
      have hcond : (!((9999999999#64).ule val && !val - 9999999999#64 == 0#64)) = false := by
        have h1 : (9999999999#64).ule val = true := by
          simp only [BitVec.ule, BitVec.toNat_ofNat]; exact decide_eq_true (by omega)
        have h2 : (val - 9999999999#64 == 0#64) = false := beq_false_of_ne (by bv_omega)
        simp [h1, h2]
      rw [ProofLib.Core.V5.ite_false_branch hcond]
      prog_steps_block
      have hq_lt : val.toNat / 10000000000 < 2 ^ 32 := by have := val.isLt; omega
      let q32 : BitVec 32 := BitVec.ofNat 32 (val.toNat / 10000000000)
      have hb10 : ext.calls 0 1 (toStringBase10V4Spec q32) := by
        simpa [hlt32, q32] using hcall_b10
      have hq32_toNat : q32.toNat = val.toNat / 10000000000 := by
        dsimp only [q32]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt]
      let qlen := (decimalBytesNat (val.toNat / 10000000000)).length
      prog_ext_call! hb10 => r0
      · refine ⟨?_, by bv_omega⟩
        simp only [mulhU64_ofNat_div10e10 val, bv32_trunc64_ofNat hq_lt, bv64_zext32_ofNat hq_lt, q32]
      rw [hq32_toNat]
      refine Entails.trans (by sep_perm : _ ⊢
          ⌜r0 = ab 0 + 11#64 + BitVec.ofNat 64 qlen⌝ ∗ _)
        (pure_sepConj_elim_left fun hr0 => ?_)
      subst hr0
      prog_steps_block
      have hqlen_le : qlen ≤ 10 := decimalBytesNat_u32_length_le _ hq_lt
      simp only [mulhU64_ofNat_div10e10 val, bv_madd_sub_10e10 val]
      have hrepart :
          (ptsToUninit (ab 0 + 11#64 + BitVec.ofNat 64 qlen) (10 - qlen) ∗
           ptsToUninit (ab 0 + 21#64) 10) =
          (ptsToUninit (ab 0 + 11#64 + BitVec.ofNat 64 qlen) 10 ∗
           ptsToUninit (ab 0 + 11#64 + BitVec.ofNat 64 qlen + 10#64) (10 - qlen)) := by
        have sL := ptsToUninit_add (addr := ab 0 + 11#64 + BitVec.ofNat 64 qlen) (m := 10 - qlen) (n := 10) (by omega)
        have sR := ptsToUninit_add (addr := ab 0 + 11#64 + BitVec.ofNat 64 qlen) (m := 10) (n := 10 - qlen) (by omega)
        rw [show ab 0 + 11#64 + BitVec.ofNat 64 qlen + BitVec.ofNat 64 (10 - qlen) = ab 0 + 21#64 by bv_omega] at sL
        rw [← sL, ← sR, show 10 - qlen + 10 = 10 + (10 - qlen) by omega]
      have hrepart3 :
          (ptsToUninit (ab 0 + 11#64 + BitVec.ofNat 64 qlen) (10 - qlen) ∗
           ptsToUninit (ab 0 + 21#64) 10 ∗ ptsToUninit (ab 0 + 31#64) 1) =
          (ptsToUninit (ab 0 + 11#64 + BitVec.ofNat 64 qlen) 10 ∗
           ptsToUninit (ab 0 + 11#64 + BitVec.ofNat 64 qlen + 10#64) (10 - qlen) ∗
           ptsToUninit (ab 0 + 31#64) 1) := by
        rw [← sepConj_assoc, hrepart, sepConj_assoc]
      refine Entails.trans (Q :=
          ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes ∗
          ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 11 ∗
          ptsTo (ab 0 + 11#64) .full (decimalBytesNat (val.toNat / 10000000000)) ∗
          ptsToUninit (ab 0 + 11#64 + BitVec.ofNat 64 qlen) 10 ∗
          ptsToUninit (ab 0 + 11#64 + BitVec.ofNat 64 qlen + 10#64) (10 - qlen) ∗
          ptsToUninit (ab 0 + 31#64) 1)
        (by rw [← hrepart3]; sep_perm) ?_
      exact toStringSize_b5 (m := val.toNat % 10000000000)
        (hd_prefix := decimalBytesNat (val.toNat / 10000000000))
        hsym1 hcall_mc hab hsret (by omega) rfl hqlen_le (decimalBytesNat_div10e10 (by omega))

end -- public section

end VerifiedLibraries.Libcxx
