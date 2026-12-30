/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Base64SimdX86.Generated.Base64X86Atoms
public import CaseStudies.Base64SimdX86.Proofs.StreamContract
public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit

import CaseStudies.Base64SimdX86.Generated.Base64X86PlainEncodeCerts
import CaseStudies.Base64SimdX86.Proofs.DataTables
import CaseStudies.Base64SimdX86.Proofs.Base64Props
import CaseStudies.Base64SimdX86.Proofs.Base64StreamBridge
import CaseStudies.Base64SimdX86.Proofs.Base64SimdPure
import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Program.Tiers

set_option autoImplicit false

namespace CaseStudies.Base64SimdX86.Proofs.PlainEncode

open _root_.CaseStudies.Base64SimdX86.X86 (base64_stream_encode_plainAtom base64_table_enc_6bitAtom
  base64_table_enc_12bitAtom base64_table_enc_6bitAtomId base64_table_enc_12bitAtomId)
open CaseStudies.Base64SimdX86.Generated.Base64X86PlainEncodeCerts
open CaseStudies.Base64SimdX86.Proofs
open CaseStudies.Base64SimdX86.Proofs.DataTables
open CaseStudies.Base64SimdX86.Proofs.Base64StreamBridge
open CaseStudies.Base64SimdX86.Proofs.Base64SimdPure
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering X86.ObjLink
open scoped X86.SepNotation

/-! ## 1. Pure BitVec, Arithmetic, and `BufCell` Helper Lemmas -/

private theorem bv64_add_ofNat_assoc (base : BitVec 64) (a b : Nat) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem bv64_add_sub_cancel_addr (base : BitVec 64) (a : Nat) :
    (base + BitVec.ofNat 64 a) - base = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; have := base.isLt; omega

private theorem bv64_sub_add_cancel (base : BitVec 64) (n off : Nat) (hoff : off ≤ n) :
    (base + BitVec.ofNat 64 n) - (base + BitVec.ofNat 64 off) = BitVec.ofNat 64 (n - off) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; have := base.isLt; omega

private theorem bv64_add_neg1 (n : Nat) (hn : 1 ≤ n) :
    BitVec.ofNat 64 n + 0xffffffffffffffff#64 = BitVec.ofNat 64 (n - 1) := by
  have hS : BitVec.ofNat 64 n = BitVec.ofNat 64 (n - 1) + 1#64 := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  have h0 : (1#64 : BitVec 64) + 0xffffffffffffffff#64 = 0#64 := by decide
  rw [hS, BitVec.add_assoc, h0, BitVec.add_zero]

private theorem bv64_add_neg2 (n : Nat) (hn : 2 ≤ n) :
    BitVec.ofNat 64 n + 0xfffffffffffffffe#64 = BitVec.ofNat 64 (n - 2) := by
  have hS : BitVec.ofNat 64 n = BitVec.ofNat 64 (n - 2) + 2#64 := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  have h0 : (2#64 : BitVec 64) + 0xfffffffffffffffe#64 = 0#64 := by decide
  rw [hS, BitVec.add_assoc, h0, BitVec.add_zero]

private theorem bv64_eq_zero_nat {n : Nat} (hn : n < 2 ^ 64) (h : BitVec.ofNat 64 n = 0#64) :
    n = 0 := by
  have hN := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at hN; rw [Nat.mod_eq_of_lt hn] at hN; exact hN

private theorem bv64_and_self_eq_zero {n : Nat} (hn : n < 2 ^ 64)
    (h : (BitVec.ofNat 64 n &&& BitVec.ofNat 64 n == 0#64) = true) : n = 0 :=
  bv64_eq_zero_nat hn (by simpa [BitVec.and_self] using h)

private theorem bv64_ult_iff {n k : Nat} (hn : n < 2 ^ 64) (hk : k < 2 ^ 64) :
    (BitVec.ofNat 64 n).ult (BitVec.ofNat 64 k) = true ↔ n < k := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hk]

private theorem nat_magic_div6 (x : Nat) (hx : x < 2 ^ 61) :
    (x * 12297829382473034411) / (2 ^ 64) / 4 = x / 6 := by
  rw [Nat.div_div_eq_div_mul, show (2 ^ 64 * 4 : Nat) = 73786976294838206464 by decide]
  have h6M : 6 * 12297829382473034411 = 73786976294838206464 + 2 := by decide
  let q := x / 6; let r := x % 6
  have hr : r ≤ 5 := by have := Nat.mod_lt x (by decide : 0 < 6); omega
  have hProd : x * 12297829382473034411 =
      73786976294838206464 * q + (2 * q + r * 12297829382473034411) := by
    calc x * 12297829382473034411
        = (6 * q + r) * 12297829382473034411 := by rw [(Nat.div_add_mod x 6).symm]
      _ = q * (6 * 12297829382473034411) + r * 12297829382473034411 := by
          rw [Nat.add_mul, Nat.mul_comm 6 q, Nat.mul_assoc]
      _ = q * (73786976294838206464 + 2) + r * 12297829382473034411 := by rw [h6M]
      _ = 73786976294838206464 * q + (2 * q + r * 12297829382473034411) := by
          rw [Nat.mul_add, Nat.mul_comm q _, Nat.mul_comm q 2, Nat.add_assoc]
  have hRemLt : 2 * q + r * 12297829382473034411 < 73786976294838206464 :=
    Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.mul_le_mul_left 2 (by omega : q ≤ 2 ^ 61))
        (Nat.mul_le_mul_right _ hr)) (by decide)
  rw [hProd, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hRemLt, Nat.add_zero]

private theorem bv64_mulhU_div (x s : Nat) (hx : x < 2 ^ 61) (hs : 2 ≤ s) :
    evalBinOp .mulhU .w64 (BitVec.ofNat 64 x) 0xaaaaaaaaaaaaaaab#64 >>> s =
      BitVec.ofNat 64 (x / (6 * 2 ^ (s - 2))) := by
  have hLt : (x * 12297829382473034411) / 2 ^ 64 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hx)) (by decide))
  have hcEq : (0xaaaaaaaaaaaaaaab#64 : BitVec 64).toNat = 12297829382473034411 := by decide
  have hPow : 2 ^ s = 4 * 2 ^ (s - 2) := by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1; omega
  have hDivLt : x / (6 * 2 ^ (s - 2)) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 64 ((BitVec.ofNat 64 x).toNat * (0xaaaaaaaaaaaaaaab#64).toNat / 2 ^ 64) >>>
      s).toNat = (BitVec.ofNat 64 (x / (6 * 2 ^ (s - 2)))).toNat
  rw [hcEq, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x < 2 ^ 64), Nat.mod_eq_of_lt hLt,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hDivLt, hPow, ← Nat.div_div_eq_div_mul,
      nat_magic_div6 x hx, Nat.div_div_eq_div_mul]

private theorem bit8_and_eq_zero_iff_bit (k : Nat) :
    ((BitVec.ofNat 64 k).truncate 8 &&& 4#8 == 0#8) = decide ((k / 4) % 2 = 0) ∧
    ((BitVec.ofNat 64 k).truncate 8 &&& 2#8 == 0#8) = decide ((k / 2) % 2 = 0) ∧
    ((BitVec.ofNat 64 k).truncate 8 &&& 1#8 == 0#8) = decide (k % 2 = 0) := by
  have hAnd : ∀ (m : Nat) (b : BitVec 8), b = BitVec.ofNat 8 (2 ^ m) → m < 8 →
      ((BitVec.ofNat 64 k).truncate 8 &&& b == 0#8) = decide ((k / 2 ^ m) % 2 = 0) := by
    intro m b hb hm; subst hb
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have hb := congrArg (fun v => v.getLsbD m) h
      simp only [BitVec.truncate, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_ofNat, hm, decide_true, Bool.true_and, Nat.testBit_two_pow_self,
        Bool.and_true] at hb
      rw [Nat.testBit_eq_decide_div_mod_eq] at hb; simp at hb; omega
    · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.truncate, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_two_pow]
      by_cases him : m = i
      · subst him; simp [Nat.testBit_eq_decide_div_mod_eq, h, show m < 64 by omega]
      · simp [him]
  exact ⟨hAnd 2 4#8 rfl (by omega), hAnd 1 2#8 rfl (by omega), by simpa using hAnd 0 1#8 rfl (by omega)⟩

private theorem word64OfBytesLE_take_drop (bs : List (BitVec 8)) (off : Nat) :
    AsmCore.word64OfBytesLE ((bs.drop off).take 8) 0 = AsmCore.word64OfBytesLE bs off := by
  have hD : ∀ k < 8, ((bs.drop off).take 8).getD k 0#8 = bs.getD (off + k) 0#8 := fun k hk => by
    simp only [List.getD, List.getElem?_take, List.getElem?_drop, hk, ↓reduceIte]
  simp only [AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE,
    hD 0 (by omega), hD 1 (by omega), hD 2 (by omega), hD 3 (by omega),
    hD 4 (by omega), hD 5 (by omega), hD 6 (by omega), hD 7 (by omega),
    Nat.zero_add, Nat.add_zero, Nat.add_assoc]

/-! ### Four 12-bit table address identities matching Clang's `enc12Bit` codegen -/

private theorem enc12_addr0 (tbl12 be : BitVec 64) :
    ((be >>> 52) + (be >>> 52)) + tbl12 =
      tbl12 + BitVec.ofNat 64 (2 * (BitVec.truncate 12 (be >>> 52)).toNat) := by
  rw [BitVec.add_comm]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]; have := be.isLt; omega

private theorem enc12_addr_mid (k : Nat) (tbl12 be : BitVec 64) :
    let v := (((be >>> k).truncate 32 &&& 0xfff#32).zeroExtend 64)
    (v + v) + tbl12 =
      tbl12 + BitVec.ofNat 64 (2 * (BitVec.truncate 12 (be >>> k &&& 4095#64)).toNat) := by
  dsimp only; rw [BitVec.add_comm]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  have h1 : ∀ n : Nat, (n % 2 ^ 32) &&& 4095 = n % 4096 := fun n => by
    rw [show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have h2 : ∀ n : Nat, (n &&& 4095) % 4096 = n % 4096 := fun n => by
    rw [show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  change (((be.toNat >>> k % 2 ^ 32 &&& 4095) % 2 ^ 64) +
          ((be.toNat >>> k % 2 ^ 32 &&& 4095) % 2 ^ 64)) % 2 ^ 64 =
    (2 * ((be.toNat >>> k &&& 4095) % 4096)) % 2 ^ 64
  rw [h1, h2]; omega

private theorem enc12_addr3 (tbl12 be : BitVec 64) :
    ((be.truncate 32 >>> 15 &&& 0x1ffe#32).zeroExtend 64) + tbl12 =
      tbl12 + BitVec.ofNat 64 (2 * (BitVec.truncate 12 (be >>> 16 &&& 4095#64)).toNat) := by
  rw [BitVec.add_comm]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  have hMask : ∀ n : Nat, (n &&& 0x1ffe) = 2 * ((n / 2) % 4096) := by
    intro n
    have ha : n &&& 0x1fff = n % 8192 := by
      rw [show (0x1fff : Nat) = 2 ^ 13 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have hb : n &&& 1 = n % 2 := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have h1 : n &&& 0x1ffe = (n &&& 0x1fff) - (n &&& 1) := by
      apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
      cases i with
      | zero => simp only [Nat.testBit_zero]; rw [ha, hb]; simp [show (n % 8192 - n % 2) % 2 = 0 by omega]
      | succ k =>
          rw [Nat.testBit_succ ((n &&& 0x1fff) - (n &&& 1)),
              show ((n &&& 0x1fff) - (n &&& 1)) / 2 = (n &&& 0x1fff) / 2 by rw [ha, hb]; omega,
              ← Nat.testBit_succ (n &&& 0x1fff), Nat.testBit_and,
              show (0x1ffe : Nat).testBit (k + 1) = (0x1fff : Nat).testBit (k + 1) by rw [Nat.testBit_succ, Nat.testBit_succ]]
    rw [h1, ha, hb]; omega
  rw [show (0x1ffe : Nat) % 2 ^ 32 = 0x1ffe by decide, show (4095 : Nat) % 2 ^ 64 = 4095 by decide,
      hMask, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

/-! ### `BufCell` read/write helpers -/

private theorem bufCell_read_enc12_eq (tbl12 addr : BitVec 64) (idx : BitVec 12)
    (hAddr : addr = tbl12 + BitVec.ofNat 64 (2 * idx.toNat)) :
    (BufCell.init tbl12 .discarded base64_table_enc_12bitAtom.bytes).read addr .w16 =
      some (.int .w16 (enc12BitTable idx)) := by
  rw [hAddr, BufCell.read_init_w16 tbl12 .discarded base64_table_enc_12bitAtom.bytes (2 * idx.toNat)
        (by rw [base64_table_enc_12bitAtom_bytes_length]; decide)
        (by rw [base64_table_enc_12bitAtom_bytes_length]; have := idx.isLt; omega),
      base64_table_enc_12bit_word16]

private theorem bufCell_read_enc6 (tbl6 : BitVec 64) (v : BitVec 6) :
    (BufCell.init tbl6 .discarded base64_table_enc_6bitAtom.bytes).read
      (tbl6 + BitVec.ofNat 64 v.toNat) .w8 =
      some (.int .w8 (enc6BitTable v)) := by
  rw [BufCell.read_init_w8 tbl6 .discarded base64_table_enc_6bitAtom.bytes v.toNat
        (by rw [base64_table_enc_6bitAtom_bytes_length]; decide)
        (by rw [base64_table_enc_6bitAtom_bytes_length]; have := v.isLt; omega),
      base64_table_enc_6bit_eq_enc6BitTable]

private theorem updateBytes_append_prefix (pfx rem bs : List (BitVec 8)) :
    updateBytes (pfx ++ rem) pfx.length bs = (pfx ++ bs) ++ rem.drop bs.length := by
  simp only [updateBytes, List.take_left, List.drop_append, List.append_assoc]; simp

private theorem bufCell_write_out_w16_eq (outPtr addr : BitVec 64) (written outRem : List (BitVec 8))
    (v : BitVec 16) (hAddr : addr = outPtr + BitVec.ofNat 64 written.length)
    (hBound : written.length + outRem.length ≤ 2 ^ 64) (hRem : 2 ≤ outRem.length) :
    (BufCell.init outPtr .full (written ++ outRem)).write addr .w16 (.int .w16 v) =
      some [.init outPtr .full ((written ++ AsmCore.leBytes16 v) ++ outRem.drop 2)] := by
  rw [hAddr, BufCell.write_init_at outPtr (written ++ outRem) written.length .w16 (.int .w16 v)
        (by simp; omega) (by simp [MemW.bytes]; omega)]
  change some [BufCell.init outPtr .full (updateBytes (written ++ outRem) written.length (AsmCore.leBytes16 v))] = _
  rw [updateBytes_append_prefix]; simp [AsmCore.leBytes16]

private theorem bufCell_write_out_w8 (outPtr : BitVec 64) (written outRem : List (BitVec 8))
    (b : BitVec 8) (hBound : written.length + outRem.length ≤ 2 ^ 64) (hRem : 1 ≤ outRem.length) :
    (BufCell.init outPtr .full (written ++ outRem)).write
      (outPtr + BitVec.ofNat 64 written.length) .w8 (.int .w8 b) =
      some [.init outPtr .full ((written ++ [b]) ++ outRem.drop 1)] := by
  rw [BufCell.write_init_at outPtr (written ++ outRem) written.length .w8 (.int .w8 b)
        (by simp; omega) (by simp [MemW.bytes]; omega)]
  change some [BufCell.init outPtr .full (updateBytes (written ++ outRem) written.length [b])] = _
  rw [updateBytes_append_prefix]; simp

private theorem encode_take_add6 (src : List (BitVec 8)) (off : Nat)
    (h3 : off % 3 = 0) (hoff : off + 6 ≤ src.length) :
    Base64.encode (src.take (off + 6)) =
      Base64.encode (src.take off) ++ Base64.encode ((src.drop off).take 6) := by
  have hLen3 : (src.take off).length % 3 = 0 := by
    rw [List.length_take, Nat.min_eq_left (by omega)]; exact h3
  have hPfx := streamEncodePrefix_append_triplets (src.take off) ((src.drop off).take 6) hLen3
  have hFin1 := streamEncode_final_eq_encode (src.take off ++ (src.drop off).take 6)
  have hFin2 := streamEncode_final_eq_encode ((src.drop off).take 6)
  have hR1 : streamEncodeRemBytes (src.take off ++ (src.drop off).take 6) = 0 := by
    simp only [streamEncodeRemBytes, List.length_append, List.length_take, List.length_drop]; omega
  have hR2 : streamEncodeRemBytes ((src.drop off).take 6) = 0 := by
    simp only [streamEncodeRemBytes, List.length_take, List.length_drop]; omega
  have hNil0 : ∀ c, streamEncodeFinalSuffix 0 c = [] := fun _ => rfl
  rw [hR1, hNil0, List.append_nil] at hFin1; rw [hR2, hNil0, List.append_nil] at hFin2
  rw [List.take_add, ← hFin1, hPfx, hFin2]

private theorem encode_take_length (src : List (BitVec 8)) (off : Nat)
    (h3 : off % 3 = 0) (hoff : off ≤ src.length) :
    (Base64.encode (src.take off)).length = (off / 3) * 4 := by
  rw [Base64Props.encode_length, List.length_take, Nat.min_eq_left hoff]; simp only [Base64.encodedLen]; omega

private theorem encodedLen_lt_2p64 (n : Nat) (hn : n < 2 ^ 61) : Base64.encodedLen n < 2 ^ 64 := by
  simp only [Base64.encodedLen]; omega

/-! ## 2. Empty `Mem2RegPlan` & Pure `BufReaches` Proof -/

private theorem plainPlan_valid :
    checkMem2Reg base64_stream_encode_plainL2Fn Mem2RegPlan.empty = true :=
  checkMem2Reg_empty base64_stream_encode_plainL2Fn

private abbrev plainPfn : PromotedFn := promoteFn base64_stream_encode_plainL2Fn Mem2RegPlan.empty

private abbrev mkPlainMem (statePtr srcPtr outPtr outlenPtr tbl12 tbl6 : BitVec 64)
    (stateBs srcBytes outBs outlenBs : List (BitVec 8)) : BufMem :=
  [.init statePtr .full stateBs, .init srcPtr .discarded srcBytes,
   .init outPtr .full outBs, .init outlenPtr .full outlenBs,
   .init tbl12 .discarded base64_table_enc_12bitAtom.bytes,
   .init tbl6 .discarded base64_table_enc_6bitAtom.bytes]

private def plainStop (statePtr srcPtr outPtr outlenPtr tbl12 tbl6 : BitVec 64)
    (srcBytes outInit statePad : List (BitVec 8)) : StepOutcome → BufMem → Prop := fun out m' =>
  ∃ (rets : List Val) (nrs : RegEnv) (carryAfter : BitVec 8) (tail : List (BitVec 8)),
    out = .ret rets nrs ∧
    (streamEncodeRemBytes srcBytes ≠ 0 → carryAfter = streamEncodeCarry srcBytes) ∧
    tail.length = outInit.length - (streamEncodePrefix srcBytes).length ∧
    m' = mkPlainMem statePtr srcPtr outPtr outlenPtr tbl12 tbl6
      (base64StateBytes (BitVec.ofNat 32 (streamEncodeRemBytes srcBytes)) 0#32 carryAfter statePad)
      srcBytes (streamEncodePrefix srcBytes ++ tail)
      (AsmCore.leBytes64 (BitVec.ofNat 64 (streamEncodePrefix srcBytes).length))

private theorem bufCell_write_state_bytes (statePtr : BitVec 64) (oldBytes newBytes flags : BitVec 32)
    (carry : BitVec 8) (pad : List (BitVec 8)) (hpad : pad.length = 3) :
    (BufCell.init statePtr .full (base64StateBytes oldBytes flags carry pad)).write
      statePtr .w32 (.int .w32 newBytes) =
      some [.init statePtr .full (base64StateBytes newBytes flags carry pad)] := by
  have hLen : (base64StateBytes oldBytes flags carry pad).length = 12 := by
    simp [base64StateBytes, AsmCore.leBytes32, hpad]
  rw [BufCell.write_init_zero statePtr _ .w32 (.int .w32 newBytes) (by rw [hLen]; decide) (by rw [hLen]; decide)]; congr 3

private theorem bufCell_write_state_carry (statePtr : BitVec 64) (bytes flags : BitVec 32)
    (oldCarry newCarry : BitVec 8) (pad : List (BitVec 8)) (hpad : pad.length = 3) :
    (BufCell.init statePtr .full (base64StateBytes bytes flags oldCarry pad)).write
      (statePtr + 8#64) .w8 (.int .w8 newCarry) =
      some [.init statePtr .full (base64StateBytes bytes flags newCarry pad)] := by
  have hLen : (base64StateBytes bytes flags oldCarry pad).length = 12 := by
    simp [base64StateBytes, AsmCore.leBytes32, hpad]
  rw [BufCell.write_init_at statePtr _ 8 .w8 (.int .w8 newCarry) (by rw [hLen]; decide) (by rw [hLen]; decide)]; congr 3

private theorem bufCell_write_outlen (outlenPtr : BitVec 64) (oldV newV : BitVec 64) :
    (BufCell.init outlenPtr .full (AsmCore.leBytes64 oldV)).write
      outlenPtr .w64 (.int .w64 newV) = some [.init outlenPtr .full (AsmCore.leBytes64 newV)] := by
  have hLen : (AsmCore.leBytes64 oldV).length = 8 := by simp [AsmCore.leBytes64]
  rw [BufCell.write_init_zero outlenPtr _ .w64 (.int .w64 newV) (by rw [hLen]; decide) (by rw [hLen]; decide)]; congr 3

private theorem duff_addr0 (tbl6 : BitVec 64) (b0 : BitVec 8) :
    (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b0 >>> 2)) + tbl6 =
      tbl6 + BitVec.ofNat 64 (BitVec.truncate 6 (b0 >>> 2)).toNat := by
  rw [BitVec.add_comm]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have := b0.isLt; omega

private theorem duff_addr_or (tbl6 : BitVec 64) (c b : BitVec 8) (sh : Nat)
    (hc : c.toNat < 64) (hOr : (c.toNat ||| b.toNat >>> sh) < 64) :
    (BitVec.zeroExtend 64 c ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b >>> sh)) + tbl6 =
      tbl6 + BitVec.ofNat 64 (BitVec.truncate 6 (c ||| (b >>> sh))).toNat := by
  rw [BitVec.add_comm]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_or, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  have hb := b.isLt
  have hbs : (b.toNat % 2 ^ 32) >>> sh = b.toNat >>> sh := by
    congr 1; exact Nat.mod_eq_of_lt (by omega)
  have hshLt : b.toNat >>> sh < 2 ^ 64 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  rw [hbs, Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 64), Nat.mod_eq_of_lt hshLt,
      Nat.mod_eq_of_lt hOr, Nat.mod_eq_of_lt (by omega : (c.toNat ||| b.toNat >>> sh) < 2 ^ 64)]

private theorem duff_addr1 (tbl6 : BitVec 64) (b0 b1 : BitVec 8) :
    let c1 := (b0 <<< 4) &&& 0x30#8
    (BitVec.zeroExtend 64 c1 ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b1 >>> 4)) + tbl6 =
      tbl6 + BitVec.ofNat 64 (BitVec.truncate 6 (c1 ||| (b1 >>> 4))).toNat :=
  duff_addr_or tbl6 _ b1 4
    (by rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
    (by have h := (duffEncode_idx_bounds b0 b1 0#8).2.1
        simpa [BitVec.toNat_or, BitVec.toNat_ushiftRight] using h)

private theorem duff_addr2 (tbl6 : BitVec 64) (b1 b2 : BitVec 8) :
    let c2 := (b1 <<< 2) &&& 0x3c#8
    (BitVec.zeroExtend 64 c2 ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b2 >>> 6)) + tbl6 =
      tbl6 + BitVec.ofNat 64 (BitVec.truncate 6 (c2 ||| (b2 >>> 6))).toNat :=
  duff_addr_or tbl6 _ b2 6
    (by rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
    (by have h := (duffEncode_idx_bounds 0#8 b1 b2).2.2.1
        simpa [BitVec.toNat_or, BitVec.toNat_ushiftRight] using h)

private theorem duff_addr3 (tbl6 : BitVec 64) (b2 : BitVec 8) :
    (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b2 &&& 0x3f#32)) + tbl6 =
      tbl6 + BitVec.ofNat 64 (BitVec.truncate 6 (b2 &&& 0x3f#8)).toNat := by
  rw [BitVec.add_comm]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_and, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  have hb2 := b2.isLt
  have h1 : (b2.toNat % 2 ^ 32 &&& 63 % 2 ^ 32) = b2.toNat % 64 := by
    rw [Nat.mod_eq_of_lt (by omega : b2.toNat < 2 ^ 32),
        show (63 % 2 ^ 32 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have h2 : (b2.toNat &&& 63 % 2 ^ 8) = b2.toNat % 64 := by
    rw [show (63 % 2 ^ 8 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [h1, h2]; omega

private theorem insertBits_low8_truncate8 (base : BitVec 64) (c : BitVec 8) :
    BitVec.truncate 8 (bvInsertBits 0 8 base (BitVec.zeroExtend 64 c)) = c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [bvInsertBits, BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, Nat.sub_zero, decide_true, Bool.true_and, hi]
  have hMask : (2 ^ 8 - 1 : Nat).testBit i = true := by
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
  simp [hMask, show i < 64 by omega]

private theorem encode_take_add3 (src : List (BitVec 8)) (off : Nat) (b0 b1 b2 : BitVec 8)
    (rest : List (BitVec 8)) (h3 : off % 3 = 0)
    (hDrop : src.drop off = b0 :: b1 :: b2 :: rest) :
    Base64.encode (src.take (off + 3)) =
      Base64.encode (src.take off) ++ Base64.encodeTriplet b0 b1 b2 := by
  have hLen : off + 3 ≤ src.length := by
    have hdl := congrArg List.length hDrop; simp at hdl; omega
  have hSplit : src.take (off + 3) = src.take off ++ [b0, b1, b2] := by
    rw [List.take_add, hDrop]; rfl
  have hLen3 : (src.take off).length % 3 = 0 := by
    rw [List.length_take, Nat.min_eq_left (by omega)]; exact h3
  have hPfx := streamEncodePrefix_append_triplets (src.take off) [b0, b1, b2] hLen3
  have hFin1 := streamEncode_final_eq_encode (src.take off ++ [b0, b1, b2])
  have hRem1 : streamEncodeRemBytes (src.take off ++ [b0, b1, b2]) = 0 := by
    simp only [streamEncodeRemBytes, List.length_append, List.length_take, List.length_cons,
      List.length_nil]; omega
  rw [hRem1] at hFin1
  have hNil0 : ∀ c, streamEncodeFinalSuffix 0 c = [] := fun _ => rfl
  rw [hNil0, List.append_nil] at hFin1
  rw [hSplit, ← hFin1, hPfx]; simp [streamEncodePrefix]

private theorem streamEncode_drop_eq (src : List (BitVec 8)) (off : Nat)
    (h3 : off % 3 = 0) (hoff : off ≤ src.length) :
    streamEncodePrefix src = Base64.encode (src.take off) ++ streamEncodePrefix (src.drop off) ∧
    streamEncodeCarry src = streamEncodeCarry (src.drop off) ∧
    streamEncodeRemBytes src = streamEncodeRemBytes (src.drop off) := by
  have hEq : src = src.take off ++ src.drop off := (List.take_append_drop off src).symm
  have hLen3 : (src.take off).length % 3 = 0 := by
    rw [List.length_take, Nat.min_eq_left hoff]; exact h3
  refine ⟨?_, ?_, by simp only [streamEncodeRemBytes, List.length_drop]; omega⟩
  · conv => lhs; rw [hEq]
    exact streamEncodePrefix_append_triplets _ _ hLen3
  · conv => lhs; rw [hEq]
    exact streamEncodeCarry_append_triplets _ _ hLen3

private theorem drop_cons_of_lt {α : Type} {xs : List α} {k : Nat} (hk : k < xs.length) :
    ∃ x rest, xs.drop k = x :: rest ∧ xs[k]'hk = x := by
  cases h : xs.drop k with
  | nil => exfalso; have := List.drop_eq_nil_iff.mp h; omega
  | cons x rest =>
      have hg := List.drop_eq_getElem_cons hk
      rw [h] at hg; exact ⟨x, rest, rfl, (List.cons.inj hg).1.symm⟩

section PlainBlocks

variable {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
variable {statePtr srcPtr outPtr outlenPtr tbl12 tbl6 : BitVec 64}
variable {srcBytes outInit statePad : List (BitVec 8)} {outlenInit : BitVec 64}

private theorem blk26_reaches (outRem : List (BitVec 8)) (r11Val : BitVec 64)
    (hPad : statePad.length = 3)
    (hOutRem : outRem.length = outInit.length - (streamEncodePrefix srcBytes).length)
    (hCarry : streamEncodeRemBytes srcBytes ≠ 0 → r11Val.truncate 8 = streamEncodeCarry srcBytes) :
    BufReaches plainPfn symAddr ab tls
      (plainStop statePtr srcPtr outPtr outlenPtr tbl12 tbl6 srcBytes outInit statePad) 26
      [.int .w64 (outPtr + BitVec.ofNat 64 (streamEncodePrefix srcBytes).length),
       .int .w64 outPtr, .int .w64 statePtr, .int .w64 outlenPtr,
       .int .w64 (BitVec.ofNat 64 (streamEncodeRemBytes srcBytes)), .int .w64 r11Val] []
      (mkPlainMem statePtr srcPtr outPtr outlenPtr tbl12 tbl6
        (base64StateBytes 0#32 0#32 0#8 statePad) srcBytes
        (streamEncodePrefix srcBytes ++ outRem) (AsmCore.leBytes64 outlenInit)) := by
  buf_steps; buf_store 0
  · have hTrunc : (BitVec.ofNat 64 (streamEncodeRemBytes srcBytes)).truncate 32 =
        BitVec.ofNat 32 (streamEncodeRemBytes srcBytes) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have : streamEncodeRemBytes srcBytes < 3 := by simp [streamEncodeRemBytes]; omega
      omega
    rw [hTrunc]; exact bufCell_write_state_bytes statePtr 0#32 _ 0#32 0#8 statePad hPad
  buf_steps; buf_store 0
  · exact bufCell_write_state_carry statePtr _ 0#32 0#8 (r11Val.truncate 8) statePad hPad
  buf_steps; buf_store 3
  · rw [bv64_add_sub_cancel_addr]; exact bufCell_write_outlen outlenPtr outlenInit _
  buf_steps
  exact ⟨_, _, r11Val.truncate 8, outRem, rfl, hCarry, hOutRem, by simp⟩

private theorem blk17_reaches
    (hSym6 : symAddr 2 = tbl6) (hSrcLt : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length) (hPad : statePad.length = 3) :
    ∀ (rem off : Nat) (outRem : List (BitVec 8)) (r11Val : BitVec 64),
      rem = srcBytes.length - off → off ≤ srcBytes.length → off % 3 = 0 →
      let written := Base64.encode (srcBytes.take off)
      written.length + outRem.length = outInit.length →
      BufReaches plainPfn symAddr ab tls
        (plainStop statePtr srcPtr outPtr outlenPtr tbl12 tbl6 srcBytes outInit statePad) 17
        [.int .w64 (outPtr + BitVec.ofNat 64 written.length), .int .w64 outPtr,
         .int .w64 (BitVec.ofNat 64 (srcBytes.length - off)),
         .int .w64 (srcPtr + BitVec.ofNat 64 off), .int .w64 statePtr,
         .int .w64 outlenPtr, .int .w64 r11Val] []
        (mkPlainMem statePtr srcPtr outPtr outlenPtr tbl12 tbl6
          (base64StateBytes 0#32 0#32 0#8 statePad) srcBytes
          (written ++ outRem) (AsmCore.leBytes64 outlenInit)) := by
  intro rem; refine Nat.strongRecOn rem fun rem ih => ?_
  intro off outRem r11Val hRem hOff hOff3 written hOutSum
  have hOutBound : written.length + outRem.length ≤ 2 ^ 64 := by
    rw [hOutSum, hOutLen]; exact Nat.le_of_lt (encodedLen_lt_2p64 _ hSrcLt)
  have hSrcBound : srcBytes.length ≤ 2 ^ 64 := by omega
  have hDropEq := streamEncode_drop_eq srcBytes off hOff3 hOff
  have hPfxLen : (streamEncodePrefix srcBytes).length ≤ outInit.length := by
    rw [hOutLen]; exact streamEncodePrefix_length_le_encodedLen srcBytes
  buf_steps; buf_branch
  · -- rdx == 0 → BLK 24 → BLK 26
    rename_i hZero
    have hRem0 := bv64_and_self_eq_zero (by omega) hZero
    have hDropNil : srcBytes.drop off = [] := List.drop_eq_nil_iff.mpr (by omega)
    have hPfxEq : streamEncodePrefix srcBytes = written := by
      rw [hDropEq.1, hDropNil, duffEncode_step0.1, List.append_nil]
    have hRemEq : streamEncodeRemBytes srcBytes = 0 := by
      rw [hDropEq.2.2, hDropNil, duffEncode_step0.2.1]
    buf_enter; buf_pure
    rw [← hPfxEq, show (0#64 : BitVec 64) = BitVec.ofNat 64 (streamEncodeRemBytes srcBytes) by rw [hRemEq]]
    exact blk26_reaches outRem r11Val hPad (by rw [hPfxEq]; omega) (fun h => absurd hRemEq h)
  · -- rdx ≠ 0 → BLK 18
    rename_i hNonZero
    have hRemPos : 0 < srcBytes.length - off := Nat.pos_of_ne_zero fun h0 => hNonZero (by simp [h0])
    have hOffLt : off < srcBytes.length := by omega
    obtain ⟨b0, rest1, hDrop1, hb0⟩ := drop_cons_of_lt hOffLt
    have hOutRem1 : 1 ≤ outRem.length := by
      have hPL := congrArg List.length hDropEq.1; rw [List.length_append, hDrop1] at hPL
      have : 1 ≤ (streamEncodePrefix (b0 :: rest1)).length := by rw [streamEncodePrefix_length]; simp; omega
      have : written.length = (Base64.encode (srcBytes.take off)).length := rfl
      omega
    buf_steps
    buf_load 1; · exact BufCell.read_init_w8 srcPtr .discarded srcBytes off hSrcBound hOffLt
    buf_steps
    buf_load 5; · rw [hSym6, hb0, duff_addr0]; exact bufCell_read_enc6 tbl6 ((b0 >>> 2).truncate 6)
    buf_steps
    buf_store 2; · exact bufCell_write_out_w8 outPtr written outRem _ hOutBound hOutRem1
    buf_steps
    buf_load 1; · exact BufCell.read_init_w8 srcPtr .discarded srcBytes off hSrcBound hOffLt
    buf_steps
    rw [hb0, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_neg1 _ hRemPos]
    let c1 := (b0 <<< 4) &&& 0x30#8
    let w1 := written ++ [enc6BitTable ((b0 >>> 2).truncate 6)]
    let r11_1 : BitVec 64 := bvInsertBits 0 8 (BitVec.zeroExtend 64 b0) (BitVec.zeroExtend 64 c1)
    have hR11_1 : r11_1.truncate 8 = c1 := insertBits_low8_truncate8 _ c1
    have hw1Len : w1.length = written.length + 1 := by simp [w1]
    have hOutBound1 : w1.length + (outRem.drop 1).length ≤ 2 ^ 64 := by simp [w1]; omega
    split
    · -- rdx == 0 → BLK 25 → BLK 26 (1 remaining byte)
      rename_i hZero1
      have hRem1 := bv64_and_self_eq_zero (by omega) hZero1
      have hRest1Nil : rest1 = [] :=
        List.eq_nil_of_length_eq_zero (by have hL := congrArg List.length hDrop1; simp at hL; omega)
      subst hRest1Nil
      have hS1 := duffEncode_step1 b0
      have hPfxEq : streamEncodePrefix srcBytes = w1 := by rw [hDropEq.1, hDrop1, hS1.1]
      have hRemEq : streamEncodeRemBytes srcBytes = 1 := by rw [hDropEq.2.2, hDrop1, hS1.2.1]
      have hCarryEq : streamEncodeCarry srcBytes = c1 := by rw [hDropEq.2.1, hDrop1, hS1.2.2]
      buf_enter; buf_pure
      rw [← hw1Len, ← hPfxEq,
          show (1#64 : BitVec 64) = BitVec.ofNat 64 (streamEncodeRemBytes srcBytes) by rw [hRemEq]]
      simpa only [List.cons_append, List.nil_append, hPfxEq, w1, c1, r11_1] using
        @blk26_reaches symAddr ab tls statePtr srcPtr outPtr outlenPtr tbl12 tbl6
          srcBytes outInit statePad outlenInit (outRem.drop 1) r11_1 hPad
          (by rw [List.length_drop, hPfxEq, hw1Len]; omega) (fun _ => by rw [hR11_1, hCarryEq])
    · -- rdx ≠ 0 → BLK 20
      rename_i hNonZero1
      have hRem1Pos : 0 < srcBytes.length - off - 1 :=
        Nat.pos_of_ne_zero fun h0 => hNonZero1 (by simp [h0])
      have hOff1Lt : off + 1 < srcBytes.length := by omega
      obtain ⟨b1, rest2, hDrop1', hb1⟩ := drop_cons_of_lt hOff1Lt
      have hR1 : rest1 = b1 :: rest2 := by
        have h : srcBytes.drop (off + 1) = rest1 := by rw [← List.drop_drop, hDrop1]; rfl
        rw [← h, hDrop1']
      subst hR1
      have hOutRem2 : 1 ≤ (outRem.drop 1).length := by
        have hPL := congrArg List.length hDropEq.1; rw [List.length_append, hDrop1] at hPL
        have : 2 ≤ (streamEncodePrefix (b0 :: b1 :: rest2)).length := by
          rw [streamEncodePrefix_length]; simp; omega
        have : written.length = (Base64.encode (srcBytes.take off)).length := rfl
        simp; omega
      buf_steps
      buf_load 1; · exact BufCell.read_init_w8 srcPtr .discarded srcBytes (off + 1) hSrcBound hOff1Lt
      buf_steps
      buf_load 5
      · rw [hSym6, hb1, hR11_1, duff_addr1]
        exact bufCell_read_enc6 tbl6 ((c1 ||| (b1 >>> 4)).truncate 6)
      buf_steps
      buf_store 2; · rw [← hw1Len]; exact bufCell_write_out_w8 outPtr w1 (outRem.drop 1) _ hOutBound1 hOutRem2
      buf_steps
      buf_load 1; · exact BufCell.read_init_w8 srcPtr .discarded srcBytes (off + 1) hSrcBound hOff1Lt
      buf_steps
      rw [hb1, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_neg1 _ hRem1Pos]
      let c2 := (b1 <<< 2) &&& 0x3c#8
      let w2 := w1 ++ [enc6BitTable ((c1 ||| (b1 >>> 4)).truncate 6)]
      let r11_2 : BitVec 64 := bvInsertBits 0 8 (BitVec.zeroExtend 64 b1) (BitVec.zeroExtend 64 c2)
      have hR11_2 : r11_2.truncate 8 = c2 := insertBits_low8_truncate8 _ c2
      have hw2Len : w2.length = written.length + 2 := by simp [w2, w1]
      have hOutBound2 : w2.length + (outRem.drop 2).length ≤ 2 ^ 64 := by simp [w2, w1]; omega
      rw [show (outRem.drop 1).drop 1 = outRem.drop 2 by simp]
      split
      · -- rdx == 0 → BLK 23 → BLK 26 (2 remaining bytes)
        rename_i hZero2
        have hRem2 := bv64_and_self_eq_zero (by omega) hZero2
        have hRest2Nil : rest2 = [] :=
          List.eq_nil_of_length_eq_zero (by have hL := congrArg List.length hDrop1; simp at hL; omega)
        subst hRest2Nil
        have hS2 := duffEncode_step2 b0 b1
        have hPfxEq : streamEncodePrefix srcBytes = w2 := by
          rw [hDropEq.1, hDrop1, hS2.1]; simp [w2, w1, c1, written, List.append_assoc]
        have hRemEq : streamEncodeRemBytes srcBytes = 2 := by rw [hDropEq.2.2, hDrop1, hS2.2.1]
        have hCarryEq : streamEncodeCarry srcBytes = c2 := by rw [hDropEq.2.1, hDrop1, hS2.2.2]
        buf_enter; buf_pure
        rw [show written.length + 1 + 1 = w2.length by omega, ← hPfxEq,
            show (2#64 : BitVec 64) = BitVec.ofNat 64 (streamEncodeRemBytes srcBytes) by rw [hRemEq]]
        simpa only [List.cons_append, List.nil_append, hPfxEq, w2, c2, r11_2] using
          @blk26_reaches symAddr ab tls statePtr srcPtr outPtr outlenPtr tbl12 tbl6
            srcBytes outInit statePad outlenInit (outRem.drop 2) r11_2 hPad
            (by rw [List.length_drop, hPfxEq, hw2Len]; omega) (fun _ => by rw [hR11_2, hCarryEq])
      · -- rdx ≠ 0 → BLK 22 → loop back to BLK 17
        rename_i hNonZero2
        have hRem2Pos : 0 < srcBytes.length - off - 1 - 1 :=
          Nat.pos_of_ne_zero fun h0 => hNonZero2 (by simp [h0])
        have hOff2Lt : off + 2 < srcBytes.length := by omega
        obtain ⟨b2, rest3, hDrop2', hb2⟩ := drop_cons_of_lt hOff2Lt
        have hR2 : rest2 = b2 :: rest3 := by
          have h : srcBytes.drop (off + 2) = rest2 := by rw [← List.drop_drop, hDrop1]; rfl
          rw [← h, hDrop2']
        subst hR2
        have hOutRem4Full : 4 ≤ outRem.length := by
          have hPL := congrArg List.length hDropEq.1; rw [List.length_append, hDrop1] at hPL
          have : 4 ≤ (streamEncodePrefix (b0 :: b1 :: b2 :: rest3)).length := by
            rw [streamEncodePrefix_length]; simp; omega
          have : written.length = (Base64.encode (srcBytes.take off)).length := rfl
          omega
        have hOutRem4 : 2 ≤ (outRem.drop 2).length := by simp; omega
        buf_steps
        buf_load 1
        · rw [show off + 1 + 1 = off + 2 by omega]
          exact BufCell.read_init_w8 srcPtr .discarded srcBytes (off + 2) hSrcBound hOff2Lt
        buf_steps
        buf_load 5
        · rw [hSym6, hb2, hR11_2, duff_addr2]
          exact bufCell_read_enc6 tbl6 ((c2 ||| (b2 >>> 6)).truncate 6)
        buf_steps
        buf_store 2
        · rw [show written.length + 1 + 1 = w2.length by omega]
          exact bufCell_write_out_w8 outPtr w2 (outRem.drop 2) _ hOutBound2 (by omega)
        buf_steps
        buf_load 1
        · rw [show off + 1 + 1 = off + 2 by omega]
          exact BufCell.read_init_w8 srcPtr .discarded srcBytes (off + 2) hSrcBound hOff2Lt
        buf_steps
        buf_load 5
        · rw [hSym6, hb2, duff_addr3]; exact bufCell_read_enc6 tbl6 ((b2 &&& 0x3f#8).truncate 6)
        buf_steps
        let w3 := w2 ++ [enc6BitTable ((c2 ||| (b2 >>> 6)).truncate 6)]
        have hw3Len : w3.length = written.length + 3 := by simp [w3, w2, w1]
        have hOutBound3 : w3.length + ((outRem.drop 2).drop 1).length ≤ 2 ^ 64 := by
          simp [w3, w2, w1]; omega
        buf_store 2
        · rw [bv64_add_ofNat_assoc, show written.length + 1 + 1 + 1 = w3.length by omega]
          exact bufCell_write_out_w8 outPtr w3 ((outRem.drop 2).drop 1) _ hOutBound3 (by simp; omega)
        buf_pure
        rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_neg1 _ hRem2Pos]
        have hNextW : w3 ++ [enc6BitTable ((b2 &&& 0x3f#8).truncate 6)] =
            Base64.encode (srcBytes.take (off + 3)) := by
          rw [encode_take_add3 srcBytes off b0 b1 b2 rest3 hOff3 hDrop1,
              ← (duffEncode_step3 b0 b1 b2 rest3).1]
          simp [w3, w2, w1, c1, c2, written, List.append_assoc]
        have hNextLen : (Base64.encode (srcBytes.take (off + 3))).length = written.length + 4 := by
          rw [← hNextW]; simp [w3, w2, w1]
        rw [hNextW, show ((outRem.drop 2).drop 1).drop 1 = outRem.drop 4 by simp,
            show written.length + 1 + 1 + 2 = (Base64.encode (srcBytes.take (off + 3))).length by omega,
            show off + 1 + 1 + 1 = off + 3 by omega,
            show srcBytes.length - off - 1 - 1 - 1 = srcBytes.length - (off + 3) by omega]
        exact ih (srcBytes.length - (off + 3)) (by omega) (off + 3) (outRem.drop 4) r11_2
          rfl (by omega) (by omega) (by rw [hNextLen, List.length_drop]; omega)

private theorem blk13_reaches (outRem : List (BitVec 8)) (off : Nat) (r11Val : BitVec 64)
    (hSym6 : symAddr 2 = tbl6) (hSrcLt : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length) (hPad : statePad.length = 3)
    (hOff : off ≤ srcBytes.length) (hOff3 : off % 3 = 0)
    (hOutSum : (Base64.encode (srcBytes.take off)).length + outRem.length = outInit.length) :
    let written := Base64.encode (srcBytes.take off)
    BufReaches plainPfn symAddr ab tls
      (plainStop statePtr srcPtr outPtr outlenPtr tbl12 tbl6 srcBytes outInit statePad) 13
      [.int .w64 (outPtr + BitVec.ofNat 64 written.length), .int .w64 outPtr,
       .int .w64 (BitVec.ofNat 64 srcBytes.length), .int .w64 (srcPtr + BitVec.ofNat 64 off),
       .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 r11Val] []
      (mkPlainMem statePtr srcPtr outPtr outlenPtr tbl12 tbl6
        (base64StateBytes 0#32 0#32 0#8 statePad) srcBytes
        (written ++ outRem) (AsmCore.leBytes64 outlenInit)) := by
  dsimp only; buf_enter; buf_pure
  rw [BitVec.add_comm (BitVec.ofNat 64 srcBytes.length) srcPtr,
      bv64_sub_add_cancel srcPtr srcBytes.length off hOff]
  exact blk17_reaches hSym6 hSrcLt hOutLen hPad
    (srcBytes.length - off) off outRem r11Val rfl hOff hOff3 hOutSum

/-! ### 12-Bit Table Chunk Stepper & Unrolled Fast Path (BLK 6–12) -/

private theorem bufCell_read_src_w64_eq (srcPtr addr : BitVec 64) (srcBytes : List (BitVec 8))
    (k : Nat) (hAddr : addr = srcPtr + BitVec.ofNat 64 k)
    (hBound : srcBytes.length ≤ 2 ^ 64) (hRange : k + 8 ≤ srcBytes.length) :
    (BufCell.init srcPtr .discarded srcBytes).read addr .w64 =
      some (.int .w64 (AsmCore.word64OfBytesLE srcBytes k)) := by
  rw [hAddr]; exact BufCell.read_init_w64 srcPtr .discarded srcBytes k hBound hRange

private theorem bufFuncMReaches_of_mem_eq {m m' : BufMem} {prog : FuncM StepOutcome}
    {Q : StepOutcome → BufMem → Prop} (hEq : m = m') (h : BufFuncMReaches m' prog Q) :
    BufFuncMReaches m prog Q := hEq ▸ h

private theorem enc12_chunk_collapse (srcBytes outRem : List (BitVec 8))
    (off sOff oOff sOff' oOff' : Nat)
    (hS : sOff + 6 = sOff') (hO : oOff + 8 = oOff')
    (h3 : off % 3 = 0) (hs3 : sOff % 3 = 0) (hoff : off + sOff + 8 ≤ srcBytes.length) :
    let be := bvBswap .w64 (AsmCore.word64OfBytesLE srcBytes (off + sOff))
    ((((Base64.encode (srcBytes.take (off + sOff)) ++
        AsmCore.leBytes16 (enc12BitTable (BitVec.truncate 12 (be >>> 52)))) ++
        AsmCore.leBytes16 (enc12BitTable (BitVec.truncate 12 (be >>> 40 &&& 4095#64)))) ++
        AsmCore.leBytes16 (enc12BitTable (BitVec.truncate 12 (be >>> 28 &&& 4095#64)))) ++
        AsmCore.leBytes16 (enc12BitTable (BitVec.truncate 12 (be >>> 16 &&& 4095#64)))) ++
      ((((outRem.drop oOff).drop 2).drop 2).drop 2).drop 2 =
    Base64.encode (srcBytes.take (off + sOff')) ++ outRem.drop oOff' := by
  dsimp only
  subst hS; subst hO
  have hSlice := (enc12Bit_step64_slice (src := srcBytes) (off := off + sOff) hoff).1
  rw [word64OfBytesLE_take_drop] at hSlice
  have hDrop : ((((outRem.drop oOff).drop 2).drop 2).drop 2).drop 2 = outRem.drop (oOff + 8) := by
    simp [Nat.add_assoc]
  rw [hDrop, show off + (sOff + 6) = (off + sOff) + 6 by omega,
      encode_take_add6 srcBytes (off + sOff) (by omega) (by omega), ← hSlice]
  simp [List.append_assoc]

private theorem envGet_cons_zero (v : Val) (env : List Val) : envGet (v :: env) 0 = v := rfl
private theorem envGet_cons_succ (v : Val) (env : List Val) (k : Nat) :
    envGet (v :: env) (k + 1) = envGet env k := rfl

private theorem envGet_dead_append {dead base : List Val} {n k : Nat}
    (hLen : dead.length = n) :
    envGet (dead ++ base) k =
      match n - k with | 0 => envGet base (k - n) | _ + 1 => envGet dead k := by
  split
  · next h => simp [envGet, List.getElem?_append_right (by omega : dead.length ≤ k), hLen]
  · next h => simp [envGet, List.getElem?_append_left (by omega : k < dead.length)]

private theorem evalCorePureOp_add64 (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (a b : BitVec 64) :
    (evalCorePureOp symAddr ab tls (.bin .add .w64) [.int .w64 a, .int .w64 b]).as64 = a + b := rfl

private theorem evalCorePureOp_add64_val (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (a b : BitVec 64) :
    evalCorePureOp symAddr ab tls (.bin .add .w64) [.int .w64 a, .int .w64 b] = .int .w64 (a + b) := rfl

private theorem evalCorePureOp_ne64_val (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (a b : BitVec 64) :
    evalCorePureOp symAddr ab tls (.cmp .ne .w64) [.int .w64 a, .int .w64 b] = .bool (a != b) := rfl

private theorem bufFuncMReaches_of_env_eq
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {ops : List PromotedOp} {env env' : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM StepOutcome} {m : BufMem}
    {Q : StepOutcome → BufMem → Prop} (hEq : env = env')
    (h : BufFuncMReaches m (evalPromotedOps symAddr ab tls ops env' regs k) Q) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls ops env regs k) Q := hEq ▸ h

private theorem bufFuncMReaches_absorb_env
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {ops : List PromotedOp} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM StepOutcome} {m : BufMem}
    {Q : StepOutcome → BufMem → Prop} (pfx base : List Val)
    (h : ∀ (dead : List Val), dead.length = pfx.length →
      BufFuncMReaches m (evalPromotedOps symAddr ab tls ops (dead ++ base) regs k) Q) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls ops (pfx ++ base) regs k) Q :=
  h pfx rfl

local macro "step_enc12_out16" "(" sOff:term "," srcBytes:term "," off:term "," hOff3:term "," norm:tactic ")" : tactic =>
  `(tactic| (
    buf_steps; buf_store 2
    · exact bufCell_write_out_w16_eq _ _ _ _ _
        (by $norm; simp only [List.length_append, AsmCore.leBytes16, List.length_cons, List.length_nil]
            rw [encode_take_length $srcBytes ($off + $sOff) (by omega) (by omega),
                encode_take_length $srcBytes $off $hOff3 (by omega), bv64_add_ofNat_assoc] <;>
            exact congrArg (fun k => _ + BitVec.ofNat 64 k) (by omega))
        (by simp only [List.length_append, AsmCore.leBytes16, List.length_cons, List.length_nil, List.length_drop]
            rw [encode_take_length $srcBytes ($off + $sOff) (by omega) (by omega),
                encode_take_length $srcBytes $off $hOff3 (by omega)] at *; omega)
        (by simp only [List.length_drop]; omega)))

local macro "step_enc12_chunk" "(" sOff:term "," oOff:term "," sOff':term "," oOff':term ","
    srcBytes:term "," outRem:term "," off:term "," hOff3:term "," hSrcBound:term "," hSym12:term "," norm:tactic ")" : tactic =>
  `(tactic| (
    buf_steps; buf_load 1
    · exact bufCell_read_src_w64_eq _ _ _ ($off + $sOff)
        (by $norm; (try rw [bv64_add_ofNat_assoc]) <;> exact congrArg (fun k => _ + BitVec.ofNat 64 k) (by omega))
        $hSrcBound (by omega)
    buf_steps; buf_load 4; · exact bufCell_read_enc12_eq _ _ _ (by rw [($hSym12), enc12_addr0])
    buf_steps; buf_store 2
    · exact bufCell_write_out_w16_eq _ _ _ _ _
        (by $norm; rw [encode_take_length $srcBytes ($off + $sOff) (by omega) (by omega),
                encode_take_length $srcBytes $off $hOff3 (by omega)]
            (try rw [bv64_add_ofNat_assoc]) <;> exact congrArg (fun k => _ + BitVec.ofNat 64 k) (by omega))
        (by rw [encode_take_length $srcBytes ($off + $sOff) (by omega) (by omega),
                encode_take_length $srcBytes $off $hOff3 (by omega), List.length_drop] at *; omega)
        (by rw [List.length_drop]; omega)
    buf_steps; buf_load 4; · exact bufCell_read_enc12_eq _ _ _ (by rw [($hSym12), enc12_addr_mid 40])
    step_enc12_out16 ($sOff, $srcBytes, $off, $hOff3, $norm)
    buf_steps; buf_load 4; · exact bufCell_read_enc12_eq _ _ _ (by rw [($hSym12), enc12_addr_mid 28])
    step_enc12_out16 ($sOff, $srcBytes, $off, $hOff3, $norm)
    buf_steps; buf_load 4; · exact bufCell_read_enc12_eq _ _ _ (by rw [($hSym12), enc12_addr3])
    step_enc12_out16 ($sOff, $srcBytes, $off, $hOff3, $norm)
    refine bufFuncMReaches_of_mem_eq (by
      simp only [List.cons_append, List.nil_append]
      rw [enc12_chunk_collapse $srcBytes $outRem $off $sOff $oOff $sOff' $oOff' rfl rfl $hOff3 (by omega) (by omega)]) ?_))

local macro "step_enc12_chunk_blk6" "(" sOff:term "," oOff:term "," sOff':term "," oOff':term ","
    srcBytes:term "," outRem:term "," off:term "," hOff3:term "," hSrcBound:term ","
    hSym12:term "," baseEnv:term "," dead:ident "," hDead:ident ")" : tactic =>
  `(tactic| (
    step_enc12_chunk ($sOff, $oOff, $sOff', $oOff', $srcBytes, $outRem, $off, $hOff3, $hSrcBound, $hSym12,
      simp only [envGet_cons_succ, envGet_dead_append ($hDead:ident), Nat.reduceSub,
        $baseEnv:term, envGet_cons_zero, evalCorePureOp_add64])
    refine bufFuncMReaches_of_env_eq (env' := _ ++ $baseEnv) (by simp only [← List.cons_append]; rfl) ?_
    refine bufFuncMReaches_absorb_env _ $baseEnv fun _ _ => ?_
    rename_i deadNew hDeadNew
    simp only [List.length_cons, ($hDead:ident), Nat.add_assoc, Nat.reduceAdd] at hDeadNew
    clear $dead $hDead; revert deadNew hDeadNew; intro $dead $hDead))

private theorem encode_take_len_add (src : List (BitVec 8)) (off m : Nat)
    (h3 : off % 3 = 0) (hm : off + 3 * m ≤ src.length) :
    (Base64.encode (src.take off)).length + 4 * m = (Base64.encode (src.take (off + 3 * m))).length := by
  rw [encode_take_length src off h3 (by omega), encode_take_length src (off + 3 * m) (by omega) hm]; omega

private theorem outRem_drop_sum (src outInit outRem : List (BitVec 8)) (off m : Nat)
    (h3 : off % 3 = 0) (hm : off + 3 * m ≤ src.length) (hRem : 4 * m ≤ outRem.length)
    (hSum : (Base64.encode (src.take off)).length + outRem.length = outInit.length) :
    (Base64.encode (src.take (off + 3 * m))).length + (outRem.drop (4 * m)).length = outInit.length := by
  rw [← encode_take_len_add src off m h3 hm, List.length_drop]; omega

private theorem blk11_reaches (outRem : List (BitVec 8)) (off : Nat) (r11Val : BitVec 64)
    (hSym12 : symAddr 1 = tbl12) (hSym6 : symAddr 2 = tbl6) (hSrcLt : srcBytes.length < 2 ^ 61)
    (hSrcGe8 : 8 ≤ srcBytes.length) (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3) (hOffEq : off = 6 * (2 * (((srcBytes.length - 2) / 6) / 2)))
    (hOutSum : (Base64.encode (srcBytes.take off)).length + outRem.length = outInit.length) :
    let written := Base64.encode (srcBytes.take off)
    BufReaches plainPfn symAddr ab tls
      (plainStop statePtr srcPtr outPtr outlenPtr tbl12 tbl6 srcBytes outInit statePad) 11
      [.int .w64 (outPtr + BitVec.ofNat 64 written.length), .int .w64 outPtr,
       .int .w64 (BitVec.ofNat 64 srcBytes.length), .int .w64 (srcPtr + BitVec.ofNat 64 off),
       .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr,
       .int .w64 (BitVec.ofNat 64 ((srcBytes.length - 2) / 6)), .int .w64 r11Val] []
      (mkPlainMem statePtr srcPtr outPtr outlenPtr tbl12 tbl6
        (base64StateBytes 0#32 0#32 0#8 statePad) srcBytes (written ++ outRem) (AsmCore.leBytes64 outlenInit)) := by
  dsimp only; have hOff3 : off % 3 = 0 := by omega
  have hSrcBound : srcBytes.length ≤ 2 ^ 64 := by omega
  have hOutBound : (Base64.encode (srcBytes.take off)).length + outRem.length ≤ 2 ^ 64 := by
    rw [hOutSum, hOutLen]; exact Nat.le_of_lt (encodedLen_lt_2p64 _ hSrcLt)
  buf_steps; rw [(bit8_and_eq_zero_iff_bit ((srcBytes.length - 2) / 6)).2.2]; buf_branch
  · exact blk13_reaches outRem off r11Val hSym6 hSrcLt hOutLen hPad (by omega) hOff3 hOutSum
  · rename_i hBit1
    have hMod : ((srcBytes.length - 2) / 6) % 2 = 1 := by simp only [decide_eq_true_eq] at hBit1; omega
    have hOutRem8 : 8 ≤ outRem.length := by
      have := (encode_write_bounds (n := srcBytes.length) (off := off) hOff3).2.1 (by omega)
      have := encode_take_length srcBytes off hOff3 (by omega); omega
    rw [show Base64.encode (srcBytes.take off) ++ outRem = Base64.encode (srcBytes.take (off + 0)) ++ outRem.drop 0 by simp]
    step_enc12_chunk (0, 0, 6, 8, srcBytes, outRem, off, hOff3, hSrcBound, hSym12, skip)
    buf_pure
    rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, encode_take_len_add srcBytes off 2 hOff3 (by omega)]
    exact blk13_reaches (outRem.drop 8) (off + 6) r11Val hSym6 hSrcLt hOutLen hPad (by omega) (by omega)
      (outRem_drop_sum srcBytes outInit outRem off 2 hOff3 (by omega) hOutRem8 hOutSum)

private theorem blk9_reaches (outRem : List (BitVec 8)) (off : Nat) (r11Val : BitVec 64)
    (hSym12 : symAddr 1 = tbl12) (hSym6 : symAddr 2 = tbl6) (hSrcLt : srcBytes.length < 2 ^ 61)
    (hSrcGe8 : 8 ≤ srcBytes.length) (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3) (hOffEq : off = 6 * (4 * (((srcBytes.length - 2) / 6) / 4)))
    (hOutSum : (Base64.encode (srcBytes.take off)).length + outRem.length = outInit.length) :
    let written := Base64.encode (srcBytes.take off)
    BufReaches plainPfn symAddr ab tls
      (plainStop statePtr srcPtr outPtr outlenPtr tbl12 tbl6 srcBytes outInit statePad) 9
      [.int .w64 (outPtr + BitVec.ofNat 64 written.length), .int .w64 outPtr,
       .int .w64 (srcPtr + BitVec.ofNat 64 off), .int .w64 srcPtr, .int .w64 statePtr,
       .int .w64 outlenPtr, .int .w64 (BitVec.ofNat 64 ((srcBytes.length - 2) / 6)),
       .int .w64 r11Val, .int .w64 (BitVec.ofNat 64 srcBytes.length)] []
      (mkPlainMem statePtr srcPtr outPtr outlenPtr tbl12 tbl6
        (base64StateBytes 0#32 0#32 0#8 statePad) srcBytes (written ++ outRem) (AsmCore.leBytes64 outlenInit)) := by
  dsimp only; have hOff3 : off % 3 = 0 := by omega
  have hSrcBound : srcBytes.length ≤ 2 ^ 64 := by omega
  have hOutBound : (Base64.encode (srcBytes.take off)).length + outRem.length ≤ 2 ^ 64 := by
    rw [hOutSum, hOutLen]; exact Nat.le_of_lt (encodedLen_lt_2p64 _ hSrcLt)
  buf_steps; rw [(bit8_and_eq_zero_iff_bit ((srcBytes.length - 2) / 6)).2.1]; buf_branch
  · rename_i hBit0; simp only [decide_eq_true_eq] at hBit0
    exact blk11_reaches outRem off r11Val hSym12 hSym6 hSrcLt hSrcGe8 hOutLen hPad (by omega) hOutSum
  · rename_i hBit1
    have hMod : (((srcBytes.length - 2) / 6) / 2) % 2 = 1 := by simp only [decide_eq_true_eq] at hBit1; omega
    have hOutRem16 : 16 ≤ outRem.length := by
      have := encode_take_length srcBytes off hOff3 (by omega)
      have : Base64.encodedLen srcBytes.length = ((srcBytes.length + 2) / 3) * 4 := rfl; omega
    rw [show Base64.encode (srcBytes.take off) ++ outRem = Base64.encode (srcBytes.take (off + 0)) ++ outRem.drop 0 by simp]
    step_enc12_chunk (0, 0, 6, 8, srcBytes, outRem, off, hOff3, hSrcBound, hSym12, skip)
    step_enc12_chunk (6, 8, 12, 16, srcBytes, outRem, off, hOff3, hSrcBound, hSym12, skip)
    buf_pure
    rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, encode_take_len_add srcBytes off 4 hOff3 (by omega)]
    exact blk11_reaches (outRem.drop 16) (off + 12) r11Val hSym12 hSym6 hSrcLt hSrcGe8 hOutLen hPad (by omega)
      (outRem_drop_sum srcBytes outInit outRem off 4 hOff3 (by omega) hOutRem16 hOutSum)

private theorem blk7_reaches (outRem : List (BitVec 8)) (off : Nat) (r11Val : BitVec 64)
    (hSym12 : symAddr 1 = tbl12) (hSym6 : symAddr 2 = tbl6) (hSrcLt : srcBytes.length < 2 ^ 61)
    (hSrcGe8 : 8 ≤ srcBytes.length) (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3) (hOffEq : off = 6 * (8 * (((srcBytes.length - 2) / 6) / 8)))
    (hOutSum : (Base64.encode (srcBytes.take off)).length + outRem.length = outInit.length) :
    let written := Base64.encode (srcBytes.take off)
    BufReaches plainPfn symAddr ab tls
      (plainStop statePtr srcPtr outPtr outlenPtr tbl12 tbl6 srcBytes outInit statePad) 7
      [.int .w64 (outPtr + BitVec.ofNat 64 written.length), .int .w64 outPtr,
       .int .w64 (srcPtr + BitVec.ofNat 64 off), .int .w64 srcPtr, .int .w64 statePtr,
       .int .w64 outlenPtr, .int .w64 (BitVec.ofNat 64 ((srcBytes.length - 2) / 6)),
       .int .w64 r11Val, .int .w64 (BitVec.ofNat 64 srcBytes.length)] []
      (mkPlainMem statePtr srcPtr outPtr outlenPtr tbl12 tbl6
        (base64StateBytes 0#32 0#32 0#8 statePad) srcBytes (written ++ outRem) (AsmCore.leBytes64 outlenInit)) := by
  dsimp only; have hOff3 : off % 3 = 0 := by omega
  have hSrcBound : srcBytes.length ≤ 2 ^ 64 := by omega
  have hOutBound : (Base64.encode (srcBytes.take off)).length + outRem.length ≤ 2 ^ 64 := by
    rw [hOutSum, hOutLen]; exact Nat.le_of_lt (encodedLen_lt_2p64 _ hSrcLt)
  buf_steps; rw [(bit8_and_eq_zero_iff_bit ((srcBytes.length - 2) / 6)).1]; buf_branch
  · rename_i hBit0; simp only [decide_eq_true_eq] at hBit0
    exact blk9_reaches outRem off r11Val hSym12 hSym6 hSrcLt hSrcGe8 hOutLen hPad (by omega) hOutSum
  · rename_i hBit1
    have hMod : (((srcBytes.length - 2) / 6) / 4) % 2 = 1 := by simp only [decide_eq_true_eq] at hBit1; omega
    have hOutRem32 : 32 ≤ outRem.length := by
      have := encode_take_length srcBytes off hOff3 (by omega)
      have : Base64.encodedLen srcBytes.length = ((srcBytes.length + 2) / 3) * 4 := rfl; omega
    rw [show Base64.encode (srcBytes.take off) ++ outRem = Base64.encode (srcBytes.take (off + 0)) ++ outRem.drop 0 by simp]
    step_enc12_chunk (0, 0, 6, 8, srcBytes, outRem, off, hOff3, hSrcBound, hSym12, skip)
    step_enc12_chunk (6, 8, 12, 16, srcBytes, outRem, off, hOff3, hSrcBound, hSym12, skip)
    step_enc12_chunk (12, 16, 18, 24, srcBytes, outRem, off, hOff3, hSrcBound, hSym12, skip)
    step_enc12_chunk (18, 24, 24, 32, srcBytes, outRem, off, hOff3, hSrcBound, hSym12, skip)
    buf_pure
    rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, encode_take_len_add srcBytes off 8 hOff3 (by omega)]
    exact blk9_reaches (outRem.drop 32) (off + 24) r11Val hSym12 hSym6 hSrcLt hSrcGe8 hOutLen hPad (by omega)
      (outRem_drop_sum srcBytes outInit outRem off 8 hOff3 (by omega) hOutRem32 hOutSum)

set_option maxHeartbeats 600000 in
private theorem blk6_reaches (r11Val : BitVec 64)
    (hSym12 : symAddr 1 = tbl12) (hSym6 : symAddr 2 = tbl6) (hSrcLt : srcBytes.length < 2 ^ 61)
    (hSrcGe8 : 8 ≤ srcBytes.length) (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3) :
    ∀ (remIter off : Nat) (outRem : List (BitVec 8)),
      1 ≤ remIter → off + 48 * remIter = 48 * (((srcBytes.length - 2) / 6) / 8) → off % 3 = 0 →
      (Base64.encode (srcBytes.take off)).length + outRem.length = outInit.length →
      let written := Base64.encode (srcBytes.take off)
      BufReaches plainPfn symAddr ab tls
        (plainStop statePtr srcPtr outPtr outlenPtr tbl12 tbl6 srcBytes outInit statePad) 6
        [.int .w64 (outPtr + BitVec.ofNat 64 written.length), .int .w64 outPtr,
         .int .w64 (BitVec.ofNat 64 remIter), .int .w64 (srcPtr + BitVec.ofNat 64 off),
         .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr,
         .int .w64 (BitVec.ofNat 64 ((srcBytes.length - 2) / 6)), .int .w64 r11Val,
         .int .w64 (BitVec.ofNat 64 srcBytes.length)] []
        (mkPlainMem statePtr srcPtr outPtr outlenPtr tbl12 tbl6
          (base64StateBytes 0#32 0#32 0#8 statePad) srcBytes (written ++ outRem) (AsmCore.leBytes64 outlenInit)) := by
  intro remIter; induction remIter with
  | zero => intro _ _ hGe; omega
  | succ rem' ih =>
      intro off outRem _ hSumIter hOff3 hOutSum; dsimp only
      have hSrcBound : srcBytes.length ≤ 2 ^ 64 := by omega
      have hOutBound : (Base64.encode (srcBytes.take off)).length + outRem.length ≤ 2 ^ 64 := by
        rw [hOutSum, hOutLen]; exact Nat.le_of_lt (encodedLen_lt_2p64 _ hSrcLt)
      have hOutRem64 : 64 ≤ outRem.length := by
        have := encode_take_length srcBytes off hOff3 (by omega)
        have : Base64.encodedLen srcBytes.length = ((srcBytes.length + 2) / 3) * 4 := rfl; omega
      rw [show Base64.encode (srcBytes.take off) ++ outRem = Base64.encode (srcBytes.take (off + 0)) ++ outRem.drop 0 by simp]
      let baseEnv : List Val :=
        [.int .w64 (BitVec.ofNat 64 srcBytes.length), .int .w64 r11Val,
         .int .w64 (BitVec.ofNat 64 ((srcBytes.length - 2) / 6)), .int .w64 outlenPtr,
         .int .w64 statePtr, .int .w64 srcPtr, .int .w64 (srcPtr + BitVec.ofNat 64 off),
         .int .w64 (BitVec.ofNat 64 (rem' + 1)), .int .w64 outPtr,
         .int .w64 (outPtr + BitVec.ofNat 64 (Base64.encode (srcBytes.take off)).length)]
      buf_enter
      refine bufFuncMReaches_of_env_eq (env' := ([] : List Val) ++ baseEnv) rfl ?_
      refine bufFuncMReaches_absorb_env [] baseEnv fun dead hDead => ?_
      simp only [List.length_nil] at hDead
      step_enc12_chunk_blk6 (0, 0, 6, 8, srcBytes, outRem, off, hOff3, hSrcBound, hSym12, baseEnv, dead, hDead)
      step_enc12_chunk_blk6 (6, 8, 12, 16, srcBytes, outRem, off, hOff3, hSrcBound, hSym12, baseEnv, dead, hDead)
      step_enc12_chunk_blk6 (12, 16, 18, 24, srcBytes, outRem, off, hOff3, hSrcBound, hSym12, baseEnv, dead, hDead)
      step_enc12_chunk_blk6 (18, 24, 24, 32, srcBytes, outRem, off, hOff3, hSrcBound, hSym12, baseEnv, dead, hDead)
      step_enc12_chunk_blk6 (24, 32, 30, 40, srcBytes, outRem, off, hOff3, hSrcBound, hSym12, baseEnv, dead, hDead)
      step_enc12_chunk_blk6 (30, 40, 36, 48, srcBytes, outRem, off, hOff3, hSrcBound, hSym12, baseEnv, dead, hDead)
      step_enc12_chunk_blk6 (36, 48, 42, 56, srcBytes, outRem, off, hOff3, hSrcBound, hSym12, baseEnv, dead, hDead)
      step_enc12_chunk_blk6 (42, 56, 48, 64, srcBytes, outRem, off, hOff3, hSrcBound, hSym12, baseEnv, dead, hDead)
      buf_pure
      simp only [envGet_cons_succ, envGet_dead_append hDead, Nat.reduceSub,
        baseEnv, envGet_cons_zero, evalCorePureOp_add64_val, evalCorePureOp_ne64_val]
      rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_neg1 (rem' + 1) (by omega),
          show (rem' + 1 - 1) = rem' by omega, encode_take_len_add srcBytes off 16 hOff3 (by omega)]
      have hNextSum := outRem_drop_sum srcBytes outInit outRem off 16 hOff3 (by omega) hOutRem64 hOutSum
      buf_branch
      · rename_i hNe0
        exact ih (off + 48) (outRem.drop 64)
          (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hNe0) (by omega) (by omega) hNextSum
      · rename_i hEq0
        have hRem0 : rem' = 0 := bv64_eq_zero_nat (by omega) (by simpa using hEq0)
        exact blk7_reaches (outRem.drop 64) (off + 48) r11Val hSym12 hSym6 hSrcLt hSrcGe8
          hOutLen hPad (by omega) hNextSum

/-! ### Entry Dispatch (BLK 0–5) -/

private theorem bufCell_read_state_bytes0 (statePtr : BitVec 64) (pad : List (BitVec 8))
    (hpad : pad.length = 3) :
    (BufCell.init statePtr .full (base64StateBytes 0#32 0#32 0#8 pad)).read statePtr .w32 =
      some (.int .w32 0#32) := by
  have hLen : (base64StateBytes 0#32 0#32 0#8 pad).length = 12 := by simp [base64StateBytes, AsmCore.leBytes32, hpad]
  have h := BufCell.read_init_w32 statePtr .full _ 0 (by rw [hLen]; decide) (by rw [hLen]; decide)
  rw [BitVec.add_zero] at h; rw [h]; simp [base64StateBytes, AsmCore.leBytes32, AsmCore.word32OfBytesLE]

private theorem bufCell_read_state_carry0 (statePtr : BitVec 64) (pad : List (BitVec 8))
    (hpad : pad.length = 3) :
    (BufCell.init statePtr .full (base64StateBytes 0#32 0#32 0#8 pad)).read (statePtr + 8#64) .w8 =
      some (.int .w8 0#8) := by
  have hLen : (base64StateBytes 0#32 0#32 0#8 pad).length = 12 := by simp [base64StateBytes, AsmCore.leBytes32, hpad]
  rw [BufCell.read_init_w8 statePtr .full _ 8 (by rw [hLen]; decide) (by rw [hLen]; decide)]
  simp [base64StateBytes, AsmCore.leBytes32]

private theorem blk0_reaches (r9Arg : Val)
    (hSym12 : symAddr 1 = tbl12) (hSym6 : symAddr 2 = tbl6) (hSrcLt : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length) (hPad : statePad.length = 3) :
    BufReaches plainPfn symAddr ab tls
      (plainStop statePtr srcPtr outPtr outlenPtr tbl12 tbl6 srcBytes outInit statePad) 0
      [.int .w64 statePtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
       .int .w64 outPtr, .int .w64 outlenPtr, r9Arg] []
      (mkPlainMem statePtr srcPtr outPtr outlenPtr tbl12 tbl6
        (base64StateBytes 0#32 0#32 0#8 statePad) srcBytes
        outInit (AsmCore.leBytes64 outlenInit)) := by
  have hEncNil : Base64.encode [] = [] := rfl
  have hZ : (Base64.encode (srcBytes.take 0)).length = 0 := rfl
  buf_steps; buf_load 0; · exact bufCell_read_state_bytes0 statePtr statePad hPad
  buf_steps; buf_load 0; · exact bufCell_read_state_carry0 statePtr statePad hPad
  buf_steps; buf_branch
  · -- srclen < 8 → BLK 13
    simpa only [hZ, BitVec.add_zero, List.take_zero, hEncNil, List.length_nil, List.nil_append] using
      blk13_reaches outInit 0 0#64 hSym6 hSrcLt hOutLen hPad (by omega) (by omega) (by rw [hZ]; omega)
  · -- 8 ≤ srclen → BLK 4
    rename_i hGe8Bv
    have hSrcGe8 : 8 ≤ srcBytes.length := by
      rw [bv64_ult_iff (by omega) (by decide)] at hGe8Bv; omega
    buf_enter; buf_pure
    rw [bv64_add_neg2 srcBytes.length (by omega),
        bv64_mulhU_div (srcBytes.length - 2) 2 (by omega) (by decide)]
    buf_branch
    · -- srclen - 2 < 48 → BLK 7 (off = 0, K < 8)
      rename_i hLt48Bv
      have hLt48 : srcBytes.length - 2 < 48 :=
        (bv64_ult_iff (by omega) (by decide)).mp hLt48Bv
      simpa only [hZ, BitVec.add_zero, List.take_zero, hEncNil, List.length_nil, List.nil_append] using
        blk7_reaches outInit 0 0#64 hSym12 hSym6 hSrcLt hSrcGe8 hOutLen hPad (by omega) (by rw [hZ]; omega)
    · -- 48 ≤ srclen - 2 → BLK 5 → BLK 6
      rename_i hGe48Bv
      have hGe48 : 48 ≤ srcBytes.length - 2 := by
        rw [bv64_ult_iff (by omega) (by decide)] at hGe48Bv; omega
      buf_enter; buf_pure
      rw [bv64_mulhU_div (srcBytes.length - 2) 5 (by omega) (by decide)]
      simpa only [hZ, BitVec.add_zero, List.take_zero, hEncNil, List.length_nil, List.nil_append] using
        blk6_reaches 0#64 hSym12 hSym6 hSrcLt hSrcGe8 hOutLen hPad
          ((srcBytes.length - 2) / 48) 0 outInit (by omega) (by omega) (by omega) (by rw [hZ]; omega)

end PlainBlocks

/-! ## 3. Lowering Certificate & Public `FnSpecAt` Theorem -/

private theorem plainCert_dataRefs_ok :
    (base64_stream_encode_plainCert.dataRefs.all fun d =>
      (d.target == .sym "base64_table_enc_12bit" false && d.symId == 1 && d.effAddend == 0) ||
      (d.target == .sym "base64_table_enc_6bit" false && d.symId == 2 && d.effAddend == 0)) = true := by
  decide

private theorem fnSpecAt_assume_args_len6 {runCfg : X86.RunCfg} {addr : BitVec 64}
    {ctx : X86.SepProp} {s : FnSpec} (hCc : s.cc = base64Sysv6CC)
    (h : FnSpecAt runCfg addr ctx
      (s.withPrePost (fun args => ⌜args.length = 6⌝ ∗ s.spec.pre args) s.spec.post)) :
    FnSpecAt runCfg addr ctx s := by
  intro rb retAddr cap hsp hdf hcap
  have hLen6 : (readCallConvArgs s.cc rb).length = 6 := by rw [hCc]; rfl
  refine X86.Reaches.mono_pre ?_ (h rb retAddr cap hsp hdf hcap)
  dsimp only [FnSpec.withPrePost]
  exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.pure_sepConj_intro_left hLen6 X86.Entails.rfl))))))

private theorem list_eq_six_of_take5 {α : Type} {xs : List α} {a0 a1 a2 a3 a4 : α}
    (hLen : xs.length = 6) (hTake : xs.take 5 = [a0, a1, a2, a3, a4]) :
    ∃ a5, xs = [a0, a1, a2, a3, a4, a5] := by
  match xs, hLen, hTake with
  | [_, _, _, _, _, x5], _, hT =>
      simp only [List.take, List.cons.injEq, and_true] at hT
      rcases hT with ⟨rfl, rfl, rfl, rfl, rfl⟩; exact ⟨x5, rfl⟩

public section

/-- Placement-generic ProofLib V5 (`BufReaches`) verification of `base64_stream_encode_plain`
    satisfying `streamEncodeFnSpec` over arbitrary `pl : LinkPlacement`. -/
theorem base64_stream_encode_plain_fnSpecAt
    {runCfg : X86.RunCfg} {pl : X86.ObjLink.LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (c : X86.CpuProfile)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes outInit statePad : List (BitVec 8)) (outlenInit : BitVec 64)
    (hCode : ctx ⊢ X86.ObjLink.CodeAtomLoaded base64_stream_encode_plainAtom pl)
    (hEnc6 : ctx ⊢ X86.ObjLink.RODataAtomLoaded base64_table_enc_6bitAtom pl)
    (hEnc12 : ctx ⊢ X86.ObjLink.RODataAtomLoaded base64_table_enc_12bitAtom pl)
    (hSymEnc6 : pl.symAddr "base64_table_enc_6bit" = pl.atomAddr base64_table_enc_6bitAtomId)
    (hSymEnc12 : pl.symAddr "base64_table_enc_12bit" = pl.atomAddr base64_table_enc_12bitAtomId)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    ProofLib.X86.ABI.FnSpecAt runCfg (pl.atomAddr base64_stream_encode_plainAtom.id) ctx
      (CaseStudies.Base64SimdX86.Proofs.streamEncodeFnSpec c
        statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad outlenInit) := by
  refine fnSpecAt_assume_args_len6 rfl ?_
  let tbl12Addr := pl.atomAddr base64_table_enc_12bitAtomId
  let tbl6Addr := pl.atomAddr base64_table_enc_6bitAtomId
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then pl.atomAddr base64_stream_encode_plainAtom.id
        else if s = 1 then tbl12Addr else tbl6Addr
      calls := fun _ _ _ => False, callsInd := fun _ _ _ => False
      callConvs := x86CallConvTable, ctx := ctx, ctxPers := inferInstance
      stackOf := fun _ => 48, tls := none }
  let P : MidProg := MidProg.empty.add 0 base64_stream_encode_plainCert.toMidFn
  have hLookupCc : env.callConvs.lookup ccSysv6 = some base64Sysv6CC := rfl
  have hLinked : X86ProgLinked runCfg .erased P env := by
    refine x86ProgLinked_single (fun _ _ _ _ hFalse _ => False.elim hFalse) hLookupCc
      fun envCtx hSym _ _ => base64_stream_encode_plainLowerCert (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun _ hc => by simp [base64_stream_encode_plainCert] at hc
          calleeSound := fun _ hc => by simp [base64_stream_encode_plainCert] at hc
          calleeStacks := fun _ hc => by simp [base64_stream_encode_plainCert] at hc
          dataRefAddrs := fun d hd => by
            have hAll := List.all_eq_true.mp plainCert_dataRefs_ok d hd
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hAll
            rcases hAll with ⟨⟨hTgt, hSid⟩, hEff⟩ | ⟨⟨hTgt, hSid⟩, hEff⟩
            · rw [hTgt, hSid, hEff, hSym]
              exact ⟨rfl, by simp [env, tbl12Addr, LinkPlacement.targetBase, hSymEnc12]⟩
            · rw [hTgt, hSid, hEff, hSym]
              exact ⟨rfl, by simp [env, tbl6Addr, LinkPlacement.targetBase, hSymEnc6]⟩
          cpuOk := ⟨none, trivial,
            X86.Entails.trans (by sep_perm : env.ctx ⊢ (env.ctx ∗ X86.emp))
              (X86.sepConj_elim_right _ _)⟩ }
  let fnSpec0 := streamEncodeFnSpec c statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad outlenInit
  let spec6 : V4CallSpec X86.SepProp :=
    { cc := ccSysv6, pre := fun args => ⌜args.length = 6⌝ ∗ fnSpec0.spec.pre args, post := fnSpec0.spec.post }
  refine x86_fnSpec_of_midProg_ctx (sym := 0) (spec := spec6) hLinked hLookupCc fun args => ?_
  refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
  change ((ctx ∗ (⌜args.length = 6⌝ ∗ fnSpec0.spec.pre args)) ∗
      midAllocaRes x86V4Arch.logic base64_stream_encode_plainL2Fn.allocas ab) ⊢ _
  rw [← boundedAllocas_eq_midAllocaRes]
  refine wpFnTerm_of_wpPromotedBlock_noKept
    (progArch x86V4Arch .erased P env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
    env.toV4 env.callCfg ab (fun o _ => runCfg.onExit o)
    base64_stream_encode_plainL2Fn Mem2RegPlan.empty plainPlan_valid rfl
    (ctx ∗ (⌜args.length = 6⌝ ∗ fnSpec0.spec.pre args)) (spec6.post args) (spec6.post args) args ?_
  dsimp only [fnSpec0, streamEncodeFnSpec, spec6]
  have hCtxTables : ctx ⊢
      (X86.ptsTo tbl12Addr .discarded base64_table_enc_12bitAtom.bytes ∗
       X86.ptsTo tbl6Addr .discarded base64_table_enc_6bitAtom.bytes) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono
      (X86.Entails.trans hEnc12 (base64_table_enc_12bit_ptsTo pl))
      (X86.Entails.trans hEnc6 (base64_table_enc_6bit_ptsTo pl)))
  refine X86.Entails.trans (X86.sepConj_mono_left _ hCtxTables) ?_
  refine X86.Entails.trans (by simp only [interpBufMem_x86_init, interpBufMem_x86_nil]; sep_perm :
    _ ⊢ (⌜args.length = 6⌝ ∗
      ⌜List.take 5 args =
          [.int .w64 statePtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
           .int .w64 outPtr, .int .w64 outlenPtr] ∧
        srcBytes.length < 2 ^ 61 ∧ outInit.length = Base64.encodedLen srcBytes.length ∧
        statePad.length = 3⌝ ∗
      (interpBufMem x86V4Arch.logic
        (mkPlainMem statePtr srcPtr outPtr outlenPtr tbl12Addr tbl6Addr
          (base64StateBytes 0#32 0#32 0#8 statePad)
          srcBytes outInit (AsmCore.leBytes64 outlenInit)) ∗ X86.cpuOwn c))) ?_
  refine X86.pure_sepConj_elim_left fun hLen6 =>
    X86.pure_sepConj_elim_left fun ⟨hTake5, hSrcLt, hOutLen, hPad⟩ => ?_
  obtain ⟨r9Arg, rfl⟩ := list_eq_six_of_take5 hLen6 hTake5
  refine x86WpPromotedBlock_of_bufReaches plainPlan_valid (F := X86.cpuOwn c)
    (blk0_reaches r9Arg rfl rfl hSrcLt hOutLen hPad)
    (fun _ _ _ _ h => by rcases h with ⟨_, _, _, _, hEq, _⟩; cases hEq)
    (fun _ _ _ hStop => ?_)
  rcases hStop with ⟨_, _, carryAfter, tail, _, hCarry, hTailLen, rfl⟩
  change (interpBufMem x86V4Arch.logic _ ∗ X86.cpuOwn c) ⊢ |==> (X86.emp ∗ _)
  refine X86.Entails.trans ?_ (X86.bupd_intro _)
  simp only [interpBufMem_x86_init, interpBufMem_x86_nil]
  let stRes := X86.ptsTo statePtr .full
    (base64StateBytes (BitVec.ofNat 32 (streamEncodeRemBytes srcBytes)) 0#32 carryAfter statePad)
  let outRes := X86.ptsTo outPtr .full (streamEncodePrefix srcBytes ++ tail)
  let lenRes := X86.ptsTo outlenPtr .full
    (AsmCore.leBytes64 (BitVec.ofNat 64 (streamEncodePrefix srcBytes).length))
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsTo tbl12Addr .discarded base64_table_enc_12bitAtom.bytes ∗
          X86.ptsTo tbl6Addr .discarded base64_table_enc_6bitAtom.bytes) ∗
         (X86.emp ∗ X86.cpuOwn c ∗ stRes ∗ X86.ptsTo srcPtr .discarded srcBytes ∗ outRes ∗ lenRes))) ?_
  refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono ?_ X86.Entails.rfl))))
  · exact X86.Entails.trans (X86.pure_sepConj_intro_left hCarry X86.Entails.rfl)
      (X86.sepExists_intro (fun c' =>
        ⌜streamEncodeRemBytes srcBytes ≠ 0 → c' = streamEncodeCarry srcBytes⌝ ∗
        X86.ptsTo statePtr .full
          (base64StateBytes (BitVec.ofNat 32 (streamEncodeRemBytes srcBytes)) 0#32 c' statePad)) carryAfter)
  · exact X86.Entails.trans (X86.pure_sepConj_intro_left hTailLen X86.Entails.rfl)
      (X86.sepExists_intro (fun t =>
        ⌜t.length = outInit.length - (streamEncodePrefix srcBytes).length⌝ ∗
        X86.ptsTo outPtr .full (streamEncodePrefix srcBytes ++ t)) tail)

end

end CaseStudies.Base64SimdX86.Proofs.PlainEncode
