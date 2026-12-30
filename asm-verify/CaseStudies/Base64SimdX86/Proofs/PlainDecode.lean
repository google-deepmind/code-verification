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

import CaseStudies.Base64SimdX86.Generated.Base64X86PlainDecodeCerts
import CaseStudies.Base64SimdX86.Proofs.DataTables
import CaseStudies.Base64SimdX86.Proofs.Base64StreamBridge
import CaseStudies.Base64SimdX86.Proofs.Base64SimdPure
import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Program.Tiers

/-!
# ProofLib V5 Proof of `base64_stream_decode_plain` (`CaseStudies.Base64SimdX86.Proofs.PlainDecode`)

Verifies `base64_stream_decode_plainAtom` over arbitrary `pl : LinkPlacement` from
`base64_stream_decode_plainLowerCert` (`MidProg`), discharging `StreamContract.streamDecodeFnSpec`.
-/

set_option autoImplicit false

namespace CaseStudies.Base64SimdX86.Proofs

open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering
open CaseStudies.Base64SimdX86.X86
open CaseStudies.Base64SimdX86.Generated.Base64X86PlainDecodeCerts
open CaseStudies.Base64SimdX86.Proofs.DataTables
open CaseStudies.Base64SimdX86.Proofs.Base64StreamBridge
open CaseStudies.Base64SimdX86.Proofs.Base64SimdPure
open scoped X86.SepNotation

local macro "norm_l2" : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte])

/-! ## Pure Bit-Vector, List & `duffDecode` Helpers -/

private theorem bv64_zext8_eq_ofNat (b : BitVec 8) :
    b.zeroExtend 64 = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  have hb := b.isLt
  simp [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega)]

private theorem bv64_shl2_zext8 (b : BitVec 8) :
    b.zeroExtend 64 <<< 2#64 = BitVec.ofNat 64 (4 * b.toNat) := by
  revert b; decide

private theorem bv64_shl2_nat_zext8 (b : BitVec 8) :
    b.zeroExtend 64 <<< 2 = BitVec.ofNat 64 (4 * b.toNat) := by
  revert b; decide

private theorem leBytes64_pack32 (lo hi : BitVec 32) :
    AsmCore.leBytes64 (bvInsertBits 32 32 (lo.zeroExtend 64) (hi.zeroExtend 64)) =
    AsmCore.leBytes32 lo ++ AsmCore.leBytes32 hi := by
  unfold bvInsertBits; dsimp only
  have hlo : lo.zeroExtend 64 &&& ~~~(BitVec.ofNat 64 (2 ^ 32 - 1) <<< 32) = lo.zeroExtend 64 := by
    have hnot : ~~~(BitVec.ofNat 64 (2 ^ 32 - 1) <<< 32) = 0x00000000ffffffff#64 := by decide
    rw [hnot]; apply BitVec.eq_of_toNat_eq; have hlt := lo.isLt
    simp only [BitVec.zeroExtend, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show lo.toNat < 2 ^ 64 by omega),
        show (0x00000000ffffffff : Nat) % 2 ^ 64 = 2 ^ 32 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
  have hhi : hi.zeroExtend 64 &&& BitVec.ofNat 64 (2 ^ 32 - 1) = hi.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq; have hlt := hi.isLt
    simp only [BitVec.zeroExtend, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show hi.toNat < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by decide : 2 ^ 32 - 1 < 2 ^ 64),
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
  rw [hlo, hhi]
  have hDisj : lo.zeroExtend 64 &&& (hi.zeroExtend 64 <<< 32) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    by_cases hlt : i < 32
    · simp [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, show ¬(32 ≤ i) by omega]
    · have hlo0 : lo.getLsbD i = false := BitVec.getLsbD_of_ge lo i (by omega)
      simp [BitVec.zeroExtend, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hlo0]
  have hVal : (lo.zeroExtend 64 ||| hi.zeroExtend 64 <<< 32).toNat = lo.toNat + hi.toNat * 2 ^ 32 := by
    rw [AtomSep.BV.or_eq_add_of_and_eq_zero hDisj]
    have hlo' := lo.isLt; have hhi' := hi.isLt
    simp only [BitVec.zeroExtend, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft]
    rw [Nat.mod_eq_of_lt (show lo.toNat < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show hi.toNat < 2 ^ 64 by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show hi.toNat * 2 ^ 32 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by omega)]
  have hbyte : ∀ (x : BitVec 64) (s : Nat), (x.extractLsb' s 8).toNat = (x.toNat / 2 ^ s) % 256 := by
    intro x s; simp [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hbyte32 : ∀ (x : BitVec 32) (s : Nat), (x.extractLsb' s 8).toNat = (x.toNat / 2 ^ s) % 256 := by
    intro x s; simp [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  simp only [AsmCore.leBytes64, AsmCore.leBytes32, List.cons_append, List.nil_append,
    List.cons.injEq, and_true]
  refine ⟨BitVec.eq_of_toNat_eq (by rw [hbyte, hbyte32, hVal]; omega),
          BitVec.eq_of_toNat_eq (by rw [hbyte, hbyte32, hVal]; omega),
          BitVec.eq_of_toNat_eq (by rw [hbyte, hbyte32, hVal]; omega),
          BitVec.eq_of_toNat_eq (by rw [hbyte, hbyte32, hVal]; omega),
          BitVec.eq_of_toNat_eq (by rw [hbyte, hbyte32, hVal]; have := lo.isLt; omega),
          BitVec.eq_of_toNat_eq (by rw [hbyte, hbyte32, hVal]; have := lo.isLt; omega),
          BitVec.eq_of_toNat_eq (by rw [hbyte, hbyte32, hVal]; have := lo.isLt; omega),
          BitVec.eq_of_toNat_eq (by rw [hbyte, hbyte32, hVal]; have := lo.isLt; omega)⟩

private theorem leBytes16_word16OfBytesLE (p0 p1 : BitVec 8) :
    AsmCore.leBytes16 (AsmCore.word16OfBytesLE [p0, p1] 0) = [p0, p1] := by
  simp only [AsmCore.leBytes16, AsmCore.word16OfBytesLE, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, List.cons.injEq, and_true]
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_append, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_append, show ¬(8 + i < 8) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem writeSlice4_take_prefix {outBuf outPfx : List (BitVec 8)} {cap outPos : Nat}
    {w : BitVec 32}
    (hLen : outBuf.length = cap) (hTake : outBuf.take outPos = outPfx)
    (hBnd : outPos + 4 ≤ cap) :
    let outBuf' := outBuf.take outPos ++ AsmCore.leBytes32 w ++ outBuf.drop (outPos + 4)
    outBuf'.length = cap ∧ outBuf'.take (outPos + 3) = outPfx ++ (AsmCore.leBytes32 w).take 3 := by
  have hLe32 : (AsmCore.leBytes32 w).length = 4 := by simp [AsmCore.leBytes32]
  have hTakeLen : (outBuf.take outPos).length = outPos := by simp [hLen]; omega
  refine ⟨by simp [hLe32, hLen]; omega, ?_⟩
  rw [List.take_append_of_le_length (by simp [hTakeLen, hLe32]),
      List.take_append, hTakeLen, Nat.add_sub_cancel_left,
      List.take_of_length_le (by omega), hTake]

private theorem writeSlice1_take_prefix {outBuf outPfx : List (BitVec 8)} {cap outPos : Nat}
    (b : BitVec 8)
    (hLen : outBuf.length = cap) (hTake : outBuf.take outPos = outPfx)
    (hLt : outPos < cap) :
    let outBuf' := outBuf.take outPos ++ [b] ++ outBuf.drop (outPos + 1)
    outBuf'.length = cap ∧ outBuf'.take (outPos + 1) = outPfx ++ [b] := by
  have hTakeLen : (outBuf.take outPos).length = outPos := by simp [hLen]; omega
  refine ⟨by simp [hLen]; omega, ?_⟩
  rw [List.take_append_of_le_length (by simp [hTakeLen]),
      List.take_append, hTakeLen, Nat.add_sub_cancel_left,
      List.take_of_length_le (by simp [hTakeLen]), hTake]
  rfl

private theorem state_ptsTo_split5 (statePtr : BitVec 64) (b f : BitVec 32) (c p0 p1 p2 : BitVec 8) :
    X86.ptsTo statePtr .full (base64StateBytes b f c [p0, p1, p2]) =
      (X86.ptsTo statePtr .full (AsmCore.leBytes32 b) ∗
       X86.ptsTo (statePtr + 4#64) .full (AsmCore.leBytes32 f) ∗
       X86.ptsTo (statePtr + 8#64) .full [c] ∗
       X86.ptsTo (statePtr + 9#64) .full [p0, p1] ∗
       X86.ptsTo (statePtr + 11#64) .full [p2]) := by
  have h4 : ∀ x : BitVec 32, (AsmCore.leBytes32 x).length = 4 := fun _ => by simp [AsmCore.leBytes32]
  have hsp : base64StateBytes b f c [p0, p1, p2] =
      AsmCore.leBytes32 b ++ AsmCore.leBytes32 f ++ [c] ++ [p0, p1] ++ [p2] := by
    simp [base64StateBytes]
  rw [hsp, List.append_assoc, List.append_assoc, List.append_assoc,
      X86.ptsTo_append (by simp [h4]), X86.ptsTo_append (by simp [h4]),
      X86.ptsTo_append (by simp), X86.ptsTo_append (by simp)]
  simp only [h4, List.length_cons, List.length_nil, BitVec.add_assoc]; rfl

private theorem state_ptsTo_split4 (statePtr : BitVec 64) (b f : BitVec 32) (c p0 p1 p2 : BitVec 8) :
    X86.ptsTo statePtr .full (base64StateBytes b f c [p0, p1, p2]) =
      (X86.ptsTo statePtr .full (AsmCore.leBytes32 b ++ AsmCore.leBytes32 f) ∗
       X86.ptsTo (statePtr + 8#64) .full [c] ∗
       X86.ptsTo (statePtr + 9#64) .full [p0, p1] ∗
       X86.ptsTo (statePtr + 11#64) .full [p2]) := by
  have h4 : ∀ x : BitVec 32, (AsmCore.leBytes32 x).length = 4 := fun _ => by simp [AsmCore.leBytes32]
  rw [state_ptsTo_split5, X86.ptsTo_append (by simp [h4]), h4]
  exact (X86.sepConj_assoc _ _ _).symm

private theorem duff_ugt_fd_iff (q : BitVec 8) :
    (evalCmpPred (L2.cmpPredInvert .ule) .w8 q 0xfd#8 = true) ↔ 254 ≤ q.toNat := by revert q; decide

private theorem duff_zext32_eq_fe (q : BitVec 8) :
    (evalCmpPred .eq .w32 (q.zeroExtend 32) 0xfe#32 = true) ↔ (q == 254#8) = true := by revert q; decide

private theorem duff_trunc32_zext64_eq_ff (q : BitVec 8) :
    (((q.zeroExtend 64).truncate W.w32.bits == BitVec.truncate 32 255#64) = true) ↔ (q == 255#8) = true := by
  revert q; decide

private theorem duff_ne_fe8 (q : BitVec 8) :
    (evalCmpPred (L2.cmpPredInvert .eq) .w8 q 0xfe#8 = true) ↔ (q == 254#8) = false := by revert q; decide

private theorem duff_trunc8_zext64_eq_ff (q : BitVec 8) :
    (((q.zeroExtend 64).truncate W.w8.bits == 255#8) = true) ↔ (q == 255#8) = true := by revert q; decide

private theorem duff_trunc8_zext64 (b : BitVec 8) :
    (b.zeroExtend 64).truncate 8 = b := by revert b; decide

private theorem duff_trunc8_trunc32_zext64 (q : BitVec 8) :
    ((q.zeroExtend 64).truncate 32).truncate 8 = q := by revert q; decide

private theorem duff_trunc8_insert8 (x y : BitVec 8) :
    ((bvInsertBits 0 8 (x.zeroExtend 64) (y.zeroExtend 64)).truncate 32 |>.zeroExtend 64 |>.truncate 8) = y := by
  have h255 : ∀ i : Nat, i < 8 → (255#64).getLsbD i = true := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unfold bvInsertBits
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    Nat.sub_zero, Nat.not_lt_zero, decide_false, Bool.not_false, show i < 8 from hi,
    show i < 32 by omega, show i < 64 by omega, decide_true, Bool.true_and,
    show BitVec.ofNat 64 (2 ^ 8 - 1) = 255#64 from rfl, h255 i hi,
    Bool.not_true, Bool.and_false, Bool.and_true, Bool.false_or]

private theorem bv64_ofNat_eq_zero_iff {n : Nat} (hn : n < 2 ^ 64) :
    ((BitVec.ofNat 64 n == 0#64) = true) ↔ n = 0 := by
  rw [beq_iff_eq]
  exact ⟨fun h => by have := congrArg BitVec.toNat h; simpa [Nat.mod_eq_of_lt hn] using this,
         fun h => by subst h; rfl⟩

private theorem bv64_ofNat_and_self_eq_zero_iff {n : Nat} (hn : n < 2 ^ 64) :
    (((BitVec.ofNat 64 n &&& BitVec.ofNat 64 n) == 0#64) = true) ↔ n = 0 := by
  rw [BitVec.and_self]; exact bv64_ofNat_eq_zero_iff hn

private theorem bv64_ofNat_add_neg1 {n : Nat} (hn : 0 < n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n + 0xffffffffffffffff#64 = BitVec.ofNat 64 (n - 1) := by
  have h1 : BitVec.ofNat 64 n = BitVec.ofNat 64 (n - 1) + 1#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (show n - 1 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [h1]; bv_omega

private theorem bv64_ofNat_add_neg4 {n : Nat} (hn : 4 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n + 0xfffffffffffffffc#64 = BitVec.ofNat 64 (n - 4) := by
  have h1 : BitVec.ofNat 64 n = BitVec.ofNat 64 (n - 4) + 4#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (show n - 4 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [h1]; bv_omega

private theorem bv64_lshr5 {n : Nat} (hlt : n < 2 ^ 64) :
    evalBinOp .lshr .w64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 (5#8).toNat) = BitVec.ofNat 64 (n / 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [evalBinOp, W.bits, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (show n / 32 < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow]

private theorem bv64_uge_8_iff {n : Nat} (hlt : n < 2 ^ 64) :
    (evalCmpPred (L2.cmpPredInvert .ult) .w64 (BitVec.ofNat 64 n) 8#64 = true) ↔ 8 ≤ n := by
  simp only [evalCmpPred, L2.cmpPredInvert, BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq]
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64)]

private theorem bv8_trunc_ofNat64 (n : Nat) :
    (BitVec.ofNat 64 n).truncate 8 = BitVec.ofNat 8 (n % 256) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd n ⟨2 ^ 56, by decide⟩, Nat.mod_mod]

private theorem bv8_test_16_iff (n : Nat) :
    (((BitVec.ofNat 64 n).truncate 8 &&& 16#8 == 0#8) = true) ↔ n % 32 < 16 := by
  have hb : ∀ b : BitVec 8, ((b &&& 16#8 == 0#8) = true) ↔ b.toNat % 32 < 16 := by decide
  rw [bv8_trunc_ofNat64, hb, BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_mod_of_dvd n ⟨8, by decide⟩]

private theorem bv8_test_8_iff (n : Nat) :
    (((BitVec.ofNat 64 n).truncate 8 &&& 8#8 == 0#8) = true) ↔ n % 16 < 8 := by
  have hb : ∀ b : BitVec 8, ((b &&& 8#8 == 0#8) = true) ↔ b.toNat % 16 < 8 := by decide
  rw [bv8_trunc_ofNat64, hb, BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_mod_of_dvd n ⟨16, by decide⟩]

private theorem bv8_test_4_iff (n : Nat) :
    (((BitVec.ofNat 64 n).truncate 8 &&& 4#8 == 0#8) = true) ↔ n % 8 < 4 := by
  have hb : ∀ b : BitVec 8, ((b &&& 4#8 == 0#8) = true) ↔ b.toNat % 8 < 4 := by decide
  rw [bv8_trunc_ofNat64, hb, BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_mod_of_dvd n ⟨32, by decide⟩]

private theorem bv8_test_16_ne_iff (n : Nat) :
    (evalCmpPred (L2.cmpPredInvert .eq) .w8 ((BitVec.ofNat 64 n).truncate 8 &&& 16#8) 0#8 = true) ↔ 16 ≤ n % 32 := by
  have hb : ∀ b : BitVec 8, (evalCmpPred (L2.cmpPredInvert .eq) .w8 (b &&& 16#8) 0#8 = true) ↔ 16 ≤ b.toNat % 32 := by decide
  rw [bv8_trunc_ofNat64, hb, BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_mod_of_dvd n ⟨8, by decide⟩]

private theorem bv8_test_8_ne_iff (n : Nat) :
    (evalCmpPred (L2.cmpPredInvert .eq) .w8 ((BitVec.ofNat 64 n).truncate 8 &&& 8#8) 0#8 = true) ↔ 8 ≤ n % 16 := by
  have hb : ∀ b : BitVec 8, (evalCmpPred (L2.cmpPredInvert .eq) .w8 (b &&& 8#8) 0#8 = true) ↔ 8 ≤ b.toNat % 16 := by decide
  rw [bv8_trunc_ofNat64, hb, BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_mod_of_dvd n ⟨16, by decide⟩]

private theorem bv64_ofNat_ne_zero_iff {n : Nat} (hn : n < 2 ^ 64) :
    (evalCmpPred (L2.cmpPredInvert .eq) .w64 (BitVec.ofNat 64 n) 0#64 = true) ↔ n ≠ 0 := by
  simp only [evalCmpPred, L2.cmpPredInvert, bne_iff_ne, ne_eq]
  constructor
  · intro h hz; subst hz; exact h rfl
  · intro h heq; exact h ((bv64_ofNat_eq_zero_iff hn).mp (beq_iff_eq.mpr heq))

private theorem decodeLE_w8_take1_drop {xs : List (BitVec 8)} {i : Nat} (hi : i < xs.length) :
    Val.decodeLE MemW.w8 (List.take 1 (List.drop i xs)) = Val.int W.w8 (xs[i]'hi) := by
  rw [List.drop_eq_getElem_cons hi]; rfl

private theorem bv32_slt_zero_iff (w : BitVec 32) : (w.slt 0#32 = true) ↔ w.msb = true := by
  rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_msb_cond, show (0#32).toInt = 0 by decide]
  have hlt : (w.toNat : Int) < (2 ^ 32 : Nat) := Int.ofNat_lt.mpr w.isLt
  cases hm : w.msb
  · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]; omega
  · simp only [↓reduceIte, iff_true]; omega

private theorem decodeValidQuads_len : ∀ {xs out : List (BitVec 8)},
    decodeValidQuads xs = some out → xs.length % 4 = 0 ∧ out.length = (xs.length / 4) * 3
  | [], out, h => by
      simp only [decodeValidQuads, Option.some.injEq] at h
      subst h; exact ⟨rfl, rfl⟩
  | [_], _, h => by simp [decodeValidQuads] at h
  | [_, _], _, h => by simp [decodeValidQuads] at h
  | [_, _, _], _, h => by simp [decodeValidQuads] at h
  | c0 :: c1 :: c2 :: c3 :: rest, out, h => by
      simp only [decodeValidQuads] at h
      cases h0 : Base64.decode6Bit? c0 <;> simp only [h0] at h <;> try cases h
      cases h1 : Base64.decode6Bit? c1 <;> simp only [h1] at h <;> try cases h
      cases h2 : Base64.decode6Bit? c2 <;> simp only [h2] at h <;> try cases h
      cases h3 : Base64.decode6Bit? c3 <;> simp only [h3] at h <;> try cases h
      cases hR : decodeValidQuads rest with
      | none => simp only [hR] at h; cases h
      | some outR =>
          simp only [hR, Option.map_some, Option.some.injEq] at h
          have ⟨hMod, hLen⟩ := decodeValidQuads_len hR
          rw [← h]
          simp only [Base64.decodeQuadBytes, List.length_append, List.length_cons, List.length_nil]
          omega

private theorem dec32_quad_valid_step {src outPfx outBuf : List (BitVec 8)} {off : Nat}
    (h8 : off + 8 ≤ src.length)
    (hPfx : decodeValidQuads (src.take off) = some outPfx)
    (hBufLen : outBuf.length = Base64.decodedBufCap src.length)
    (hTake : outBuf.take outPfx.length = outPfx)
    (hOk : (dec32Quad (src[off]'(by omega)) (src[off + 1]'(by omega))
                      (src[off + 2]'(by omega)) (src[off + 3]'(by omega))).msb = false) :
    let w := dec32Quad (src[off]'(by omega)) (src[off + 1]'(by omega))
                       (src[off + 2]'(by omega)) (src[off + 3]'(by omega))
    let outPfx' := outPfx ++ (AsmCore.leBytes32 w).take 3
    let outBuf' := outBuf.take outPfx.length ++ AsmCore.leBytes32 w ++ outBuf.drop (outPfx.length + 4)
    decodeValidQuads (src.take (off + 4)) = some outPfx' ∧
    outPfx'.length = outPfx.length + 3 ∧
    outPfx.length + 4 ≤ outBuf.length ∧
    outBuf'.length = Base64.decodedBufCap src.length ∧
    outBuf'.take outPfx'.length = outPfx' := by
  have hTakeLen : (src.take off).length = off := by simp; omega
  have ⟨hMod4, hOutLen⟩ := decodeValidQuads_len hPfx
  rw [hTakeLen] at hMod4 hOutLen
  have hCap4 : outPfx.length + 4 ≤ Base64.decodedBufCap src.length := by
    rw [hOutLen]; exact (decode_write_bounds hMod4).1 h8
  have hGet : ∀ i (hi : i < src.length), src.getD i 0#8 = src[i] := fun i hi => by
    simp [List.getD, hi]
  have hOk' : (dec32Quad (src.getD off 0#8) (src.getD (off + 1) 0#8)
      (src.getD (off + 2) 0#8) (src.getD (off + 3) 0#8)).msb = false := by
    simpa only [hGet off (by omega), hGet (off + 1) (by omega),
      hGet (off + 2) (by omega), hGet (off + 3) (by omega)] using hOk
  have hStep := dec32_step_slice (by omega : off + 4 ≤ src.length) hPfx hOk'
  simp only [hGet off (by omega), hGet (off + 1) (by omega),
    hGet (off + 2) (by omega), hGet (off + 3) (by omega)] at hStep
  have hW3 : ((AsmCore.leBytes32 (dec32Quad (src[off]'(by omega)) (src[off + 1]'(by omega))
      (src[off + 2]'(by omega)) (src[off + 3]'(by omega)))).take 3).length = 3 := by
    simp [AsmCore.leBytes32]
  have ⟨hBL, hBT⟩ := writeSlice4_take_prefix (w := dec32Quad (src[off]'(by omega))
      (src[off + 1]'(by omega)) (src[off + 2]'(by omega)) (src[off + 3]'(by omega)))
      hBufLen hTake hCap4
  refine ⟨hStep.1, by simp [hW3], by omega, hBL, by simpa only [List.length_append, hW3] using hBT⟩

private theorem bv64_ptr_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv64_ptr_add1 (p : BitVec 64) (n : Nat) :
    p + BitVec.ofNat 64 n + 1#64 = p + BitVec.ofNat 64 (n + 1) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem duff_bad0_fst {c0 : BitVec 8} (rest : List (BitVec 8))
    (hBad : 254 ≤ (dec8BitTable c0).toNat) :
    (duffDecode (c0 :: rest)).1 = false := by
  match rest with
  | [] => rw [duffDecode.eq_2]; simp [hBad]
  | [c1] => rw [duffDecode.eq_3]; simp [hBad]
  | [c1, c2] => rw [duffDecode.eq_4]; simp [hBad]
  | c1 :: c2 :: c3 :: r => rw [duffDecode.eq_5]; simp [hBad]

private theorem duff_bad1_fst {c0 c1 : BitVec 8} (rest : List (BitVec 8))
    (h0 : ¬(254 ≤ (dec8BitTable c0).toNat)) (h1 : 254 ≤ (dec8BitTable c1).toNat) :
    (duffDecode (c0 :: c1 :: rest)).1 = false := by
  match rest with
  | [] => rw [duffDecode.eq_3]; simp [h0, h1]
  | [c2] => rw [duffDecode.eq_4]; simp [h0, h1]
  | c2 :: c3 :: r => rw [duffDecode.eq_5]; simp [h0, h1]

private theorem duff_len_ge1 {c0 c1 : BitVec 8} (rest : List (BitVec 8))
    (h0 : ¬(254 ≤ (dec8BitTable c0).toNat)) (h1 : ¬(254 ≤ (dec8BitTable c1).toNat)) :
    1 ≤ (duffDecode (c0 :: c1 :: rest)).2.2.length := by
  match rest with
  | [] => rw [duffDecode.eq_3]; simp [h0, h1]
  | [c2] =>
      rw [duffDecode.eq_4]; dsimp only; simp only [h0, h1, ↓reduceIte]
      split
      · simp
      · split <;> simp
  | c2 :: c3 :: r =>
      rw [duffDecode.eq_5]; dsimp only; simp only [h0, h1, ↓reduceIte]
      split
      · simp
      · split
        · split <;> simp
        · split
          · simp
          · split <;> simp

private theorem duff_bad2_fst {c0 c1 c2 : BitVec 8} (rest : List (BitVec 8))
    (h0 : ¬(254 ≤ (dec8BitTable c0).toNat)) (h1 : ¬(254 ≤ (dec8BitTable c1).toNat))
    (h2 : (dec8BitTable c2 == 255#8) = true) :
    (duffDecode (c0 :: c1 :: c2 :: rest)).1 = false := by
  match rest with
  | [] => rw [duffDecode.eq_4]; simp [h0, h1, h2]
  | c3 :: r => rw [duffDecode.eq_5]; simp [h0, h1, h2]

private theorem duff_len_ge2 {c0 c1 c2 : BitVec 8} (rest : List (BitVec 8))
    (h0 : ¬(254 ≤ (dec8BitTable c0).toNat)) (h1 : ¬(254 ≤ (dec8BitTable c1).toNat))
    (h2ff : (dec8BitTable c2 == 255#8) = false) (h2fe : (dec8BitTable c2 == 254#8) = false) :
    2 ≤ (duffDecode (c0 :: c1 :: c2 :: rest)).2.2.length := by
  match rest with
  | [] => rw [duffDecode.eq_4]; dsimp only; simp [h0, h1, h2ff, h2fe]
  | c3 :: r =>
      rw [duffDecode.eq_5]; dsimp only
      simp only [h0, h1, h2ff, h2fe, ↓reduceIte, Bool.false_eq_true]
      split
      · simp
      · split <;> simp

private theorem list_eq_of_len6_take5 {α : Type} {xs : List α} {a0 a1 a2 a3 a4 : α}
    (hLen : xs.length = 6) (hTake : xs.take 5 = [a0, a1, a2, a3, a4]) :
    ∃ a5, xs = [a0, a1, a2, a3, a4, a5] := by
  match xs, hLen, hTake with
  | [x0, x1, x2, x3, x4, x5], _, hTake =>
      simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at hTake
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hTake
      exact ⟨x5, rfl⟩

/-! ## Environment, `PlainDecCtx`, & `X86ProgLinked` Setup -/

private def plainDecodeSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr base64_stream_decode_plainAtom.id
  | 1 => pl.atomAddr base64_table_dec_32bit_d1Atom.id
  | 2 => pl.atomAddr base64_table_dec_32bit_d0Atom.id
  | 3 => pl.atomAddr base64_table_dec_32bit_d2Atom.id
  | 4 => pl.atomAddr base64_table_dec_32bit_d3Atom.id
  | 5 => pl.atomAddr base64_table_dec_8bitAtom.id
  | _ => 0#64

private theorem jumpTable_entry_ptsTo (pl : LinkPlacement) {ctx : X86.SepProp}
    (hJt : ctx ⊢ RODataAtomLoaded generic_base64_stream_decode_plainAtom pl)
    (i : Nat) (hi : i < 4) :
    ctx ⊢ X86.ptsTo
      (pl.atomAddr generic_base64_stream_decode_plainAtom.id + 0#64 + BitVec.ofNat 64 (8 * i))
      .discarded
      (AsmCore.leBytes64 (pl.atomAddr base64_stream_decode_plainAtom.id +
        BitVec.ofNat 64 ([95, 137, 121, 129][i]'hi))) := by
  have hBase := X86.Entails.trans hJt (generic_decode_plain_jumpTable_ptsTo pl)
  have hlen8 : ∀ x : BitVec 64, (AsmCore.leBytes64 x).length = 8 := fun _ => by simp [AsmCore.leBytes64]
  have hSplit :
      X86.ptsTo (pl.atomAddr generic_base64_stream_decode_plainAtom.id) .discarded
        (AsmCore.leBytes64 (pl.atomAddr base64_stream_decode_plainAtomId + 95#64) ++
         AsmCore.leBytes64 (pl.atomAddr base64_stream_decode_plainAtomId + 137#64) ++
         AsmCore.leBytes64 (pl.atomAddr base64_stream_decode_plainAtomId + 121#64) ++
         AsmCore.leBytes64 (pl.atomAddr base64_stream_decode_plainAtomId + 129#64)) =
      (X86.ptsTo (pl.atomAddr generic_base64_stream_decode_plainAtom.id) .discarded
         (AsmCore.leBytes64 (pl.atomAddr base64_stream_decode_plainAtomId + 95#64)) ∗
       X86.ptsTo (pl.atomAddr generic_base64_stream_decode_plainAtom.id + 8#64) .discarded
         (AsmCore.leBytes64 (pl.atomAddr base64_stream_decode_plainAtomId + 137#64)) ∗
       X86.ptsTo (pl.atomAddr generic_base64_stream_decode_plainAtom.id + 16#64) .discarded
         (AsmCore.leBytes64 (pl.atomAddr base64_stream_decode_plainAtomId + 121#64)) ∗
       X86.ptsTo (pl.atomAddr generic_base64_stream_decode_plainAtom.id + 24#64) .discarded
         (AsmCore.leBytes64 (pl.atomAddr base64_stream_decode_plainAtomId + 129#64))) := by
    rw [List.append_assoc, List.append_assoc,
      X86.ptsTo_append (by simp [hlen8]), X86.ptsTo_append (by simp [hlen8]),
      X86.ptsTo_append (by simp [hlen8])]
    simp only [hlen8, BitVec.add_assoc]; rfl
  rw [hSplit] at hBase
  have hid : base64_stream_decode_plainAtom.id = base64_stream_decode_plainAtomId := rfl
  rw [hid]
  match i, hi with
  | 0, _ => simpa using X86.Entails.trans hBase (X86.sepConj_elim_left _ _)
  | 1, _ =>
      simpa using X86.Entails.trans hBase
        (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _))
  | 2, _ =>
      simpa using X86.Entails.trans hBase
        (X86.Entails.trans (X86.sepConj_elim_right _ _)
          (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _)))
  | 3, _ =>
      simpa using X86.Entails.trans hBase
        (X86.Entails.trans (X86.sepConj_elim_right _ _)
          (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_right _ _)))

private theorem plainDecode_envExtOk
    {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    (hSymAddr : envCtx.symAddr = plainDecodeSymAddr pl)
    (hCode : ctx ⊢ CodeAtomLoaded base64_stream_decode_plainAtom pl)
    (hJt : ctx ⊢ RODataAtomLoaded generic_base64_stream_decode_plainAtom pl)
    (hSymDec8 : pl.symAddr "base64_table_dec_8bit" = pl.atomAddr base64_table_dec_8bitAtom.id)
    (hSymD0 : pl.symAddr "base64_table_dec_32bit_d0" = pl.atomAddr base64_table_dec_32bit_d0Atom.id)
    (hSymD1 : pl.symAddr "base64_table_dec_32bit_d1" = pl.atomAddr base64_table_dec_32bit_d1Atom.id)
    (hSymD2 : pl.symAddr "base64_table_dec_32bit_d2" = pl.atomAddr base64_table_dec_32bit_d2Atom.id)
    (hSymD3 : pl.symAddr "base64_table_dec_32bit_d3" = pl.atomAddr base64_table_dec_32bit_d3Atom.id)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    X86AtomEnvExtOk runCfg .erased none ctx pl envCtx calleeStack base64_stream_decode_plainCert where
  codeLoaded := hCode
  noExtern := hNoExt
  calleeAddrs := by intro _ h; cases h
  calleeSound := by intro _ h; cases h
  calleeGotSlots := by intro _ h; cases h
  calleeStacks := by intro _ h; cases h
  dataRefAddrs := by
    intro d hd
    have hCheck :
        (base64_stream_decode_plainCert.dataRefs.all fun d =>
          decide (d.effAddend = 0) &&
          match d.symId, d.target with
          | 1, .sym "base64_table_dec_32bit_d1" false => true
          | 2, .sym "base64_table_dec_32bit_d0" false => true
          | 3, .sym "base64_table_dec_32bit_d2" false => true
          | 4, .sym "base64_table_dec_32bit_d3" false => true
          | 5, .sym "base64_table_dec_8bit" false => true
          | _, _ => false) = true := by decide
    have hd' := List.all_eq_true.mp hCheck d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd'
    obtain ⟨hEff, hMatch⟩ := hd'
    rw [hSymAddr, hEff]
    cases hs : d.symId with
    | zero => rw [hs] at hMatch; cases hMatch
    | succ n =>
        match n with
        | 0 =>
            rw [hs] at hMatch; cases ht : d.target with
            | atom _ _ => rw [ht] at hMatch; cases hMatch
            | sym name weak =>
                rw [ht] at hMatch
                have : name = "base64_table_dec_32bit_d1" ∧ weak = false := by split at hMatch <;> simp_all
                obtain ⟨rfl, rfl⟩ := this
                simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget,
                  AtomSep.ObjLink.LinkPlacement.targetBase, plainDecodeSymAddr, hSymD1]
        | 1 =>
            rw [hs] at hMatch; cases ht : d.target with
            | atom _ _ => rw [ht] at hMatch; cases hMatch
            | sym name weak =>
                rw [ht] at hMatch
                have : name = "base64_table_dec_32bit_d0" ∧ weak = false := by split at hMatch <;> simp_all
                obtain ⟨rfl, rfl⟩ := this
                simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget,
                  AtomSep.ObjLink.LinkPlacement.targetBase, plainDecodeSymAddr, hSymD0]
        | 2 =>
            rw [hs] at hMatch; cases ht : d.target with
            | atom _ _ => rw [ht] at hMatch; cases hMatch
            | sym name weak =>
                rw [ht] at hMatch
                have : name = "base64_table_dec_32bit_d2" ∧ weak = false := by split at hMatch <;> simp_all
                obtain ⟨rfl, rfl⟩ := this
                simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget,
                  AtomSep.ObjLink.LinkPlacement.targetBase, plainDecodeSymAddr, hSymD2]
        | 3 =>
            rw [hs] at hMatch; cases ht : d.target with
            | atom _ _ => rw [ht] at hMatch; cases hMatch
            | sym name weak =>
                rw [ht] at hMatch
                have : name = "base64_table_dec_32bit_d3" ∧ weak = false := by split at hMatch <;> simp_all
                obtain ⟨rfl, rfl⟩ := this
                simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget,
                  AtomSep.ObjLink.LinkPlacement.targetBase, plainDecodeSymAddr, hSymD3]
        | 4 =>
            rw [hs] at hMatch; cases ht : d.target with
            | atom _ _ => rw [ht] at hMatch; cases hMatch
            | sym name weak =>
                rw [ht] at hMatch
                have : name = "base64_table_dec_8bit" ∧ weak = false := by split at hMatch <;> simp_all
                obtain ⟨rfl, rfl⟩ := this
                simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget,
                  AtomSep.ObjLink.LinkPlacement.targetBase, plainDecodeSymAddr, hSymDec8]
        | n' + 5 => rw [hs] at hMatch; cases hMatch
  dataRefGotSlots := by
    intro d hd hGot
    have hCheck : (base64_stream_decode_plainCert.dataRefs.all fun d => !d.isGot) = true := by decide
    have := List.all_eq_true.mp hCheck d hd; simp [hGot] at this
  callIndSound := by intro h; cases h
  switchTables := by
    intro sw hsw
    have hEq : base64_stream_decode_plainCert.switchSites =
        [{ insnOff := 87, relocOff := 91, nextOff := 95,
           target := .atom generic_base64_stream_decode_plainAtom.id 0,
           addend := 0, armOffs := [95, 137, 121, 129] }] := rfl
    rw [hEq, List.mem_singleton] at hsw; subst hsw
    refine ⟨rfl, fun i hi => ?_⟩
    have hAtomId : base64_stream_decode_plainCert.atom.id = base64_stream_decode_plainAtom.id := rfl
    rw [hAtomId]
    simpa [AtomSep.ObjLink.LinkPlacement.targetBase] using jumpTable_entry_ptsTo pl hJt i hi
  cpuOk := ⟨none, trivial, by
    change ctx ⊢ X86.emp
    exact X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj ctx).symm) (X86.sepConj_elim_left _ _)⟩

private theorem extract_ro_tables {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (hDec8 : ctx ⊢ RODataAtomLoaded base64_table_dec_8bitAtom pl)
    (hD0 : ctx ⊢ RODataAtomLoaded base64_table_dec_32bit_d0Atom pl)
    (hD1 : ctx ⊢ RODataAtomLoaded base64_table_dec_32bit_d1Atom pl)
    (hD2 : ctx ⊢ RODataAtomLoaded base64_table_dec_32bit_d2Atom pl)
    (hD3 : ctx ⊢ RODataAtomLoaded base64_table_dec_32bit_d3Atom pl) :
    ctx ⊢
      (X86.ptsTo (pl.atomAddr base64_table_dec_32bit_d1Atom.id) .discarded base64_table_dec_32bit_d1Atom.bytes ∗
       X86.ptsTo (pl.atomAddr base64_table_dec_32bit_d0Atom.id) .discarded base64_table_dec_32bit_d0Atom.bytes ∗
       X86.ptsTo (pl.atomAddr base64_table_dec_32bit_d2Atom.id) .discarded base64_table_dec_32bit_d2Atom.bytes ∗
       X86.ptsTo (pl.atomAddr base64_table_dec_32bit_d3Atom.id) .discarded base64_table_dec_32bit_d3Atom.bytes) ∗
      X86.ptsTo (pl.atomAddr base64_table_dec_8bitAtom.id) .discarded base64_table_dec_8bitAtom.bytes := by
  have h1 := X86.extract_pers hD1
  have h2 := X86.extract_pers hD0
  have h3 := X86.extract_pers hD2
  have h4 := X86.extract_pers hD3
  have hAll :=
    X86.Entails.trans h1 (X86.sepConj_mono (base64_table_dec_32bit_d1_ptsTo pl)
      (X86.Entails.trans h2 (X86.sepConj_mono (base64_table_dec_32bit_d0_ptsTo pl)
        (X86.Entails.trans h3 (X86.sepConj_mono (base64_table_dec_32bit_d2_ptsTo pl)
          (X86.Entails.trans h4 (X86.sepConj_mono (base64_table_dec_32bit_d3_ptsTo pl)
            (X86.Entails.trans hDec8 (base64_table_dec_8bit_ptsTo pl)))))))))
  exact X86.Entails.trans hAll (by sep_perm)

private theorem fnSpecAt_of_args6 {runCfg : X86.RunCfg} {entryAddr : BitVec 64} {ctx : X86.SepProp}
    {s : FnSpec} (hcc : s.cc = base64Sysv6CC)
    (hOk : FnSpecAt runCfg entryAddr ctx
      { s with spec := { s.spec with pre := fun args => ⌜args.length = 6⌝ ∗ s.spec.pre args } }) :
    FnSpecAt runCfg entryAddr ctx s := by
  intro rb retAddr cap hsp hdf hcap
  have hLen : (readCallConvArgs s.cc rb).length = 6 := by rw [hcc]; rfl
  refine X86.Reaches.mono_pre ?_ (hOk rb retAddr cap hsp hdf hcap)
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))
  exact X86.pure_sepConj_intro_left hLen X86.Entails.rfl

private theorem plainDecode_allocas_eq :
    base64_stream_decode_plainCert.toMidFn.fn.allocas = [{ size := 128 }] := by decide

private structure PlainDecCtx where
  runCfg : X86.RunCfg
  pl : LinkPlacement
  ctxProp : X86.SepProp
  ctxPers : X86.SepPersistent ctxProp
  c : X86.CpuProfile
  statePtr : BitVec 64
  srcPtr : BitVec 64
  outPtr : BitVec 64
  outlenPtr : BitVec 64
  srcBytes : List (BitVec 8)
  outInit : List (BitVec 8)
  p0 : BitVec 8
  p1 : BitVec 8
  p2 : BitVec 8
  outlenInit : BitVec 64
  a5 : Val
  ab : AllocaId → BitVec 64
  hSrcLen : srcBytes.length < 2 ^ 61
  hOutLen : outInit.length = Base64.decodedBufCap srcBytes.length
  hAbBnd : (ab 0).toNat + 128 ≤ 2 ^ 64

private def plainDecodeEnv (pl : LinkPlacement) (ctx : X86.SepProp) [X86.SepPersistent ctx] :
    ProofLib.X86.Program.X86EnvCtx where
  symAddr := plainDecodeSymAddr pl
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False
  ctx := ctx
  ctxPers := inferInstance
  stackOf := fun _ => 176
  tls := none

private def PlainDecCtx.env (d : PlainDecCtx) : ProofLib.X86.Program.X86EnvCtx :=
  @plainDecodeEnv d.pl d.ctxProp d.ctxPers

private def PlainDecCtx.prog : MidProg :=
  MidProg.empty.add 0 base64_stream_decode_plainCert.toMidFn

private def PlainDecCtx.arch (d : PlainDecCtx) : V4Arch X86.SepProp :=
  progArch x86V4Arch .erased PlainDecCtx.prog d.env.toV4 d.env.callCfg (fun o _ => d.runCfg.onExit o)

private def PlainDecCtx.post (d : PlainDecCtx) : List Val → X86.SepProp := fun rets =>
  |==> (midAllocaRes x86V4Arch.logic base64_stream_decode_plainCert.toMidFn.fn.allocas d.ab ∗
    (streamDecodeFnSpec d.c d.statePtr d.srcPtr d.outPtr d.outlenPtr d.srcBytes d.outInit
      [d.p0, d.p1, d.p2] d.outlenInit).spec.post
      [.int .w64 d.statePtr, .int .w64 d.srcPtr, .int .w64 (BitVec.ofNat 64 d.srcBytes.length),
       .int .w64 d.outPtr, .int .w64 d.outlenPtr, d.a5] rets)

private def PlainDecCtx.allocaDone (d : PlainDecCtx) : X86.SepProp :=
  X86.ptsToUninit (d.ab 0) 124 ∗
  X86.ptsTo (d.ab 0 + 124#64) .full [d.p0, d.p1] ∗
  X86.ptsTo (d.ab 0 + 126#64) .full [d.p2] ∗
  X86.ptsToUninit (d.ab 0 + 127#64) 1

private def PlainDecCtx.exitRes (d : PlainDecCtx) : X86.SepProp :=
  X86.cpuOwn d.c ∗
  X86.ptsTo d.statePtr .full (base64StateBytes 0#32 0#32 0#8 [d.p0, d.p1, d.p2]) ∗
  X86.ptsTo d.outlenPtr .full (AsmCore.leBytes64 d.outlenInit) ∗
  d.allocaDone

private def PlainDecCtx.roDec8 (d : PlainDecCtx) : X86.SepProp :=
  X86.ptsTo (d.pl.atomAddr base64_table_dec_8bitAtom.id) .discarded base64_table_dec_8bitAtom.bytes

private def PlainDecCtx.roDec32 (d : PlainDecCtx) : X86.SepProp :=
  X86.ptsTo (d.pl.atomAddr base64_table_dec_32bit_d1Atom.id) .discarded base64_table_dec_32bit_d1Atom.bytes ∗
  X86.ptsTo (d.pl.atomAddr base64_table_dec_32bit_d0Atom.id) .discarded base64_table_dec_32bit_d0Atom.bytes ∗
  X86.ptsTo (d.pl.atomAddr base64_table_dec_32bit_d2Atom.id) .discarded base64_table_dec_32bit_d2Atom.bytes ∗
  X86.ptsTo (d.pl.atomAddr base64_table_dec_32bit_d3Atom.id) .discarded base64_table_dec_32bit_d3Atom.bytes

private theorem PlainDecCtx.symAddr_eq (d : PlainDecCtx) (s : SymId) :
    d.arch.symAddr d.env.toV4 s = plainDecodeSymAddr d.pl s := rfl

private theorem PlainDecCtx.reclaim_alloca (d : PlainDecCtx) :
    d.allocaDone ⊢ |==> midAllocaRes x86V4Arch.logic base64_stream_decode_plainCert.toMidFn.fn.allocas d.ab := by
  have h128 : X86.ptsToUninit (d.ab 0) 128 =
      (X86.ptsToUninit (d.ab 0) 124 ∗ X86.ptsToUninit (d.ab 0 + 124#64) 2 ∗
       X86.ptsToUninit (d.ab 0 + 126#64) 1 ∗ X86.ptsToUninit (d.ab 0 + 127#64) 1) :=
    ptsToUninit_eq_layoutAt x86V4Arch.logic (d.ab 0) (total := 128) [124, 2, 1, 1] rfl (by decide)
  rw [plainDecode_allocas_eq, midAllocaRes_singleton]
  change d.allocaDone ⊢ |==> (⌜(d.ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ X86.ptsToUninit (d.ab 0) 128 ∗ X86.emp)
  rw [X86.sepConj_emp, h128]
  dsimp only [PlainDecCtx.allocaDone]
  refine X86.Entails.trans (X86.sepConj_mono (X86.bupd_intro _)
    (X86.sepConj_mono (X86.ptsTo_to_uninit (d.ab 0 + 124#64) [d.p0, d.p1])
      (X86.sepConj_mono (X86.ptsTo_to_uninit (d.ab 0 + 126#64) [d.p2])
        (X86.bupd_intro _)))) ?_
  refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl
    (X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.bupd_sepConj _ _))
      (X86.bupd_sepConj _ _))) ?_
  refine X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono ?_)
  exact X86.pure_sepConj_intro_left d.hAbBnd X86.Entails.rfl

/-! ## Shared Exit Blocks (`BLK 68` Success & `BLK 71` Error) -/

private theorem blk68_ok (d : PlainDecCtx)
    (flags64 bytes64 carry64 : BitVec 64) (outLen : Nat) (outBuf : List (BitVec 8))
    (hOutBufLen : outBuf.length = d.outInit.length)
    (hDec : match Base64.decode d.srcBytes with
      | some decoded => bytes64.truncate 32 = 0#32 ∧ outLen = decoded.length ∧ outBuf.take decoded.length = decoded
      | none => bytes64.truncate 32 ≠ 0#32) :
    (X86.ptsTo d.outPtr .full outBuf ∗ X86.ptsTo d.srcPtr .discarded d.srcBytes ∗ d.roDec8 ∗ d.exitRes) ⊢
      wpBlockTerm d.arch .erased d.env.toV4 d.env.callCfg base64_stream_decode_plainCert.toMidFn.fn
        d.ab d.post d.post (fun o _ => d.runCfg.onExit o)
        68 [.int .w64 flags64, .int .w64 d.outPtr, .int .w64 bytes64, .int .w64 (d.ab 0 + 168#64),
            .int .w64 d.statePtr, .int .w64 d.outlenPtr, .int .w64 (d.statePtr + 9#64),
            .int .w64 (d.outPtr + BitVec.ofNat 64 outLen), .int .w64 carry64] := by
  refine X86.Entails.trans (X86.Entails.of_eq (by sep_perm : _ =
    (X86.ptsTo d.outPtr .full outBuf ∗ X86.ptsTo d.srcPtr .discarded d.srcBytes ∗ d.exitRes) ∗ d.roDec8)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  dsimp only [PlainDecCtx.exitRes, PlainDecCtx.allocaDone]
  rw [state_ptsTo_split4 d.statePtr 0#32 0#32 0#8 d.p0 d.p1 d.p2]
  prog_steps
  have hSub : (d.outPtr + BitVec.ofNat 64 outLen) - d.outPtr = BitVec.ofNat 64 outLen := by bv_omega
  norm_l2
  simp only [Val.encodeLE, Val.decodeLE, Val.asInt, Val.as64, ↓reduceDIte, hSub, W.bits,
    leBytes16_word16OfBytesLE, leBytes64_pack32]
  dsimp only [PlainDecCtx.post, streamDecodeFnSpec]
  have hStateRe :
      (X86.ptsTo d.statePtr .full (AsmCore.leBytes32 (bytes64.truncate 32) ++ AsmCore.leBytes32 (flags64.truncate 32)) ∗
       X86.ptsTo (d.statePtr + 8#64) .full [carry64.truncate 8] ∗
       X86.ptsTo (d.statePtr + 9#64) .full [d.p0, d.p1] ∗
       X86.ptsTo (d.statePtr + 11#64) .full [d.p2]) =
      X86.ptsTo d.statePtr .full
        (base64StateBytes (bytes64.truncate 32) (flags64.truncate 32) (carry64.truncate 8) [d.p0, d.p1, d.p2]) :=
    (state_ptsTo_split4 d.statePtr _ _ _ d.p0 d.p1 d.p2).symm
  cases hDecEq : Base64.decode d.srcBytes with
  | some decoded =>
      rw [hDecEq] at hDec
      obtain ⟨hB0, hOL, hTake⟩ := hDec
      refine X86.Entails.trans (X86.Entails.of_eq (by dsimp only [PlainDecCtx.allocaDone]; sep_perm : _ =
        d.allocaDone ∗
        (X86.cpuOwn d.c ∗ X86.ptsTo d.srcPtr .discarded d.srcBytes ∗
         X86.ptsTo d.statePtr .full (AsmCore.leBytes32 (bytes64.truncate 32) ++ AsmCore.leBytes32 (flags64.truncate 32)) ∗
         X86.ptsTo (d.statePtr + 8#64) .full [carry64.truncate 8] ∗
         X86.ptsTo (d.statePtr + 9#64) .full [d.p0, d.p1] ∗
         X86.ptsTo (d.statePtr + 11#64) .full [d.p2] ∗
         X86.ptsTo d.outPtr .full outBuf ∗
         X86.ptsTo d.outlenPtr .full (AsmCore.leBytes64 (BitVec.ofNat 64 outLen))))) ?_
      refine X86.Entails.trans (X86.sepConj_mono d.reclaim_alloca (X86.bupd_intro _)) ?_
      refine X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono (X86.sepConj_mono X86.Entails.rfl ?_))
      refine X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl ?_)
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ 1#64)
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ (flags64.truncate 32))
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ (carry64.truncate 8))
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ [d.p0, d.p1, d.p2])
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ (outBuf.drop decoded.length))
      refine X86.pure_sepConj_intro_left ⟨rfl, rfl, rfl, by simp [hOutBufLen]⟩ ?_
      have hOutSplit : outBuf = decoded ++ outBuf.drop decoded.length :=
        (List.take_append_drop decoded.length outBuf).symm.trans (by rw [hTake])
      rw [← hB0, ← hOutSplit, ← hOL, ← hStateRe]
      exact X86.Entails.of_eq (by sep_perm)
  | none =>
      rw [hDecEq] at hDec
      refine X86.Entails.trans (X86.Entails.of_eq (by dsimp only [PlainDecCtx.allocaDone]; sep_perm : _ =
        d.allocaDone ∗
        (X86.cpuOwn d.c ∗ X86.ptsTo d.srcPtr .discarded d.srcBytes ∗
         X86.ptsTo d.statePtr .full (AsmCore.leBytes32 (bytes64.truncate 32) ++ AsmCore.leBytes32 (flags64.truncate 32)) ∗
         X86.ptsTo (d.statePtr + 8#64) .full [carry64.truncate 8] ∗
         X86.ptsTo (d.statePtr + 9#64) .full [d.p0, d.p1] ∗
         X86.ptsTo (d.statePtr + 11#64) .full [d.p2] ∗
         X86.ptsTo d.outPtr .full outBuf ∗
         X86.ptsTo d.outlenPtr .full (AsmCore.leBytes64 (BitVec.ofNat 64 outLen))))) ?_
      refine X86.Entails.trans (X86.sepConj_mono d.reclaim_alloca (X86.bupd_intro _)) ?_
      refine X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono (X86.sepConj_mono X86.Entails.rfl ?_))
      refine X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl ?_)
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ 1#64)
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ (bytes64.truncate 32))
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ (flags64.truncate 32))
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ (carry64.truncate 8))
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ [d.p0, d.p1, d.p2])
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ outBuf)
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ (BitVec.ofNat 64 outLen))
      refine X86.pure_sepConj_intro_left ⟨rfl, Or.inr hDec, rfl, hOutBufLen⟩ ?_
      rw [← hStateRe]
      exact X86.Entails.of_eq (by sep_perm)

private theorem blk71_err (d : PlainDecCtx)
    (flags64 bytes64 carry64 : BitVec 64) (outLen : Nat) (outBuf : List (BitVec 8))
    (hOutBufLen : outBuf.length = d.outInit.length)
    (hNone : Base64.decode d.srcBytes = none) :
    (X86.ptsTo d.outPtr .full outBuf ∗ X86.ptsTo d.srcPtr .discarded d.srcBytes ∗ d.roDec8 ∗ d.exitRes) ⊢
      wpBlockTerm d.arch .erased d.env.toV4 d.env.callCfg base64_stream_decode_plainCert.toMidFn.fn
        d.ab d.post d.post (fun o _ => d.runCfg.onExit o)
        71 [.int .w64 flags64, .int .w64 d.outPtr, .int .w64 bytes64, .int .w64 (d.ab 0 + 168#64),
            .int .w64 d.statePtr, .int .w64 d.outlenPtr, .int .w64 (d.statePtr + 9#64),
            .int .w64 (d.outPtr + BitVec.ofNat 64 outLen), .int .w64 carry64] := by
  refine X86.Entails.trans (X86.Entails.of_eq (by sep_perm : _ =
    (X86.ptsTo d.outPtr .full outBuf ∗ X86.ptsTo d.srcPtr .discarded d.srcBytes ∗ d.exitRes) ∗ d.roDec8)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  dsimp only [PlainDecCtx.exitRes, PlainDecCtx.allocaDone]
  rw [state_ptsTo_split5 d.statePtr 0#32 0#32 0#8 d.p0 d.p1 d.p2]
  prog_steps
  have hSub : (d.outPtr + BitVec.ofNat 64 outLen) - d.outPtr = BitVec.ofNat 64 outLen := by bv_omega
  norm_l2
  simp only [Val.encodeLE, Val.decodeLE, Val.asInt, Val.as64, ↓reduceDIte, hSub, leBytes16_word16OfBytesLE]
  dsimp only [PlainDecCtx.post, streamDecodeFnSpec]
  rw [hNone]
  have hStateRe :
      (X86.ptsTo d.statePtr .full (AsmCore.leBytes32 (bytes64.truncate 32)) ∗
       X86.ptsTo (d.statePtr + 4#64) .full (AsmCore.leBytes32 (flags64.truncate 32 ||| 0x400#32)) ∗
       X86.ptsTo (d.statePtr + 8#64) .full [carry64.truncate 8] ∗
       X86.ptsTo (d.statePtr + 9#64) .full [d.p0, d.p1] ∗
       X86.ptsTo (d.statePtr + 11#64) .full [d.p2]) =
      X86.ptsTo d.statePtr .full
        (base64StateBytes (bytes64.truncate 32) (flags64.truncate 32 ||| 0x400#32)
          (carry64.truncate 8) [d.p0, d.p1, d.p2]) :=
    (state_ptsTo_split5 d.statePtr _ _ _ d.p0 d.p1 d.p2).symm
  refine X86.Entails.trans (X86.Entails.of_eq (by dsimp only [PlainDecCtx.allocaDone]; sep_perm : _ =
    d.allocaDone ∗
    (X86.cpuOwn d.c ∗ X86.ptsTo d.srcPtr .discarded d.srcBytes ∗
     X86.ptsTo d.statePtr .full (AsmCore.leBytes32 (bytes64.truncate 32)) ∗
     X86.ptsTo (d.statePtr + 4#64) .full (AsmCore.leBytes32 (flags64.truncate 32 ||| 0x400#32)) ∗
     X86.ptsTo (d.statePtr + 8#64) .full [carry64.truncate 8] ∗
     X86.ptsTo (d.statePtr + 9#64) .full [d.p0, d.p1] ∗
     X86.ptsTo (d.statePtr + 11#64) .full [d.p2] ∗
     X86.ptsTo d.outPtr .full outBuf ∗
     X86.ptsTo d.outlenPtr .full (AsmCore.leBytes64 (BitVec.ofNat 64 outLen))))) ?_
  refine X86.Entails.trans (X86.sepConj_mono d.reclaim_alloca (X86.bupd_intro _)) ?_
  refine X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono (X86.sepConj_mono X86.Entails.rfl ?_))
  refine X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ 0#64)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (bytes64.truncate 32))
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (flags64.truncate 32 ||| 0x400#32))
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (carry64.truncate 8))
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ [d.p0, d.p1, d.p2])
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ outBuf)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (BitVec.ofNat 64 outLen))
  refine X86.pure_sepConj_intro_left ⟨rfl, Or.inl rfl, rfl, hOutBufLen⟩ ?_
  rw [← hStateRe]
  exact X86.Entails.of_eq (by sep_perm)

/-! ## Duff's-Device Tail Loop (`BLK 41..67, 69..70`) & Funnel (`BLK 5`, `BLK 34..40`) -/

local macro "step_load_src_dec8" "(" d:ident "," buf:term "," idx:term "," hLt:term "," cName:ident "," qName:ident ")" : tactic =>
  `(tactic| (
    let $cName : BitVec 8 := ($d).srcBytes[$idx]'$hLt
    let $qName : BitVec 8 := dec8BitTable $cName
    prog_steps
    refine wpOps_load_slice_u8_pulled_erased (A := ($d).arch)
      (base := ($d).pl.atomAddr base64_table_dec_8bitAtom.id) (dq := .discarded)
      (bs := base64_table_dec_8bitAtom.bytes) (off := ($cName).toNat)
      (F := X86.ptsTo ($d).outPtr .full $buf ∗ X86.ptsTo ($d).srcPtr .discarded ($d).srcBytes ∗ ($d).exitRes)
      (by
        change _ = (X86.ptsTo (($d).pl.atomAddr base64_table_dec_8bitAtom.id) .discarded base64_table_dec_8bitAtom.bytes ∗ _)
        dsimp only [PlainDecCtx.roDec8]; sep_perm)
      (by simp only [envGet, Val.as64, PlainDecCtx.symAddr_eq, plainDecodeSymAddr,
            bv64_zext8_eq_ofNat]; exact BitVec.add_comm _ _)
      (by rw [base64_table_dec_8bitAtom_bytes_length]; exact ($cName).isLt) ?_
    change _ ⊢ _
    rw [base64_table_dec_8bit_byte $cName]))

private theorem blk41_duffLoop (d : PlainDecCtx) (rem : Nat) :
    ∀ (off outPos : Nat) (flags64 carry64 : BitVec 64) (outPfx outBuf : List (BitVec 8)),
      off + rem = d.srcBytes.length →
      (0 < rem → flags64 = 0#64) →
      outBuf.length = d.outInit.length →
      outBuf.take outPos = outPfx →
      outPos = outPfx.length →
      outPos + (duffDecode (d.srcBytes.drop off)).2.2.length ≤ d.outInit.length →
      (∀ decoded, Base64.decode d.srcBytes = some decoded →
        ∃ outRest, decoded = outPfx ++ outRest ∧ duffDecode (d.srcBytes.drop off) = (true, 0#32, outRest)) →
      (Base64.decode d.srcBytes = none →
        (duffDecode (d.srcBytes.drop off)).1 = false ∨ (duffDecode (d.srcBytes.drop off)).2.1 ≠ 0#32) →
      (X86.ptsTo d.outPtr .full outBuf ∗ X86.ptsTo d.srcPtr .discarded d.srcBytes ∗ d.roDec8 ∗ d.exitRes) ⊢
        wpBlockTerm d.arch .erased d.env.toV4 d.env.callCfg base64_stream_decode_plainCert.toMidFn.fn
          d.ab d.post d.post (fun o _ => d.runCfg.onExit o)
          41 [.int .w64 flags64, .int .w64 d.outPtr, .int .w64 (BitVec.ofNat 64 rem),
              .int .w64 (d.ab 0 + 168#64), .int .w64 (d.srcPtr + BitVec.ofNat 64 off),
              .int .w64 d.statePtr, .int .w64 d.outlenPtr, .int .w64 (d.statePtr + 9#64),
              .int .w64 (d.outPtr + BitVec.ofNat 64 outPos), .int .w64 carry64] := by
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
      intro off outPos flags64 carry64 outPfx outBuf hOff hFlags hOutBufLen hTake hPosLen hCap hOkSpec hErrSpec
      have hSrcLt := d.hSrcLen
      have hRemLt64 : rem < 2 ^ 64 := by omega
      prog_steps; norm_l2; split
      · -- rem == 0 -> BLK 65 -> BLK 68 (bytes = 0)
        rename_i hRemZ
        have hr0 : rem = 0 := (bv64_ofNat_and_self_eq_zero_iff hRemLt64).mp hRemZ
        have hDrop : d.srcBytes.drop off = [] := List.drop_eq_nil_iff.mpr (by omega)
        prog_steps_block
        refine blk68_ok d flags64 0#64 carry64 outPos outBuf hOutBufLen ?_
        cases hDecEq : Base64.decode d.srcBytes with
        | some decoded =>
            obtain ⟨outRest, hDecApp, hDD⟩ := hOkSpec decoded hDecEq
            rw [hDrop, duffDecode.eq_1] at hDD
            have hRestNil : outRest = [] := (congrArg (fun t => t.2.2) hDD).symm
            subst hRestNil; simp only [List.append_nil] at hDecApp; subst hDecApp
            exact ⟨rfl, hPosLen, by rw [← hPosLen]; exact hTake⟩
        | none =>
            have hErr := hErrSpec hDecEq; rw [hDrop, duffDecode.eq_1] at hErr; simp at hErr
      · -- rem > 0 -> BLK 42
        rename_i hRemNz
        have hRemPos : 0 < rem := Nat.pos_of_ne_zero fun hr0 =>
          hRemNz ((bv64_ofNat_and_self_eq_zero_iff hRemLt64).mpr hr0)
        have hFl0 : flags64 = 0#64 := hFlags hRemPos; subst hFl0
        have hOffLt : off < d.srcBytes.length := by omega
        step_load_src_dec8 (d, outBuf, off, hOffLt, c0, q0)
        prog_steps; (try norm_l2); split
        · -- q0 > 0xfd -> BLK 63 -> BLK 71 (error, bytes = 0)
          rename_i hBad0
          have hQ0Ge : 254 ≤ q0.toNat := (duff_ugt_fd_iff q0).mp hBad0
          prog_steps_block
          refine blk71_err d 0#64 0#64 carry64 outPos outBuf hOutBufLen ?_
          cases hDecEq : Base64.decode d.srcBytes with
          | none => rfl
          | some decoded =>
              exfalso; obtain ⟨_, _, hDD⟩ := hOkSpec decoded hDecEq
              rw [List.drop_eq_getElem_cons hOffLt] at hDD
              have hf := duff_bad0_fst (d.srcBytes.drop (off + 1)) hQ0Ge
              rw [hDD] at hf; exact Bool.false_ne_true hf.symm
        · -- q0 < 254 -> BLK 43 -> BLK 44
          rename_i hGood0
          have hQ0Lt : ¬(254 ≤ q0.toNat) := fun h => hGood0 ((duff_ugt_fd_iff q0).mpr h)
          prog_steps; norm_l2
          rw [bv64_ptr_add1, bv64_ofNat_add_neg1 hRemPos hRemLt64]
          split
          · -- rem - 1 == 0 -> BLK 67 -> BLK 68 (bytes = 1)
            rename_i hRem1Z
            have hr1 : rem - 1 = 0 := (bv64_ofNat_and_self_eq_zero_iff (by omega)).mp hRem1Z
            have hDrop : d.srcBytes.drop off = [c0] := by
              rw [List.drop_eq_getElem_cons hOffLt, List.drop_eq_nil_iff.mpr (by omega)]
            prog_steps_block
            refine blk68_ok d 0#64 1#64 _ outPos outBuf hOutBufLen ?_
            cases hDecEq : Base64.decode d.srcBytes with
            | none => dsimp only; decide
            | some decoded =>
                exfalso; obtain ⟨_, _, hDD⟩ := hOkSpec decoded hDecEq
                rw [hDrop, duffDecode.eq_2] at hDD
                simp only [show ¬(254 ≤ (dec8BitTable c0).toNat) from hQ0Lt, ↓reduceIte, Prod.mk.injEq] at hDD
                exact (by decide : (1#32 : BitVec 32) ≠ 0#32) hDD.2.1
          · -- rem >= 2 -> BLK 45
            rename_i hRem1Nz
            have hRemGe2 : 2 ≤ rem := by
              have hne : rem - 1 ≠ 0 := fun h0 => hRem1Nz ((bv64_ofNat_and_self_eq_zero_iff (by omega)).mpr h0)
              omega
            have hOff1Lt : off + 1 < d.srcBytes.length := by omega
            step_load_src_dec8 (d, outBuf, off + 1, hOff1Lt, c1, q1)
            prog_steps; (try norm_l2); split
            · -- q1 > 0xfd -> BLK 69 -> BLK 71 (error, bytes = 1)
              rename_i hBad1
              have hQ1Ge : 254 ≤ q1.toNat := (duff_ugt_fd_iff q1).mp hBad1
              prog_steps_block
              refine blk71_err d 0#64 1#64 _ outPos outBuf hOutBufLen ?_
              cases hDecEq : Base64.decode d.srcBytes with
              | none => rfl
              | some decoded =>
                  exfalso; obtain ⟨_, _, hDD⟩ := hOkSpec decoded hDecEq
                  rw [List.drop_eq_getElem_cons hOffLt, List.drop_eq_getElem_cons hOff1Lt] at hDD
                  have hf := duff_bad1_fst (d.srcBytes.drop (off + 2)) hQ0Lt hQ1Ge
                  rw [hDD] at hf; exact Bool.false_ne_true hf.symm
            · -- q1 < 254 -> BLK 46: store out0 -> BLK 47
              rename_i hGood1
              have hQ1Lt : ¬(254 ≤ q1.toNat) := fun h => hGood1 ((duff_ugt_fd_iff q1).mpr h)
              let out0 : BitVec 8 := q0 <<< 2#8 ||| q1 >>> 4#8
              have hOut0Bnd : outPos < outBuf.length := by
                rw [hOutBufLen]
                have hDropLen : 1 ≤ (duffDecode (d.srcBytes.drop off)).2.2.length := by
                  rw [List.drop_eq_getElem_cons hOffLt, List.drop_eq_getElem_cons hOff1Lt]
                  exact duff_len_ge1 _ hQ0Lt hQ1Lt
                omega
              prog_steps; norm_l2
              have hOut0Val :
                  (((q1.zeroExtend 64).truncate W.w32.bits).truncate 8 >>> 4 |||
                    ((bvInsertBits 0 8 (q0.zeroExtend 64)
                      (((q0.zeroExtend 64).truncate W.w8.bits <<< 2).zeroExtend 64)).truncate 32
                      |>.zeroExtend 64 |>.truncate 8)) = out0 := by
                change ((q1.zeroExtend 64).truncate 32).truncate 8 >>> 4#8 |||
                    ((bvInsertBits 0 8 (q0.zeroExtend 64)
                      (((q0.zeroExtend 64).truncate 8 <<< 2#8).zeroExtend 64)).truncate 32
                      |>.zeroExtend 64 |>.truncate 8) = q0 <<< 2#8 ||| q1 >>> 4#8
                rw [duff_trunc8_trunc32_zext64, duff_trunc8_insert8, duff_trunc8_zext64, BitVec.or_comm]
              rw [hOut0Val]
              generalize hOutBuf1Eq : outBuf.take outPos ++ [out0] ++ outBuf.drop (outPos + 1) = outBuf1
              have ⟨hOutBuf1Len, hTake1⟩ :
                  outBuf1.length = d.outInit.length ∧ outBuf1.take (outPos + 1) = outPfx ++ [out0] := by
                rw [← hOutBuf1Eq]; exact writeSlice1_take_prefix out0 hOutBufLen hTake (by rw [← hOutBufLen]; exact hOut0Bnd)
              rw [bv64_ptr_add1, bv64_ptr_add1, bv64_ofNat_add_neg1 (by omega) (by omega),
                  show off + 1 + 1 = off + 2 by omega, show rem - 1 - 1 = rem - 2 by omega]
              split
              · -- rem - 2 == 0 -> BLK 66 -> BLK 68 (bytes = 2)
                rename_i hRem2Z
                have hr2 : rem - 2 = 0 := (bv64_ofNat_and_self_eq_zero_iff (by omega)).mp hRem2Z
                have hDrop : d.srcBytes.drop off = [c0, c1] := by
                  rw [List.drop_eq_getElem_cons hOffLt, List.drop_eq_getElem_cons hOff1Lt,
                      List.drop_eq_nil_iff.mpr (by omega)]
                prog_steps_block
                refine blk68_ok d 0#64 2#64 _ (outPos + 1) outBuf1 hOutBuf1Len ?_
                cases hDecEq : Base64.decode d.srcBytes with
                | none => dsimp only; decide
                | some decoded =>
                    exfalso; obtain ⟨_, _, hDD⟩ := hOkSpec decoded hDecEq
                    rw [hDrop, duffDecode.eq_3] at hDD
                    simp only [show ¬(254 ≤ (dec8BitTable c0).toNat) from hQ0Lt,
                      show ¬(254 ≤ (dec8BitTable c1).toNat) from hQ1Lt, ↓reduceIte, Prod.mk.injEq] at hDD
                    exact (by decide : (2#32 : BitVec 32) ≠ 0#32) hDD.2.1
              · -- rem >= 3 -> BLK 48
                rename_i hRem2Nz
                have hRemGe3 : 3 ≤ rem := by
                  have hne : rem - 2 ≠ 0 := fun h0 => hRem2Nz ((bv64_ofNat_and_self_eq_zero_iff (by omega)).mpr h0)
                  omega
                have hOff2Lt : off + 2 < d.srcBytes.length := by omega
                step_load_src_dec8 (d, outBuf1, off + 2, hOff2Lt, c2, q2)
                prog_steps; (try norm_l2); split
                · -- q2 == 0xfe -> BLK 51 -> 52 -> 53 -> 54
                  rename_i hPad2
                  have hQ2Fe : (q2 == 254#8) = true := (duff_zext32_eq_fe q2).mp hPad2
                  have hQ2NeFf : (q2 == 255#8) = false := by
                    have : q2 = 254#8 := eq_of_beq hQ2Fe; rw [this]; decide
                  prog_steps; norm_l2
                  rw [ite_eq_right fun h => absurd h (by decide)]
                  prog_steps; norm_l2
                  rw [bv64_ptr_add1, bv64_ofNat_add_neg1 (by omega) (by omega),
                      show off + 2 + 1 = off + 3 by omega, show rem - 2 - 1 = rem - 3 by omega]
                  split
                  · -- rem - 3 == 0 -> BLK 64 -> BLK 68 (bytes = 3)
                    rename_i hRem3Z
                    have hr3 : rem - 3 = 0 := (bv64_ofNat_and_self_eq_zero_iff (by omega)).mp hRem3Z
                    have hDrop : d.srcBytes.drop off = [c0, c1, c2] := by
                      rw [List.drop_eq_getElem_cons hOffLt, List.drop_eq_getElem_cons hOff1Lt,
                          List.drop_eq_getElem_cons hOff2Lt, List.drop_eq_nil_iff.mpr (by omega)]
                    prog_steps_block
                    refine blk68_ok d _ 3#64 _ (outPos + 1) outBuf1 hOutBuf1Len ?_
                    cases hDecEq : Base64.decode d.srcBytes with
                    | none => dsimp only; decide
                    | some decoded =>
                        exfalso; obtain ⟨_, _, hDD⟩ := hOkSpec decoded hDecEq
                        rw [hDrop, duffDecode.eq_4] at hDD
                        simp only [show ¬(254 ≤ (dec8BitTable c0).toNat) from hQ0Lt,
                          show ¬(254 ≤ (dec8BitTable c1).toNat) from hQ1Lt,
                          show (dec8BitTable c2 == 255#8) = false from hQ2NeFf,
                          show (dec8BitTable c2 == 254#8) = true from hQ2Fe,
                          ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at hDD
                        exact (by decide : (3#32 : BitVec 32) ≠ 0#32) hDD.2.1
                  · -- rem >= 4 -> BLK 55
                    rename_i hRem3Nz
                    have hRemGe4 : 4 ≤ rem := by
                      have hne : rem - 3 ≠ 0 := fun h0 => hRem3Nz ((bv64_ofNat_and_self_eq_zero_iff (by omega)).mpr h0)
                      omega
                    have hOff3Lt : off + 3 < d.srcBytes.length := by omega
                    step_load_src_dec8 (d, outBuf1, off + 3, hOff3Lt, c3, q3)
                    prog_steps; (try norm_l2); split
                    · -- q3 != 0xfe -> BLK 58 -> BLK 71 (error, bytes = 3)
                      rename_i hNeFe3
                      have hQ3NeFe : (q3 == 254#8) = false := (duff_ne_fe8 q3).mp hNeFe3
                      prog_steps_block
                      refine blk71_err d _ 3#64 _ (outPos + 1) outBuf1 hOutBuf1Len ?_
                      cases hDecEq : Base64.decode d.srcBytes with
                      | none => rfl
                      | some decoded =>
                          exfalso; obtain ⟨_, _, hDD⟩ := hOkSpec decoded hDecEq
                          have hDrop : d.srcBytes.drop off = c0 :: c1 :: c2 :: c3 :: d.srcBytes.drop (off + 4) := by
                            rw [List.drop_eq_getElem_cons hOffLt, List.drop_eq_getElem_cons hOff1Lt,
                                List.drop_eq_getElem_cons hOff2Lt, List.drop_eq_getElem_cons hOff3Lt]
                          rw [hDrop, duffDecode.eq_5] at hDD
                          simp only [show ¬(254 ≤ (dec8BitTable c0).toNat) from hQ0Lt,
                            show ¬(254 ≤ (dec8BitTable c1).toNat) from hQ1Lt,
                            show (dec8BitTable c2 == 255#8) = false from hQ2NeFf,
                            show (dec8BitTable c2 == 254#8) = true from hQ2Fe,
                            show (dec8BitTable c3 == 254#8) = false from hQ3NeFe,
                            ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at hDD
                          exact hDD.1
                    · -- q3 == 0xfe -> BLK 56 -> 57 -> 61
                      rename_i hEqFe3
                      have hQ3Fe : (q3 == 254#8) = true := by
                        cases hq : (q3 == 254#8)
                        · exfalso; exact hEqFe3 ((duff_ne_fe8 q3).mpr hq)
                        · rfl
                      prog_steps; norm_l2
                      rw [ite_eq_right fun h => absurd h (by decide)]
                      prog_steps; norm_l2
                      rw [bv64_ptr_add1, bv64_ofNat_add_neg1 (by omega) (by omega),
                          show off + 3 + 1 = off + 4 by omega, show rem - 3 - 1 = rem - 4 by omega]
                      split
                      · -- rem - 4 == 0 -> BLK 41 with rem = 0
                        rename_i hRem4Z
                        have hr4 : rem - 4 = 0 := (bv64_ofNat_eq_zero_iff (by omega)).mp hRem4Z
                        have hDrop4 : d.srcBytes.drop (off + 4) = [] := List.drop_eq_nil_iff.mpr (by omega)
                        have hDropOff : d.srcBytes.drop off = [c0, c1, c2, c3] := by
                          rw [List.drop_eq_getElem_cons hOffLt, List.drop_eq_getElem_cons hOff1Lt,
                              List.drop_eq_getElem_cons hOff2Lt, List.drop_eq_getElem_cons hOff3Lt, hDrop4]
                        rw [hr4]
                        refine ih 0 (by omega) (off + 4) (outPos + 1) _ _ (outPfx ++ [out0]) outBuf1
                          (by omega) (fun h => by omega) hOutBuf1Len hTake1 (by simp [hPosLen])
                          (by rw [hDrop4, duffDecode.eq_1]; simp only [List.length_nil, Nat.add_zero]; omega)
                          (fun decoded hDecEq => by
                            obtain ⟨outRest, hDecApp, hDD⟩ := hOkSpec decoded hDecEq
                            rw [hDropOff, duffDecode.eq_5] at hDD
                            simp only [show ¬(254 ≤ (dec8BitTable c0).toNat) from hQ0Lt,
                              show ¬(254 ≤ (dec8BitTable c1).toNat) from hQ1Lt,
                              show (dec8BitTable c2 == 255#8) = false from hQ2NeFf,
                              show (dec8BitTable c2 == 254#8) = true from hQ2Fe,
                              show (dec8BitTable c3 == 254#8) = true from hQ3Fe,
                              ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at hDD
                            exact ⟨[], by rw [hDecApp, hDD.2.2.symm, List.append_nil]; rfl, by rw [hDrop4, duffDecode.eq_1]⟩)
                          (fun hNone => by
                            exfalso; have hErr := hErrSpec hNone; rw [hDropOff, duffDecode.eq_5] at hErr
                            simp only [show ¬(254 ≤ (dec8BitTable c0).toNat) from hQ0Lt,
                              show ¬(254 ≤ (dec8BitTable c1).toNat) from hQ1Lt,
                              show (dec8BitTable c2 == 255#8) = false from hQ2NeFf,
                              show (dec8BitTable c2 == 254#8) = true from hQ2Fe,
                              show (dec8BitTable c3 == 254#8) = true from hQ3Fe,
                              ↓reduceIte, Bool.false_eq_true, List.isEmpty_nil] at hErr
                            simp at hErr)
                      · -- rem - 4 != 0 -> BLK 62 -> BLK 41 -> BLK 42 -> BLK 63 -> BLK 71
                        rename_i hRem4Nz
                        have hRemGt4 : 4 < rem := by
                          have hne : rem - 4 ≠ 0 := fun h0 => hRem4Nz ((bv64_ofNat_eq_zero_iff (by omega)).mpr h0)
                          omega
                        prog_steps_block; norm_l2
                        rw [ite_eq_right fun h => absurd h (by decide)]
                        prog_steps_block
                        refine blk71_err d _ 0#64 _ (outPos + 1) outBuf1 hOutBuf1Len ?_
                        cases hDecEq : Base64.decode d.srcBytes with
                        | none => rfl
                        | some decoded =>
                            exfalso; obtain ⟨_, _, hDD⟩ := hOkSpec decoded hDecEq
                            have hDrop : d.srcBytes.drop off = c0 :: c1 :: c2 :: c3 :: d.srcBytes.drop (off + 4) := by
                              rw [List.drop_eq_getElem_cons hOffLt, List.drop_eq_getElem_cons hOff1Lt,
                                  List.drop_eq_getElem_cons hOff2Lt, List.drop_eq_getElem_cons hOff3Lt]
                            rw [hDrop, duffDecode.eq_5] at hDD
                            have hNeEmpty : (d.srcBytes.drop (off + 4)).isEmpty = false := by
                              rw [List.drop_eq_getElem_cons (by omega : off + 4 < d.srcBytes.length)]; rfl
                            simp only [show ¬(254 ≤ (dec8BitTable c0).toNat) from hQ0Lt,
                              show ¬(254 ≤ (dec8BitTable c1).toNat) from hQ1Lt,
                              show (dec8BitTable c2 == 255#8) = false from hQ2NeFf,
                              show (dec8BitTable c2 == 254#8) = true from hQ2Fe,
                              show (dec8BitTable c3 == 254#8) = true from hQ3Fe,
                              hNeEmpty, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at hDD
                            exact hDD.1
                · -- q2 != 0xfe -> BLK 49
                  rename_i hNeFe2
                  have hQ2NeFe : (q2 == 254#8) = false := by
                    cases hq : (q2 == 254#8)
                    · rfl
                    · exfalso; exact hNeFe2 ((duff_zext32_eq_fe q2).mpr hq)
                  prog_steps; norm_l2; split
                  · -- q2 == 0xff -> BLK 71 (error, bytes = 2)
                    rename_i hEqFf2
                    have hQ2Ff : (q2 == 255#8) = true := (duff_trunc32_zext64_eq_ff q2).mp hEqFf2
                    refine blk71_err d 0#64 2#64 _ (outPos + 1) outBuf1 hOutBuf1Len ?_
                    cases hDecEq : Base64.decode d.srcBytes with
                    | none => rfl
                    | some decoded =>
                        exfalso; obtain ⟨_, _, hDD⟩ := hOkSpec decoded hDecEq
                        rw [List.drop_eq_getElem_cons hOffLt, List.drop_eq_getElem_cons hOff1Lt,
                            List.drop_eq_getElem_cons hOff2Lt] at hDD
                        have hf := duff_bad2_fst (d.srcBytes.drop (off + 3)) hQ0Lt hQ1Lt hQ2Ff
                        rw [hDD] at hf; exact Bool.false_ne_true hf.symm
                  · -- q2 < 254 -> BLK 50: store out1 -> BLK 53 -> BLK 54
                    rename_i hNeFf2
                    have hQ2NeFf : (q2 == 255#8) = false := by
                      cases hq : (q2 == 255#8)
                      · rfl
                      · exfalso; exact hNeFf2 ((duff_trunc32_zext64_eq_ff q2).mpr hq)
                    let out1 : BitVec 8 := q1 <<< 4#8 ||| q2 >>> 2#8
                    have hOut1Bnd : outPos + 1 < outBuf1.length := by
                      rw [hOutBuf1Len]
                      have hDropLen : 2 ≤ (duffDecode (d.srcBytes.drop off)).2.2.length := by
                        rw [List.drop_eq_getElem_cons hOffLt, List.drop_eq_getElem_cons hOff1Lt,
                            List.drop_eq_getElem_cons hOff2Lt]
                        exact duff_len_ge2 _ hQ0Lt hQ1Lt hQ2NeFf hQ2NeFe
                      omega
                    prog_steps; norm_l2
                    have hOut1Val :
                        (((q2.zeroExtend 64).truncate W.w32.bits).truncate 8 >>> 2 |||
                          ((bvInsertBits 0 8 (q1.zeroExtend 64)
                            ((q1 <<< 4).zeroExtend 64)).truncate 32
                            |>.zeroExtend 64 |>.truncate 8)) = out1 := by
                      change ((q2.zeroExtend 64).truncate 32).truncate 8 >>> 2#8 |||
                          ((bvInsertBits 0 8 (q1.zeroExtend 64)
                            ((q1 <<< 4#8).zeroExtend 64)).truncate 32
                            |>.zeroExtend 64 |>.truncate 8) = q1 <<< 4#8 ||| q2 >>> 2#8
                      rw [duff_trunc8_trunc32_zext64, duff_trunc8_insert8, BitVec.or_comm]
                    rw [hOut1Val]
                    generalize hOutBuf2Eq : outBuf1.take (outPos + 1) ++ [out1] ++ outBuf1.drop (outPos + 1 + 1) = outBuf2
                    have ⟨hOutBuf2Len, hTake2⟩ :
                        outBuf2.length = d.outInit.length ∧ outBuf2.take (outPos + 2) = outPfx ++ [out0] ++ [out1] := by
                      rw [← hOutBuf2Eq]; exact writeSlice1_take_prefix out1 hOutBuf1Len hTake1 (by rw [← hOutBuf1Len]; exact hOut1Bnd)
                    rw [bv64_ptr_add1, bv64_ptr_add1, bv64_ofNat_add_neg1 (by omega) (by omega),
                        show off + 2 + 1 = off + 3 by omega, show outPos + 1 + 1 = outPos + 2 by omega,
                        show rem - 2 - 1 = rem - 3 by omega]
                    split
                    · -- rem - 3 == 0 -> BLK 64 -> BLK 68 (bytes = 3)
                      rename_i hRem3Z
                      have hr3 : rem - 3 = 0 := (bv64_ofNat_and_self_eq_zero_iff (by omega)).mp hRem3Z
                      have hDrop : d.srcBytes.drop off = [c0, c1, c2] := by
                        rw [List.drop_eq_getElem_cons hOffLt, List.drop_eq_getElem_cons hOff1Lt,
                            List.drop_eq_getElem_cons hOff2Lt, List.drop_eq_nil_iff.mpr (by omega)]
                      prog_steps_block
                      refine blk68_ok d 0#64 3#64 _ (outPos + 2) outBuf2 hOutBuf2Len ?_
                      cases hDecEq : Base64.decode d.srcBytes with
                      | none => dsimp only; decide
                      | some decoded =>
                          exfalso; obtain ⟨_, _, hDD⟩ := hOkSpec decoded hDecEq
                          rw [hDrop, duffDecode.eq_4] at hDD
                          simp only [show ¬(254 ≤ (dec8BitTable c0).toNat) from hQ0Lt,
                            show ¬(254 ≤ (dec8BitTable c1).toNat) from hQ1Lt,
                            show (dec8BitTable c2 == 255#8) = false from hQ2NeFf,
                            show (dec8BitTable c2 == 254#8) = false from hQ2NeFe,
                            ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at hDD
                          exact (by decide : (3#32 : BitVec 32) ≠ 0#32) hDD.2.1
                    · -- rem >= 4 -> BLK 55
                      rename_i hRem3Nz
                      have hRemGe4 : 4 ≤ rem := by
                        have hne : rem - 3 ≠ 0 := fun h0 => hRem3Nz ((bv64_ofNat_and_self_eq_zero_iff (by omega)).mpr h0)
                        omega
                      have hOff3Lt : off + 3 < d.srcBytes.length := by omega
                      step_load_src_dec8 (d, outBuf2, off + 3, hOff3Lt, c3, q3)
                      prog_steps; (try norm_l2); split
                      · -- q3 != 0xfe -> BLK 58 -> BLK 59
                        rename_i hNeFe3
                        have hQ3NeFe : (q3 == 254#8) = false := (duff_ne_fe8 q3).mp hNeFe3
                        prog_steps; norm_l2; split
                        · -- q3 == 0xff -> BLK 71 (error, bytes = 3)
                          rename_i hEqFf3
                          have hQ3Ff : (q3 == 255#8) = true := (duff_trunc8_zext64_eq_ff q3).mp hEqFf3
                          refine blk71_err d 0#64 3#64 _ (outPos + 2) outBuf2 hOutBuf2Len ?_
                          cases hDecEq : Base64.decode d.srcBytes with
                          | none => rfl
                          | some decoded =>
                              exfalso; obtain ⟨_, _, hDD⟩ := hOkSpec decoded hDecEq
                              have hDrop : d.srcBytes.drop off = c0 :: c1 :: c2 :: c3 :: d.srcBytes.drop (off + 4) := by
                                rw [List.drop_eq_getElem_cons hOffLt, List.drop_eq_getElem_cons hOff1Lt,
                                    List.drop_eq_getElem_cons hOff2Lt, List.drop_eq_getElem_cons hOff3Lt]
                              rw [hDrop, duffDecode.eq_5] at hDD
                              simp only [show ¬(254 ≤ (dec8BitTable c0).toNat) from hQ0Lt,
                                show ¬(254 ≤ (dec8BitTable c1).toNat) from hQ1Lt,
                                show (dec8BitTable c2 == 255#8) = false from hQ2NeFf,
                                show (dec8BitTable c2 == 254#8) = false from hQ2NeFe,
                                show (dec8BitTable c3 == 255#8) = true from hQ3Ff,
                                ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at hDD
                              exact hDD.1
                        · -- q3 < 254 -> BLK 60: store out2 -> BLK 61 -> (41 or 62 -> 41)
                          rename_i hNeFf3
                          have hQ3NeFf : (q3 == 255#8) = false := by
                            cases hq : (q3 == 255#8)
                            · rfl
                            · exfalso; exact hNeFf3 ((duff_trunc8_zext64_eq_ff q3).mpr hq)
                          let out2 : BitVec 8 := q2 <<< 6#8 ||| q3
                          have hDrop4Eq : duffDecode (d.srcBytes.drop off) =
                              let r := duffDecode (d.srcBytes.drop (off + 4))
                              (r.1, r.2.1, out0 :: out1 :: out2 :: r.2.2) := by
                            have hDrop : d.srcBytes.drop off = c0 :: c1 :: c2 :: c3 :: d.srcBytes.drop (off + 4) := by
                              rw [List.drop_eq_getElem_cons hOffLt, List.drop_eq_getElem_cons hOff1Lt,
                                  List.drop_eq_getElem_cons hOff2Lt, List.drop_eq_getElem_cons hOff3Lt]
                            rw [hDrop, duffDecode.eq_5]
                            simp only [show ¬(254 ≤ (dec8BitTable c0).toNat) from hQ0Lt,
                              show ¬(254 ≤ (dec8BitTable c1).toNat) from hQ1Lt,
                              show (dec8BitTable c2 == 255#8) = false from hQ2NeFf,
                              show (dec8BitTable c2 == 254#8) = false from hQ2NeFe,
                              show (dec8BitTable c3 == 255#8) = false from hQ3NeFf,
                              show (dec8BitTable c3 == 254#8) = false from hQ3NeFe,
                              ↓reduceIte, Bool.false_eq_true]; rfl
                          have hOut2Bnd : outPos + 2 < outBuf2.length := by
                            rw [hOutBuf2Len]; rw [hDrop4Eq] at hCap
                            simp only [List.length_cons] at hCap; omega
                          prog_steps; norm_l2
                          have hOut2Val :
                              ((q3.zeroExtend 64).truncate 8 |||
                                ((bvInsertBits 0 8 (q2.zeroExtend 64)
                                  ((q2 <<< 6).zeroExtend 64)).truncate 32
                                  |>.zeroExtend 64 |>.truncate 8)) = out2 := by
                            change (q3.zeroExtend 64).truncate 8 |||
                                ((bvInsertBits 0 8 (q2.zeroExtend 64)
                                  ((q2 <<< 6#8).zeroExtend 64)).truncate 32
                                  |>.zeroExtend 64 |>.truncate 8) = q2 <<< 6#8 ||| q3
                            rw [duff_trunc8_zext64, duff_trunc8_insert8, BitVec.or_comm]
                          rw [hOut2Val]
                          generalize hOutBuf3Eq : outBuf2.take (outPos + 2) ++ [out2] ++ outBuf2.drop (outPos + 2 + 1) = outBuf3
                          have ⟨hOutBuf3Len, hTake3⟩ :
                              outBuf3.length = d.outInit.length ∧ outBuf3.take (outPos + 3) = outPfx ++ [out0] ++ [out1] ++ [out2] := by
                            rw [← hOutBuf3Eq]; exact writeSlice1_take_prefix out2 hOutBuf2Len hTake2 (by rw [← hOutBuf2Len]; exact hOut2Bnd)
                          have hRec : ∀ carry64' : BitVec 64,
                              (X86.ptsTo d.outPtr .full outBuf3 ∗ X86.ptsTo d.srcPtr .discarded d.srcBytes ∗ d.roDec8 ∗ d.exitRes) ⊢
                                wpBlockTerm d.arch .erased d.env.toV4 d.env.callCfg base64_stream_decode_plainCert.toMidFn.fn
                                  d.ab d.post d.post (fun o _ => d.runCfg.onExit o)
                                  41 [.int .w64 0#64, .int .w64 d.outPtr, .int .w64 (BitVec.ofNat 64 (rem - 4)),
                                      .int .w64 (d.ab 0 + 168#64), .int .w64 (d.srcPtr + BitVec.ofNat 64 (off + 4)),
                                      .int .w64 d.statePtr, .int .w64 d.outlenPtr, .int .w64 (d.statePtr + 9#64),
                                      .int .w64 (d.outPtr + BitVec.ofNat 64 (outPos + 3)), .int .w64 carry64'] := fun carry64' => by
                            refine ih (rem - 4) (by omega) (off + 4) (outPos + 3) 0#64 carry64'
                              (outPfx ++ [out0] ++ [out1] ++ [out2]) outBuf3
                              (by omega) (fun _ => rfl) hOutBuf3Len hTake3 (by simp [hPosLen])
                              (by rw [hDrop4Eq] at hCap; simp only [List.length_cons] at hCap; omega)
                              (fun decoded hDecEq => by
                                obtain ⟨outRest, hDecApp, hDD⟩ := hOkSpec decoded hDecEq
                                rw [hDrop4Eq] at hDD
                                dsimp only at hDD
                                obtain ⟨h1, h2, h3⟩ := Prod.mk.inj hDD |>.imp id Prod.mk.inj
                                refine ⟨(duffDecode (d.srcBytes.drop (off + 4))).2.2, ?_, Prod.ext h1 (Prod.ext h2 rfl)⟩
                                rw [hDecApp, ← h3]; simp [List.append_assoc])
                              (fun hNone => by have hErr := hErrSpec hNone; rw [hDrop4Eq] at hErr; exact hErr)
                          rw [bv64_ptr_add1, bv64_ptr_add1, bv64_ofNat_add_neg1 (by omega) (by omega),
                              show off + 3 + 1 = off + 4 by omega, show outPos + 2 + 1 = outPos + 3 by omega,
                              show rem - 3 - 1 = rem - 4 by omega]
                          split
                          · exact hRec _
                          · prog_steps_block; norm_l2
                            simp only [show (BitVec.truncate W.w32.bits 0#64 &&& 1024#32 == 0#32) = true by decide, ↓reduceIte]
                            exact hRec _
                      · -- q3 == 0xfe (with q2 < 254) -> BLK 56 -> 57 -> 61
                        rename_i hEqFe3
                        have hQ3Fe : (q3 == 254#8) = true := by
                          cases hq : (q3 == 254#8)
                          · exfalso; exact hEqFe3 ((duff_ne_fe8 q3).mpr hq)
                          · rfl
                        have hQ3NeFf : (q3 == 255#8) = false := by
                          have : q3 = 254#8 := eq_of_beq hQ3Fe; rw [this]; decide
                        prog_steps; norm_l2
                        rw [ite_eq_right fun h => absurd h (by decide)]
                        prog_steps; norm_l2
                        rw [bv64_ptr_add1, bv64_ofNat_add_neg1 (by omega) (by omega),
                            show off + 3 + 1 = off + 4 by omega, show rem - 3 - 1 = rem - 4 by omega]
                        split
                        · -- rem - 4 == 0 -> BLK 41 with rem = 0
                          rename_i hRem4Z
                          have hr4 : rem - 4 = 0 := (bv64_ofNat_eq_zero_iff (by omega)).mp hRem4Z
                          have hDrop4 : d.srcBytes.drop (off + 4) = [] := List.drop_eq_nil_iff.mpr (by omega)
                          have hDropOff : d.srcBytes.drop off = [c0, c1, c2, c3] := by
                            rw [List.drop_eq_getElem_cons hOffLt, List.drop_eq_getElem_cons hOff1Lt,
                                List.drop_eq_getElem_cons hOff2Lt, List.drop_eq_getElem_cons hOff3Lt, hDrop4]
                          rw [hr4]
                          refine ih 0 (by omega) (off + 4) (outPos + 2) _ _ (outPfx ++ [out0] ++ [out1]) outBuf2
                            (by omega) (fun h => by omega) hOutBuf2Len hTake2 (by simp [hPosLen])
                            (by rw [hDrop4, duffDecode.eq_1]; simp only [List.length_nil, Nat.add_zero]; omega)
                            (fun decoded hDecEq => by
                              obtain ⟨outRest, hDecApp, hDD⟩ := hOkSpec decoded hDecEq
                              rw [hDropOff, duffDecode.eq_5] at hDD
                              simp only [show ¬(254 ≤ (dec8BitTable c0).toNat) from hQ0Lt,
                                show ¬(254 ≤ (dec8BitTable c1).toNat) from hQ1Lt,
                                show (dec8BitTable c2 == 255#8) = false from hQ2NeFf,
                                show (dec8BitTable c2 == 254#8) = false from hQ2NeFe,
                                show (dec8BitTable c3 == 255#8) = false from hQ3NeFf,
                                show (dec8BitTable c3 == 254#8) = true from hQ3Fe,
                                ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at hDD
                              exact ⟨[], by rw [hDecApp, hDD.2.2.symm]; simp [List.append_assoc]; exact ⟨rfl, rfl⟩,
                                by rw [hDrop4, duffDecode.eq_1]⟩)
                            (fun hNone => by
                              exfalso; have hErr := hErrSpec hNone; rw [hDropOff, duffDecode.eq_5] at hErr
                              simp only [show ¬(254 ≤ (dec8BitTable c0).toNat) from hQ0Lt,
                                show ¬(254 ≤ (dec8BitTable c1).toNat) from hQ1Lt,
                                show (dec8BitTable c2 == 255#8) = false from hQ2NeFf,
                                show (dec8BitTable c2 == 254#8) = false from hQ2NeFe,
                                show (dec8BitTable c3 == 255#8) = false from hQ3NeFf,
                                show (dec8BitTable c3 == 254#8) = true from hQ3Fe,
                                ↓reduceIte, Bool.false_eq_true, List.isEmpty_nil] at hErr
                              simp at hErr)
                        · -- rem - 4 != 0 -> BLK 62 -> BLK 41 -> BLK 42 -> BLK 63 -> BLK 71
                          rename_i hRem4Nz
                          have hRemGt4 : 4 < rem := by
                            have hne : rem - 4 ≠ 0 := fun h0 => hRem4Nz ((bv64_ofNat_eq_zero_iff (by omega)).mpr h0)
                            omega
                          prog_steps_block; norm_l2
                          rw [ite_eq_right fun h => absurd h (by decide)]
                          prog_steps_block
                          refine blk71_err d _ 0#64 _ (outPos + 2) outBuf2 hOutBuf2Len ?_
                          cases hDecEq : Base64.decode d.srcBytes with
                          | none => rfl
                          | some decoded =>
                              exfalso; obtain ⟨_, _, hDD⟩ := hOkSpec decoded hDecEq
                              have hDrop : d.srcBytes.drop off = c0 :: c1 :: c2 :: c3 :: d.srcBytes.drop (off + 4) := by
                                rw [List.drop_eq_getElem_cons hOffLt, List.drop_eq_getElem_cons hOff1Lt,
                                    List.drop_eq_getElem_cons hOff2Lt, List.drop_eq_getElem_cons hOff3Lt]
                              rw [hDrop, duffDecode.eq_5] at hDD
                              have hNeEmpty : (d.srcBytes.drop (off + 4)).isEmpty = false := by
                                rw [List.drop_eq_getElem_cons (by omega : off + 4 < d.srcBytes.length)]; rfl
                              simp only [show ¬(254 ≤ (dec8BitTable c0).toNat) from hQ0Lt,
                                show ¬(254 ≤ (dec8BitTable c1).toNat) from hQ1Lt,
                                show (dec8BitTable c2 == 255#8) = false from hQ2NeFf,
                                show (dec8BitTable c2 == 254#8) = false from hQ2NeFe,
                                show (dec8BitTable c3 == 255#8) = false from hQ3NeFf,
                                show (dec8BitTable c3 == 254#8) = true from hQ3Fe,
                                hNeEmpty, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at hDD
                              exact hDD.1

private theorem blk5_funnel (d : PlainDecCtx) (off : Nat) (outPfx outBuf : List (BitVec 8))
    (hOffLe : off ≤ d.srcBytes.length)
    (hPfx : decodeValidQuads (d.srcBytes.take off) = some outPfx)
    (hOutBufLen : outBuf.length = d.outInit.length)
    (hTake : outBuf.take outPfx.length = outPfx) :
    (X86.ptsTo d.outPtr .full outBuf ∗ X86.ptsTo d.srcPtr .discarded d.srcBytes ∗ d.roDec32 ∗ d.roDec8 ∗ d.exitRes) ⊢
      wpBlockTerm d.arch .erased d.env.toV4 d.env.callCfg base64_stream_decode_plainCert.toMidFn.fn
        d.ab d.post d.post (fun o _ => d.runCfg.onExit o)
        5 [.int .w64 0#64, .int .w64 d.outPtr, .int .w64 (BitVec.ofNat 64 d.srcBytes.length),
           .int .w64 (d.srcPtr + BitVec.ofNat 64 off), .int .w64 (d.ab 0 + 168#64),
           .int .w64 d.srcPtr, .int .w64 d.statePtr, .int .w64 d.outlenPtr,
           .int .w64 (d.statePtr + 9#64), .int .w64 (d.outPtr + BitVec.ofNat 64 outPfx.length),
           .int .w64 0#64] := by
  refine X86.Entails.trans (X86.Entails.of_eq (by sep_perm : _ =
    (X86.ptsTo d.outPtr .full outBuf ∗ X86.ptsTo d.srcPtr .discarded d.srcBytes ∗ d.roDec8 ∗ d.exitRes) ∗ d.roDec32)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  have hSrcLt := d.hSrcLen
  have hRemEq : (BitVec.ofNat 64 d.srcBytes.length + d.srcPtr) - (d.srcPtr + BitVec.ofNat 64 off) =
      BitVec.ofNat 64 (d.srcBytes.length - off) := by
    have h1 : (BitVec.ofNat 64 d.srcBytes.length + d.srcPtr) - (d.srcPtr + BitVec.ofNat 64 off) =
        BitVec.ofNat 64 d.srcBytes.length - BitVec.ofNat 64 off := by bv_omega
    rw [h1]
    have h2 : BitVec.ofNat 64 d.srcBytes.length =
        BitVec.ofNat 64 (d.srcBytes.length - off) + BitVec.ofNat 64 off := by
      rw [← BitVec.ofNat_add, Nat.sub_add_cancel hOffLe]
    rw [h2]; bv_omega
  prog_steps_block; norm_l2
  rw [hRemEq]
  obtain ⟨hCap, hOkSpec, hErrSpec⟩ := decode_pfx_duffDecode_tail hOffLe hPfx
  rw [← d.hOutLen] at hCap
  exact blk41_duffLoop d (d.srcBytes.length - off) off outPfx.length 0#64 0#64 outPfx outBuf
    (by omega) (fun _ => rfl) hOutBufLen hTake rfl hCap hOkSpec hErrSpec

private theorem pull_roDec32_d1 (d : PlainDecCtx) (outBuf : List (BitVec 8)) :
    (X86.ptsTo d.outPtr .full outBuf ∗ X86.ptsTo d.srcPtr .discarded d.srcBytes ∗ d.roDec32 ∗ d.roDec8 ∗ d.exitRes) =
    (X86.ptsTo (d.pl.atomAddr base64_table_dec_32bit_d1Atom.id) .discarded base64_table_dec_32bit_d1Atom.bytes ∗
     (X86.ptsTo d.outPtr .full outBuf ∗ X86.ptsTo d.srcPtr .discarded d.srcBytes ∗
      X86.ptsTo (d.pl.atomAddr base64_table_dec_32bit_d0Atom.id) .discarded base64_table_dec_32bit_d0Atom.bytes ∗
      X86.ptsTo (d.pl.atomAddr base64_table_dec_32bit_d2Atom.id) .discarded base64_table_dec_32bit_d2Atom.bytes ∗
      X86.ptsTo (d.pl.atomAddr base64_table_dec_32bit_d3Atom.id) .discarded base64_table_dec_32bit_d3Atom.bytes ∗
      d.roDec8 ∗ d.exitRes)) := by
  dsimp only [PlainDecCtx.roDec32]; sep_perm

private theorem pull_roDec32_d0 (d : PlainDecCtx) (outBuf : List (BitVec 8)) :
    (X86.ptsTo d.outPtr .full outBuf ∗ X86.ptsTo d.srcPtr .discarded d.srcBytes ∗ d.roDec32 ∗ d.roDec8 ∗ d.exitRes) =
    (X86.ptsTo (d.pl.atomAddr base64_table_dec_32bit_d0Atom.id) .discarded base64_table_dec_32bit_d0Atom.bytes ∗
     (X86.ptsTo d.outPtr .full outBuf ∗ X86.ptsTo d.srcPtr .discarded d.srcBytes ∗
      X86.ptsTo (d.pl.atomAddr base64_table_dec_32bit_d1Atom.id) .discarded base64_table_dec_32bit_d1Atom.bytes ∗
      X86.ptsTo (d.pl.atomAddr base64_table_dec_32bit_d2Atom.id) .discarded base64_table_dec_32bit_d2Atom.bytes ∗
      X86.ptsTo (d.pl.atomAddr base64_table_dec_32bit_d3Atom.id) .discarded base64_table_dec_32bit_d3Atom.bytes ∗
      d.roDec8 ∗ d.exitRes)) := by
  dsimp only [PlainDecCtx.roDec32]; sep_perm

private theorem pull_roDec32_d2 (d : PlainDecCtx) (outBuf : List (BitVec 8)) :
    (X86.ptsTo d.outPtr .full outBuf ∗ X86.ptsTo d.srcPtr .discarded d.srcBytes ∗ d.roDec32 ∗ d.roDec8 ∗ d.exitRes) =
    (X86.ptsTo (d.pl.atomAddr base64_table_dec_32bit_d2Atom.id) .discarded base64_table_dec_32bit_d2Atom.bytes ∗
     (X86.ptsTo d.outPtr .full outBuf ∗ X86.ptsTo d.srcPtr .discarded d.srcBytes ∗
      X86.ptsTo (d.pl.atomAddr base64_table_dec_32bit_d1Atom.id) .discarded base64_table_dec_32bit_d1Atom.bytes ∗
      X86.ptsTo (d.pl.atomAddr base64_table_dec_32bit_d0Atom.id) .discarded base64_table_dec_32bit_d0Atom.bytes ∗
      X86.ptsTo (d.pl.atomAddr base64_table_dec_32bit_d3Atom.id) .discarded base64_table_dec_32bit_d3Atom.bytes ∗
      d.roDec8 ∗ d.exitRes)) := by
  dsimp only [PlainDecCtx.roDec32]; sep_perm

private theorem pull_roDec32_d3 (d : PlainDecCtx) (outBuf : List (BitVec 8)) :
    (X86.ptsTo d.outPtr .full outBuf ∗ X86.ptsTo d.srcPtr .discarded d.srcBytes ∗ d.roDec32 ∗ d.roDec8 ∗ d.exitRes) =
    (X86.ptsTo (d.pl.atomAddr base64_table_dec_32bit_d3Atom.id) .discarded base64_table_dec_32bit_d3Atom.bytes ∗
     (X86.ptsTo d.outPtr .full outBuf ∗ X86.ptsTo d.srcPtr .discarded d.srcBytes ∗
      X86.ptsTo (d.pl.atomAddr base64_table_dec_32bit_d1Atom.id) .discarded base64_table_dec_32bit_d1Atom.bytes ∗
      X86.ptsTo (d.pl.atomAddr base64_table_dec_32bit_d0Atom.id) .discarded base64_table_dec_32bit_d0Atom.bytes ∗
      X86.ptsTo (d.pl.atomAddr base64_table_dec_32bit_d2Atom.id) .discarded base64_table_dec_32bit_d2Atom.bytes ∗
      d.roDec8 ∗ d.exitRes)) := by
  dsimp only [PlainDecCtx.roDec32]; sep_perm

local macro "step_dec32_quad_after_load" "(" d:ident "," outBuf:term "," qOff:term "," wName:ident ")" : tactic =>
  `(tactic| (
    refine wpOps_load_slice_u32_pulled_erased (A := PlainDecCtx.arch $d)
      (hPull := pull_roDec32_d1 $d $outBuf)
      (off := 4 * ((PlainDecCtx.srcBytes $d)[$qOff + 1]'(by omega)).toNat)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            decodeLE_w8_take1_drop (by omega : $qOff + 1 < (PlainDecCtx.srcBytes $d).length),
            evalCorePureOp, evalBinOp, Val.asInt, Val.as64, ↓reduceDIte, W.bits,
            show (2#64).toNat % 64 = 2 by decide,
            PlainDecCtx.symAddr_eq, plainDecodeSymAddr, bv64_shl2_zext8, bv64_shl2_nat_zext8]; rw [BitVec.add_comm])
      (by rw [base64_table_dec_32bit_d1Atom_bytes_length]; simp only [MemW.bytes]; have := ((PlainDecCtx.srcBytes $d)[$qOff + 1]'(by omega)).isLt; omega) ?_
    change _ ⊢ _
    rw [base64_table_dec_32bit_d1_word32]
    prog_steps
    refine wpOps_load_slice_u32_pulled_erased (A := PlainDecCtx.arch $d)
      (hPull := pull_roDec32_d0 $d $outBuf)
      (off := 4 * ((PlainDecCtx.srcBytes $d)[$qOff]'(by omega)).toNat)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            decodeLE_w8_take1_drop (by omega : $qOff < (PlainDecCtx.srcBytes $d).length),
            evalCorePureOp, evalBinOp, Val.asInt, Val.as64, ↓reduceDIte, W.bits,
            show (2#64).toNat % 64 = 2 by decide,
            PlainDecCtx.symAddr_eq, plainDecodeSymAddr, bv64_shl2_zext8, bv64_shl2_nat_zext8]; rw [BitVec.add_comm])
      (by rw [base64_table_dec_32bit_d0Atom_bytes_length]; simp only [MemW.bytes]; have := ((PlainDecCtx.srcBytes $d)[$qOff]'(by omega)).isLt; omega) ?_
    change _ ⊢ _
    rw [base64_table_dec_32bit_d0_word32]
    prog_steps
    refine wpOps_load_slice_u32_pulled_erased (A := PlainDecCtx.arch $d)
      (hPull := pull_roDec32_d2 $d $outBuf)
      (off := 4 * ((PlainDecCtx.srcBytes $d)[$qOff + 2]'(by omega)).toNat)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            decodeLE_w8_take1_drop (by omega : $qOff + 2 < (PlainDecCtx.srcBytes $d).length),
            evalCorePureOp, evalBinOp, Val.asInt, Val.as64, ↓reduceDIte, W.bits,
            show (2#64).toNat % 64 = 2 by decide,
            PlainDecCtx.symAddr_eq, plainDecodeSymAddr, bv64_shl2_zext8, bv64_shl2_nat_zext8]; rw [BitVec.add_comm])
      (by rw [base64_table_dec_32bit_d2Atom_bytes_length]; simp only [MemW.bytes]; have := ((PlainDecCtx.srcBytes $d)[$qOff + 2]'(by omega)).isLt; omega) ?_
    change _ ⊢ _
    rw [base64_table_dec_32bit_d2_word32]
    prog_steps
    refine wpOps_load_slice_u32_pulled_erased (A := PlainDecCtx.arch $d)
      (hPull := pull_roDec32_d3 $d $outBuf)
      (off := 4 * ((PlainDecCtx.srcBytes $d)[$qOff + 3]'(by omega)).toNat)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            decodeLE_w8_take1_drop (by omega : $qOff + 3 < (PlainDecCtx.srcBytes $d).length),
            evalCorePureOp, evalBinOp, Val.asInt, Val.as64, ↓reduceDIte, W.bits,
            show (2#64).toNat % 64 = 2 by decide,
            PlainDecCtx.symAddr_eq, plainDecodeSymAddr, bv64_shl2_zext8, bv64_shl2_nat_zext8]; rw [BitVec.add_comm])
      (by rw [base64_table_dec_32bit_d3Atom_bytes_length]; simp only [MemW.bytes]; have := ((PlainDecCtx.srcBytes $d)[$qOff + 3]'(by omega)).isLt; omega) ?_
    change _ ⊢ _
    rw [base64_table_dec_32bit_d3_word32]
    prog_steps; (try norm_l2)
    rw [dec32Quad_d1_d0_eq]
    let $wName : BitVec 32 := dec32Quad ((PlainDecCtx.srcBytes $d)[$qOff]'(by omega))
      ((PlainDecCtx.srcBytes $d)[$qOff + 1]'(by omega))
      ((PlainDecCtx.srcBytes $d)[$qOff + 2]'(by omega))
      ((PlainDecCtx.srcBytes $d)[$qOff + 3]'(by omega))
  ))

local macro "step_dec32_quad" "(" d:ident "," outBuf:term "," qOff:term "," wName:ident ")" : tactic =>
  `(tactic| (prog_steps; step_dec32_quad_after_load ($d, $outBuf, $qOff, $wName)))

/-- Step quad `j` (`j ≥ 1`, at offset `off + 4*j` and output offset `outPos0 + 3*j`), assuming
    the previous quad's store + current quad's `c0, c1` loads already happened (via `prog_steps`).
    Discharges the invalid branch (`BLK 33+j -> BLK 5`) and steps the valid branch's store into
    `outBufNext` + loads of quad `j+1` (or next block ops). -/
local macro "step_dec32_chain" "(" d:ident "," off0:term "," outPos0:term "," j:term ","
    outPfxPrev:ident "," outBufPrev:ident "," hPfxPrev:ident "," hBufLenPrev:ident "," hTakePrev:ident ","
    wName:ident "," outPfxNext:ident "," outBufNext:ident "," hPfxNext:ident "," hLenNext:ident "," hBufLenNext:ident "," hTakeNext:ident ")" : tactic =>
  `(tactic| (
    step_dec32_quad_after_load ($d, $outBufPrev, $off0 + 4 * $j, $wName)
    split
    · prog_steps_block; (try norm_l2)
      rw [bv64_ptr_add, bv64_ptr_add, show $outPos0 + 3 * $j = ($outPfxPrev).length by omega]
      exact blk5_funnel $d ($off0 + 4 * $j) $outPfxPrev $outBufPrev (by omega) $hPfxPrev $hBufLenPrev $hTakePrev
    rename_i hValid
    have hMsb : ($wName).msb = false := by
      cases hm : ($wName).msb
      · rfl
      · exfalso; exact hValid ((bv32_slt_zero_iff $wName).mpr hm)
    have ⟨$hPfxNext, hLenStep, hBndStep, hBLStep, hBTStep⟩ :=
      dec32_quad_valid_step (by omega) $hPfxPrev (($hBufLenPrev).trans (PlainDecCtx.hOutLen $d)) $hTakePrev hMsb
    have hBndProg : $outPos0 + 3 * $j + 4 ≤ ($outBufPrev).length := by omega
    prog_steps
    generalize hBufEq : ($outBufPrev).take ($outPos0 + 3 * $j) ++ AsmCore.leBytes32 $wName ++
        ($outBufPrev).drop ($outPos0 + 3 * $j + 4) = $outBufNext
    obtain ⟨$outPfxNext, hPfxEq⟩ : ∃ xs, $outPfxPrev ++ (AsmCore.leBytes32 $wName).take 3 = xs := ⟨_, rfl⟩
    rw [hPfxEq] at $hPfxNext hLenStep hBTStep
    have $hLenNext : ($outPfxNext).length = $outPos0 + 3 * ($j + 1) := hLenStep.trans (by omega)
    have $hBufLenNext : ($outBufNext).length = (PlainDecCtx.outInit $d).length := by
      rw [← hBufEq, show $outPos0 + 3 * $j = ($outPfxPrev).length by omega]
      exact hBLStep.trans (PlainDecCtx.hOutLen $d).symm
    have $hTakeNext : ($outBufNext).take ($outPfxNext).length = $outPfxNext := by
      rw [← hBufEq, show $outPos0 + 3 * $j = ($outPfxPrev).length by omega]
      exact hBTStep
    clear hLenStep hBndStep hBLStep hBTStep hBufEq hPfxEq hMsb hBndProg hValid
  ))

private theorem blk31_rem4 (d : PlainDecCtx) (off : Nat) (outPfx outBuf : List (BitVec 8))
    (hOff : off + (d.srcBytes.length - 4) % 8 + 4 = d.srcBytes.length)
    (hPfx : decodeValidQuads (d.srcBytes.take off) = some outPfx)
    (hOutBufLen : outBuf.length = d.outInit.length)
    (hTake : outBuf.take outPfx.length = outPfx) :
    (X86.ptsTo d.outPtr .full outBuf ∗ X86.ptsTo d.srcPtr .discarded d.srcBytes ∗ d.roDec32 ∗ d.roDec8 ∗ d.exitRes) ⊢
      wpBlockTerm d.arch .erased d.env.toV4 d.env.callCfg base64_stream_decode_plainCert.toMidFn.fn
        d.ab d.post d.post (fun o _ => d.runCfg.onExit o)
        31 [.int .w64 0#64, .int .w64 d.outPtr, .int .w64 (BitVec.ofNat 64 d.srcBytes.length),
            .int .w64 (d.srcPtr + BitVec.ofNat 64 off), .int .w64 (d.ab 0 + 168#64),
            .int .w64 d.srcPtr, .int .w64 d.statePtr, .int .w64 d.outlenPtr,
            .int .w64 (d.statePtr + 9#64), .int .w64 (d.outPtr + BitVec.ofNat 64 outPfx.length),
            .int .w64 0#64, .int .w64 (BitVec.ofNat 64 (d.srcBytes.length - 4))] := by
  prog_steps; (try norm_l2); split
  · exact blk5_funnel d off outPfx outBuf (by omega) hPfx hOutBufLen hTake
  · rename_i hBit4
    have hRem4 : 4 ≤ (d.srcBytes.length - 4) % 8 := by
      have hlt : ¬((d.srcBytes.length - 4) % 8 < 4) := fun h => hBit4 ((bv8_test_4_iff _).mpr h)
      omega
    have h8 : off + 8 ≤ d.srcBytes.length := by omega
    step_dec32_quad (d, outBuf, off, w0)
    split
    · exact blk5_funnel d off outPfx outBuf (by omega) hPfx hOutBufLen hTake
    · rename_i hValid0
      have hMsb0 : w0.msb = false := by
        cases hm : w0.msb
        · rfl
        · exfalso; exact hValid0 ((bv32_slt_zero_iff w0).mpr hm)
      have ⟨hPfx1, hLen1, hBnd1, hBL1, hBT1⟩ :=
        dec32_quad_valid_step h8 hPfx (hOutBufLen.trans d.hOutLen) hTake hMsb0
      prog_steps_block; prog_steps_block; (try norm_l2)
      rw [bv64_ptr_add, bv64_ptr_add, ← hLen1]
      exact blk5_funnel d (off + 4) (outPfx ++ (AsmCore.leBytes32 w0).take 3) _
        (by omega) hPfx1 (hBL1.trans d.hOutLen.symm) hBT1

private theorem blk23_rem8 (d : PlainDecCtx) (off : Nat) (outPfx outBuf : List (BitVec 8))
    (hOff : off + (d.srcBytes.length - 4) % 16 + 4 = d.srcBytes.length)
    (hRem8 : 8 ≤ (d.srcBytes.length - 4) % 16)
    (hPfx : decodeValidQuads (d.srcBytes.take off) = some outPfx)
    (hOutBufLen : outBuf.length = d.outInit.length)
    (hTake : outBuf.take outPfx.length = outPfx) :
    (X86.ptsTo d.outPtr .full outBuf ∗ X86.ptsTo d.srcPtr .discarded d.srcBytes ∗ d.roDec32 ∗ d.roDec8 ∗ d.exitRes) ⊢
      wpBlockTerm d.arch .erased d.env.toV4 d.env.callCfg base64_stream_decode_plainCert.toMidFn.fn
        d.ab d.post d.post (fun o _ => d.runCfg.onExit o)
        23 [.int .w64 0#64, .int .w64 d.outPtr, .int .w64 (BitVec.ofNat 64 d.srcBytes.length),
            .int .w64 (d.srcPtr + BitVec.ofNat 64 off), .int .w64 (d.ab 0 + 168#64),
            .int .w64 d.srcPtr, .int .w64 d.statePtr, .int .w64 d.outlenPtr,
            .int .w64 (d.statePtr + 9#64), .int .w64 (d.outPtr + BitVec.ofNat 64 outPfx.length),
            .int .w64 0#64, .int .w64 (BitVec.ofNat 64 (d.srcBytes.length - 4))] := by
  have h12 : off + 12 ≤ d.srcBytes.length := by omega
  step_dec32_quad (d, outBuf, off, w0)
  split
  · exact blk5_funnel d off outPfx outBuf (by omega) hPfx hOutBufLen hTake
  · rename_i hValid0
    have hMsb0 : w0.msb = false := by
      cases hm : w0.msb
      · rfl
      · exfalso; exact hValid0 ((bv32_slt_zero_iff w0).mpr hm)
    have ⟨hPfx1, hLen1, hBnd1, hBL1, hBT1⟩ :=
      dec32_quad_valid_step (by omega) hPfx (hOutBufLen.trans d.hOutLen) hTake hMsb0
    let outPfx1 := outPfx ++ (AsmCore.leBytes32 w0).take 3
    have hLen1' : outPfx1.length = outPfx.length + 3 := hLen1
    prog_steps
    generalize hOutBuf1Eq : outBuf.take outPfx.length ++ AsmCore.leBytes32 w0 ++ outBuf.drop (outPfx.length + 4) = outBuf1
    have hOutBuf1Len : outBuf1.length = d.outInit.length := by rw [← hOutBuf1Eq]; exact hBL1.trans d.hOutLen.symm
    have hTake1 : outBuf1.take outPfx1.length = outPfx1 := by rw [← hOutBuf1Eq]; exact hBT1
    step_dec32_quad_after_load (d, outBuf1, off + 4, w1)
    split
    · prog_steps_block; (try norm_l2)
      rw [bv64_ptr_add, bv64_ptr_add, ← hLen1']
      exact blk5_funnel d (off + 4) outPfx1 outBuf1 (by omega) hPfx1 hOutBuf1Len hTake1
    · rename_i hValid1
      have hMsb1 : w1.msb = false := by
        cases hm : w1.msb
        · rfl
        · exfalso; exact hValid1 ((bv32_slt_zero_iff w1).mpr hm)
      have ⟨hPfx2, hLen2, hBnd2, hBL2, hBT2⟩ :=
        dec32_quad_valid_step (by omega) hPfx1 (hOutBuf1Len.trans d.hOutLen) hTake1 hMsb1
      let outPfx2 := outPfx1 ++ (AsmCore.leBytes32 w1).take 3
      have hLen2' : outPfx2.length = outPfx.length + 6 := hLen2.trans (by omega)
      have hBnd2' : outPfx.length + 3 + 4 ≤ outBuf1.length := by omega
      prog_steps_block; (try norm_l2)
      rw [bv64_ptr_add, bv64_ptr_add, ← hLen2']
      exact blk31_rem4 d (off + 8) outPfx2 _
        (by omega) hPfx2 (by simpa only [← hLen1'] using hBL2.trans d.hOutLen.symm)
        (by simpa only [← hLen1'] using hBT2)

private theorem blk21_rem16 (d : PlainDecCtx) (off : Nat) (outPfx outBuf : List (BitVec 8))
    (hOff : off + (d.srcBytes.length - 4) % 32 + 4 = d.srcBytes.length)
    (hPfx : decodeValidQuads (d.srcBytes.take off) = some outPfx)
    (hOutBufLen : outBuf.length = d.outInit.length)
    (hTake : outBuf.take outPfx.length = outPfx) :
    (X86.ptsTo d.outPtr .full outBuf ∗ X86.ptsTo d.srcPtr .discarded d.srcBytes ∗ d.roDec32 ∗ d.roDec8 ∗ d.exitRes) ⊢
      wpBlockTerm d.arch .erased d.env.toV4 d.env.callCfg base64_stream_decode_plainCert.toMidFn.fn
        d.ab d.post d.post (fun o _ => d.runCfg.onExit o)
        21 [.int .w64 0#64, .int .w64 d.outPtr, .int .w64 (BitVec.ofNat 64 d.srcBytes.length),
            .int .w64 (d.srcPtr + BitVec.ofNat 64 off), .int .w64 (d.ab 0 + 168#64),
            .int .w64 d.srcPtr, .int .w64 d.statePtr, .int .w64 d.outlenPtr,
            .int .w64 (d.statePtr + 9#64), .int .w64 (d.outPtr + BitVec.ofNat 64 outPfx.length),
            .int .w64 0#64, .int .w64 (BitVec.ofNat 64 (d.srcBytes.length - 4))] := by
  prog_steps; (try norm_l2); split
  · -- r14b & 0x10 != 0 -> BLK 26..30 (4 quads)
    rename_i hBit16
    have hRem16 : 16 ≤ (d.srcBytes.length - 4) % 32 := (bv8_test_16_ne_iff _).mp hBit16
    have h20 : off + 20 ≤ d.srcBytes.length := by omega
    step_dec32_quad (d, outBuf, off, w0)
    split
    · exact blk5_funnel d off outPfx outBuf (by omega) hPfx hOutBufLen hTake
    · rename_i hValid0
      have hMsb0 : w0.msb = false := by
        cases hm : w0.msb
        · rfl
        · exfalso; exact hValid0 ((bv32_slt_zero_iff w0).mpr hm)
      have ⟨hPfx1, hLen1, hBnd1, hBL1, hBT1⟩ :=
        dec32_quad_valid_step (by omega) hPfx (hOutBufLen.trans d.hOutLen) hTake hMsb0
      let outPfx1 := outPfx ++ (AsmCore.leBytes32 w0).take 3
      have hLen1' : outPfx1.length = outPfx.length + 3 := hLen1
      prog_steps
      generalize hOutBuf1Eq : outBuf.take outPfx.length ++ AsmCore.leBytes32 w0 ++ outBuf.drop (outPfx.length + 4) = outBuf1
      have hOutBuf1Len : outBuf1.length = d.outInit.length := by rw [← hOutBuf1Eq]; exact hBL1.trans d.hOutLen.symm
      have hTake1 : outBuf1.take outPfx1.length = outPfx1 := by rw [← hOutBuf1Eq]; exact hBT1
      step_dec32_chain (d, off, outPfx.length, 1, outPfx1, outBuf1, hPfx1, hOutBuf1Len, hTake1,
        w1, outPfx2, outBuf2, hPfx2, hLen2', hOutBuf2Len, hTake2)
      step_dec32_chain (d, off, outPfx.length, 2, outPfx2, outBuf2, hPfx2, hOutBuf2Len, hTake2,
        w2, outPfx3, outBuf3, hPfx3, hLen3', hOutBuf3Len, hTake3)
      step_dec32_quad_after_load (d, outBuf3, off + 12, w3)
      split
      · prog_steps_block; (try norm_l2)
        rw [bv64_ptr_add, bv64_ptr_add, show outPfx.length + 9 = outPfx3.length by omega]
        exact blk5_funnel d (off + 12) outPfx3 outBuf3 (by omega) hPfx3 hOutBuf3Len hTake3
      · rename_i hValid3
        have hMsb3 : w3.msb = false := by
          cases hm : w3.msb
          · rfl
          · exfalso; exact hValid3 ((bv32_slt_zero_iff w3).mpr hm)
        have ⟨hPfx4, hLen4, hBnd4, hBL4, hBT4⟩ :=
          dec32_quad_valid_step (by omega) hPfx3 (hOutBuf3Len.trans d.hOutLen) hTake3 hMsb3
        let outPfx4 := outPfx3 ++ (AsmCore.leBytes32 w3).take 3
        have hLen4' : outPfx4.length = outPfx.length + 12 := hLen4.trans (by omega)
        have hBnd4' : outPfx.length + 9 + 4 ≤ outBuf3.length := by omega
        prog_steps; (try norm_l2)
        generalize hOutBuf4Eq : outBuf3.take (outPfx.length + 9) ++ AsmCore.leBytes32 w3 ++
            outBuf3.drop (outPfx.length + 9 + 4) = outBuf4
        have hOutBuf4Len : outBuf4.length = d.outInit.length := by
          rw [← hOutBuf4Eq, show outPfx.length + 9 = outPfx3.length by omega]
          exact hBL4.trans d.hOutLen.symm
        have hTake4 : outBuf4.take outPfx4.length = outPfx4 := by
          rw [← hOutBuf4Eq, show outPfx.length + 9 = outPfx3.length by omega]
          exact hBT4
        rw [bv64_ptr_add, bv64_ptr_add, ← hLen4']
        split
        · rename_i hBit8
          have hRem8 : 8 ≤ (d.srcBytes.length - 4) % 16 := (bv8_test_8_ne_iff _).mp hBit8
          exact blk23_rem8 d (off + 16) outPfx4 outBuf4 (by omega) hRem8 hPfx4 hOutBuf4Len hTake4
        · rename_i hNo8
          have hLt8 : (d.srcBytes.length - 4) % 16 < 8 := by
            cases Nat.lt_or_ge ((d.srcBytes.length - 4) % 16) 8 with
            | inl h => exact h
            | inr h => exact absurd ((bv8_test_8_ne_iff _).mpr h) hNo8
          exact blk31_rem4 d (off + 16) outPfx4 outBuf4 (by omega) hPfx4 hOutBuf4Len hTake4
  · -- r14b & 0x10 == 0 -> BLK 22
    rename_i hNo16
    have hLt16 : (d.srcBytes.length - 4) % 32 < 16 := by
      cases Nat.lt_or_ge ((d.srcBytes.length - 4) % 32) 16 with
      | inl h => exact h
      | inr h => exact absurd ((bv8_test_16_ne_iff _).mpr h) hNo16
    prog_steps; (try norm_l2); split
    · rename_i hZero8
      have hLt8 : (d.srcBytes.length - 4) % 16 < 8 := (bv8_test_8_iff _).mp hZero8
      exact blk31_rem4 d off outPfx outBuf (by omega) hPfx hOutBufLen hTake
    · rename_i hNz8
      have hRem8 : 8 ≤ (d.srcBytes.length - 4) % 16 := by
        have : ¬((d.srcBytes.length - 4) % 16 < 8) := fun h => hNz8 ((bv8_test_8_iff _).mpr h)
        omega
      exact blk23_rem8 d off outPfx outBuf (by omega) hRem8 hPfx hOutBufLen hTake

private theorem blk16_quads4_7 (d : PlainDecCtx) (k off outPos0 : Nat)
    (outPfx3 outBuf3 : List (BitVec 8))
    (hOff : off + 32 * (k + 1) + (d.srcBytes.length - 4) % 32 + 4 = d.srcBytes.length)
    (hPfx3 : decodeValidQuads (d.srcBytes.take (off + 12)) = some outPfx3)
    (hLen3 : outPfx3.length = outPos0 + 9)
    (hOutBuf3Len : outBuf3.length = d.outInit.length)
    (hTake3 : outBuf3.take outPfx3.length = outPfx3)
    (hMsb3 : (dec32Quad (d.srcBytes[off + 12]'(by omega)) (d.srcBytes[off + 13]'(by omega))
      (d.srcBytes[off + 14]'(by omega)) (d.srcBytes[off + 15]'(by omega))).msb = false)
    (hCont : ∀ (outPfx8 outBuf8 : List (BitVec 8)),
      decodeValidQuads (d.srcBytes.take (off + 32)) = some outPfx8 →
      outPfx8.length = outPos0 + 24 →
      outBuf8.length = d.outInit.length →
      outBuf8.take outPfx8.length = outPfx8 →
      (X86.ptsTo d.outPtr .full outBuf8 ∗ X86.ptsTo d.srcPtr .discarded d.srcBytes ∗ d.roDec32 ∗ d.roDec8 ∗ d.exitRes) ⊢
        if k = 0 then
          wpBlockTerm d.arch .erased d.env.toV4 d.env.callCfg base64_stream_decode_plainCert.toMidFn.fn
            d.ab d.post d.post (fun o _ => d.runCfg.onExit o)
            21 [.int .w64 0#64, .int .w64 d.outPtr, .int .w64 (BitVec.ofNat 64 d.srcBytes.length),
                .int .w64 (d.srcPtr + BitVec.ofNat 64 (off + 32)), .int .w64 (d.ab 0 + 168#64),
                .int .w64 d.srcPtr, .int .w64 d.statePtr, .int .w64 d.outlenPtr,
                .int .w64 (d.statePtr + 9#64), .int .w64 (d.outPtr + BitVec.ofNat 64 outPfx8.length),
                .int .w64 0#64, .int .w64 (BitVec.ofNat 64 (d.srcBytes.length - 4))]
        else
          wpBlockTerm d.arch .erased d.env.toV4 d.env.callCfg base64_stream_decode_plainCert.toMidFn.fn
            d.ab d.post d.post (fun o _ => d.runCfg.onExit o)
            12 [.int .w64 0#64, .int .w64 d.outPtr, .int .w64 (BitVec.ofNat 64 d.srcBytes.length),
                .int .w64 (d.srcPtr + BitVec.ofNat 64 (off + 32)), .int .w64 (d.ab 0 + 168#64),
                .int .w64 d.srcPtr, .int .w64 d.statePtr, .int .w64 d.outlenPtr,
                .int .w64 (d.statePtr + 9#64), .int .w64 (d.outPtr + BitVec.ofNat 64 outPfx8.length),
                .int .w64 0#64, .int .w64 (BitVec.ofNat 64 (d.srcBytes.length - 4)),
                .int .w64 (BitVec.ofNat 64 k)]) :
    let w3 := dec32Quad (d.srcBytes[off + 12]'(by omega)) (d.srcBytes[off + 13]'(by omega))
      (d.srcBytes[off + 14]'(by omega)) (d.srcBytes[off + 15]'(by omega))
    (X86.ptsTo d.outPtr .full outBuf3 ∗ X86.ptsTo d.srcPtr .discarded d.srcBytes ∗ d.roDec32 ∗ d.roDec8 ∗ d.exitRes) ⊢
      wpBlockTerm d.arch .erased d.env.toV4 d.env.callCfg base64_stream_decode_plainCert.toMidFn.fn
        d.ab d.post d.post (fun o _ => d.runCfg.onExit o)
        16 [.int .w64 0#64, .int .w64 d.outPtr, .int .w64 (BitVec.ofNat 64 d.srcBytes.length),
            .int .w64 (d.srcPtr + BitVec.ofNat 64 off), .int .w64 (d.ab 0 + 168#64),
            .int .w64 d.srcPtr, .int .w64 d.statePtr, .int .w64 d.outlenPtr,
            .int .w64 (d.statePtr + 9#64), .int .w64 (d.outPtr + BitVec.ofNat 64 outPos0),
            .int .w64 0#64, .int .w64 (w3.zeroExtend 64),
            .int .w64 (BitVec.ofNat 64 (d.srcBytes.length - 4)),
            .int .w64 (BitVec.ofNat 64 (k + 1))] := by
  intro w3
  have hSrcLt := d.hSrcLen
  have ⟨hPfx4, hLen4, hBnd4, hBL4, hBT4⟩ :=
    dec32_quad_valid_step (by omega) hPfx3 (hOutBuf3Len.trans d.hOutLen) hTake3 hMsb3
  have hBnd4' : outPos0 + 9 + 4 ≤ outBuf3.length := by omega
  prog_steps
  generalize hOutBuf4Eq : outBuf3.take (outPos0 + 9) ++ AsmCore.leBytes32 w3 ++ outBuf3.drop (outPos0 + 9 + 4) = outBuf4
  obtain ⟨outPfx4, hPfx4Eq⟩ : ∃ xs, outPfx3 ++ (AsmCore.leBytes32 w3).take 3 = xs := ⟨_, rfl⟩
  rw [hPfx4Eq] at hPfx4 hLen4 hBT4
  have hLen4' : outPfx4.length = outPos0 + 12 := hLen4.trans (by omega)
  have hOutBuf4Len : outBuf4.length = d.outInit.length := by
    rw [← hOutBuf4Eq, show outPos0 + 9 = outPfx3.length by omega]; exact hBL4.trans d.hOutLen.symm
  have hTake4 : outBuf4.take outPfx4.length = outPfx4 := by
    rw [← hOutBuf4Eq, show outPos0 + 9 = outPfx3.length by omega]; exact hBT4
  clear hLen4 hBnd4 hBL4 hBT4 hOutBuf4Eq hPfx4Eq hBnd4'
  step_dec32_chain (d, off, outPos0, 4, outPfx4, outBuf4, hPfx4, hOutBuf4Len, hTake4,
    w4, outPfx5, outBuf5, hPfx5, hLen5', hOutBuf5Len, hTake5)
  step_dec32_chain (d, off, outPos0, 5, outPfx5, outBuf5, hPfx5, hOutBuf5Len, hTake5,
    w5, outPfx6, outBuf6, hPfx6, hLen6', hOutBuf6Len, hTake6)
  step_dec32_chain (d, off, outPos0, 6, outPfx6, outBuf6, hPfx6, hOutBuf6Len, hTake6,
    w6, outPfx7, outBuf7, hPfx7, hLen7', hOutBuf7Len, hTake7)
  step_dec32_quad_after_load (d, outBuf7, off + 28, w7)
  split
  · prog_steps_block; (try norm_l2)
    rw [bv64_ptr_add, bv64_ptr_add, show outPos0 + 21 = outPfx7.length by omega]
    exact blk5_funnel d (off + 28) outPfx7 outBuf7 (by omega) hPfx7 hOutBuf7Len hTake7
  · rename_i hValid7
    have hMsb7 : w7.msb = false := by
      cases hm : w7.msb
      · rfl
      · exfalso; exact hValid7 ((bv32_slt_zero_iff w7).mpr hm)
    have ⟨hPfx8, hLen8, hBnd8, hBL8, hBT8⟩ :=
      dec32_quad_valid_step (by omega) hPfx7 (hOutBuf7Len.trans d.hOutLen) hTake7 hMsb7
    have hBnd8' : outPos0 + 21 + 4 ≤ outBuf7.length := by omega
    prog_steps; (try norm_l2)
    generalize hOutBuf8Eq : outBuf7.take (outPos0 + 21) ++ AsmCore.leBytes32 w7 ++ outBuf7.drop (outPos0 + 21 + 4) = outBuf8
    obtain ⟨outPfx8, hPfx8Eq⟩ : ∃ xs, outPfx7 ++ (AsmCore.leBytes32 w7).take 3 = xs := ⟨_, rfl⟩
    rw [hPfx8Eq] at hPfx8 hLen8 hBT8
    have hLen8' : outPfx8.length = outPos0 + 24 := hLen8.trans (by omega)
    have hOutBuf8Len : outBuf8.length = d.outInit.length := by
      rw [← hOutBuf8Eq, show outPos0 + 21 = outPfx7.length by omega]; exact hBL8.trans d.hOutLen.symm
    have hTake8 : outBuf8.take outPfx8.length = outPfx8 := by
      rw [← hOutBuf8Eq, show outPos0 + 21 = outPfx7.length by omega]; exact hBT8
    rw [bv64_ptr_add, bv64_ptr_add, ← hLen8',
        bv64_ofNat_add_neg1 (by omega) (by omega), show k + 1 - 1 = k by omega]
    have hC := hCont outPfx8 outBuf8 hPfx8 hLen8' hOutBuf8Len hTake8
    cases k with
    | zero =>
        simp only [↓reduceIte] at hC
        rw [ite_eq_right fun h => absurd h (by decide)]
        exact hC
    | succ k' =>
        simp only [Nat.add_one_ne_zero, ↓reduceIte] at hC
        have hNe0 : evalCmpPred (L2.cmpPredInvert .eq) .w64 (BitVec.ofNat 64 (k' + 1)) 0#64 = true :=
          (bv64_ofNat_ne_zero_iff (by omega)).mpr (by omega)
        rw [hNe0]; simp only [↓reduceIte]
        exact hC

private theorem blk12_quads0_3 (d : PlainDecCtx) (k off : Nat) (outPfx outBuf : List (BitVec 8))
    (hOff : off + 32 * (k + 1) + (d.srcBytes.length - 4) % 32 + 4 = d.srcBytes.length)
    (hPfx : decodeValidQuads (d.srcBytes.take off) = some outPfx)
    (hOutBufLen : outBuf.length = d.outInit.length)
    (hTake : outBuf.take outPfx.length = outPfx)
    (hCont : ∀ (outPfx8 outBuf8 : List (BitVec 8)),
      decodeValidQuads (d.srcBytes.take (off + 32)) = some outPfx8 →
      outPfx8.length = outPfx.length + 24 →
      outBuf8.length = d.outInit.length →
      outBuf8.take outPfx8.length = outPfx8 →
      (X86.ptsTo d.outPtr .full outBuf8 ∗ X86.ptsTo d.srcPtr .discarded d.srcBytes ∗ d.roDec32 ∗ d.roDec8 ∗ d.exitRes) ⊢
        if k = 0 then
          wpBlockTerm d.arch .erased d.env.toV4 d.env.callCfg base64_stream_decode_plainCert.toMidFn.fn
            d.ab d.post d.post (fun o _ => d.runCfg.onExit o)
            21 [.int .w64 0#64, .int .w64 d.outPtr, .int .w64 (BitVec.ofNat 64 d.srcBytes.length),
                .int .w64 (d.srcPtr + BitVec.ofNat 64 (off + 32)), .int .w64 (d.ab 0 + 168#64),
                .int .w64 d.srcPtr, .int .w64 d.statePtr, .int .w64 d.outlenPtr,
                .int .w64 (d.statePtr + 9#64), .int .w64 (d.outPtr + BitVec.ofNat 64 outPfx8.length),
                .int .w64 0#64, .int .w64 (BitVec.ofNat 64 (d.srcBytes.length - 4))]
        else
          wpBlockTerm d.arch .erased d.env.toV4 d.env.callCfg base64_stream_decode_plainCert.toMidFn.fn
            d.ab d.post d.post (fun o _ => d.runCfg.onExit o)
            12 [.int .w64 0#64, .int .w64 d.outPtr, .int .w64 (BitVec.ofNat 64 d.srcBytes.length),
                .int .w64 (d.srcPtr + BitVec.ofNat 64 (off + 32)), .int .w64 (d.ab 0 + 168#64),
                .int .w64 d.srcPtr, .int .w64 d.statePtr, .int .w64 d.outlenPtr,
                .int .w64 (d.statePtr + 9#64), .int .w64 (d.outPtr + BitVec.ofNat 64 outPfx8.length),
                .int .w64 0#64, .int .w64 (BitVec.ofNat 64 (d.srcBytes.length - 4)),
                .int .w64 (BitVec.ofNat 64 k)]) :
    (X86.ptsTo d.outPtr .full outBuf ∗ X86.ptsTo d.srcPtr .discarded d.srcBytes ∗ d.roDec32 ∗ d.roDec8 ∗ d.exitRes) ⊢
      wpBlockTerm d.arch .erased d.env.toV4 d.env.callCfg base64_stream_decode_plainCert.toMidFn.fn
        d.ab d.post d.post (fun o _ => d.runCfg.onExit o)
        12 [.int .w64 0#64, .int .w64 d.outPtr, .int .w64 (BitVec.ofNat 64 d.srcBytes.length),
            .int .w64 (d.srcPtr + BitVec.ofNat 64 off), .int .w64 (d.ab 0 + 168#64),
            .int .w64 d.srcPtr, .int .w64 d.statePtr, .int .w64 d.outlenPtr,
            .int .w64 (d.statePtr + 9#64), .int .w64 (d.outPtr + BitVec.ofNat 64 outPfx.length),
            .int .w64 0#64, .int .w64 (BitVec.ofNat 64 (d.srcBytes.length - 4)),
            .int .w64 (BitVec.ofNat 64 (k + 1))] := by
  step_dec32_quad (d, outBuf, off, w0)
  split
  · exact blk5_funnel d off outPfx outBuf (by omega) hPfx hOutBufLen hTake
  · rename_i hValid0
    have hMsb0 : w0.msb = false := by
      cases hm : w0.msb
      · rfl
      · exfalso; exact hValid0 ((bv32_slt_zero_iff w0).mpr hm)
    have ⟨hPfx1, hLen1, hBnd1, hBL1, hBT1⟩ :=
      dec32_quad_valid_step (by omega) hPfx (hOutBufLen.trans d.hOutLen) hTake hMsb0
    prog_steps
    generalize hOutBuf1Eq : outBuf.take outPfx.length ++ AsmCore.leBytes32 w0 ++ outBuf.drop (outPfx.length + 4) = outBuf1
    obtain ⟨outPfx1, hPfx1Eq⟩ : ∃ xs, outPfx ++ (AsmCore.leBytes32 w0).take 3 = xs := ⟨_, rfl⟩
    rw [hPfx1Eq] at hPfx1 hLen1 hBT1
    have hOutBuf1Len : outBuf1.length = d.outInit.length := by rw [← hOutBuf1Eq]; exact hBL1.trans d.hOutLen.symm
    have hTake1 : outBuf1.take outPfx1.length = outPfx1 := by rw [← hOutBuf1Eq]; exact hBT1
    clear hBnd1 hBL1 hBT1 hOutBuf1Eq hPfx1Eq hMsb0 hValid0
    step_dec32_chain (d, off, outPfx.length, 1, outPfx1, outBuf1, hPfx1, hOutBuf1Len, hTake1,
      w1, outPfx2, outBuf2, hPfx2, hLen2, hOutBuf2Len, hTake2)
    step_dec32_chain (d, off, outPfx.length, 2, outPfx2, outBuf2, hPfx2, hOutBuf2Len, hTake2,
      w2, outPfx3, outBuf3, hPfx3, hLen3, hOutBuf3Len, hTake3)
    step_dec32_quad_after_load (d, outBuf3, off + 12, w3)
    split
    · prog_steps_block; (try norm_l2)
      rw [bv64_ptr_add, bv64_ptr_add, show outPfx.length + 9 = outPfx3.length by omega]
      exact blk5_funnel d (off + 12) outPfx3 outBuf3 (by omega) hPfx3 hOutBuf3Len hTake3
    · rename_i hValid3
      have hMsb3 : w3.msb = false := by
        cases hm : w3.msb
        · rfl
        · exfalso; exact hValid3 ((bv32_slt_zero_iff w3).mpr hm)
      exact blk16_quads4_7 d k off outPfx.length outPfx3 outBuf3 hOff hPfx3 hLen3 hOutBuf3Len hTake3 hMsb3 hCont

private theorem blk12_loop32 (d : PlainDecCtx) (k : Nat) :
    ∀ (off : Nat) (outPfx outBuf : List (BitVec 8)),
      off + 32 * (k + 1) + (d.srcBytes.length - 4) % 32 + 4 = d.srcBytes.length →
      decodeValidQuads (d.srcBytes.take off) = some outPfx →
      outBuf.length = d.outInit.length →
      outBuf.take outPfx.length = outPfx →
      (X86.ptsTo d.outPtr .full outBuf ∗ X86.ptsTo d.srcPtr .discarded d.srcBytes ∗ d.roDec32 ∗ d.roDec8 ∗ d.exitRes) ⊢
        wpBlockTerm d.arch .erased d.env.toV4 d.env.callCfg base64_stream_decode_plainCert.toMidFn.fn
          d.ab d.post d.post (fun o _ => d.runCfg.onExit o)
          12 [.int .w64 0#64, .int .w64 d.outPtr, .int .w64 (BitVec.ofNat 64 d.srcBytes.length),
              .int .w64 (d.srcPtr + BitVec.ofNat 64 off), .int .w64 (d.ab 0 + 168#64),
              .int .w64 d.srcPtr, .int .w64 d.statePtr, .int .w64 d.outlenPtr,
              .int .w64 (d.statePtr + 9#64), .int .w64 (d.outPtr + BitVec.ofNat 64 outPfx.length),
              .int .w64 0#64, .int .w64 (BitVec.ofNat 64 (d.srcBytes.length - 4)),
              .int .w64 (BitVec.ofNat 64 (k + 1))] := by
  induction k with
  | zero =>
      intro off outPfx outBuf hOff hPfx hOutBufLen hTake
      exact blk12_quads0_3 d 0 off outPfx outBuf hOff hPfx hOutBufLen hTake
        fun outPfx8 outBuf8 hPfx8 _ hOutBuf8Len hTake8 => by
          simp only [↓reduceIte]
          exact blk21_rem16 d (off + 32) outPfx8 outBuf8 (by omega) hPfx8 hOutBuf8Len hTake8
  | succ k ih =>
      intro off outPfx outBuf hOff hPfx hOutBufLen hTake
      exact blk12_quads0_3 d (k + 1) off outPfx outBuf hOff hPfx hOutBufLen hTake
        fun outPfx8 outBuf8 hPfx8 _ hOutBuf8Len hTake8 => by
          simp only [Nat.add_one_ne_zero, ↓reduceIte]
          exact ih (off + 32) outPfx8 outBuf8 (by omega) hPfx8 hOutBuf8Len hTake8

/-! ## Main Theorem -/

public section

theorem base64_stream_decode_plain_fnSpecAt
    {runCfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (c : X86.CpuProfile)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes outInit statePad : List (BitVec 8)) (outlenInit : BitVec 64)
    (hCode : ctx ⊢ CodeAtomLoaded base64_stream_decode_plainAtom pl)
    (hDec8 : ctx ⊢ RODataAtomLoaded base64_table_dec_8bitAtom pl)
    (hD0 : ctx ⊢ RODataAtomLoaded base64_table_dec_32bit_d0Atom pl)
    (hD1 : ctx ⊢ RODataAtomLoaded base64_table_dec_32bit_d1Atom pl)
    (hD2 : ctx ⊢ RODataAtomLoaded base64_table_dec_32bit_d2Atom pl)
    (hD3 : ctx ⊢ RODataAtomLoaded base64_table_dec_32bit_d3Atom pl)
    (hJt : ctx ⊢ RODataAtomLoaded generic_base64_stream_decode_plainAtom pl)
    (hSymDec8 : pl.symAddr "base64_table_dec_8bit" = pl.atomAddr base64_table_dec_8bitAtom.id)
    (hSymD0 : pl.symAddr "base64_table_dec_32bit_d0" = pl.atomAddr base64_table_dec_32bit_d0Atom.id)
    (hSymD1 : pl.symAddr "base64_table_dec_32bit_d1" = pl.atomAddr base64_table_dec_32bit_d1Atom.id)
    (hSymD2 : pl.symAddr "base64_table_dec_32bit_d2" = pl.atomAddr base64_table_dec_32bit_d2Atom.id)
    (hSymD3 : pl.symAddr "base64_table_dec_32bit_d3" = pl.atomAddr base64_table_dec_32bit_d3Atom.id)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    FnSpecAt runCfg (pl.atomAddr base64_stream_decode_plainAtom.id) ctx
      (streamDecodeFnSpec c statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad outlenInit) := by
  refine fnSpecAt_of_args6 rfl ?_
  let env : ProofLib.X86.Program.X86EnvCtx := plainDecodeEnv pl ctx
  have hLinked : X86ProgLinked runCfg .erased PlainDecCtx.prog env :=
    x86ProgLinked_single (fun _ _ _ _ h _ => False.elim h) lookup_ccSysv6
      (fun envCtx hSym _ _ =>
        base64_stream_decode_plainLowerCert (calleeStack := env.stackOf)
          (plainDecode_envExtOk hSym hCode hJt hSymDec8 hSymD0 hSymD1 hSymD2 hSymD3 hNoExt))
  refine x86_fnSpec_of_midProg_ctx (sym := 0) hLinked lookup_ccSysv6 fun args => ?_
  dsimp only [streamDecodeFnSpec]
  refine X86.Entails.trans (X86.sepConj_mono (extract_ro_tables hDec8 hD0 hD1 hD2 hD3) X86.Entails.rfl) ?_
  refine X86.Entails.trans (X86.Entails.of_eq (by sep_perm :
    _ = (⌜args.length = 6⌝ ∗
         ⌜args.take 5 =
            [.int .w64 statePtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
             .int .w64 outPtr, .int .w64 outlenPtr] ∧
          srcBytes.length < 2 ^ 61 ∧
          outInit.length = Base64.decodedBufCap srcBytes.length ∧
          statePad.length = 3⌝ ∗
         (X86.ptsTo (pl.atomAddr base64_table_dec_32bit_d1Atom.id) .discarded base64_table_dec_32bit_d1Atom.bytes ∗
          X86.ptsTo (pl.atomAddr base64_table_dec_32bit_d0Atom.id) .discarded base64_table_dec_32bit_d0Atom.bytes ∗
          X86.ptsTo (pl.atomAddr base64_table_dec_32bit_d2Atom.id) .discarded base64_table_dec_32bit_d2Atom.bytes ∗
          X86.ptsTo (pl.atomAddr base64_table_dec_32bit_d3Atom.id) .discarded base64_table_dec_32bit_d3Atom.bytes) ∗
         X86.ptsTo (pl.atomAddr base64_table_dec_8bitAtom.id) .discarded base64_table_dec_8bitAtom.bytes ∗
         X86.cpuOwn c ∗
         X86.ptsTo statePtr .full (base64StateBytes 0#32 0#32 0#8 statePad) ∗
         X86.ptsTo srcPtr .discarded srcBytes ∗
         X86.ptsTo outPtr .full outInit ∗
         X86.ptsTo outlenPtr .full (AsmCore.leBytes64 outlenInit)))) ?_
  refine X86.pure_sepConj_elim_left fun hArgsLen => ?_
  refine X86.pure_sepConj_elim_left fun ⟨hArgs5, hSrcLen, hOutLen, hPadLen⟩ => ?_
  obtain ⟨a5, rfl⟩ := list_eq_of_len6_take5 hArgsLen hArgs5
  match statePad, hPadLen with
  | [p0, p1, p2], _ =>
      refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
      rw [plainDecode_allocas_eq, midAllocaRes_singleton]
      change (_ ∗ (⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ X86.ptsToUninit (ab 0) 128 ∗ X86.emp)) ⊢ _
      refine X86.Entails.trans (X86.Entails.of_eq (by sep_perm :
        _ = (⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗
             ((X86.ptsTo (pl.atomAddr base64_table_dec_32bit_d1Atom.id) .discarded base64_table_dec_32bit_d1Atom.bytes ∗
               X86.ptsTo (pl.atomAddr base64_table_dec_32bit_d0Atom.id) .discarded base64_table_dec_32bit_d0Atom.bytes ∗
               X86.ptsTo (pl.atomAddr base64_table_dec_32bit_d2Atom.id) .discarded base64_table_dec_32bit_d2Atom.bytes ∗
               X86.ptsTo (pl.atomAddr base64_table_dec_32bit_d3Atom.id) .discarded base64_table_dec_32bit_d3Atom.bytes) ∗
              X86.ptsTo (pl.atomAddr base64_table_dec_8bitAtom.id) .discarded base64_table_dec_8bitAtom.bytes ∗
              X86.cpuOwn c ∗
              X86.ptsTo statePtr .full (base64StateBytes 0#32 0#32 0#8 [p0, p1, p2]) ∗
              X86.ptsTo srcPtr .discarded srcBytes ∗
              X86.ptsTo outPtr .full outInit ∗
              X86.ptsTo outlenPtr .full (AsmCore.leBytes64 outlenInit) ∗
              X86.ptsToUninit (ab 0) 128)))) ?_
      refine X86.pure_sepConj_elim_left fun hAbBnd => ?_
      let d : PlainDecCtx :=
        { runCfg, pl, ctxProp := ctx, ctxPers := inferInstance, c, statePtr, srcPtr, outPtr,
          outlenPtr, srcBytes, outInit, p0, p1, p2, outlenInit, a5, ab, hSrcLen, hOutLen, hAbBnd }
      change (d.roDec32 ∗ d.roDec8 ∗ X86.cpuOwn d.c ∗
              X86.ptsTo d.statePtr .full (base64StateBytes 0#32 0#32 0#8 [d.p0, d.p1, d.p2]) ∗
              X86.ptsTo d.srcPtr .discarded d.srcBytes ∗ X86.ptsTo d.outPtr .full d.outInit ∗
              X86.ptsTo d.outlenPtr .full (AsmCore.leBytes64 d.outlenInit) ∗ X86.ptsToUninit (d.ab 0) 128) ⊢
        wpFnTerm d.arch .erased d.env.toV4 d.env.callCfg base64_stream_decode_plainCert.toMidFn.fn d.ab
          d.post d.post (fun o _ => d.runCfg.onExit o)
          [.int .w64 d.statePtr, .int .w64 d.srcPtr, .int .w64 (BitVec.ofNat 64 d.srcBytes.length),
           .int .w64 d.outPtr, .int .w64 d.outlenPtr, d.a5]
      have hSplitAb : X86.ptsToUninit (d.ab 0) 128 =
          (X86.ptsToUninit (d.ab 0) 124 ∗ X86.ptsToUninit (d.ab 0 + 124#64) 2 ∗
           X86.ptsToUninit (d.ab 0 + 126#64) 1 ∗ X86.ptsToUninit (d.ab 0 + 127#64) 1) :=
        ptsToUninit_eq_layoutAt x86V4Arch.logic (d.ab 0) (total := 128) [124, 2, 1, 1] rfl (by decide)
      rw [hSplitAb, state_ptsTo_split5]
      prog_steps
      have hP01 : Val.encodeLE MemW.w16 (Val.decodeLE MemW.w16 [d.p0, d.p1]) = [d.p0, d.p1] := by
        simp only [Val.encodeLE, Val.decodeLE, Val.asInt, ↓reduceDIte, leBytes16_word16OfBytesLE]
      rw [hP01]
      refine X86.Entails.trans (X86.Entails.of_eq (by
        dsimp only [PlainDecCtx.exitRes, PlainDecCtx.allocaDone]
        rw [state_ptsTo_split5]; sep_perm :
        _ = (X86.ptsTo d.outPtr .full d.outInit ∗ X86.ptsTo d.srcPtr .discarded d.srcBytes ∗
             d.roDec32 ∗ d.roDec8 ∗ d.exitRes))) ?_
      simp only [Val.decodeLE, ↓reduceDIte,
        show AsmCore.word32OfBytesLE (List.take 4 (List.drop 0 (AsmCore.leBytes32 0#32))) 0 = 0#32 by decide,
        show BitVec.truncate W.w8.bits (0#32 >>> ((10#32).toNat % W.w32.bits) &&& 1#32) = 0#8 by decide,
        BitVec.and_zero, beq_self_eq_true, ↓reduceIte,
        show BitVec.zeroExtend W.w64.bits 0#32 = 0#64 by decide,
        show BitVec.zeroExtend 64 ([0#8][0]) = 0#64 by decide]
      prog_steps
      rw [ite_eq_right fun h => absurd h (by decide)]
      prog_steps
      refine wpTerm_switch_erased (A := d.arch) (idx := 0) (by rfl) (by rfl) (by rfl) ?_
      change _ ⊢ wpBlockTerm d.arch .erased d.env.toV4 d.env.callCfg base64_stream_decode_plainCert.toMidFn.fn d.ab
        d.post d.post (fun o _ => d.runCfg.onExit o) 4 _
      prog_steps; (try norm_l2); split
      · -- srclen >= 8 -> BLK 10
        rename_i hGe8
        have hGe8Nat : 8 ≤ d.srcBytes.length := (bv64_uge_8_iff (by have := d.hSrcLen; omega)).mp hGe8
        prog_steps; (try norm_l2)
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [bv64_ofNat_add_neg4 (by omega) (by have := d.hSrcLen; omega),
            bv64_lshr5 (by have := d.hSrcLen; omega)]
        split
        · -- r15 == 0 -> BLK 21
          rename_i hQ0
          have hDiv0 : (d.srcBytes.length - 4) / 32 = 0 :=
            (bv64_ofNat_eq_zero_iff (by have := d.hSrcLen; omega)).mp hQ0
          simpa only [BitVec.add_zero, List.length_nil] using
            blk21_rem16 d 0 [] d.outInit (by omega) rfl rfl rfl
        · -- r15 != 0 -> BLK 11 -> BLK 12
          rename_i hQNz
          have hDivPos : 0 < (d.srcBytes.length - 4) / 32 := by
            have hne : (d.srcBytes.length - 4) / 32 ≠ 0 :=
              fun hz => hQNz ((bv64_ofNat_eq_zero_iff (by have := d.hSrcLen; omega)).mpr hz)
            omega
          prog_steps_block; (try norm_l2)
          rw [show (d.srcBytes.length - 4) / 32 = ((d.srcBytes.length - 4) / 32 - 1) + 1 by omega]
          simpa only [BitVec.add_zero, List.length_nil] using
            blk12_loop32 d ((d.srcBytes.length - 4) / 32 - 1) 0 [] d.outInit (by omega) rfl rfl rfl
      · -- srclen < 8 -> BLK 5
        rename_i hLt8
        simpa only [BitVec.add_zero, List.length_nil] using
          blk5_funnel d 0 [] d.outInit (Nat.zero_le _) rfl rfl rfl

end

end CaseStudies.Base64SimdX86.Proofs
