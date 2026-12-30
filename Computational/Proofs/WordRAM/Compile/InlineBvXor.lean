/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineScalarOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineConvOps  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-! # Inline `bv128Xor` entry (lane L1b) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineBvXor

open _root_.MainSecurity (BitCodec RAMInstr RAMBinOp RAMData Fits wordsFor wordBits unpackWords)
open _root_.ReductionDsl (AtomicPureOp atomicSig atomicPureOps bits)
open Interface (numRegs regHp regFp BlobAt)
open Prims (exec execs Safe SafeAll loadSlot storeSlot safeAll_append execs_append)
open Templates.Scalar (r2 r3 r4 r5)
open Templates.UnaryWord (q6 q7 q8 q9 q10 two_pow_half boxCode)
open InlineScalarOps (swOp)
open InlineConvOps (unaryStraight_both)
open InlineWordOps2 (wordsFor_one unpackWords_one encode_bitVec_length)
open DescBits (bits_mono)
open InlineOps (InlineTbl)
open InlineTblBnd (TblBnd)
open MacroWord.Ser (sEnc)
open Touched.Basic (InlineOp.OKT InlineTbl.OKT InstrsTouchedBelow InstrTouchedBelow instrsTouchedBelow_append)
open RamSymExec.DetBT4 (fits_mono)

local notation "Instr" => RAMInstr numRegs
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "rg" c:term:max r:term:max : term => `(($c).data.regs $r)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

local macro "bvx_ev" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp +decide only [SafeAll, Safe, InstrsTouchedBelow, InstrTouchedBelow, execs, exec,
    RAMData.set, RAMBinOp.eval, Function.update_apply, loadSlot, storeSlot, boxCode,
    List.cons_append, List.nil_append, ite_true, ite_false, ↓reduceIte, true_and, and_true, $ls,*])
local macro "bvx_fits" h:ident : tactic =>
  `(tactic| (repeat (first
    | exact fits_mono $h (by omega)
    | exact Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.mod_lt _ (Nat.two_pow_pos _))
    | exact Nat.mod_lt _ (Nat.two_pow_pos _)
    | apply And.intro)))

private theorem encode_bv_xor {n : Nat} (a b : BitVec n) :
    BitCodec.encode (a ^^^ b) = List.zipWith bne (BitCodec.encode a) (BitCodec.encode b) :=
  List.ext_getElem (by simp [BitCodec.encode]) fun _ _ _ => by
    simp only [BitCodec.encode, List.getElem_ofFn, List.getElem_zipWith, BitVec.getLsbD_xor]

private theorem wordBits_mask_xor_take {w m : Nat} (hm : m ≤ w) (wx wy : Nat) :
    (wordBits w ((wx % 2 ^ m) ^^^ (wy % 2 ^ m))).take m =
      List.zipWith bne ((wordBits w wx).take m) ((wordBits w wy).take m) :=
  List.ext_getElem (by simp [wordBits]) fun i h1 _ => by
    simp only [List.length_take, wordBits, List.length_ofFn] at h1
    simp only [List.getElem_take, wordBits, List.getElem_ofFn, List.getElem_zipWith,
      Nat.testBit_xor, Nat.testBit_mod_two_pow, decide_eq_true (show i < m by omega), Bool.true_and]

private theorem wordsFor_two_128 {w : Nat} (hw : 64 ≤ w) (hlt : w < 128) : wordsFor w 128 = 2 := by
  unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]; exact Nat.div_eq_of_lt_le (by omega) (by omega)

private theorem unpackWords_two_128 {w : Nat} (mem : Nat → Nat) (a : Nat) (hw : 64 ≤ w) (hlt : w < 128) :
    unpackWords w mem a 128 = (wordBits w (mem a) ++ wordBits w (mem (a + 1))).take 128 := by
  unfold unpackWords; rw [wordsFor_two_128 hw hlt, show List.range 2 = [0, 1] from rfl]; simp

@[expose] def bvXor1Load (dst : Nat) : List Instr :=
  loadSlot r5 r4 (dst + 1) ++ [.load r2 r5, .const q6 1, .bin .add r4 r5 q6, .load r3 r4,
    .bin .add r2 r2 q6, .load r2 r2, .bin .add r3 r3 q6, .load r3 r3]
@[expose] def bvXor1Calc : List Instr :=
  [.const q7 7, .bin .shiftLeft q7 q6 q7, .bin .sub q8 q7 q6, .bin .shiftLeft q9 q6 q8,
   .bin .sub q10 q9 q6, .bin .add q10 q10 q9, .bin .and r2 r2 q10, .bin .and r3 r3 q10, .bin .xor r2 r2 r3]
@[expose] def bvXorFin1 (dst : Nat) : List Instr := bvXor1Load dst ++ bvXor1Calc ++ boxCode ++ storeSlot r5 r4 dst
@[expose] def bvXor2Mask (w : Nat) : List Instr :=
  [.const q7 w, .const q6 1, .bin .sub q8 q7 q6, .bin .shiftLeft q9 q6 q8,
   .bin .sub q10 q9 q6, .bin .add q10 q10 q9, .const q7 7, .bin .shiftLeft q7 q6 q7]
@[expose] def bvXor2Ptrs (dst : Nat) : List Instr :=
  loadSlot r5 r4 (dst + 1) ++ [.load q8 r5, .bin .add r4 r5 q6, .load q9 r4]
@[expose] def bvXor2Step (d : Fin numRegs) : List Instr :=
  [.bin .add q8 q8 q6, .load d q8, .bin .and d d q10, .bin .add q9 q9 q6, .load r4 q9, .bin .and r4 r4 q10, .bin .xor d d r4]
@[expose] def box3Code : List Instr :=
  [.copy r5 regHp, .const r4 3, .bin .add regHp regHp r4, .store r5 q7, .bin .add r4 r5 q6,
   .store r4 r2, .bin .add r4 r4 q6, .store r4 r3]
@[expose] def bvXorFin2 (w dst : Nat) : List Instr :=
  (bvXor2Mask w ++ bvXor2Ptrs dst ++ bvXor2Step r2) ++ (bvXor2Step r3 ++ box3Code ++ storeSlot r5 r4 dst)
@[expose] def bvXorFin (w dst : Nat) : List Instr := if w < 128 then bvXorFin2 w dst else bvXorFin1 dst
@[expose] def bvXorLen (w : Nat) : Nat := if w < 128 then 39 else 30

@[simp] theorem bvXorFin_length (w dst : Nat) : (bvXorFin w dst).length = bvXorLen w := by
  unfold bvXorFin bvXorLen; split_ifs <;> rfl

section Table

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]
local notation "sE" => @sEnc (atomicSig ℓ Pt) _

@[expose] def atomicBvXorTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .bv128Xor => some (swOp (O := atomicPureOps ℓ Pt) .bv128Xor (bvXorFin w) (bvXorLen w))
  | _ => none

private theorem bv128Xor_both (w B : Nat) (hw : 64 ≤ w) :
    (swOp (O := atomicPureOps ℓ Pt) .bv128Xor (bvXorFin w) (bvXorLen w)).OK w sE B ∧
      InlineOp.OKT w sE B (swOp (O := atomicPureOps ℓ Pt) .bv128Xor (bvXorFin w) (bvXorLen w)) :=
  unaryStraight_both (O := atomicPureOps ℓ Pt) (o := .bv128Xor) (fun dst _ => bvXorFin w dst) (bvXorLen w)
    (fun dst _ => bvXorFin_length w dst) (fun _ _ => by unfold bvXorFin; split_ifs <;> rfl) (fun _ => bvXorLen w)
    (fun _ => le_rfl) fun dst room _ hb ⟨a, b⟩ c hrm ⟨hdr, hb0, hbh, hfit⟩ hrep => by
      set fp := rfp c with hfp; set hp := rhp c with hhp; set m0 := mm c with hm
      obtain ⟨-, -, hp_lt, hra, hrb⟩ := hrep; dsimp only [Interface.Repr, BlobAt, sEnc] at hra hrb
      set pa := m0 (m0 (fp + (dst + 1))) with hpa; set pb := m0 (m0 (fp + (dst + 1)) + 1) with hpb
      by_cases hlt : w < 128
      · simp only [bvXorFin, bvXorLen, hlt, ↓reduceIte] at hfit ⊢
        rw [encode_bitVec_length a, wordsFor_two_128 hw hlt] at hra
        rw [encode_bitVec_length b, wordsFor_two_128 hw hlt] at hrb
        obtain ⟨-, hf128, -, -, hpx_lt, hunpa⟩ := hra; obtain ⟨-, -, -, -, hpy_lt, hunpb⟩ := hrb
        have := two_pow_half (L := w) (by omega); have : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
        have hwlt : w < 2 ^ w := Nat.lt_two_pow_self
        have : (2 : Nat) ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
        have hsh : (1 : Nat) <<< (w - 1) = 2 ^ (w - 1) := Nat.one_shiftLeft _
        have hms : 2 ^ (w - 1) - 1 + 2 ^ (w - 1) = 2 ^ w - 1 := by omega
        obtain ⟨c1, hc1, hMs, hMt, hf1, hh1, hm1, h61, h71, h101⟩ : ∃ c1, execs (bvXor2Mask w) c = c1 ∧
            SafeAll w (bvXor2Mask w) c ∧ InstrsTouchedBelow (hp + 39) (bvXor2Mask w) c ∧
            rfp c1 = fp ∧ rhp c1 = hp ∧ mm c1 = m0 ∧ rg c1 q6 = 1 ∧ rg c1 q7 = 128 ∧ rg c1 q10 = 2 ^ w - 1 :=
          ⟨_, rfl, by bvx_ev [bvXor2Mask, ← hfp, ← hhp, ← hm, hsh, hms]; unfold Fits; exact ⟨hwlt, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩⟩
        obtain ⟨c2, hc2, hPSs, hPSt, hf2, hh2, hm2, h62, h72, h102, h82, h92, hr2⟩ : ∃ c2,
            execs (bvXor2Ptrs dst ++ bvXor2Step r2) c1 = c2 ∧
            SafeAll w (bvXor2Ptrs dst ++ bvXor2Step r2) c1 ∧ InstrsTouchedBelow (hp + 39) (bvXor2Ptrs dst ++ bvXor2Step r2) c1 ∧
            rfp c2 = fp ∧ rhp c2 = hp ∧ mm c2 = m0 ∧ rg c2 q6 = 1 ∧ rg c2 q7 = 128 ∧ rg c2 q10 = 2 ^ w - 1 ∧
            rg c2 q8 = pa + 1 ∧ rg c2 q9 = pb + 1 ∧ rg c2 r2 = m0 (pa + 1) % 2 ^ w ^^^ m0 (pb + 1) % 2 ^ w :=
          ⟨_, rfl, by bvx_ev [bvXor2Ptrs, bvXor2Step, hf1, hh1, hm1, h61, h71, h101, ← hpa, ← hpb, Nat.and_two_pow_sub_one_eq_mod]
                      exact ⟨by bvx_fits hfit, by and_intros <;> omega⟩⟩
        obtain ⟨c3, hc3, hS3s, hS3t, hf3, hh3, hm3, h63, h73, hr23, hr33⟩ : ∃ c3,
            execs (bvXor2Step r3) c2 = c3 ∧ SafeAll w (bvXor2Step r3) c2 ∧ InstrsTouchedBelow (hp + 39) (bvXor2Step r3) c2 ∧
            rfp c3 = fp ∧ rhp c3 = hp ∧ mm c3 = m0 ∧ rg c3 q6 = 1 ∧ rg c3 q7 = 128 ∧
            rg c3 r2 = m0 (pa + 1) % 2 ^ w ^^^ m0 (pb + 1) % 2 ^ w ∧
            rg c3 r3 = m0 (pa + 1 + 1) % 2 ^ w ^^^ m0 (pb + 1 + 1) % 2 ^ w :=
          ⟨_, rfl, by bvx_ev [bvXor2Step, hf2, hh2, hm2, h62, h72, h102, h82, h92, hr2, Nat.and_two_pow_sub_one_eq_mod]
                      exact ⟨by bvx_fits hfit, by omega⟩⟩
        have heq2 : bvXorFin2 w dst =
            ((bvXor2Mask w ++ (bvXor2Ptrs dst ++ bvXor2Step r2)) ++ bvXor2Step r3) ++
              (box3Code ++ storeSlot r5 r4 dst) := by simp [bvXorFin2, List.append_assoc]
        have hcc2 : execs (bvXor2Mask w ++ (bvXor2Ptrs dst ++ bvXor2Step r2)) c = c2 := by rw [execs_append, hc1, hc2]
        have hcc3 : execs ((bvXor2Mask w ++ (bvXor2Ptrs dst ++ bvXor2Step r2)) ++ bvXor2Step r3) c = c3 := by
          rw [execs_append, hcc2, hc3]
        rw [heq2, safeAll_append, safeAll_append, safeAll_append, instrsTouchedBelow_append,
          instrsTouchedBelow_append, instrsTouchedBelow_append, execs_append (_ ++ bvXor2Step r3), hcc3, hcc2, hc1]
        refine ⟨⟨⟨⟨hMs, hPSs⟩, hS3s⟩, by bvx_ev [box3Code, hf3, hh3, h63]; bvx_fits hfit⟩,
          ⟨⟨⟨hMt, hPSt⟩, hS3t⟩, by bvx_ev [box3Code, hf3, hh3, h63]; omega⟩, ?_⟩
        bvx_ev [Compose.FinPost, box3Code, hf3, hh3, hm3, h63, h73, hr23, hr33, ← hfp, ← hhp, ← hm]
        refine ⟨by omega, by omega, fun x hx hne => by
          simp only [hne, show x ≠ hp + 2 by omega, show x ≠ hp + 1 by omega, show x ≠ hp by omega, ↓reduceIte], ?_⟩
        dsimp only [Interface.Repr, BlobAt, sEnc, AtomicPureOp.eval]
        simp only [encode_bitVec_length (a ^^^ b), wordsFor_two_128 hw hlt]
        rw [unpackWords_two_128 m0 _ hw hlt] at hunpa hunpb
        refine ⟨by omega, hf128, by simp [show hp ≠ fp + dst by omega, show hp ≠ hp + 1 + 1 by omega], hbh, le_rfl, ?_⟩
        have hW : ∀ u v, wordBits w (u % 2 ^ w ^^^ v % 2 ^ w) = List.zipWith bne (wordBits w u) (wordBits w v) :=
          fun u v => by simpa [List.take_of_length_le (by simp [wordBits] : (wordBits w _).length ≤ w)] using
            wordBits_mask_xor_take (w := w) le_rfl u v
        rw [unpackWords_two_128 _ (hp + 1) hw hlt]
        simp only [Function.update_apply, show hp + 1 ≠ fp + dst by omega,
          show hp + 1 ≠ hp + 1 + 1 by omega, show hp + 1 + 1 ≠ fp + dst by omega, ↓reduceIte, hW]
        rw [← List.zipWith_append (by simp [wordBits]), List.take_zipWith, hunpa, hunpb]; exact (encode_bv_xor a b).symm
      · simp only [bvXorFin, bvXorLen, hlt, ↓reduceIte] at hfit ⊢
        have hw128 : 128 ≤ w := by omega
        have hPw : (2 : Nat) ^ 128 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw128
        rw [encode_bitVec_length a, wordsFor_one (by norm_num) hw128] at hra
        rw [encode_bitVec_length b, wordsFor_one (by norm_num) hw128] at hrb
        obtain ⟨-, hf128, -, -, hpx_lt, hunpa⟩ := hra; obtain ⟨-, -, -, -, hpy_lt, hunpb⟩ := hrb
        obtain ⟨c1, hc1, hLs, hLt, hf1, hh1, hm1, h61, hr21, hr31⟩ : ∃ c1, execs (bvXor1Load dst) c = c1 ∧
            SafeAll w (bvXor1Load dst) c ∧ InstrsTouchedBelow (hp + 30) (bvXor1Load dst) c ∧
            rfp c1 = fp ∧ rhp c1 = hp ∧ mm c1 = m0 ∧ rg c1 q6 = 1 ∧ rg c1 r2 = m0 (pa + 1) ∧ rg c1 r3 = m0 (pb + 1) :=
          ⟨_, rfl, by bvx_ev [bvXor1Load, ← hfp, ← hhp, ← hm, ← hpa, ← hpb]
                      exact ⟨by bvx_fits hfit, by and_intros <;> omega⟩⟩
        have h128 : (1 : Nat) <<< 7 = 128 := by decide
        have h127 : (1 : Nat) <<< 127 = 2 ^ 127 := Nat.one_shiftLeft 127
        have hm128 : 2 ^ 127 - 1 + 2 ^ 127 = 2 ^ 128 - 1 := by omega
        have h2p : 0 < (2 : Nat) ^ 128 := by positivity
        have hxr := Nat.xor_lt_two_pow (Nat.mod_lt (m0 (pa + 1)) h2p) (Nat.mod_lt (m0 (pb + 1)) h2p)
        obtain ⟨c2, hc2, hCs, hCt, hf2, hh2, hm2, h72, hr22⟩ : ∃ c2, execs bvXor1Calc c1 = c2 ∧
            SafeAll w bvXor1Calc c1 ∧ InstrsTouchedBelow (hp + 30) bvXor1Calc c1 ∧
            rfp c2 = fp ∧ rhp c2 = hp ∧ mm c2 = m0 ∧ rg c2 q7 = 128 ∧
            rg c2 r2 = m0 (pa + 1) % 2 ^ 128 ^^^ m0 (pb + 1) % 2 ^ 128 :=
          ⟨_, rfl, by bvx_ev [bvXor1Calc, hf1, hh1, hm1, h61, hr21, hr31, h128, show (128 : Nat) - 1 = 127 from rfl,
                        h127, hm128, Nat.and_two_pow_sub_one_eq_mod]
                      unfold Fits; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩⟩
        have heq1 : bvXorFin1 dst = (bvXor1Load dst ++ bvXor1Calc) ++ (boxCode ++ storeSlot r5 r4 dst) := by
          simp [bvXorFin1, List.append_assoc]
        have hcc2 : execs (bvXor1Load dst ++ bvXor1Calc) c = c2 := by rw [execs_append, hc1, hc2]
        rw [heq1, safeAll_append, safeAll_append, instrsTouchedBelow_append, instrsTouchedBelow_append,
          execs_append (bvXor1Load dst ++ _), hcc2, hc1]
        refine ⟨⟨⟨hLs, hCs⟩, by bvx_ev [hf2, hh2]; bvx_fits hfit⟩, ⟨⟨hLt, hCt⟩, by bvx_ev [hf2, hh2]; omega⟩, ?_⟩
        bvx_ev [Compose.FinPost, hf2, hh2, hm2, h72, hr22, ← hfp, ← hhp, ← hm]
        refine ⟨by omega, by omega, fun x hx hne => by
          simp only [hne, show x ≠ hp + 1 by omega, show x ≠ hp by omega, ↓reduceIte], ?_⟩
        dsimp only [Interface.Repr, BlobAt, sEnc, AtomicPureOp.eval]
        simp only [encode_bitVec_length (a ^^^ b), wordsFor_one (by norm_num) hw128]
        rw [unpackWords_one m0 _ (by norm_num) hw128] at hunpa hunpb
        refine ⟨by omega, hf128, by simp [show hp ≠ fp + dst by omega], hbh, le_rfl, ?_⟩
        rw [unpackWords_one _ (hp + 1) (by norm_num) hw128]
        simp only [Function.update_apply, show hp + 1 ≠ fp + dst by omega, ↓reduceIte, wordBits_mask_xor_take hw128, hunpa, hunpb]
        exact (encode_bv_xor a b).symm

theorem atomicBvXorTbl_OK (w B : Nat) (hw : 64 ≤ w) : (atomicBvXorTbl ℓ Pt w).OK w sE B := fun o _ h => by
  cases o with | bv128Xor => cases h; exact (bv128Xor_both ℓ Pt w B hw).1 | _ => cases h
theorem atomicBvXorTbl_OKT (w B : Nat) (hw : 64 ≤ w) : InlineTbl.OKT w sE B (atomicBvXorTbl ℓ Pt w) := fun o _ h => by
  cases o with | bv128Xor => cases h; exact (bv128Xor_both ℓ Pt w B hw).2 | _ => cases h
omit [BitCodec Pt] in
theorem atomicBvXorTbl_covers_bv128Xor (w : Nat) : (atomicBvXorTbl ℓ Pt w).Covers .bv128Xor := Option.some_ne_none _

omit [BitCodec Pt] in
theorem atomicBvXorTbl_bnd16 (w : Nat) {N : Nat} (hN : 15 ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicBvXorTbl ℓ Pt w) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 39 N (fun _ => 16) :=
  TblBnd.of_entry fun o _ h => by
    cases o with
    | bv128Xor =>
      cases h
      exact TblBnd.unEntry
        (fun _ => le_trans (show bvXorLen w ≤ 1377 * 2 by unfold bvXorLen; split_ifs <;> omega) (Nat.le_add_right _ _))
        (by omega) (by unfold bvXorLen; split_ifs <;> omega) fun _ dst _ hd _ => ⟨bvXorFin_length w dst, by
          unfold bvXorFin; split_ifs with hlt
          · have hbw : bits w ≤ 7 := (by decide : bits 127 = 7) ▸ bits_mono (by omega : w ≤ 127)
            rw [show bvXorFin2 w dst = bvXor2Mask w ++ (bvXor2Ptrs dst ++ bvXor2Step r2 ++ bvXor2Step r3 ++ box3Code ++ storeSlot r5 r4 dst) by simp [bvXorFin2, List.append_assoc],
              CodeSize.wideSum_append, CodeSizeCompile.wideSum_of_smallP hN (p := bvXor2Ptrs dst ++ bvXor2Step r2 ++ bvXor2Step r3 ++ box3Code ++ storeSlot r5 r4 dst) (by smallp_auto), Nat.add_zero]
            widesum_auto
          · rw [CodeSizeCompile.wideSum_of_smallP hN (by smallp_auto : CodeSizeCompile.SmallP N (bvXorFin1 dst))]; omega⟩
    | _ => cases h

end Table
end Computational.Proofs.WordRAM.Compile.InlineBvXor
