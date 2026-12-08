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

/-! # Inline `checkShortCiphertext` entry (lane L1b) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineCheckShortCt

open _root_.MainSecurity (BitCodec RAMInstr RAMCfg Fits)
open _root_.ReductionDsl (AtomicPureOp atomicSig atomicPureOps)
open CryptoVerification.E2E (shortCiphertext)
open Interface (numRegs regHp regFp)
open Prims (execs SafeAll safeAll_append execs_append loadSlot storeSlot)
open Templates.Scalar (r2 r3 r4 r5 storeFin)
open Templates.UnaryWord (q6 q7 q8 q9 q10 Pres)
open InlineScalarOps (swOp)
open InlineConvOps (unaryStraight_both)
open InlineWordOps (encode_bytes_length)
open InlineOps (InlineTbl)
open InlineTblBnd (TblBnd)
open CodeSizeCompile (wideSum_of_smallP)
open MacroWord.Nav (fits_mono)
open MacroWord.Ser (sEnc)
open Touched.Basic (InstrTouchedBelow InstrsTouchedBelow instrsTouchedBelow_append
  storeSlot_instrsTouchedBelow InlineOp.OKT InlineTbl.OKT)

local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "rg" c:term:max r:term:max : term => `(($c).data.regs $r)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

private theorem sub_div_self' (x y : Nat) : (y - x) / (y - x) = if x < y then 1 else 0 := by
  split; exact Nat.div_self (by omega); rw [show y - x = 0 by omega]
private theorem div_self_ind (y : Nat) : y / y = if 0 < y then 1 else 0 := by simpa using sub_div_self' 0 y

@[expose] def cscLoadCode (dst : Nat) : List (RAMInstr numRegs) :=
  loadSlot r5 r4 (dst + 1) ++
    [.load r2 r5, .load r2 r2, .const q6 1, .bin .add r4 r5 q6, .load r3 r4, .bin .div q7 r3 r3,
     .bin .sub q8 q6 q7, .bin .mul r3 q7 r3, .bin .mul r5 q8 r5, .bin .add r3 r3 r5, .load r3 r3, .load r3 r3]

@[expose] def cscCalcCode : List (RAMInstr numRegs) :=
  [.const q9 9, .bin .sub r2 r2 q6, .bin .div r2 r2 q9, .bin .sub r3 r3 q6, .bin .div r3 r3 q9,
   .const q9 8, .bin .add q9 q9 q9, .bin .add q9 q9 q9, .bin .shiftLeft q9 q6 q9, .const q10 11,
   .bin .shiftLeft q10 q6 q10, .bin .sub q10 q9 q10, .bin .sub r4 q9 r2, .bin .div r2 r4 r4,
   .bin .sub r5 q10 r3, .bin .div r3 r5 r5, .bin .mul r3 q7 r3, .bin .add r3 q8 r3, .bin .mul r2 r2 r3]

@[expose] def checkShortCtFin (dst : Nat) : List (RAMInstr numRegs) :=
  cscLoadCode dst ++ cscCalcCode ++ storeSlot r2 r4 dst

section Table

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]
local notation "sE" => @sEnc (atomicSig ℓ Pt) _

@[expose] def atomicCheckShortCtTbl : InlineTbl (atomicPureOps ℓ Pt)
  | .checkShortCiphertext => some (swOp (O := atomicPureOps ℓ Pt) .checkShortCiphertext checkShortCtFin 37)
  | _ => none

private theorem checkShortCt_both (w B : Nat) (hw : 64 ≤ w) :
    (swOp (O := atomicPureOps ℓ Pt) .checkShortCiphertext checkShortCtFin 37).OK w sE B ∧
      InlineOp.OKT w sE B (swOp (O := atomicPureOps ℓ Pt) .checkShortCiphertext checkShortCtFin 37) :=
  unaryStraight_both (O := atomicPureOps ℓ Pt) (o := .checkShortCiphertext)
    (fun dst _ => checkShortCtFin dst) 37 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => 37) (fun _ => le_rfl)
    fun dst room _ hb ⟨ct, inner?⟩ c hrm ⟨hdr, _, hbh, hfit⟩ hrep => by
      obtain ⟨hx0, -, hx2, ⟨-, hf_hc, hmc, _, hpc_lt, _⟩, hropt⟩ := hrep
      set x := mm c (rfp c + (dst + 1)) with hx_def; clear_value x
      set p := mm c (x + 1); set k := if 0 < p then 1 else 0; set q := if 0 < p then p else x
      have hmem_pc : mm c (mm c x) = 9 * ct.length + 1 := hmc.trans (encode_bytes_length ct)
      rw [← hmc] at hf_hc
      have ⟨hf_popt, hf_hi, hq_lt, hmq_lt, hres⟩ :
          Fits w p ∧ Fits w (mm c (mm c q)) ∧ q < rhp c + 37 ∧ mm c q < rhp c + 37 ∧
          ((if ct.length < 2 ^ 32 then 1 else 0) * ((1 - k) + k * (if (mm c (mm c q) - 1) / 9 < 2 ^ 32 - 2048 then 1 else 0)) =
            if (atomicPureOps ℓ Pt).eval .checkShortCiphertext (ct, inner?) then 1 else 0) := by
        cases inner? with
        | none =>
          have hp0 : p = 0 := hropt
          refine ⟨hp0 ▸ fits_mono hfit (by omega), by simp [q, hp0, hf_hc], by simp [q, hp0]; omega, by simp [q, hp0]; omega, ?_⟩
          change _ = if (shortCiphertext ct && true) = true then 1 else 0; simp [k, hp0, shortCiphertext]
        | some i =>
          obtain ⟨hp0, -, hph, -, hf_hi, hmi, _, hpi_lt, _⟩ := hropt
          have hmem_pi : mm c (mm c p) = 9 * i.length + 1 := hmi.trans (encode_bytes_length i)
          rw [← hmi] at hf_hi; change 0 < p at hp0
          refine ⟨fits_mono hfit (by omega), by simp [q, hp0, hf_hi], by simp [q, hp0]; omega, by simp [q, hp0]; omega, ?_⟩
          change _ = if (shortCiphertext ct && decide (i.length + 2048 < 2 ^ 32)) = true then 1 else 0
          simp only [k, q, hp0, ↓reduceIte, hmem_pi, shortCiphertext, Bool.and_eq_true, decide_eq_true_eq]
          rw [show (9 * i.length + 1 - 1) / 9 = i.length by omega]; split_ifs <;> omega
      obtain ⟨cL, hcL, sL, tL, rL2, rL3, rL6, rL7, rL8, fL, hL, mL⟩ : ∃ cL, execs (cscLoadCode dst) c = cL ∧
          SafeAll w (cscLoadCode dst) c ∧ InstrsTouchedBelow (rhp c + 37) (cscLoadCode dst) c ∧
          rg cL r2 = mm c (mm c x) ∧ rg cL r3 = mm c (mm c q) ∧ rg cL q6 = 1 ∧ rg cL q7 = k ∧ rg cL q8 = 1 - k ∧ Pres c cL := by
        refine ⟨_, rfl, ?_⟩
        have hb1 : rfp c + (dst + 1) < rhp c + 37 := by omega
        have hb2 : x + 1 < rhp c + 37 := by omega
        have hb3 : mm c x < rhp c + 37 := by omega
        exec_simp [cscLoadCode, loadSlot, Pres, InstrsTouchedBelow, InstrTouchedBelow,
          List.cons_append, List.nil_append, div_self_ind, ← hx_def]
        dsimp only [p, k, q] at hf_popt hf_hi hq_lt hmq_lt ⊢; unfold Fits at *
        rcases Nat.eq_zero_or_pos (mm c (x + 1)) with hp0 | hp0
        · simp only [hp0, lt_self_iff_false, ↓reduceIte, Nat.zero_mul, Nat.sub_zero, Nat.one_mul, Nat.zero_add] at hf_hi hq_lt hmq_lt ⊢
          and_intros <;> first | trivial | rfl | omega
        · simp only [hp0, ↓reduceIte, Nat.one_mul, Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hf_hi hq_lt hmq_lt ⊢
          and_intros <;> first | trivial | rfl | omega
      have ⟨sC, tC, rC2, fC, hC, mC⟩ :
          SafeAll w cscCalcCode cL ∧ InstrsTouchedBelow (rhp c + 37) cscCalcCode cL ∧
          rg (execs cscCalcCode cL) r2 = (if (mm c (mm c x) - 1) / 9 < 2 ^ 32 then 1 else 0) *
            ((1 - k) + k * (if (mm c (mm c q) - 1) / 9 < 2 ^ 32 - 2048 then 1 else 0)) ∧ Pres cL (execs cscCalcCode cL) := by
        have hpow : (2 : Nat) ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
        have hdiv1 : (mm c (mm c x) - 1) / 9 ≤ mm c (mm c x) := Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
        have hdiv2 : (mm c (mm c q) - 1) / 9 ≤ mm c (mm c q) := Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
        have hk : k = 0 ∨ k = 1 := by dsimp only [k]; split_ifs <;> simp
        exec_simp [cscCalcCode, Pres, InstrsTouchedBelow, InstrTouchedBelow, rL2, rL3, rL6, rL7, rL8, sub_div_self', Nat.shiftLeft_eq]
        rw [show 1 * 2 ^ (8 + 8 + (8 + 8)) = 2 ^ 32 by norm_num, show 1 * 2 ^ 11 = 2048 by norm_num]
        unfold Fits at hf_hc hf_hi ⊢; have h2_64 : (2 : Nat) ^ 32 < 2 ^ 64 := by norm_num
        generalize (mm c (mm c x) - 1) / 9 = lc at hdiv1 ⊢; generalize (mm c (mm c q) - 1) / 9 = li at hdiv2 ⊢
        rcases hk with hk | hk <;> simp only [hk] <;> (try and_intros) <;> (try split_ifs) <;> first | trivial | omega
      have hex := (execs_append (cscLoadCode dst) cscCalcCode c).trans (by rw [hcL])
      have hsf := storeFin (enc := sE) (t := .bool) (cscLoadCode dst ++ cscCalcCode) r2 (by decide)
        hb dst ((atomicPureOps ℓ Pt).eval .checkShortCiphertext (ct, inner?)) c
        ((safeAll_append _ _ _ _).2 ⟨sL, hcL ▸ sC⟩) (fits_mono hfit (by omega)) (fits_mono hfit (by omega))
        (by rw [hex, fC, fL]) (by rw [hex, hC, hL]) (by rw [hex, hC, hL]; omega) (fun _ _ => by rw [hex, mC, mL])
        (by change rg (execs (cscLoadCode dst ++ cscCalcCode) c) r2 = _; rw [hex, rC2]
            rw [show (mm c (mm c x) - 1) / 9 = ct.length by rw [hmem_pc]; omega]; exact hres)
      refine ⟨hsf.1, ?_, by simpa [checkShortCtFin, cscLoadCode, cscCalcCode] using hsf.2⟩
      simp only [checkShortCtFin, instrsTouchedBelow_append, execs_append, hcL]
      exact ⟨⟨tL, tC⟩, storeSlot_instrsTouchedBelow r2 r4 dst (by decide) (by rw [fC, fL]; omega)⟩

theorem atomicCheckShortCtTbl_OK (w B : Nat) (hw : 64 ≤ w) : (atomicCheckShortCtTbl ℓ Pt).OK w sE B :=
  fun o _ h => by cases o with | checkShortCiphertext => cases h; exact (checkShortCt_both ℓ Pt w B hw).1 | _ => cases h

theorem atomicCheckShortCtTbl_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w sE B (atomicCheckShortCtTbl ℓ Pt) := fun o _ h => by
  cases o with | checkShortCiphertext => cases h; exact (checkShortCt_both ℓ Pt w B hw).2 | _ => cases h

omit [BitCodec Pt] in
theorem atomicCheckShortCtTbl_covers : (atomicCheckShortCtTbl ℓ Pt).Covers .checkShortCiphertext := Option.some_ne_none _

omit [BitCodec Pt] in
theorem atomicCheckShortCtTbl_bnd {N : Nat} (hN : 15 ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicCheckShortCtTbl ℓ Pt) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 37 N (fun _ => 0) :=
  TblBnd.of_entry fun o _ h => by
    cases o with
    | checkShortCiphertext =>
      cases h
      exact TblBnd.unEntry (fun _ => le_trans (by simp [AtomicPureOp.cost]) (Nat.le_add_right _ _)) (by omega) le_rfl
        fun _ _ _ hd _ => ⟨rfl, (wideSum_of_smallP hN (by smallp_auto)).le⟩
    | _ => cases h

omit [BitCodec Pt] in
theorem atomicCheckShortCtTbl_bnd16 {N : Nat} (hN : 15 ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicCheckShortCtTbl ℓ Pt) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 48 N (fun _ => 16) :=
  (atomicCheckShortCtTbl_bnd ℓ Pt hN s).mono (fun _ _ => le_rfl) le_rfl (by omega) (fun _ => by omega)

end Table
end Computational.Proofs.WordRAM.Compile.InlineCheckShortCt
