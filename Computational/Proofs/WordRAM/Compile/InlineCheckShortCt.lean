/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineScalarOps  -- proof-setup: allow-public-import

/-!
# Inline `checkShortCiphertext` entry (lane L1b)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineCheckShortCt

open _root_.MainSecurity (BitCodec RAMInstr RAMCfg RAMData RAMBinOp Fits)
open _root_.ReductionDsl (AtomicPureOp AtomicSort atomicSig atomicPureOps)
open CryptoVerification.E2E (shortCiphertext)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll safeAll_append
  execs_append loadSlot storeSlot)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (r2 r3 r4 r5 storeFin)
open Computational.Proofs.WordRAM.Compile.Templates.ScalarWord (q6 q7 q8 q9 q10 Pres sub_div_self' gen_sw)
open Computational.Proofs.WordRAM.Compile.InlineScalarOps (swOp fits_le)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_bytes_length)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP FinW genW_un wideSum_of_smallP)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)

theorem div_self_ind (y : Nat) : y / y = if 0 < y then 1 else 0 := by simpa using sub_div_self' 0 y

@[expose] def cscLoadCode (dst : Nat) : List (RAMInstr numRegs) :=
  loadSlot r5 r4 (dst + 1) ++
    [.load r2 r5, .load r2 r2, .const q6 1, .bin .add r4 r5 q6, .load r3 r4,
      .bin .div q7 r3 r3, .bin .sub q8 q6 q7, .bin .mul r3 q7 r3, .bin .mul r5 q8 r5,
      .bin .add r3 r3 r5, .load r3 r3, .load r3 r3]

@[simp] theorem cscLoadCode_length (dst : Nat) : (cscLoadCode dst).length = 15 := rfl

theorem cscLoad_facts {w : Nat} (dst : Nat) (c : RAMCfg numRegs)
    (hd1 : Fits w (dst + 1)) (hfa1 : Fits w (c.data.regs regFp + (dst + 1))) (hf1 : Fits w 1)
    (hx : Fits w (c.data.mem (c.data.regs regFp + (dst + 1))))
    (hx1 : Fits w (c.data.mem (c.data.regs regFp + (dst + 1)) + 1))
    (hopt : Fits w (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1))) :
    let x := c.data.mem (c.data.regs regFp + (dst + 1)); let p_opt := c.data.mem (x + 1)
    let k := if 0 < p_opt then 1 else 0; let q := if 0 < p_opt then p_opt else x
    SafeAll w (cscLoadCode dst) c ∧
    (execs (cscLoadCode dst) c).data.regs r2 = c.data.mem (c.data.mem x) ∧
    (execs (cscLoadCode dst) c).data.regs r3 = c.data.mem (c.data.mem q) ∧
    (execs (cscLoadCode dst) c).data.regs q6 = 1 ∧ (execs (cscLoadCode dst) c).data.regs q7 = k ∧
    (execs (cscLoadCode dst) c).data.regs q8 = 1 - k ∧ Pres c (execs (cscLoadCode dst) c) := by
  dsimp only; unfold cscLoadCode
  simp only [SafeAll, Safe, execs, exec, RAMData.set, RAMBinOp.eval, Pres, Function.update_apply,
    q6, q7, q8, r2, r3, r4, r5, regFp, regHp, loadSlot, List.cons_append, List.nil_append,
    Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true, Nat.reduceEqDiff, div_self_ind] at *
  unfold Fits at *; and_intros <;> first | rfl | assumption | (split_ifs <;> simp_all)

@[expose] def cscCalcCode : List (RAMInstr numRegs) :=
  [.const q9 9, .bin .sub r2 r2 q6, .bin .div r2 r2 q9, .bin .sub r3 r3 q6, .bin .div r3 r3 q9,
    .const q9 8, .bin .add q9 q9 q9, .bin .add q9 q9 q9, .bin .shiftLeft q9 q6 q9,
    .const q10 11, .bin .shiftLeft q10 q6 q10, .bin .sub q10 q9 q10,
    .bin .sub r4 q9 r2, .bin .div r2 r4 r4, .bin .sub r5 q10 r3, .bin .div r3 r5 r5,
    .bin .mul r3 q7 r3, .bin .add r3 q8 r3, .bin .mul r2 r2 r3]

@[simp] theorem cscCalcCode_length : cscCalcCode.length = 19 := rfl

theorem cscCalc_facts {w : Nat} (hw : 64 ≤ w) (c : RAMCfg numRegs) {hc hi k : Nat}
    (h2 : c.data.regs r2 = hc) (h3 : c.data.regs r3 = hi)
    (h6 : c.data.regs q6 = 1) (h7 : c.data.regs q7 = k) (h8 : c.data.regs q8 = 1 - k)
    (hfhc : Fits w hc) (hfhi : Fits w hi) (hk : k ≤ 1) :
    SafeAll w cscCalcCode c ∧
    (execs cscCalcCode c).data.regs r2 =
      (if (hc - 1) / 9 < 2 ^ 32 then 1 else 0) * ((1 - k) + k * (if (hi - 1) / 9 < 2 ^ 32 - 2048 then 1 else 0)) ∧
    Pres c (execs cscCalcCode c) := by
  have hpow : (2 : Nat) ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num : 0 < 2) hw
  have hdiv1 : (hc - 1) / 9 ≤ hc := Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
  have hdiv2 : (hi - 1) / 9 ≤ hi := Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
  unfold cscCalcCode
  simp only [SafeAll, Safe, execs, exec, RAMData.set, RAMBinOp.eval, Pres, Function.update_apply,
    q6, q7, q8, q9, q10, r2, r3, r4, r5, regFp, regHp, Fin.mk.injEq, reduceCtorEq, ↓reduceIte, and_true, Nat.reduceEqDiff]
  simp only [q6, q7, q8, r2, r3] at h2 h3 h6 h7 h8; rw [h2, h3, h6, h7, h8]
  simp only [sub_div_self', Nat.shiftLeft_eq]
  rw [show 1 * 2 ^ (8 + 8 + (8 + 8)) = 2 ^ 32 by norm_num, show 1 * 2 ^ 11 = 2048 by norm_num]
  unfold Fits at hfhc hfhi ⊢; have h2_64 : (2 : Nat) ^ 32 < 2 ^ 64 := by norm_num
  generalize (hc - 1) / 9 = lc at hdiv1 ⊢; generalize (hi - 1) / 9 = li at hdiv2 ⊢
  and_intros <;> (try split_ifs) <;> omega

@[expose] def checkShortCtFin (dst : Nat) : List (RAMInstr numRegs) :=
  cscLoadCode dst ++ cscCalcCode ++ storeSlot r2 r4 dst

@[simp] theorem checkShortCtFin_length (dst : Nat) : (checkShortCtFin dst).length = 37 := rfl

section Table

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

theorem bytes_blob_hdr {w hb hp p : Nat} {mem : Nat → Nat} {bs : List (BitVec 8)}
    (h : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb hp mem (.base (.bytes 32)) bs p) :
    0 < p ∧ p < hp ∧ Fits w (mem p) ∧ mem p = 9 * bs.length + 1 :=
  let ⟨hp0, hf, hm, _, hph, _⟩ := h; ⟨hp0, by omega, hm ▸ hf, hm.trans (encode_bytes_length bs)⟩

theorem checkShortCt_hF {w : Nat} (hw : 64 ≤ w) (hb dst room : Nat) (c : RAMCfg numRegs)
    (v : ((atomicPureOps ℓ Pt).dom AtomicPureOp.checkShortCiphertext).denote) (hroom : 2 ≤ room)
    (hk : ∀ k, k < room → Fits w (dst + k) ∧ Fits w (c.data.regs regFp + (dst + k)))
    (hj : ∀ j, j ≤ 37 → Fits w (c.data.regs regHp + j)) (_hb0 : 0 < hb)
    (_hfb : c.data.regs regFp + dst + room ≤ hb) (_hbh : hb ≤ c.data.regs regHp)
    (hrep : Repr w (@sEnc (atomicSig ℓ Pt) _) hb (c.data.regs regHp) c.data.mem
      ((atomicPureOps ℓ Pt).dom AtomicPureOp.checkShortCiphertext) v (c.data.mem (c.data.regs regFp + (dst + 1)))) :
    SafeAll w (checkShortCtFin dst) c ∧
    FinPost w (@sEnc (atomicSig ℓ Pt) _) .bool hb dst 37
      ((atomicPureOps ℓ Pt).eval AtomicPureOp.checkShortCiphertext v) c (execs (checkShortCtFin dst) c) := by
  obtain ⟨ct, inner?⟩ := v
  obtain ⟨hfd0, hfa0⟩ := hk 0 (by omega); simp only [Nat.add_zero] at hfd0 hfa0
  obtain ⟨hfd1, hfa1⟩ := hk 1 (by omega)
  have hf0 : Fits w 0 := fits_le (by omega) hfd1; have hf1 : Fits w 1 := fits_le (by omega) hfd1
  have hhp : Fits w (c.data.regs regHp) := by simpa using hj 0 (by omega)
  set x := c.data.mem (c.data.regs regFp + (dst + 1)) with hx_def
  obtain ⟨hx0, -, hx2, hrc, hropt⟩ := hrep; dsimp only at hrc hropt
  obtain ⟨-, hpc_lt, hf_hc, hmem_pc⟩ := bytes_blob_hdr ℓ Pt hrc
  have hopt_cases : Fits w (c.data.mem (x + 1)) ∧
      Fits w (c.data.mem (c.data.mem (if 0 < c.data.mem (x + 1) then c.data.mem (x + 1) else x))) ∧
      ((if ct.length < 2 ^ 32 then 1 else 0) * ((1 - (if 0 < c.data.mem (x + 1) then 1 else 0)) +
          (if 0 < c.data.mem (x + 1) then 1 else 0) *
            (if (c.data.mem (c.data.mem (if 0 < c.data.mem (x + 1) then c.data.mem (x + 1) else x)) - 1) / 9 < 2 ^ 32 - 2048 then 1 else 0)) =
        if ((atomicPureOps ℓ Pt).eval AtomicPureOp.checkShortCiphertext (ct, inner?)) then 1 else 0) := by
    cases inner? with
    | none =>
      rw [show c.data.mem (x + 1) = 0 from hropt]; refine ⟨hf0, hf_hc, ?_⟩
      change (if ct.length < 2 ^ 32 then 1 else 0) * ((1 - if 0 < 0 then 1 else 0) + (if 0 < 0 then 1 else 0) * _) =
        if (shortCiphertext ct && true) = true then 1 else 0
      simp only [Nat.lt_irrefl, ↓reduceIte, shortCiphertext, Bool.and_true, decide_eq_true_eq]; omega
    | some i =>
      obtain ⟨hp0, -, hph, hri⟩ := hropt; obtain ⟨-, -, hf_hi, hmem_pi⟩ := bytes_blob_hdr ℓ Pt hri
      refine ⟨fits_le (by omega) hhp, by simp only [hp0, ↓reduceIte]; exact hf_hi, ?_⟩
      change (if ct.length < 2 ^ 32 then 1 else 0) * _ = if (shortCiphertext ct && decide (i.length + 2048 < 2 ^ 32)) = true then 1 else 0
      simp only [hp0, ↓reduceIte, hmem_pi, shortCiphertext, Bool.and_eq_true, decide_eq_true_eq]
      rw [show (9 * i.length + 1 - 1) / 9 = i.length by omega]; split_ifs <;> omega
  obtain ⟨hf_popt, hf_hi, hres_eq⟩ := hopt_cases
  obtain ⟨sL, rL2, rL3, rL6, rL7, rL8, fL, hL, mL⟩ := cscLoad_facts dst c hfd1 hfa1 hf1 (fits_le (by omega) hhp) (fits_le (by omega) hhp) hf_popt
  obtain ⟨sC, rC2, fC, hC, mC⟩ := cscCalc_facts hw (execs (cscLoadCode dst) c) rL2 rL3 rL6 rL7 rL8 hf_hc hf_hi (by split_ifs <;> omega)
  have hex := execs_append (cscLoadCode dst) cscCalcCode c
  simpa [checkShortCtFin] using storeFin (enc := @sEnc (atomicSig ℓ Pt) _) (t := .bool)
    (cscLoadCode dst ++ cscCalcCode) r2 (by decide) hb dst ((atomicPureOps ℓ Pt).eval .checkShortCiphertext (ct, inner?)) c
    ((safeAll_append _ _ _ _).2 ⟨sL, sC⟩) hfd0 hfa0 (by rw [hex, fC, fL]) (by rw [hex, hC, hL]) (by rw [hex, hC, hL]; omega)
    (fun _ _ => by rw [hex, mC, mL]) (by
      change (execs (cscLoadCode dst ++ cscCalcCode) c).data.regs r2 = _
      rw [hex, rC2]; simp only [← hx_def]; rw [show (c.data.mem (c.data.mem x) - 1) / 9 = ct.length by rw [hmem_pc]; omega]; exact hres_eq)

omit [BitCodec Pt] in
theorem finW_checkShortCt {N : Nat} (hN : 15 ≤ N) : FinW N (fun _ dst _ => checkShortCtFin dst) 37 2 0 :=
  fun _ _ _ hd _ => ⟨rfl, by beta_reduce; rw [wideSum_of_smallP hN]; simp only [checkShortCtFin, cscLoadCode, cscCalcCode, loadSlot, storeSlot, List.cons_append, List.nil_append, SmallP, SmallF, true_and, and_true]; omega⟩

@[expose] def atomicCheckShortCtTbl : InlineTbl (atomicPureOps ℓ Pt)
  | .checkShortCiphertext => some (swOp (O := atomicPureOps ℓ Pt) .checkShortCiphertext checkShortCtFin 37)
  | _ => none

theorem atomicCheckShortCtTbl_OK (w B : Nat) (hw : 64 ≤ w) :
    (atomicCheckShortCtTbl ℓ Pt).OK w (@sEnc (atomicSig ℓ Pt) _) B := by
  intro o io h; unfold atomicCheckShortCtTbl at h; split at h <;> cases h
  exact fun _ _ => gen_sw (O := atomicPureOps ℓ Pt) .checkShortCiphertext checkShortCtFin 37 checkShortCtFin_length (checkShortCt_hF ℓ Pt hw)

omit [BitCodec Pt] in
theorem atomicCheckShortCtTbl_covers : (atomicCheckShortCtTbl ℓ Pt).Covers .checkShortCiphertext := by
  simp [InlineTbl.Covers, atomicCheckShortCtTbl]

omit [BitCodec Pt] in
theorem atomicCheckShortCtTbl_bnd {N : Nat} (hN : 15 ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicCheckShortCtTbl ℓ Pt) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 37 N (fun _ => 0) where
  x_le o io h v := by unfold atomicCheckShortCtTbl at h; split at h <;> cases h; refine le_trans ?_ (Nat.le_add_right _ _); simp [swOp, AtomicPureOp.cost]
  req_le o io h ra := by unfold atomicCheckShortCtTbl at h; split at h <;> cases h; show max 2 (ra + 1) ≤ ra + 7; omega
  len_le o io h la := by unfold atomicCheckShortCtTbl at h; split at h <;> cases h; exact le_rfl
  genW o io h ga la ra La hA := by unfold atomicCheckShortCtTbl at h; split at h <;> cases h; rw [Nat.zero_add]; exact genW_un hA (finW_checkShortCt hN) le_rfl

omit [BitCodec Pt] in
theorem atomicCheckShortCtTbl_bnd16 {N : Nat} (hN : 15 ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicCheckShortCtTbl ℓ Pt) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 48 N (fun _ => 16) :=
  (atomicCheckShortCtTbl_bnd ℓ Pt hN s).mono (fun _ _ => le_rfl) le_rfl (by omega) (fun _ => by omega)

end Table

end Computational.Proofs.WordRAM.Compile.InlineCheckShortCt
