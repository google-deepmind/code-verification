/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.ConvFin -- proof-setup: allow-public-import

/-! # Macro-free lexicographic byte-list comparison (`ltFin`, lane L1e) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.BytesLt

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp Fits wordsFor unpackWords)
open CryptoVerification.LibsignalSpqrV1 (bytesLt)
open RamLib.Spec (BlockAt)
open RamLib.Instr (goto condHolds)
open Interface (numRegs regHp regFp BlobAt)
open Prims (exec execs SafeAll Safe execs_queries execs_append safeAll_append)
open MacroWord.Nav (fits_mono)
open Templates.BitStream (sb rdVal rdVal_lt rdVal_sb unpackWords_eq_iff_sb testBit_false_of_lt_pow)
open Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3 u4 u5 rdCode rd_facts rdCode_tch fits_two_pow_le forLoop_detBT4)
open Templates.ConvFin (frameF frameF_length frameF_getElem encode_bytes_frameF closeCode closeCode_detBT4
  openLoopClose_detBT4 mask_eq div_le_wordsFor)
open Touched.Basic (InstrTouchedBelow InstrsTouchedBelow instrsTouchedBelow_append)
open RamSymExec.DetBT4 (DetBT4Ex maxFields detBT4_straight_reflective)

local notation "Cfg" => RAMCfg numRegs
local notation "Instr" => RAMInstr numRegs
local notation "BV8" => List (BitVec 8)
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "rg" c:term:max r:term:max : term => `(($c).data.regs $r)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

local macro "lt_ev" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp +decide only [SafeAll, Safe, InstrsTouchedBelow, InstrTouchedBelow, execs, exec, RAMBinOp.eval,
    _root_.MainSecurity.RAMData.set, Function.update_apply, ite_true, ite_false, true_and, and_true, $ls,*])

section Pure

@[expose] def fv (x : BV8) (i : Nat) : Nat := if h : i < x.length then 2 * x[i].toNat + 1 else 0
@[expose] def ltIters : BV8 → BV8 → Nat
  | a :: xs, b :: ys => if a = b then ltIters xs ys + 1 else 1
  | [], _ | _ :: _, [] => 1
private def cmpV (ga gb : Nat) : Nat := if ga = gb ∧ ga ≠ 0 then 512 else if ga < gb then 1 else 0
@[expose] def ansV (x y : BV8) : Nat := if bytesLt x y then 1 else 0

private theorem fv_lt (x : BV8) (i : Nat) : fv x i < 512 := by unfold fv; split; · have := x[i].isLt; omega
                                                               · omega

theorem ltIters_spec : ∀ (x y : BV8),
    1 ≤ ltIters x y ∧ ltIters x y ≤ x.length + 1 ∧ ltIters x y ≤ y.length + 1 ∧
    (∀ i, i + 1 < ltIters x y → fv x i = fv y i ∧ fv x i ≠ 0) ∧
    ¬(fv x (ltIters x y - 1) = fv y (ltIters x y - 1) ∧ fv x (ltIters x y - 1) ≠ 0) ∧
    bytesLt x y = decide (fv x (ltIters x y - 1) < fv y (ltIters x y - 1))
  | [], [] | [], _ :: _ | _ :: _, [] => by simp [ltIters, fv, bytesLt]
  | a :: xs, b :: ys => by
    by_cases hab : a = b
    · subst hab; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ltIters_spec xs ys
      obtain ⟨K, hKe⟩ : ∃ K, ltIters xs ys = K + 1 := ⟨ltIters xs ys - 1, by omega⟩
      have hfvS : ∀ (z : BV8) (j : Nat), fv (a :: z) (j + 1) = fv z j := fun z j => by unfold fv; by_cases h : j < z.length <;> simp [h]
      simp only [ltIters, ↓reduceIte, hKe, Nat.add_sub_cancel, List.length_cons, bytesLt, BitVec.lt_def, lt_irrefl, hfvS] at h2 h3 h4 h5 h6 ⊢
      refine ⟨by omega, by omega, by omega, fun i hi => ?_, h5, h6⟩
      cases i with | zero => simp [fv] | succ i => rw [hfvS, hfvS]; exact h4 i (by omega)
    · have hne : a.toNat ≠ b.toNat := fun h => hab (BitVec.eq_of_toNat_eq h)
      simp only [ltIters, hab, ↓reduceIte, Nat.sub_self, fv, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero, bytesLt, BitVec.lt_def]
      refine ⟨le_rfl, by omega, by omega, fun _ hi => by omega, by omega, ?_⟩
      by_cases h1 : a.toNat < b.toNat <;> simp [h1, show ¬ b.toNat < a.toNat ↔ a.toNat < b.toNat by omega]

theorem ltIters_le_left (x y : BV8) : ltIters x y ≤ x.length + 1 := (ltIters_spec x y).2.1
theorem ltIters_le_right (x y : BV8) : ltIters x y ≤ y.length + 1 := (ltIters_spec x y).2.2.1

private theorem cmpV_iter (x y : BV8) (i : Nat) (hi : i + 1 ≤ ltIters x y) :
    cmpV (fv x i) (fv y i) = if i + 1 = ltIters x y then ansV x y else 512 := by
  obtain ⟨_, _, _, h4, h5, h6⟩ := ltIters_spec x y; unfold cmpV ansV
  by_cases hl : i + 1 = ltIters x y
  · have : i = ltIters x y - 1 := by omega
    subst this; simp only [h5, hl, h6, ↓reduceIte]; by_cases h : fv x (ltIters x y - 1) < fv y (ltIters x y - 1) <;> simp [h]
  · obtain ⟨e, ne⟩ := h4 i (by omega); rw [e] at ne; simp [hl, e, ne]

private theorem cmp_eq (ga gb : Nat) (ha : ga < 512) (hb : gb < 512) :
    ((ga + 511) >>> 9 - (ga - gb + (gb - ga) + 511) >>> 9) <<< 9 + (gb - ga + 511) >>> 9 = cmpV ga gb := by
  simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reducePow]; unfold cmpV; split_ifs <;> omega

private theorem encode_bytes_eq (x : BV8) :
    BitCodec.encode x = frameF x.length (fun j => (x.getD (j / 8) 0).getLsbD (j % 8)) :=
  encode_bytes_frameF x _ fun j hj i hi => by
    rw [show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

private theorem enc_getD (x : BV8) (t : Nat) (ht : t < 9 * x.length + 1) :
    (BitCodec.encode x).getD t false = if t = 9 * x.length then false else if t % 9 = 0 then true
      else (x.getD ((8 * (t / 9) + t % 9 - 1) / 8) 0).getLsbD ((8 * (t / 9) + t % 9 - 1) % 8) := by
  rw [encode_bytes_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [frameF_length]; exact ht),
    Option.getD_some, frameF_getElem]

private theorem read_fv {w : Nat} (hw : 9 ≤ w) (mem : Nat → Nat) (a : Nat) (x : BV8)
    (hsb : ∀ j, j < 9 * x.length + 1 → sb w mem a j = (BitCodec.encode x).getD j false) (i : Nat) (hi : i ≤ x.length) :
    rdVal w (mem (a + 9 * i / w)) (mem (a + 9 * i / w + 1)) (9 * i % w) 9 *
      (rdVal w (mem (a + 9 * i / w)) (mem (a + 9 * i / w + 1)) (9 * i % w) 9 &&& 1) = fv x i := by
  have hbit := fun t ht => rdVal_sb (by omega : 0 < w) mem a (9 * i) 9 t hw ht
  have hglt := rdVal_lt (w := w) (mem (a + 9 * i / w)) (mem (a + 9 * i / w + 1)) (9 * i % w) 9 hw
  generalize rdVal w (mem (a + 9 * i / w)) (mem (a + 9 * i / w + 1)) (9 * i % w) 9 = g at hbit hglt ⊢
  have h0 : g.testBit 0 = decide (i < x.length) := by
    rw [hbit 0 (by norm_num), Nat.add_zero, hsb _ (by omega), enc_getD x _ (by omega)]
    by_cases h : i = x.length; · subst h; simp
    · simp [show 9 * i ≠ 9 * x.length by omega, show i < x.length by omega]
  have hmsk : g * (g &&& 1) = if g % 2 = 1 then g else 0 := by
    rw [Nat.and_one_is_mod]; rcases Nat.mod_two_eq_zero_or_one g with h | h <;> simp [h]
  rw [hmsk]; rcases Nat.lt_or_ge i x.length with hlt | hge
  · have hodd : g % 2 = 1 := by simpa [hlt, Nat.testBit_zero] using h0
    have hb8 : x[i].toNat < 256 := x[i].isLt
    have hgv : g = 2 * x[i].toNat + 1 := Nat.eq_of_testBit_eq fun t => by
      rcases Nat.lt_or_ge t 9 with ht | ht
      · rcases t with _ | s
        · rw [h0]; simp [hlt, Nat.testBit_zero]
        · rw [hbit _ ht, hsb _ (by omega), enc_getD x _ (by omega)]
          simp only [show 9 * i + (s + 1) ≠ 9 * x.length by omega, show (9 * i + (s + 1)) % 9 ≠ 0 by omega, ↓reduceIte,
            show 8 * ((9 * i + (s + 1)) / 9) + (9 * i + (s + 1)) % 9 - 1 = 8 * i + s by omega, show (8 * i + s) / 8 = i by omega,
            show (8 * i + s) % 8 = s by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
            Nat.testBit_succ, show (2 * x[i].toNat + 1) / 2 = x[i].toNat by omega]; rfl
      · rw [testBit_false_of_lt_pow hglt ht, testBit_false_of_lt_pow (R := 9) (by omega) ht]
    simp [hgv, fv, hlt]
  · have : g % 2 ≠ 1 := by simpa [show ¬ i < x.length by omega, Nat.testBit_zero] using h0
    simp [this, fv, show ¬ i < x.length by omega]

end Pure

section Code

@[expose] def ltOpen (w dst : Nat) : List Instr :=
  [.const u1 dst, .bin .add u1 regFp u1, .const u2 1, .bin .add u1 u1 u2, .load u1 u1, .load xD u1,
   .bin .add xD xD u2, .bin .add u1 u1 u2, .load xE u1, .bin .add xE xE u2, .const xW w, .const u3 (w - 1),
   .bin .shiftLeft xMask u2 u3, .bin .sub xMask xMask u2, .bin .add xMask xMask xMask, .bin .add xMask xMask u2,
   .const xB 511, .const xF 512, .const xS 0]
@[expose] def selX : List Instr := [.copy xA xD]
@[expose] def midCode : List Instr := [.copy xP u3, .copy xA xE]
@[expose] def mskCode : List Instr := [.const u4 1, .bin .and u5 xP u4, .bin .mul xP xP u5, .bin .and u5 u3 u4, .bin .mul u3 u3 u5]
@[expose] def cmpCode : List Instr :=
  [.bin .sub u1 u3 xP, .bin .sub u2 xP u3, .bin .add u2 u2 u1, .const u4 9, .bin .add u1 u1 xB,
   .bin .shiftRight u1 u1 u4, .bin .add u2 u2 xB, .bin .shiftRight u2 u2 u4, .bin .add u3 xP xB,
   .bin .shiftRight u3 u3 u4, .bin .sub u3 u3 u2, .bin .shiftLeft u3 u3 u4, .bin .add xF u3 u1]
@[expose] def stepS : List Instr := [.const u5 9, .bin .add xS xS u5]
@[expose] def lbody : List Instr := selX ++ rdCode ++ midCode ++ rdCode ++ mskCode ++ cmpCode ++ stepS
@[expose] def ltLoop (oL : Nat) : List Instr := .branch (.lt xF xB) (oL + 63) :: lbody ++ [.jump oL]
@[expose] def ltClose (dst : Nat) : List Instr := closeCode dst
@[expose] def ltFin (w dst oF : Nat) : List Instr := ltOpen w dst ++ (ltLoop (oF + 19) ++ ltClose dst)
@[simp] theorem ltFin_length (w dst oF : Nat) : (ltFin w dst oF).length = 85 := rfl
@[expose] def ltExtra (x y : BV8) : Nat := 63 * ltIters x y + 23

end Code

section Fin

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

private def BaseSt (w q0 fp hp ax ay : Nat) (m0 : Nat → Nat) (c : Cfg) : Prop :=
  c.queries = q0 ∧ mm c = m0 ∧ rfp c = fp ∧ rhp c = hp ∧ rg c xW = w ∧
  rg c xMask = 2 ^ w - 1 ∧ rg c xD = ax ∧ rg c xE = ay ∧ rg c xB = 511

private def LtInv (w q0 fp hp ax ay : Nat) (m0 : Nat → Nat) (x y : BV8) (k : Nat) (c : Cfg) : Prop :=
  k ≤ ltIters x y ∧ BaseSt w q0 fp hp ax ay m0 c ∧ rg c xS = 9 * (ltIters x y - k) ∧
  rg c xF = if k = 0 then ansV x y else 512

private theorem lbody_step (x y : BV8) (q0 fp hp ax ay B0 : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w)
    (hfit' : Fits w (hp + (63 * ltIters x y + 23)))
    (hxe : ax + wordsFor w (9 * x.length + 1) ≤ hp) (hye : ay + wordsFor w (9 * y.length + 1) ≤ hp) (hB0 : hp + 1 < B0)
    (hsbx : ∀ j, j < 9 * x.length + 1 → sb w m0 ax j = (BitCodec.encode x).getD j false)
    (hsby : ∀ j, j < 9 * y.length + 1 → sb w m0 ay j = (BitCodec.encode y).getD j false)
    (k : Nat) (c : Cfg) (hI : LtInv w q0 fp hp ax ay m0 x y (k + 1) c) :
    SafeAll w lbody c ∧ InstrsTouchedBelow B0 lbody c ∧ LtInv w q0 fp hp ax ay m0 x y k (execs lbody c) := by
  have hw0 : 0 < w := by omega
  obtain ⟨hkle, hBase, hS, _⟩ := hI; set K := ltIters x y; set i := K - (k + 1)
  have hKx := ltIters_le_left x y; have hKy := ltIters_le_right x y
  have hdb : ∀ a (z : BV8), a + wordsFor w (9 * z.length + 1) ≤ hp → K ≤ z.length + 1 →
      Fits w (a + 9 * i / w + 1) ∧ a + 9 * i / w + 1 < B0 := fun a z hze hKz => by
    have := div_le_wordsFor (w := w) (L := 9 * z.length + 1) hw0
    have := Nat.div_le_div_right (c := w) (show 9 * i ≤ 9 * z.length + 1 by omega)
    exact ⟨fits_mono hfit' (by omega), by omega⟩
  have hfS : Fits w (9 * i) := fits_mono hfit' (by omega); have hfS9 : Fits w (9 * i + 9) := fits_mono hfit' (by omega)
  have hRd : ∀ a c0, BaseSt w q0 fp hp ax ay m0 c0 → rg c0 xA = a → rg c0 xS = 9 * i →
      Fits w (a + 9 * i / w + 1) → a + 9 * i / w + 1 < B0 →
      let c' := execs rdCode c0
      SafeAll w rdCode c0 ∧ InstrsTouchedBelow B0 rdCode c0 ∧ BaseSt w q0 fp hp ax ay m0 c' ∧
        rg c' xS = 9 * i ∧ rg c' xP = rg c0 xP ∧
        rg c' u3 = rdVal w (m0 (a + 9 * i / w)) (m0 (a + 9 * i / w + 1)) (9 * i % w) 9 := fun a c0 hB hA hS0 hfa hdB => by
    obtain ⟨hq, hm, h1, h2, h3, h4, h5, h6, h7⟩ := hB
    obtain ⟨hs, hmr, hkp, hu⟩ := rd_facts hw hfa hfS c0 h3 h4 hA hS0 h7
    exact ⟨hs, rdCode_tch h3 hA hS0 hdB,
      ⟨(execs_queries ..).trans hq, hmr.trans hm, (hkp regFp (by decide)).trans h1, (hkp regHp (by decide)).trans h2,
       (hkp xW (by decide)).trans h3, (hkp xMask (by decide)).trans h4, (hkp xD (by decide)).trans h5,
       (hkp xE (by decide)).trans h6, (hkp xB (by decide)).trans h7⟩,
      (hkp xS (by decide)).trans hS0, hkp xP (by decide), hm ▸ hu⟩
  set c1 := execs selX c; set c2 := execs rdCode c1; set c3 := execs midCode c2; set c4 := execs rdCode c3
  have ⟨hB1, hA1, hS1⟩ : BaseSt w q0 fp hp ax ay m0 c1 ∧ rg c1 xA = ax ∧ rg c1 xS = 9 * i :=
    let ⟨hq, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hBase
    ⟨⟨(execs_queries ..).trans hq, by lt_ev [c1, selX, h2, h3, h4, h5, h6, h7, h8, h9]⟩, by lt_ev [c1, selX, h7], by lt_ev [c1, selX, hS]⟩
  obtain ⟨hsR1, htR1, hB2, hS2, _, hu2⟩ := hRd ax c1 hB1 hA1 hS1 (hdb ax x hxe hKx).1 (hdb ax x hxe hKx).2
  set gx := rdVal w (m0 (ax + 9 * i / w)) (m0 (ax + 9 * i / w + 1)) (9 * i % w) 9
  have ⟨hB3, hA3, hS3, hP3⟩ : BaseSt w q0 fp hp ax ay m0 c3 ∧ rg c3 xA = ay ∧ rg c3 xS = 9 * i ∧ rg c3 xP = gx :=
    let ⟨hq, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hB2
    ⟨⟨(execs_queries ..).trans hq, by lt_ev [c3, c2, midCode, h2, h3, h4, h5, h6, h7, h8, h9]⟩,
     by lt_ev [c3, c2, midCode, h8], by lt_ev [c3, c2, midCode, hS2], by lt_ev [c3, c2, midCode, hu2]⟩
  obtain ⟨hsR2, htR2, hB4, hS4, hP4, hu4⟩ := hRd ay c3 hB3 hA3 hS3 (hdb ay y hye hKy).1 (hdb ay y hye hKy).2
  set gy := rdVal w (m0 (ay + 9 * i / w)) (m0 (ay + 9 * i / w + 1)) (9 * i % w) 9; rw [hP3] at hP4
  have hgx : gx < 512 := rdVal_lt _ _ _ 9 (by omega); have hgy : gy < 512 := rdVal_lt _ _ _ 9 (by omega)
  have hmx : gx * (gx &&& 1) = fv x i := read_fv (by omega) m0 ax x hsbx i (by omega)
  have hmy : gy * (gy &&& 1) = fv y i := read_fv (by omega) m0 ay y hsby i (by omega)
  have hfv1 := fv_lt x i; have hfv2 := fv_lt y i
  have := Nat.and_le_right (n := gx) (m := 1); have := Nat.and_le_right (n := gy) (m := 1)
  set c5 := execs mskCode c4; set c6 := execs cmpCode c5; set c7 := execs stepS c6
  obtain ⟨hq4, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hB4
  have ⟨hP5, hu5, hS5, hB59, hsMsk⟩ : rg c5 xP = fv x i ∧ rg c5 u3 = fv y i ∧ rg c5 xS = 9 * i ∧ rg c5 xB = 511 ∧ SafeAll w mskCode c4 :=
    ⟨by lt_ev [c5, c4, mskCode, hP4, hmx], by lt_ev [c5, c4, mskCode, hu4, hmy], by lt_ev [c5, c4, mskCode, hS4], by lt_ev [c5, c4, mskCode, h9],
     by lt_ev [c4, mskCode, hP4, hu4]; and_intros <;> exact fits_two_pow_le hw (by omega)⟩
  have ⟨hF6, hS6, hsCmp⟩ : rg c6 xF = cmpV (fv x i) (fv y i) ∧ rg c6 xS = 9 * i ∧ SafeAll w cmpCode c5 :=
    ⟨by lt_ev [c6, cmpCode, hB59, hP5, hu5]; exact cmp_eq _ _ hfv1 hfv2, by lt_ev [c6, cmpCode, hS5],
     by lt_ev [cmpCode, hB59, hP5, hu5]; simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reducePow]
        and_intros <;> exact fits_two_pow_le hw (by omega)⟩
  refine ⟨by unfold lbody; simp only [safeAll_append, execs_append]
             exact ⟨⟨⟨⟨⟨⟨by lt_ev [selX], hsR1⟩, by lt_ev [midCode]⟩, hsR2⟩, hsMsk⟩, hsCmp⟩,
               by change SafeAll w stepS c6; lt_ev [stepS, hS6]; exact ⟨fits_two_pow_le hw (by decide), hfS9⟩⟩,
    by unfold lbody; simp only [instrsTouchedBelow_append, execs_append]
       exact ⟨⟨⟨⟨⟨⟨⟨trivial, trivial⟩, htR1⟩, by simp [midCode, InstrsTouchedBelow, InstrTouchedBelow]⟩, htR2⟩,
         by simp [mskCode, InstrsTouchedBelow, InstrTouchedBelow]⟩, by simp [cmpCode, InstrsTouchedBelow, InstrTouchedBelow]⟩,
         by simp [stepS, InstrsTouchedBelow, InstrTouchedBelow]⟩,
    by unfold lbody LtInv; simp only [execs_append]
       exact ⟨by omega,
         show BaseSt w q0 fp hp ax ay m0 c7 from ⟨by simp only [c7, c6, c5, c4, execs_queries, hB3.1],
           by lt_ev [c7, c6, c5, c4, stepS, cmpCode, mskCode, h2, h3, h4, h5, h6, h7, h8, h9]⟩,
         by change rg c7 xS = _; lt_ev [c7, stepS, hS6, show 9 * i + 9 = 9 * (ltIters x y - k) by omega],
         by change rg c7 xF = _; lt_ev [c7, stepS, hF6]; rw [cmpV_iter x y i (by omega)]; exact if_congr (by omega) rfl rfl⟩⟩

theorem ltFin_detBT4 (x y : BV8) (hbase dst room oF : Nat) (hroom : 2 ≤ room) (hw : 16 ≤ w)
    (hblk : BlockAt p oF (ltFin w dst oF)) :
    DetBT4Ex (spec := spec) w M p oF (ltFin w dst oF) (maxFields (ltFin w dst oF))
      (fun c => (rfp c + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ rhp c ∧ Fits w (rhp c + ltExtra x y)) ∧
        (hbase ≤ mm c (rfp c + (dst + 1)) ∧ mm c (rfp c + (dst + 1)) + 2 ≤ rhp c ∧
          BlobAt w (mm c) hbase (rhp c) (mm c (mm c (rfp c + (dst + 1)))) (BitCodec.encode x) ∧
          BlobAt w (mm c) hbase (rhp c) (mm c (mm c (rfp c + (dst + 1)) + 1)) (BitCodec.encode y)))
      (fun c c' => c'.queries = c.queries ∧ rfp c' = rfp c ∧ rhp c' = rhp c ∧
        mm c' = Function.update (mm c) (rfp c + dst) (ansV x y))
      (ltExtra x y) (fun c => rhp c + ltExtra x y) := by
  have hblk0 : BlockAt p oF (ltOpen w dst ++ (ltLoop (oF + 19) ++ ltClose dst)) := hblk
  have hw0 : 0 < w := by omega
  set K := ltIters x y; set Nf := maxFields (ltFin w dst oF)
  have hwf : Fits w w := Nat.lt_two_pow_self; have hsh : 1 <<< (w - 1) = 2 ^ (w - 1) := Nat.one_shiftLeft _
  have hpw : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpw2 : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hmask := mask_eq (w := w) (by omega); have hKpos := (ltIters_spec x y).1
  refine openLoopClose_detBT4 (tO := 19) (tL := K * 63 + 1) hblk0 le_rfl rfl (by unfold ltExtra; omega) ?_
  rintro q0 fp hp m0 ⟨c0, ⟨⟨hdr, hb0, hbh, hfit⟩, hbx, hxp2, ⟨_, _, hxe, hunx⟩, ⟨_, _, hye, huny⟩⟩, hq0, hfp0, hhp0, hm0⟩
  simp only [hfp0, hhp0, hm0] at hdr hbh hfit hbx hxp2 hxe hunx hye huny
  set xp := m0 (fp + (dst + 1)); set ax := m0 xp + 1; set ay := m0 (xp + 1) + 1
  have hlen : ∀ z : BV8, (BitCodec.encode z).length = 9 * z.length + 1 := fun z => by rw [encode_bytes_eq, frameF_length]
  rw [hlen x] at hxe hunx; rw [hlen y] at hye huny; have hfit' : Fits w (hp + (63 * K + 23)) := hfit
  have hsb : ∀ a (z : BV8), unpackWords w m0 a (9 * z.length + 1) = BitCodec.encode z →
      ∀ j, j < 9 * z.length + 1 → sb w m0 a j = (BitCodec.encode z).getD j false := fun a z hu j hj => by
    have hzl := hlen z
    rw [(unpackWords_eq_iff_sb hw0 m0 a (BitCodec.encode z)).mp (hzl ▸ hu) j (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  set B0 := hp + ltExtra x y; have hfd1 : fp + dst + 1 = fp + (dst + 1) := by omega
  refine ⟨LtInv w q0 fp hp ax ay m0 x y K, LtInv w q0 fp hp ax ay m0 x y 0, B0, fun _ _ _ _ hhp _ => hhp ▸ le_rfl, ?_, ?_, ?_⟩
  · exact ⟨_, detBT4_straight_reflective (ltOpen w dst) oF Nf hblk0.left rfl (by simp [Nf, ltFin])
      (fun _ ⟨_, hfp, _, hm⟩ => by
        lt_ev [ltOpen, hfp, hm, hfd1]; dsimp only [ax, ay, xp] at hxe hye
        and_intros <;> first
          | exact fits_mono hfit' (by omega) | exact fits_two_pow_le hw (by decide)
          | exact hwf | exact fits_mono hwf (by omega) | (rw [hsh]; exact hpw) | (rw [hsh]; unfold Fits; omega))
      (fun _ ⟨_, hfp, _, hm⟩ => by lt_ev [ltOpen, hfp, hm, hfd1]; dsimp [B0, ltExtra]; omega)
      (fun _ _ ⟨hq, hfp, hhp, hm⟩ => by
        lt_ev [LtInv, BaseSt, ltOpen, K, ax, ay, xp, hq, hfp, hhp, hm, hfd1, show ltIters x y ≠ 0 by omega, Nat.sub_self, Nat.mul_zero]
        exact ⟨le_rfl, hmask⟩)⟩
  · exact forLoop_detBT4 (cnd := .lt xF xB) (body := lbody) (Inv := LtInv w q0 fp hp ax ay m0 x y) (gB := execs lbody)
      hblk0.right.left (by change maxFields (ltLoop (oF + 19)) ≤ _; simp [Nf, ltFin]) rfl
      (fun _ _ _ h => by simpa [LtInv, BaseSt, goto] using h)
      (fun _ _ ⟨_, hB, _, hF⟩ => by have : ansV x y < 511 := by unfold ansV; split <;> omega
                                    simp [condHolds, hF, hB.2.2.2.2.2.2.2.2, this])
      (fun _ _ _ ⟨_, hB, _, hF⟩ => by simp [condHolds, hF, hB.2.2.2.2.2.2.2.2]) (fun _ => rfl)
      (fun k c hc => lbody_step x y q0 fp hp ax ay B0 m0 hw hfit' hxe hye (by dsimp [B0, ltExtra]; omega) (hsb ax x hunx) (hsb ay y huny) k c hc)
  · exact ((closeCode_detBT4 (spec := spec) (M := M) (B := B0) (fp := fp) (val := ansV x y) hblk0.right.right (by simp [Nf, ltFin, ltClose])
      (fits_mono hfit' (by omega)) (by dsimp [B0, ltExtra]; omega) (Pre := LtInv w q0 fp hp ax ay m0 x y 0)
      fun _ ⟨_, hB, _, hF⟩ => ⟨hB.2.2.1, by simpa using hF⟩).mono' (fun _ h => h)
      (fun _ _ ⟨_, hB, _, _⟩ ⟨hq', hfp', hhp', hm'⟩ c _ hq0 hfp0 hhp0 hm0 => by
        rw [hq0, hfp0, hhp0, hm0]; exact ⟨hq'.trans hB.1, hfp', hhp'.trans hB.2.2.2.1, by rw [hm', hB.2.1]⟩) le_rfl).toEx

end Fin
end Computational.Proofs.WordRAM.Compile.Templates.BytesLt
