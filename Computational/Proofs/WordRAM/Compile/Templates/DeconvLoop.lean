/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.ConvFin -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.AutoCodec.Micro

/-! # Macro-free byte unframing loop (`deconvLoop`, lane L1e) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits wordsFor)
open RamLib.Spec (BlockAt)
open RamLib.Instr (condHolds)
open Interface (numRegs regHp regFp BlobAt)
open Prims (execs SafeAll execs_append)
open MacroWord.Nav (fits_mono)
open Templates.BitStream (sb rdVal rdVal_lt rdVal_sb unpackWords_eq_iff_sb)
open Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3 u4 u5
  rdCode wrCode regOnly_lt11 fits_two_pow_le forLoop_detBT4 BitInv bitLoopStep)
open Templates.ConvFin (frameF frameF_length frameF_getElem encode_bytes_frameF openCodeRaw closeCode openM1 openRs
  openBlobFin_detBT4 convExtra div_lt_wordsFor)
open Touched.Basic (InstrTouchedBelow InstrsTouchedBelow)
open RamSymExec.DetBT4 (DetBT4Ex maxFields)

local notation "Cfg" => RAMCfg numRegs
local notation "RIs" => List (RAMInstr numRegs)
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "rg" c:term:max r:term:max : term => `(($c).data.regs $r)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

@[expose] def dfixCode : RIs :=
  [.const u4 1, .bin .and u5 u3 u4, .bin .shiftRight u3 u3 u4, .bin .mul u3 u3 u5,
   .const u4 9, .bin .mul u5 u5 u4, .bin .add xS xS u5]
@[expose] def dstepCode : RIs := [.const u5 8, .bin .add xP xP u5]
@[expose] def dbodyCode : RIs := rdCode ++ dfixCode ++ wrCode ++ dstepCode
@[expose] def deconvLoop (oL : Nat) : RIs := .branch (.eq xP xE) (oL + 44) :: dbodyCode ++ [.jump oL]
@[expose] def dB (bs : List (BitVec 8)) (t : Nat) : Bool := (bs.getD (t / 8) 0#8).getLsbD (t % 8)

theorem dB_of_ge (bs : List (BitVec 8)) (t : Nat) (h : bs.length ≤ t / 8) : dB bs t = false := by
  unfold dB; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; simp
theorem and_one_of_testBit (g : Nat) : g &&& 1 = if g.testBit 0 then 1 else 0 := by
  rw [Nat.and_one_is_mod]; rcases Nat.mod_two_eq_zero_or_one g with h | h <;> simp [Nat.testBit_zero, h]

@[expose] def DeconvInvOff (w a d S0 n K : Nat) (bs : List (BitVec 8)) (m0 : Nat → Nat)
    (rs : Fin numRegs → Nat) (q0 k : Nat) (c : Cfg) : Prop :=
  k ≤ n ∧ c.queries = q0 ∧ rg c xW = w ∧ rg c xMask = 2 ^ w - 1 ∧ rg c xA = a ∧
  rg c xD = d ∧ rg c xE = 8 * n ∧ rg c xB = 511 ∧ rg c xS = S0 + 9 * min (n - k) K ∧
  rg c xP = 8 * (n - k) ∧ (∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xP → rg c i = rs i) ∧
  (∀ x, x < d → mm c x = m0 x) ∧ (∀ t, t < 8 * (n - k) → sb w (mm c) d t = dB bs t) ∧
  mm c (d + 8 * (n - k) / w) < 2 ^ (8 * (n - k) % w)

private def dbodyG (c : Cfg) : Cfg := execs dstepCode (execs wrCode (execs dfixCode (execs rdCode c)))

section Fin

@[expose] def dopenCode (w n dst : Nat) : RIs :=
  [.const xB 1, .const u1 dst, .bin .add u1 regFp u1, .bin .add xA u1 xB, .load xA xA,
   .bin .add xA xA xB, .copy xF regHp, .const u2 (8 * n), .store xF u2, .bin .add xD xF xB,
   .const u2 0, .store xD u2, .const u2 (wordsFor w (8 * n) + 1), .bin .add regHp regHp u2,
   .const xW w, .const u2 (w - 1), .bin .shiftLeft xMask xB u2, .bin .sub xMask xMask xB,
   .bin .add xMask xMask xMask, .bin .add xMask xMask xB, .const xB 511, .const xE (8 * n), .const xS 0, .const xP 0]
@[expose] def deconvFin (w n dst oF : Nat) : RIs := dopenCode w n dst ++ (deconvLoop (oF + 24) ++ closeCode dst)
@[simp] theorem deconvFin_length (w n dst oF : Nat) : (deconvFin w n dst oF).length = 71 := rfl
@[expose] def deframe (n : Nat) (bs : List (BitVec 8)) : List Bool := List.ofFn (fun t : Fin (8 * n) => dB bs t.val)
@[simp] theorem deframe_length (n : Nat) (bs : List (BitVec 8)) : (deframe n bs).length = 8 * n := by simp [deframe]

theorem encode_bytes_dB (bs : List (BitVec 8)) : BitCodec.encode bs = frameF bs.length (dB bs) :=
  encode_bytes_frameF bs (dB bs) fun j hj i hi => by
    unfold dB; rw [show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

theorem deconvLoop_off_detBT4 (oL N_sm B : Nat) (hb : BlockAt p oL (deconvLoop oL)) (a d S0 n K : Nat)
    (bs : List (BitVec 8)) (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 : Nat) (hw : 16 ≤ w)
    (hfS0 : Fits w (S0 + 9 * n)) (hfa : Fits w (a + (S0 + 9 * K) / w + 1)) (hfP0 : Fits w (8 * n)) (hfd : Fits w (d + 8 * n / w + 1))
    (hsrc : ∀ t, t < S0 + 9 * K + 1 → a + t / w < d) (hfr : ∀ i, i < K → sb w m0 a (S0 + 9 * i) = true)
    (hend : K < n → sb w m0 a (S0 + 9 * K) = false) (hdat : ∀ i t, i < K → t < 8 → sb w m0 a (S0 + 9 * i + 1 + t) = dB bs (8 * i + t))
    (hK : K < n → bs.length ≤ K) (hdB : ∀ j, j < n → d + (8 * j) / w + 1 < B) (hN : maxFields (deconvLoop oL) ≤ N_sm) :
    DetBT4Ex (spec := spec) w M p oL (deconvLoop oL) N_sm (DeconvInvOff w a d S0 n K bs m0 rs q0 n)
      (fun _ => DeconvInvOff w a d S0 n K bs m0 rs q0 0) (n * 44 + 1) (fun _ => B) :=
  forLoop_detBT4 (cnd := .eq xP xE) (body := dbodyCode) (Inv := DeconvInvOff w a d S0 n K bs m0 rs q0) (gB := dbodyG)
    hb hN rfl (fun _ _ _ hI => hI) (fun _ _ ⟨_, _, _, _, _, _, hE, _, _, hP, _⟩ => by simp [condHolds, hE, hP])
    (fun _ _ _ ⟨hk, _, _, _, _, _, hE, _, _, hP, _⟩ => by simp [condHolds, hE, hP]; omega)
    (fun _ => by simp [dbodyCode, dbodyG, execs_append]) fun k c ⟨hkN, hq0, hW, hM, hA, hD, hE, hB, hS, hP, hrs, hlow, hcopy, hinv⟩ => by
      set j := n - (k + 1); set S := S0 + 9 * min j K
      set g := rdVal w (mm c (a + S / w)) (mm c (a + S / w + 1)) (S % w) 9; set g' := (g >>> 1) * (g &&& 1)
      have hg9 : g < 2 ^ 9 := rdVal_lt _ _ _ 9 (by omega); have hf1 : g &&& 1 ≤ 1 := Nat.and_le_right
      have hsh : g >>> 1 < 2 ^ 8 := by rw [Nat.shiftRight_eq_div_pow]; omega
      have hg' : g' < 2 ^ 8 := lt_of_le_of_lt (le_trans (Nat.mul_le_mul_left _ hf1) (Nat.mul_one _).le) hsh
      have hbit : ∀ t, t < 9 → S + t < S0 + 9 * K + 1 → g.testBit t = sb w m0 a (S + t) := fun t ht hst => by
        rw [rdVal_sb (by omega) (mm c) a S 9 t (by omega) ht]; unfold sb; rw [hlow _ (hsrc _ hst)]
      have hfix : g &&& 1 = if j < K then 1 else 0 := by
        rw [and_one_of_testBit]; by_cases hjK : j < K
        · have h0 := hbit 0 (by omega) (by omega); rw [show S + 0 = S0 + 9 * j by omega, hfr j hjK] at h0; simp [h0, hjK]
        · have h0 := hbit 0 (by omega) (by omega); rw [show S + 0 = S0 + 9 * K by omega, hend (by omega)] at h0; simp [h0, hjK]
      have hd_lt := hdB j (by omega)
      have hBI : BitInv w a d 0 (8 * n) 8 m0 rs (dB bs) q0 S j c :=
        ⟨hq0, hW, hM, hA, hD, hE, hB, hS, by simpa using hP, hrs, hlow, fun _ h => absurd h (Nat.not_lt_zero _),
          by simpa using hcopy, by simpa using hinv⟩
      have hst := bitLoopStep (B := B) (mid := dfixCode) (stp := dstepCode) (S' := S + (g &&& 1) * 9) (S'' := S + (g &&& 1) * 9)
        (g' := g') hw (by omega) hg'
        (fits_mono hfa (by have := Nat.div_le_div_right (c := w) (show S ≤ S0 + 9 * K by omega); omega))
        (fits_mono hfS0 (by omega))
        (fits_mono hfd (by rw [Nat.zero_add]; have := Nat.div_le_div_right (c := w) (show 8 * j ≤ 8 * n by omega); omega))
        (fits_mono hfP0 (by omega)) (by have := hsrc S (by omega); have := Nat.zero_le ((8 * j) / w); omega)
        (by simpa using hd_lt) hBI
        (fun _ hS1 hu3 => let ⟨hm, hr⟩ := regOnly_lt11 [xS] dfixCode _ (by decide)
          have hu3' : rg (execs rdCode c) u3 = g := hu3
          ⟨by micro_simp [dfixCode, hu3', hS1]
              exact ⟨fits_two_pow_le hw (by decide), fits_two_pow_le hw (by omega), fits_two_pow_le hw (by omega),
                fits_two_pow_le hw (by omega), fits_two_pow_le hw (by decide), fits_two_pow_le hw (by omega), fits_mono hfS0 (by omega)⟩,
           by simp +decide [dfixCode, InstrsTouchedBelow, InstrTouchedBelow], hm,
           by micro_simp [dfixCode, hu3']; rfl, by micro_simp [dfixCode, hu3', hS1], fun i hi hne => hr i hi (by simp [hne])⟩)
        (fun hP3 hS3 => let ⟨hm, hr⟩ := regOnly_lt11 [xP] dstepCode _ (by decide)
          ⟨by micro_simp [dstepCode, hP3]; exact ⟨fits_two_pow_le hw (by decide), fits_mono hfP0 (by omega)⟩,
           by simp +decide [dstepCode, InstrsTouchedBelow, InstrTouchedBelow], hm, by micro_simp [dstepCode, hP3],
           (hr xS (by decide) (by decide)).trans hS3, fun i hi h1 _ => hr i hi (by simp [h1])⟩)
        (fun t' ht' => by
          show ((g >>> 1) * (g &&& 1)).testBit t' = _; rw [hfix]; by_cases hjK : j < K
          · simp only [hjK, ↓reduceIte, Nat.mul_one]
            rw [Nat.testBit_shiftRight, hbit (1 + t') (by omega) (by omega), show S + (1 + t') = S0 + 9 * j + 1 + t' by omega, hdat j t' hjK ht']
          · simp only [hjK, ↓reduceIte, Nat.mul_zero, Nat.zero_testBit]; exact (dB_of_ge bs _ (by have := hK (by omega); omega)).symm)
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, _, b13, b14⟩ := hst.2.2
      exact ⟨hst.1, hst.2.1, by omega, b1, b2, b3, b4, b5, b6, b7, by dsimp only [dbodyG]; rw [b8, hfix]; split <;> omega,
        by rw [show n - k = j + 1 by omega]; simpa [dbodyG] using b9, b10, b11, by rw [show n - k = j + 1 by omega]; simpa [dbodyG] using b13,
        by rw [show n - k = j + 1 by omega]; simpa [dbodyG] using b14⟩

theorem deconvFin_detBT4 (n : Nat) (bs : List (BitVec 8)) (hbase dst room oF N_sm : Nat) (hroom : 2 ≤ room)
    (hw : 16 ≤ w) (hblk : BlockAt p oF (deconvFin w n dst oF)) (hN : maxFields (deconvFin w n dst oF) ≤ N_sm) :
    DetBT4Ex (spec := spec) w M p oF (deconvFin w n dst oF) N_sm
      (fun c => (rfp c + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ rhp c ∧ Fits w (rhp c + convExtra n)) ∧
        BlobAt w (mm c) hbase (rhp c) (mm c (rfp c + (dst + 1))) (BitCodec.encode bs))
      (fun c c' => c'.queries = c.queries ∧ rfp c' = rfp c ∧ rhp c' = rhp c + (wordsFor w (8 * n) + 1) ∧
        (∀ a, a < rhp c → a ≠ rfp c + dst → mm c' a = mm c a) ∧ mm c' (rfp c + dst) = rhp c ∧
        BlobAt w (mm c') hbase (rhp c') (rhp c) (deframe n bs))
      (convExtra n) (fun c => rhp c + convExtra n) := by
  have hw0 : 0 < w := by omega
  refine openBlobFin_detBT4 (n := n) (hdr := 8 * n) (w0 := 0) (eVal := 8 * n) (pVal := 0) (tL := n * 44 + 1)
    hroom hw (by simp [deconvLoop, dbodyCode, rdCode, dfixCode, wrCode, dstepCode]) rfl (deframe_length ..) (by omega)
    (by omega) le_rfl (by omega) (by unfold convExtra; omega) hblk hN ?_
  intro q0 fp hp m0 hdr hb0 hbh hfit ⟨_, hbx, hxp, hunp⟩ hLoop hmL
  set x := m0 (fp + (dst + 1)); set K := bs.length with hK; have hfit' : Fits w (hp + (44 * n + 28)) := hfit
  have hl : (BitCodec.encode bs).length = 9 * K + 1 := by rw [encode_bytes_dB, frameF_length]
  rw [hl] at hxp hunp
  set m1 := openM1 m0 hp (8 * n) 0; set rs1 := openRs w fp hp x (wordsFor w (8 * n) + 1) (8 * n)
  have hsrcW : ∀ t, t < 9 * K + 1 → x + 1 + t / w < hp := fun t ht => by have := div_lt_wordsFor hw0 ht; omega
  have hbits : ∀ t (ht : t < 9 * K + 1), sb w m1 (x + 1) t = (frameF K (dB bs))[t]'(by rw [frameF_length]; exact ht) := fun t ht => by
    have e : (BitCodec.encode bs)[t]'(hl ▸ ht) = (frameF K (dB bs))[t]'(by rw [frameF_length]; exact ht) := by simp only [encode_bytes_dB, hK]
    rw [← e, ← (unpackWords_eq_iff_sb hw0 m0 (x + 1) _).mp (hl ▸ hunp) t (hl ▸ ht)]
    unfold sb; have := hsrcW t ht; simp [m1, openM1, show x + 1 + t / w ≠ hp + 1 by omega, show x + 1 + t / w ≠ hp by omega]
  refine ⟨DeconvInvOff w (x + 1) (hp + 1) 0 n K bs m1 rs1 q0 n, DeconvInvOff w (x + 1) (hp + 1) 0 n K bs m1 rs1 q0 0,
    fun _ ⟨hq, hW, hM, hA, hD, hE, hB, hS, hP, hR, hm'⟩ =>
      ⟨le_rfl, hq, hW, hM, hA, hD, hE, hB, by simpa using hS, by simpa using hP, hR, fun _ _ => congrFun hm' _,
        fun _ ht => by omega, by simp [hm', openM1]⟩,
    deconvLoop_off_detBT4 (spec := spec) (M := M) (oF + 24) N_sm (hp + convExtra n) hLoop (x + 1) (hp + 1) 0 n K bs m1 rs1 q0 hw
      (fits_mono hfit' (by omega)) (fits_mono hfit' (by rw [Nat.zero_add]; have := div_lt_wordsFor hw0 (show 9 * K < 9 * K + 1 by omega); omega))
      (fits_mono hfit' (by omega)) (fits_mono hfit' (by have := Nat.div_le_self (8 * n) w; omega))
      (fun t ht => by have := hsrcW t (by omega); omega)
      (fun i hi => by rw [Nat.zero_add, hbits _ (by omega), frameF_getElem]; simp [show 9 * i ≠ 9 * K by omega])
      (fun _ => by rw [Nat.zero_add, hbits _ (by omega), frameF_getElem]; simp)
      (fun i t hi ht => by rw [Nat.zero_add, hbits _ (by omega), frameF_getElem]; simp only [show 9 * i + 1 + t ≠ 9 * K by omega, ↓reduceIte,
        show (9 * i + 1 + t) % 9 = t + 1 by omega, show (9 * i + 1 + t) / 9 = i by omega, show t + 1 ≠ 0 by omega]; congr 1)
      (fun _ => hK.symm.le) (fun j hj => by have := Nat.div_le_self (8 * j) w; dsimp only [convExtra]; omega) hmL,
    fun c ⟨_, hq, _, _, _, _, _, _, _, _, hr, hlow, hsb, _⟩ => ⟨hq, hr, hlow, fun i hi => by rw [hsb i (by omega)]; simp [deframe]⟩⟩

end Fin
end Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop
