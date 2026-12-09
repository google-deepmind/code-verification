/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.BitCopy -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.AutoCodec.Micro

/-! # Macro-free byte framing loop (`convLoop`, lane L1e) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.ConvLoop

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits)
open RamLib.Spec (BlockAt)
open RamLib.Instr (goto condHolds)
open Interface (numRegs)
open Prims (execs SafeAll execs_append execs_queries)
open MacroExtDet (DetB det_straight)
open MacroWord.Nav (fits_mono)
open Templates.BitStream (sb rdVal rdVal_sb)
open Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3 u4 u5
  rdCode wrCode Keep regOnly_lt11 fits_two_pow_le forLoop_detBT4 BitInv bitLoopStep)
open Touched.Basic (InstrTouchedBelow InstrsTouchedBelow)
open RamSymExec.DetBT4 (DetBT4Ex maxFields)

local notation "Cfg" => RAMCfg numRegs
local notation "RIs" => List (RAMInstr numRegs)
local macro:max "rg" c:term:max r:term:max : term => `(($c).data.regs $r)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

@[expose] def fixCode : RIs :=
  [.const u4 1, .bin .shiftRight u5 xB u4, .bin .and u3 u3 u5, .bin .shiftLeft u3 u3 u4, .bin .or u3 u3 u4]
@[expose] def step8Code : RIs := [.const u5 9, .bin .add xP xP u5, .const u5 8, .bin .add xS xS u5]
@[expose] def cbodyCode : RIs := rdCode ++ fixCode ++ wrCode ++ step8Code
@[expose] def convLoop (oL : Nat) : RIs := .branch (.eq xS xE) (oL + 44) :: cbodyCode ++ [.jump oL]
@[simp] theorem fixCode_length : fixCode.length = 5 := rfl
@[simp] theorem cbodyCode_length : cbodyCode.length = 42 := rfl
@[simp] theorem convLoop_length (oL : Nat) : (convLoop oL).length = 44 := rfl

@[expose] def frameV (g : Nat) : Nat := ((g &&& 255) <<< 1) ||| 1
@[expose] def convB (w : Nat) (m0 : Nat → Nat) (a t : Nat) : Bool :=
  if t % 9 = 0 then true else sb w m0 a (8 * (t / 9) + t % 9 - 1)

theorem frameV_lt (g : Nat) : frameV g < 2 ^ 9 := by
  have : g &&& 255 ≤ 255 := Nat.and_le_right
  exact Nat.or_lt_two_pow (by rw [Nat.shiftLeft_eq]; omega) (by norm_num)
theorem frameV_testBit_zero (g : Nat) : (frameV g).testBit 0 = true := by simp [frameV]
theorem frameV_testBit_succ (g t : Nat) (ht : t < 8) : (frameV g).testBit (t + 1) = g.testBit t := by
  unfold frameV
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_lt_two_pow (x := 1) (i := t + 1)
    (by have := Nat.one_lt_two_pow (n := t + 1) (by omega); omega),
    show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  simp [show t + 1 ≥ 1 by omega, ht]

private theorem fix_facts {w g : Nat} (hw : 16 ≤ w) (c : Cfg) (hB : rg c xB = 511) (h3 : rg c u3 = g) :
    SafeAll w fixCode c ∧ mm (execs fixCode c) = mm c ∧ Keep c (execs fixCode c) ∧ rg (execs fixCode c) u3 = frameV g := by
  have h1 : g &&& 255 ≤ 255 := Nat.and_le_right; have h2 : (g &&& 255) <<< 1 < 2 ^ 16 := by rw [Nat.shiftLeft_eq]; omega
  have e255 : (511 : Nat) >>> 1 = 255 := rfl; have ⟨hm, hk⟩ := regOnly_lt11 [] fixCode c rfl
  exact ⟨by micro_simp [fixCode, hB, h3, e255]
            exact ⟨fits_two_pow_le hw (by decide), fits_two_pow_le hw (by decide), fits_two_pow_le hw (by omega),
              fits_two_pow_le hw h2, fits_two_pow_le hw (Nat.or_lt_two_pow h2 (by decide))⟩,
    hm, fun i hi => hk i hi (by simp), by micro_simp [fixCode, hB, h3, e255]; rfl⟩

section Blocks

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

theorem fix_det (o : Nat) (hb : BlockAt p o fixCode) (g : Nat) (hw : 16 ≤ w) :
    DetB (spec := spec) w M p o 5 (fun c => rg c xB = 511 ∧ rg c u3 = g) (execs fixCode)
      (fun c c' => c'.queries = c.queries ∧ mm c' = mm c ∧ Keep c c' ∧ rg c' u3 = frameV g) 5 :=
  (det_straight fixCode o hb).mono' (fun c ⟨hB, h3⟩ => (fix_facts hw c hB h3).1)
    (fun c _ ⟨hB, h3⟩ _ => let ⟨_, hm, hk, hu⟩ := fix_facts hw c hB h3; ⟨execs_queries _ _, hm, hk, hu⟩) le_rfl

@[expose] def ConvInvOff (w a d P0 N : Nat) (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 k : Nat) (c : Cfg) : Prop :=
  k ≤ N ∧ BitInv w a d P0 (8 * N) 9 m0 rs (convB w m0 a) q0 (8 * (N - k)) (N - k) c
abbrev ConvInv (w a d N : Nat) (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 k : Nat) (c : Cfg) : Prop :=
  ConvInvOff w a d 0 N m0 rs q0 k c

private def cbodyG (c : Cfg) : Cfg := execs step8Code (execs wrCode (execs fixCode (execs rdCode c)))

theorem convLoop_off_detBT4 (oL N_sm B : Nat) (hb : BlockAt p oL (convLoop oL)) (a d P0 N : Nat)
    (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 : Nat) (hw : 16 ≤ w) (hfS0 : Fits w (8 * N))
    (hfa : Fits w (a + 8 * N / w + 1)) (hfP0 : Fits w (P0 + 9 * N)) (hfd : Fits w (d + (P0 + 9 * N) / w + 1))
    (hsrc : ∀ i, i < 8 * N → a + i / w < d) (hdB : ∀ t, t < 9 * N → d + (P0 + t) / w + 1 < B)
    (hN : maxFields (convLoop oL) ≤ N_sm) :
    DetBT4Ex (spec := spec) w M p oL (convLoop oL) N_sm (ConvInvOff w a d P0 N m0 rs q0 N)
      (fun _ => ConvInvOff w a d P0 N m0 rs q0 0) (N * 44 + 1) (fun _ => B) :=
  forLoop_detBT4 (cnd := .eq xS xE) (body := cbodyCode) (Inv := ConvInvOff w a d P0 N m0 rs q0) (gB := cbodyG)
    hb hN rfl (fun _ _ _ hI => by simpa [ConvInvOff, BitInv, goto] using hI)
    (fun _ _ ⟨_, _, _, _, _, _, hE, _, hS, _⟩ => by simp [condHolds, hE, hS])
    (fun _ _ _ ⟨hk, _, _, _, _, _, hE, _, hS, _⟩ => by simp [condHolds, hE, hS]; omega)
    (fun _ => by simp [cbodyCode, cbodyG, execs_append]) fun k c ⟨hkN, hBI⟩ => by
      set j := N - (k + 1); set S := 8 * j
      set g := rdVal w (mm c (a + S / w)) (mm c (a + S / w + 1)) (S % w) 9
      have hlow := hBI.2.2.2.2.2.2.2.2.2.2.1; have hd_lt := hdB (9 * j) (by omega)
      have hst := bitLoopStep (mid := fixCode) (stp := step8Code) (S' := S) (S'' := S + 8) (g' := frameV g)
        hw le_rfl (frameV_lt g)
        (fits_mono hfa (by have := Nat.div_le_div_right (c := w) (show S ≤ 8 * N by omega); omega))
        (fits_mono hfS0 (by omega))
        (fits_mono hfd (by have := Nat.div_le_div_right (c := w) (show P0 + 9 * j ≤ P0 + 9 * N by omega); omega))
        (fits_mono hfP0 (by omega)) (by have := hsrc S (by omega); have := Nat.zero_le ((P0 + 9 * j) / w); omega) hd_lt hBI
        (fun hB1 hS1 hu3 => let ⟨a1, a2, a3, a4⟩ := fix_facts hw _ hB1 hu3
          ⟨a1, by simp +decide [fixCode, InstrsTouchedBelow, InstrTouchedBelow], a2, a4, (a3 xS (by decide)).trans hS1, fun i hi _ => a3 i hi⟩)
        (fun hP3 hS3 => let ⟨hm, hr⟩ := regOnly_lt11 [xP, xS] step8Code _ (by decide)
          ⟨by micro_simp [step8Code, hP3, hS3]; exact ⟨fits_two_pow_le hw (by decide), fits_mono hfP0 (by omega), fits_two_pow_le hw (by decide), fits_mono hfS0 (by omega)⟩,
           by simp +decide [step8Code, InstrsTouchedBelow, InstrTouchedBelow], hm,
           by micro_simp [step8Code, hP3], by micro_simp [step8Code, hS3], fun i hi h1 h2 => hr i hi (by simp [h1, h2])⟩)
        (fun t' ht' => by
          unfold convB; rw [show (9 * j + t') % 9 = t' by omega, show (9 * j + t') / 9 = j by omega]
          rcases Nat.eq_zero_or_pos t' with rfl | hpos
          · simpa using frameV_testBit_zero g
          · obtain ⟨t'', rfl⟩ : ∃ t'', t' = t'' + 1 := ⟨t' - 1, by omega⟩
            rw [frameV_testBit_succ g t'' (by omega), ite_eq_right (by omega),
              show 8 * j + (t'' + 1) - 1 = S + t'' by omega, rdVal_sb (by omega) (mm c) a S 9 t'' (by omega) (by omega)]
            unfold sb; rw [hlow _ (hsrc _ (by omega))])
      exact ⟨hst.1, hst.2.1, by omega, by rw [show N - k = j + 1 by omega, show 8 * (j + 1) = S + 8 by omega]; exact hst.2.2⟩

theorem convLoop_detBT4 (oL N_sm B : Nat) (hb : BlockAt p oL (convLoop oL)) (a d N : Nat)
    (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 : Nat) (hw : 16 ≤ w) (hfS0 : Fits w (8 * N))
    (hfa : Fits w (a + 8 * N / w + 1)) (hfP0 : Fits w (9 * N)) (hfd : Fits w (d + 9 * N / w + 1))
    (hsrc : ∀ i, i < 8 * N → a + i / w < d) (hdB : ∀ t, t < 9 * N → d + t / w + 1 < B)
    (hN : maxFields (convLoop oL) ≤ N_sm) :
    DetBT4Ex (spec := spec) w M p oL (convLoop oL) N_sm (ConvInv w a d N m0 rs q0 N)
      (fun _ => ConvInv w a d N m0 rs q0 0) (N * 44 + 1) (fun _ => B) :=
  convLoop_off_detBT4 oL N_sm B hb a d 0 N m0 rs q0 hw hfS0 hfa (by simpa using hfP0) (by simpa using hfd) hsrc (by simpa using hdB) hN

end Blocks
end Computational.Proofs.WordRAM.Compile.Templates.ConvLoop
