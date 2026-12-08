/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.ConvFin -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.BytesFin -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec -- proof-setup: allow-public-import

/-!
# Macro-free LEB128 `varint` finisher (`varFin`, lane L1c)

Untrusted. Relocatable 56-instruction finisher turning `n` in slot `dst + 1` into a fresh
byte-list blob holding its LEB128 (`varint`) bytes (`vExtra len = 32 len + 23`), verified in one
`DetBT4` pass (`varFin_detBT4`) yielding both `varFin_det` and `varFin_exitsTouched`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.Varint

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits wordsFor)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp)
open Computational.Proofs.WordRAM.Compile.Prims (execs execs_queries)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (BlockExitsTouched)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb memW memW_other sb_memW_lt
  sb_memW_field memW_inv unpackWords_eq_iff_sb testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3
  u4 u5 wrCode wr_detBT4 Keep fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (frameF frameF_length frameF_getElem
  closeCode)
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (ProPre TailPost)
open Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4 (DetBT4 DetBT4Ex blockAt_split
  blockAt_whileBlk_parts detBT4_seq detBT4_seq_post detBT4_for fits_mono fits_div)

/-! ## 1. LEB128 arithmetic -/

section Arith

@[expose] def vbyte (n j : Nat) : Nat :=
  n / 128 ^ j % 128 + (1 - (1 - n / 128 ^ (j + 1))) * 128
@[expose] def vF (n m : Nat) : Bool := (vbyte n (m / 8)).testBit (m % 8)
@[expose] def vB (n t : Nat) : Bool :=
  if t % 9 = 0 then true else (vbyte n (t / 9)).testBit (t % 9 - 1)

theorem div_pow_succ (n i : Nat) : n / 128 ^ (i + 1) = n / 128 ^ i / 128 := by
  rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
theorem div_pow_succ' (n i : Nat) : n / 128 ^ (i + 1) = n / 128 / 128 ^ i := by
  rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
theorem vbyte_lt (n j : Nat) : vbyte n j < 256 := by
  unfold vbyte; generalize n / 128 ^ j = a; generalize n / 128 ^ (j + 1) = b
  have := Nat.mod_lt a (show 0 < 128 by norm_num); omega
theorem vbyte_succ (n j : Nat) : vbyte (n / 128) j = vbyte n (j + 1) := by
  unfold vbyte; rw [← div_pow_succ' n j, ← div_pow_succ' n (j + 1)]
theorem frame_lt (b : Nat) (hb : b < 256) : 2 * b + 1 < 2 ^ 9 := by omega
theorem frame_testBit_zero (b : Nat) : (2 * b + 1).testBit 0 = true := by simp [Nat.testBit_zero]
theorem frame_testBit_succ (b t : Nat) : (2 * b + 1).testBit (t + 1) = b.testBit t := by
  rw [Nat.testBit_succ]; congr 1; omega
theorem vF_frame (n t : Nat) (ht : t % 9 ≠ 0) :
    vF n (8 * (t / 9) + t % 9 - 1) = (vbyte n (t / 9)).testBit (t % 9 - 1) := by
  unfold vF
  rw [show (8 * (t / 9) + t % 9 - 1) / 8 = t / 9 by omega,
    show (8 * (t / 9) + t % 9 - 1) % 8 = t % 9 - 1 by omega]
theorem frameF_vB (n len t : Nat) (ht : t < 9 * len) :
    (frameF len (vF n))[t]'(by rw [frameF_length]; omega) = vB n t := by
  rw [frameF_getElem]; unfold vB; simp only [show t ≠ 9 * len by omega, ite_false]
  split; · rfl
  · rename_i h; exact vF_frame n t h
theorem wordsFor_succ_mul (w E : Nat) (hw : 0 < w) : wordsFor w (E + 1) = E / w + 1 := by
  unfold wordsFor; simp only [show w ≠ 0 by omega, ite_false]
  rw [show E + 1 + w - 1 = E + w * 1 by omega, Nat.add_mul_div_left _ _ hw]

end Arith

/-! ## 2. Code -/

section Template

@[expose] def openCode (dst : Nat) : List (RAMInstr numRegs) :=
  [.const xB 1, .const u1 dst, .bin .add u1 regFp u1, .bin .add u1 u1 xB, .load xA u1,
   .copy xS xA, .const xMask 128, .const xE 9, .const xD 9]
@[expose] def cbodyCode : List (RAMInstr numRegs) :=
  [.bin .div xS xS xMask, .bin .add xE xE xD]
@[expose] def cntLoop (oC : Nat) : List (RAMInstr numRegs) :=
  .branch (.lt xS xMask) (oC + 4) :: cbodyCode ++ [.jump oC]
@[expose] def allocCode (w : Nat) : List (RAMInstr numRegs) :=
  [.copy xF regHp, .bin .add u3 xE xB, .store xF u3, .bin .add xD xF xB, .const u4 0, .store xD u4,
   .const xW w, .bin .div u5 xE xW, .bin .add u5 u5 xB, .bin .add u5 u5 xB,
   .bin .add regHp regHp u5, .const xP 0]
@[expose] def fieldCode : List (RAMInstr numRegs) :=
  [.bin .mod u3 xA xMask, .bin .div u4 xA xMask, .bin .sub u2 xB u4, .bin .sub u2 xB u2,
   .const u4 7, .bin .shiftLeft u2 u2 u4, .bin .add u3 u3 u2, .bin .add u3 u3 u3,
   .bin .add u3 u3 xB]
@[expose] def advCode : List (RAMInstr numRegs) :=
  [.bin .div xA xA xMask, .const u5 9, .bin .add xP xP u5]
@[expose] def ebodyCode : List (RAMInstr numRegs) := fieldCode ++ wrCode ++ advCode
@[expose] def emitLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xP xE) (oL + 28) :: ebodyCode ++ [.jump oL]
@[expose] def varFin (w dst oF : Nat) : List (RAMInstr numRegs) :=
  openCode dst ++ (cntLoop (oF + 9) ++ (allocCode w ++ (emitLoop (oF + 25) ++ closeCode dst)))

@[simp] theorem openCode_length (dst : Nat) : (openCode dst).length = 9 := rfl
@[simp] theorem cntLoop_length (oC : Nat) : (cntLoop oC).length = 4 := rfl
@[simp] theorem allocCode_length (w : Nat) : (allocCode w).length = 12 := rfl
@[simp] theorem cbodyCode_length : cbodyCode.length = 2 := rfl
@[simp] theorem fieldCode_length : fieldCode.length = 9 := rfl
@[simp] theorem advCode_length : advCode.length = 3 := rfl
@[simp] theorem ebodyCode_length : ebodyCode.length = 26 := rfl
@[simp] theorem emitLoop_length (oL : Nat) : (emitLoop oL).length = 28 := rfl
@[simp] theorem varFin_length (w dst oF : Nat) : (varFin w dst oF).length = 56 := rfl

@[expose] def vExtra (len : Nat) : Nat := 32 * len + 23

/-! ## 3. Shared `wrCode` `DetBT4` & Varint Proofs -/

section DetBT4Proofs

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-- Reusable 4-in-1 `DetBT4` upgrade of `wrCode` (delegates directly to `BitCopy.wr_detBT4`). -/
theorem wrCode_detBT4 {o N : Nat} (hb : BlockAt p o wrCode) (d P g B : Nat)
    (hw : 16 ≤ w) (hg : g < 2 ^ 9) (hfd : Fits w (d + P / w + 1)) (hfP : Fits w P)
    (hdB : d + P / w + 1 < B) (hN : 1 ≤ N) :
    DetBT4 (spec := spec) w M p o wrCode N
      (fun c => c.data.regs xW = w ∧ c.data.regs xD = d ∧ c.data.regs xP = P ∧
        c.data.regs u3 = g ∧ c.data.mem (d + P / w) < 2 ^ (P % w))
      (execs wrCode)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = memW w c.data.mem d P g ∧ Keep c c')
      14 (fun _ => B) :=
  wr_detBT4 o N B hb d P g hw hg hfd hfP hdB hN

@[expose] def CntInv (fp hp n N : Nat) (m0 : Nat → Nat) (q0 k : Nat) (c : RAMCfg numRegs) :
    Prop :=
  k ≤ N ∧ c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
  c.data.regs xA = n ∧ c.data.regs xB = 1 ∧ c.data.regs xMask = 128 ∧ c.data.regs xD = 9 ∧
  c.data.regs xS = n / 128 ^ (N - k) ∧ c.data.regs xE = 9 * (N - k + 1)

@[expose] def varM1 (m0 : Nat → Nat) (hp len : Nat) : Nat → Nat :=
  Function.update (Function.update m0 hp (9 * len + 1)) (hp + 1) 0

@[expose] def EmitInv (w fp hp2 f d n N : Nat) (m1 : Nat → Nat) (q0 k : Nat)
    (c : RAMCfg numRegs) : Prop :=
  k ≤ N ∧ c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp2 ∧
  c.data.regs xF = f ∧ c.data.regs xW = w ∧ c.data.regs xMask = 128 ∧ c.data.regs xD = d ∧
  c.data.regs xE = 9 * N ∧ c.data.regs xB = 1 ∧ c.data.regs xA = n / 128 ^ (N - k) ∧
  c.data.regs xP = 9 * (N - k) ∧ (∀ x, x < d → c.data.mem x = m1 x) ∧
  (∀ t, t < 9 * (N - k) → sb w c.data.mem d t = vB n t) ∧
  c.data.mem (d + 9 * (N - k) / w) < 2 ^ (9 * (N - k) % w)

private theorem lt11_ne {i u : Fin numRegs} (hi : i.val < 11) (hu : 11 ≤ u.val := by decide) : i ≠ u :=
  fun h => by subst h; omega

private theorem fieldCode_detBT4 {o Nbound : Nat} (hb : BlockAt p o fieldCode) (v B : Nat)
    (hw : 16 ≤ w) (hv : Fits w v) (hN : 7 ≤ Nbound) :
    DetBT4 (spec := spec) w M p o fieldCode Nbound
      (fun c => c.data.regs xA = v ∧ c.data.regs xMask = 128 ∧ c.data.regs xB = 1)
      (execs fieldCode)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs u3 = 2 * (v % 128 + (1 - (1 - v / 128)) * 128) + 1 ∧
        ∀ i : Fin numRegs, i.val < 11 → c'.data.regs i = c.data.regs i) 9 (fun _ => B) := by
  have h1 : v % 128 < 128 := Nat.mod_lt _ (by decide)
  have hsh : (1 - (1 - v / 128)) <<< 7 = (1 - (1 - v / 128)) * 128 := Nat.shiftLeft_eq _ _
  ram_symexec using hb [fieldCode]
  all_goals first
    | (intro i hi; simp only [lt11_ne hi (u := u3), lt11_ne hi (u := u4), lt11_ne hi (u := u2),
         ↓reduceIte, RamSymExec.SymExec.SymExpr.eval])
    | ((try rw [‹c.data.regs xA = v›]); (try rw [‹c.data.regs xMask = 128›])
       (try rw [‹c.data.regs xB = 1›]); (try rw [hsh])
       first | exact fits_div hv | exact fits_two_pow_le hw (by omega) | omega)

private theorem advCode_detBT4 {o Nbound : Nat} (hb : BlockAt p o advCode) (v P B : Nat)
    (hw : 16 ≤ w) (hv : Fits w v) (hfP : Fits w (P + 9)) (hN : 9 ≤ Nbound) :
    DetBT4 (spec := spec) w M p o advCode Nbound
      (fun c => c.data.regs xA = v ∧ c.data.regs xMask = 128 ∧ c.data.regs xP = P)
      (execs advCode)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs xA = v / 128 ∧ c'.data.regs xP = P + 9 ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → i ≠ xP → c'.data.regs i = c.data.regs i)
      3 (fun _ => B) := by
  have _ : Fits w 9 := fits_two_pow_le hw (by decide)
  ram_symexec using hb [advCode]
  all_goals first
    | (intro i hi hA hP; simp only [hA, hP, lt11_ne hi (u := u5), ↓reduceIte, RamSymExec.SymExec.SymExpr.eval])
    | (simp only [‹c.data.regs xA = v›, ‹c.data.regs xMask = 128›]; exact fits_div hv)
    | (simp only [‹c.data.regs xA = v›, ‹c.data.regs xMask = 128›])

private theorem allocCode_detBT4 {o Nbound : Nat} (hb : BlockAt p o (allocCode w))
    (hp E B : Nat) (hw : 16 ≤ w) (hfitE : Fits w (E + 1))
    (hfitH : Fits w (hp + (E / w + 2))) (hB : hp + 1 < B) (hN : max w 1 ≤ Nbound) :
    DetBT4 (spec := spec) w M p o (allocCode w) Nbound
      (fun c => c.data.regs regHp = hp ∧ c.data.regs xE = E ∧ c.data.regs xB = 1)
      (execs (allocCode w))
      (fun c c' => c'.queries = c.queries ∧ c'.data.regs regFp = c.data.regs regFp ∧
        c'.data.regs regHp = hp + (E / w + 2) ∧ c'.data.regs xF = hp ∧ c'.data.regs xW = w ∧
        c'.data.regs xMask = c.data.regs xMask ∧ c'.data.regs xD = hp + 1 ∧ c'.data.regs xE = E ∧
        c'.data.regs xB = 1 ∧ c'.data.regs xA = c.data.regs xA ∧ c'.data.regs xP = 0 ∧
        c'.data.mem = Function.update (Function.update c.data.mem hp (E + 1)) (hp + 1) 0)
      12 (fun _ => B) := by
  have _ : Fits w w := Nat.lt_two_pow_self
  have _ := Nat.zero_le (E / w); have _ := Nat.div_le_self E w
  ram_symexec using hb [allocCode]
  all_goals
    try rw [‹c.data.regs regHp = hp›]
    try rw [‹c.data.regs xE = E›]
    try rw [‹c.data.regs xB = 1›]
    first | done | (refine fits_mono hfitH ?_; omega)

private theorem ebody_detBT4 {oB Nbound : Nat} (hb : BlockAt p oB ebodyCode)
    (fp hp2 f d n N B : Nat) (m1 : Nat → Nat) (q0 k : Nat) (hw : 16 ≤ w) (hN1 : 1 ≤ N)
    (hn : Fits w n) (hfP0 : Fits w (9 * N)) (hfd : Fits w (d + 9 * N / w + 1))
    (hdB : d + 9 * N / w + 1 < B) (hN : 9 ≤ Nbound) :
    DetBT4 (spec := spec) w M p oB ebodyCode Nbound (EmitInv w fp hp2 f d n N m1 q0 (k + 1))
      (fun c => execs advCode (execs wrCode (execs fieldCode c)))
      (fun _ c' => EmitInv w fp hp2 f d n N m1 q0 k c') 26 (fun _ => B) := by
  have hw0 : 0 < w := by omega
  obtain ⟨hbFW, hbA⟩ := blockAt_split (oB := oB + 23) (hb : BlockAt p oB _) (by simp [fieldCode, wrCode])
  obtain ⟨hbF, hbW⟩ := blockAt_split (oB := oB + 9) hbFW (by simp [fieldCode])
  let j := N - (k + 1); let P := 9 * j; let v := n / 128 ^ j; let g := 2 * vbyte n j + 1
  have hv : Fits w v := fits_mono hn (Nat.div_le_self _ _)
  have hg9 : g < 2 ^ 9 := frame_lt _ (vbyte_lt n j)
  have hgv : 2 * (v % 128 + (1 - (1 - v / 128)) * 128) + 1 = g := by unfold g vbyte; rw [div_pow_succ]
  have hP_le : P ≤ 9 * N := by dsimp [P, j]; omega
  have hdiv : P / w ≤ 9 * N / w := Nat.div_le_div_right hP_le
  have hF4 := (fieldCode_detBT4 (spec := spec) (M := M) (Nbound := Nbound) hbF v B hw hv (by omega)).mono'
    (Pre' := EmitInv w fp hp2 f d n N m1 q0 (k + 1))
    (Q' := fun _ c1 => EmitInv w fp hp2 f d n N m1 q0 (k + 1) c1 ∧ c1.data.regs u3 = g)
    (fun _ hI => ⟨hI.2.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.1⟩)
    (fun _ _ hI ⟨hq1, hm1, hu3, hk1⟩ => by
      obtain ⟨hkN, hq0, hfp, hhp, hf, hW', hM', hD', hE', hB', hA', hP', hlow, hcopy, hinv⟩ := hI
      exact ⟨⟨hkN, hq1.trans hq0, (hk1 regFp (by decide)).trans hfp, (hk1 regHp (by decide)).trans hhp,
        (hk1 xF (by decide)).trans hf, (hk1 xW (by decide)).trans hW', (hk1 xMask (by decide)).trans hM',
        (hk1 xD (by decide)).trans hD', (hk1 xE (by decide)).trans hE', (hk1 xB (by decide)).trans hB',
        (hk1 xA (by decide)).trans hA', (hk1 xP (by decide)).trans hP', hm1 ▸ hlow, hm1 ▸ hcopy, hm1 ▸ hinv⟩, hu3.trans hgv⟩) le_rfl
  have hW4 := (wr_detBT4 (spec := spec) (M := M) (oB + 9) Nbound B hbW d P g hw hg9
      (fits_mono hfd (by omega)) (fits_mono hfP0 hP_le) (by omega)
      (le_trans (by decide : RamSymExec.DetBT4.maxFields wrCode ≤ 1) (by omega))).mono'
    (Pre' := fun c1 => EmitInv w fp hp2 f d n N m1 q0 (k + 1) c1 ∧ c1.data.regs u3 = g)
    (Q' := fun c1 c2 => EmitInv w fp hp2 f d n N m1 q0 (k + 1) c1 ∧ c2.queries = c1.queries ∧ c2.data.mem = memW w c1.data.mem d P g ∧ Keep c1 c2)
    (fun _ ⟨hI, hu3⟩ => ⟨hI.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2.2.1, hu3, hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
    (fun _ _ ⟨hI, _⟩ hq => ⟨hI, hq⟩) le_rfl
  have hFW4 := detBT4_seq hF4 hW4 (fun _ _ _ h => h) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  refine (detBT4_seq_post hFW4 (advCode_detBT4 (spec := spec) (M := M) (Nbound := Nbound) hbA v P B hw hv
      (fits_mono hfP0 (by dsimp [P, j]; omega)) (by omega))
    (fun _ _ _ ⟨_, hI, _, _, hk2⟩ => ⟨(hk2 xA (by decide)).trans hI.2.2.2.2.2.2.2.2.2.2.1,
      (hk2 xMask (by decide)).trans hI.2.2.2.2.2.2.1, (hk2 xP (by decide)).trans hI.2.2.2.2.2.2.2.2.2.2.2.1⟩)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ ⟨_, hI, hq2, hm2, hk2⟩ ⟨hq3, hm3, hA3, hP3, hk3⟩ => ?_) le_rfl).eq_blk rfl
  obtain ⟨hkN, hq0, hfp, hhp, hf, hW', hM', hD', hE', hB', _, _, hlow, hcopy, hinv⟩ := hI
  have hreg (i : Fin numRegs) (hi : i.val < 11) (h1 : i ≠ xA) (h2 : i ≠ xP) := (hk3 i hi h1 h2).trans (hk2 i hi)
  have hmem : (execs advCode _).data.mem = memW w _ d P g := hm3.trans hm2
  refine ⟨by omega, hq3.trans (hq2.trans hq0),
    (hreg regFp (by decide) (by decide) (by decide)).trans hfp, (hreg regHp (by decide) (by decide) (by decide)).trans hhp,
    (hreg xF (by decide) (by decide) (by decide)).trans hf, (hreg xW (by decide) (by decide) (by decide)).trans hW',
    (hreg xMask (by decide) (by decide) (by decide)).trans hM', (hreg xD (by decide) (by decide) (by decide)).trans hD',
    (hreg xE (by decide) (by decide) (by decide)).trans hE', (hreg xB (by decide) (by decide) (by decide)).trans hB',
    by rw [hA3, show N - k = j + 1 by dsimp [j]; omega, div_pow_succ], by rw [hP3]; dsimp [P, j]; omega,
    fun x hx => by have := Nat.zero_le (P / w); rw [hmem, memW_other (w := w) _ d P g x (by omega) (by omega)]; exact hlow x hx,
    fun t ht => by
      rw [hmem]; by_cases htt : t < P
      · rw [sb_memW_lt hw0 _ _ _ _ _ htt]; exact hcopy t (by omega)
      · obtain ⟨t', rfl⟩ : ∃ t', t = P + t' := ⟨t - P, by omega⟩
        rw [sb_memW_field hw0 _ _ _ _ _ (by omega) hinv]
        unfold vB; rw [show (P + t') % 9 = t' by omega, show (P + t') / 9 = j by omega]
        rcases t' with _ | t''
        · exact frame_testBit_zero (vbyte n j)
        · simp only [show t'' + 1 ≠ 0 by omega, ite_false, Nat.add_sub_cancel]; exact frame_testBit_succ (vbyte n j) t'',
    by rw [hmem, show 9 * (N - k) = P + 9 by dsimp [P, j]; omega]; exact memW_inv hw0 _ d P g 9 (by omega) hg9 hinv⟩

/-- **Unified 4-in-1 `DetBT4Ex` for `varFin`** (`vExtra N` steps, touched `< hp + vExtra N`). -/
theorem varFin_detBT4 (dst oF : Nat) (hblk : BlockAt p oF (varFin w dst oF)) (fp hp hb0 n N : Nat)
    (m0 : Nat → Nat) (q0 f0 : Nat) (hw : 16 ≤ w) (hn0 : m0 (fp + (dst + 1)) = n)
    (hn : Fits w n) (hN1 : 1 ≤ N) (hN0 : n / 128 ^ (N - 1) < 128)
    (hNS : ∀ i, i + 1 < N → 128 ≤ n / 128 ^ i)
    (hdst : fp + dst + 2 ≤ hb0) (hbh : hb0 ≤ hp) (hfit : Fits w (hp + vExtra N)) :
    let Nmax := max (max w (max dst (oF + 56))) 128
    DetBT4Ex (spec := spec) w M p oF (varFin w dst oF) Nmax (ProPre fp hp m0 q0 f0)
      (fun _ c' => TailPost w fp hp hb0 dst m0 q0 (9 * N + 1) (frameF N (vF n)) c')
      (vExtra N) (fun _ => hp + vExtra N) := by
  intro Nmax; have hw0 : 0 < w := by omega
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
  have hfit' : Fits w (hp + (32 * (K + 1) + 23)) := hfit; have hW9 := Nat.div_le_self (9 * (K + 1)) w
  obtain ⟨hOpen, h1⟩ := blockAt_split (oB := oF + 9) (hblk : BlockAt p oF _) rfl
  obtain ⟨hCnt, h2⟩ := blockAt_split (oB := oF + 13) h1 rfl
  obtain ⟨hAlloc, h3⟩ := blockAt_split (oB := oF + 25) h2 rfl
  obtain ⟨hEmit, hClose⟩ := blockAt_split (oB := oF + 53) h3 rfl
  have hOpen4 : DetBT4 (spec := spec) w M p oF (openCode dst) Nmax (ProPre fp hp m0 q0 f0)
      (execs (openCode dst)) (fun _ c' => CntInv fp hp n K m0 q0 K c') 9 (fun _ => hp + vExtra (K + 1)) := by
    have _ : Fits w 128 := fits_two_pow_le hw (by norm_num)
    have _ : Fits w 9 := fits_two_pow_le hw (by norm_num)
    ram_symexec using hOpen [openCode] unfolding [ProPre, CntInv]
    all_goals first
      | ((try rw [‹c.data.regs regFp = fp›]); exact fits_mono hfit' (by omega))
      | (rw [‹c.data.regs regFp = fp›, ‹c.data.mem = m0›, hn0]; try simp)
  have hCnt4 := by
    obtain ⟨-, hbCB, -⟩ := blockAt_whileBlk_parts (body := cbodyCode) hCnt
    exact detBT4_for (spec := spec) (w := w) (M := M) (p := p) (N := Nmax) (tB := 2)
      (.lt xS xMask) (CntInv fp hp n K m0 q0) (fun _ => hp + vExtra (K + 1)) hCnt
      (by ram_smallp [cbodyCode]) (by ram_qfree [cbodyCode]) (by simp [cbodyCode]; omega)
      (fun _ _ _ hI => by simpa [CntInv, goto] using hI) (fun _ _ => rfl)
      (fun _ _ ⟨_, _, _, _, _, _, _, hM, _, hS, _⟩ => by simp [condHolds, hM, hS]; simpa using hN0)
      (fun k _ _ ⟨hk, _, _, _, _, _, _, hM, _, hS, _⟩ => by
        have := hNS (K - (k + 1)) (by omega); simp [condHolds, hM, hS]; omega)
      (fun k => by
        ram_symexec using hbCB [cbodyCode] unfolding [CntInv]
        · rw [‹c.data.regs xS = _›, ‹c.data.regs xMask = _›]
          exact fits_mono hn (le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _))
        · rw [‹c.data.regs xS = _›, ‹c.data.regs xMask = _›, show K - k = K - (k + 1) + 1 by omega, div_pow_succ])
      (fun _ _ _ => le_rfl) K
  have hAlloc4 : DetBT4 (spec := spec) w M p (oF + 13) (allocCode w) Nmax (CntInv fp hp n K m0 q0 0)
      (execs (allocCode w)) (fun _ c' => EmitInv w fp (hp + 1 + wordsFor w (9 * (K + 1) + 1)) hp
        (hp + 1) n (K + 1) (varM1 m0 hp (K + 1)) q0 (K + 1) c') 12 (fun _ => hp + vExtra (K + 1)) := by
    refine (allocCode_detBT4 (Nbound := Nmax) hAlloc hp (9 * (K + 1)) (hp + vExtra (K + 1)) hw
      (fits_mono hfit' (by omega)) (fits_mono hfit' (by omega)) (by unfold vExtra; omega) (by omega)).mono'
      (fun _ hI => ⟨hI.2.2.2.2.1, by simpa using hI.2.2.2.2.2.2.2.2.2.2, hI.2.2.2.2.2.2.1⟩)
      (fun c _ hI ⟨hq', hfp', hhp', hf', hW', hM', hD', hE', hB', hA', hP', hm'⟩ => ?_) le_rfl
    obtain ⟨_, hq, hm, hfp, _, hA, _, hM, _, _, _⟩ := hI; rw [wordsFor_succ_mul w _ hw0]
    exact ⟨le_rfl, hq'.trans hq, hfp'.trans hfp, by omega, hf', hW', hM'.trans hM, hD', hE', hB',
      by simpa using hA'.trans hA, by simpa using hP',
      fun x hx => by rw [hm', hm]; simp [varM1, Function.update_apply],
      fun t ht => by simp at ht, by rw [hm', hm]; simp⟩
  have hEmit4 := by
    obtain ⟨-, hbEB, -⟩ := blockAt_whileBlk_parts (body := ebodyCode) hEmit
    exact detBT4_for (spec := spec) (w := w) (M := M) (p := p) (N := Nmax) (tB := 26)
      (.eq xP xE) (EmitInv w fp (hp + 1 + wordsFor w (9 * (K + 1) + 1)) hp (hp + 1) n (K + 1)
        (varM1 m0 hp (K + 1)) q0) (fun _ => hp + vExtra (K + 1)) hEmit
      (by ram_smallp [ebodyCode, fieldCode, wrCode, advCode])
      (by ram_qfree [ebodyCode, fieldCode, wrCode, advCode]) (by simp [ebodyCode]; omega)
      (fun _ _ _ hI => by simpa [EmitInv, goto] using hI) (fun _ _ => rfl)
      (fun _ _ ⟨_, _, _, _, _, _, _, _, hE, _, _, hP, _⟩ => by simp [condHolds, hE, hP])
      (fun _ _ _ ⟨hk, _, _, _, _, _, _, _, hE, _, _, hP, _⟩ => by simp [condHolds, hE, hP]; omega)
      (fun k => ebody_detBT4 hbEB fp (hp + 1 + wordsFor w (9 * (K + 1) + 1)) hp (hp + 1)
        n (K + 1) (hp + vExtra (K + 1)) (varM1 m0 hp (K + 1)) q0 k hw (by omega) hn
        (fits_mono hfit' (by omega)) (fits_mono hfit' (by omega)) (by unfold vExtra; omega) (by omega))
      (fun _ _ _ => le_rfl) (K + 1)
  have hClose4 : DetBT4 (spec := spec) w M p (oF + 53) (closeCode dst) Nmax
      (EmitInv w fp (hp + 1 + wordsFor w (9 * (K + 1) + 1)) hp (hp + 1) n (K + 1) (varM1 m0 hp (K + 1)) q0 0)
      (execs (closeCode dst)) (fun _ c' => TailPost w fp hp hb0 dst m0 q0 (9 * (K + 1) + 1)
        (frameF (K + 1) (vF n)) c') 3 (fun _ => hp + vExtra (K + 1)) := by
    have hFL := frameF_length (K + 1) (vF n)
    have hC0 : DetBT4 (spec := spec) w M p (oF + 53) (closeCode dst) Nmax
        (fun c => c.data.regs regFp = fp ∧ c.data.regs xF = hp) (execs (closeCode dst))
        (fun c c' => c'.queries = c.queries ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = c.data.regs regHp ∧
          c'.data.mem = Function.update c.data.mem (fp + dst) hp) 3 (fun _ => hp + vExtra (K + 1)) := by
      ram_symexec using hClose [closeCode]
      all_goals (try rw [‹c.data.regs regFp = fp›]; try rw [‹c.data.regs xF = hp›])
    refine hC0.mono' (fun _ hI => ⟨hI.2.2.1, hI.2.2.2.2.1⟩) (fun c _ hI ⟨hq', hfp', hhp', hm'⟩ => ?_) le_rfl
    obtain ⟨_, hq, _, hhp, _, _, _, _, _, _, _, _, hlow, hsb, htop⟩ := hI
    refine ⟨hq'.trans hq, hfp', hhp'.trans hhp, fun a ha hne => by
        rw [hm', Function.update_of_ne hne, hlow a (by omega)]
        simp [varM1, show a ≠ hp + 1 by omega, show a ≠ hp by omega],
      by rw [hm', Function.update_self],
      ⟨by rw [hm', Function.update_of_ne (by omega), hlow hp (by omega), hFL]; simp [varM1],
       hbh, le_of_eq (by rw [hFL]), ?_⟩⟩
    rw [unpackWords_eq_iff_sb hw0]; intro i hi; rw [hFL] at hi
    have hupd : sb w (Function.update c.data.mem (fp + dst) hp) (hp + 1) i = sb w c.data.mem (hp + 1) i := by
      unfold sb; rw [Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (show fp + dst < hp + 1 by omega)
        (Nat.le_add_right _ _)))]
    rw [hm', hupd]; by_cases hi9 : i = 9 * (K + 1)
    · subst hi9; rw [frameF_getElem]; simp only [ite_true]
      simp only [Nat.sub_zero] at htop; exact testBit_false_of_lt_pow htop le_rfl
    · rw [frameF_vB n (K + 1) i (by omega)]; exact hsb i (by omega)
  have h45 := detBT4_seq hEmit4 hClose4 (fun _ _ _ h => h) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  have h345 := detBT4_seq hAlloc4 h45 (fun _ _ _ h => h) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  have h2345 := detBT4_seq hCnt4 h345 (fun _ _ _ h => h) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  have hAll := detBT4_seq hOpen4 h2345 (fun _ _ _ h => h) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  exact ⟨_, hAll.mono' (fun _ h => h) (fun _ _ _ ⟨_, _, _, _, hT⟩ => hT) (by unfold vExtra; omega)⟩

theorem varFin_det (dst oF : Nat) (hblk : BlockAt p oF (varFin w dst oF)) (fp hp hb0 n N : Nat)
    (m0 : Nat → Nat) (q0 f0 : Nat) (hw : 16 ≤ w) (hn0 : m0 (fp + (dst + 1)) = n)
    (hn : Fits w n) (hN1 : 1 ≤ N) (hN0 : n / 128 ^ (N - 1) < 128)
    (hNS : ∀ i, i + 1 < N → 128 ≤ n / 128 ^ i)
    (hdst : fp + dst + 2 ≤ hb0) (hbh : hb0 ≤ hp) (hfit : Fits w (hp + vExtra N)) :
    ∃ g, DetB (spec := spec) w M p oF 56 (ProPre fp hp m0 q0 f0) g
      (fun _ c' => TailPost w fp hp hb0 dst m0 q0 (9 * N + 1) (frameF N (vF n)) c') (vExtra N) :=
  (varFin_detBT4 dst oF hblk fp hp hb0 n N m0 q0 f0 hw hn0 hn hN1 hN0 hNS hdst hbh hfit).toDetB

theorem varFin_exitsTouched (dst oF : Nat) (hblk : BlockAt p oF (varFin w dst oF))
    (fp hp hb0 n N : Nat) (m0 : Nat → Nat) (q0 f0 : Nat) (hw : 16 ≤ w)
    (hn0 : m0 (fp + (dst + 1)) = n) (hn : Fits w n) (hN1 : 1 ≤ N)
    (hN0 : n / 128 ^ (N - 1) < 128) (hNS : ∀ i, i + 1 < N → 128 ≤ n / 128 ^ i)
    (hdst : fp + dst + 2 ≤ hb0) (hbh : hb0 ≤ hp) (hfit : Fits w (hp + vExtra N)) :
    BlockExitsTouched (spec := spec) w M p oF 56 (ProPre fp hp m0 q0 f0) (fun _ => hp + vExtra N) :=
  (varFin_detBT4 dst oF hblk fp hp hb0 n N m0 q0 f0 hw hn0 hn hN1 hN0 hNS hdst hbh hfit).toBlockExitsTouched

end DetBT4Proofs
end Template
end Computational.Proofs.WordRAM.Compile.Templates.Varint
