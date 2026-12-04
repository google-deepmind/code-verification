/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.ConvFin -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac

/-!
# Macro-free byte unframing loop (`deconvLoop`, lane L1e)

Untrusted. The inverse of `ConvLoop.convLoop`: a relocatable word-RAM loop turning the byte-list
frame stream of `bs : List (BitVec 8)` (per byte a `true` frame bit and 8 bits, then a `false`
terminator; base word `a`) into exactly `n` raw little-endian bytes at `d`: byte `i < n` is `bs[i]`
if `i < |bs|` and `0` otherwise (`dB bs`). It reuses lane L1c's field reader `BitCopy.rdCode`
(9-bit read) and field writer `BitCopy.wrCode`. The loop runs exactly `n` iterations; once the
terminator is reached the source cursor stops and every further byte is `0` (branch-free):

* `dfixCode` (7 instructions): `f := u3 &&& 1`, `u3 := (u3 >>> 1) * f`, `S += 9 f`;
* `dstepCode` (2 instructions): `P += 8`;
* `deconvLoop` (44 instructions, `44 n + 1` steps), invariant `DeconvInv`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries exec_queries)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_loop det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb rdVal rdVal_lt rdVal_sb memW
  memW_other sb_memW_lt sb_memW_field memW_inv)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3
  u4 u5 rdCode wrCode rd_det wr_det Keep det_paramG fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore (RegOnlyAvoid execs_regOnly
  blkSplit loopParts detParamWit detSeqEx)

/-! ## 1. Code -/

/-- Unframe fix-up (7 instructions): `f := u3 &&& 1`, `u3 := (u3 >>> 1) * f`, `S += 9 f`. -/
@[expose] def dfixCode : List (RAMInstr numRegs) :=
  [.const u4 1,
   .bin .and u5 u3 u4,
   .bin .shiftRight u3 u3 u4,
   .bin .mul u3 u3 u5,
   .const u4 9,
   .bin .mul u5 u5 u4,
   .bin .add xS xS u5]

/-- Destination cursor step (2 instructions): `P += 8`. -/
@[expose] def dstepCode : List (RAMInstr numRegs) :=
  [.const u5 8,
   .bin .add xP xP u5]

/-- Loop body (42 instructions). -/
@[expose] def dbodyCode : List (RAMInstr numRegs) := rdCode ++ dfixCode ++ wrCode ++ dstepCode

/-- Byte unframing loop (44 instructions, layout of `det_loop`): exit when `P = E`. -/
@[expose] def deconvLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xP xE) (oL + 44) :: dbodyCode ++ [.jump oL]

@[simp] theorem dfixCode_length : dfixCode.length = 7 := rfl
@[simp] theorem dstepCode_length : dstepCode.length = 2 := rfl
@[simp] theorem dbodyCode_length : dbodyCode.length = 42 := rfl
@[simp] theorem deconvLoop_length (oL : Nat) : (deconvLoop oL).length = 44 := rfl

/-! ## 2. The raw byte stream -/

/-- Bit `t` of the raw little-endian byte stream of `bs`, zero-padded. -/
@[expose] def dB (bs : List (BitVec 8)) (t : Nat) : Bool := (bs.getD (t / 8) 0#8).getLsbD (t % 8)

theorem dB_of_ge (bs : List (BitVec 8)) (t : Nat) (h : bs.length ≤ t / 8) : dB bs t = false := by
  unfold dB
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  simp

theorem and_one_of_testBit (g : Nat) : g &&& 1 = if g.testBit 0 then 1 else 0 := by
  rw [Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one g with h | h <;> simp [Nat.testBit_zero, h]

/-! ## 3. Straight-line blocks -/

section Blocks

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private theorem regs_lt11_avoid {code : List (RAMInstr numRegs)} {c : RAMCfg numRegs} {skip : Fin numRegs}
    (h : RegOnlyAvoid ([regHp, regFp, xW, xMask, xD, xP, xA, xS, xE, xB, xF].filter (· ≠ skip)) code = true) :
    c.data.mem = (execs code c).data.mem ∧
    ∀ i : Fin numRegs, i.val < 11 → i ≠ skip → (execs code c).data.regs i = c.data.regs i := by
  have ⟨hm, hr⟩ := execs_regOnly _ code c h
  refine ⟨hm.symm, fun ⟨k, hk⟩ hlt hne => ?_⟩
  simp only at hlt
  have hmem : (⟨k, hk⟩ : Fin numRegs) ∈ [regHp, regFp, xW, xMask, xD, xP, xA, xS, xE, xB, xF] := by
    interval_cases k <;> simp [regHp, regFp, xW, xMask, xD, xP, xA, xS, xE, xB, xF]
  exact hr ⟨k, hk⟩ (List.mem_filter.mpr ⟨hmem, decide_eq_true hne⟩)

theorem dfix_det (o : Nat) (hb : BlockAt p o dfixCode) (g S : Nat) (hw : 16 ≤ w)
    (hg : g < 2 ^ 9) (hfS : Fits w (S + 9)) :
    DetB (spec := spec) w M p o 7
      (fun c => c.data.regs u3 = g ∧ c.data.regs xS = S)
      (execs dfixCode)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs xS = S + (g &&& 1) * 9 ∧ c'.data.regs u3 = (g >>> 1) * (g &&& 1) ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → c'.data.regs i = c.data.regs i)
      7 := by
  have hf : g &&& 1 ≤ 1 := Nat.and_le_right
  have hsh : g >>> 1 < 2 ^ 8 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hm : (g >>> 1) * (g &&& 1) ≤ g >>> 1 := le_trans (Nat.mul_le_mul_left _ hf) (Nat.mul_one _).le
  have hm9 : (g &&& 1) * 9 ≤ 9 := by omega
  exact (det_straight (spec := spec) (w := w) (M := M) (p := p) dfixCode o hb).mono'
    (fun c ⟨h3, hS⟩ => by
      det_simp [dfixCode, h3, hS]
      exact ⟨fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by omega),
        fits_two_pow_le hw (by omega), fits_two_pow_le hw (by omega),
        fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by omega), fits_mono hfS (by omega)⟩)
    (fun c _ ⟨h3, hS⟩ _ =>
      have ⟨hm', hr'⟩ := regs_lt11_avoid (skip := xS) (c := c) (by decide)
      ⟨execs_queries .., hm'.symm, by det_simp [dfixCode, h3, hS], by det_simp [dfixCode, h3], hr'⟩) le_rfl

theorem dstep_det (o : Nat) (hb : BlockAt p o dstepCode) (P : Nat) (hw : 16 ≤ w)
    (hfP : Fits w (P + 8)) :
    DetB (spec := spec) w M p o 2
      (fun c => c.data.regs xP = P)
      (execs dstepCode)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs xP = P + 8 ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xP → c'.data.regs i = c.data.regs i)
      2 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) dstepCode o hb).mono'
    (fun c hc => by det_simp [dstepCode, hc]; exact ⟨fits_two_pow_le hw (by norm_num), hfP⟩)
    (fun c _ hc _ =>
      have ⟨hm', hr'⟩ := regs_lt11_avoid (skip := xP) (c := c) (by decide)
      ⟨execs_queries .., hm'.symm, by det_simp [dstepCode, hc], hr'⟩) le_rfl

/-! ## 4. The loop -/

/-- Loop invariant of `deconvLoop` with `k` of `n` output bytes remaining (`K` source bytes).
`rs` fixes registers `< 11` other than the cursors; the source stream (`m0`, base `a`) lies below
`d`. -/
@[expose] def DeconvInv (w a d n K : Nat) (bs : List (BitVec 8)) (m0 : Nat → Nat)
    (rs : Fin numRegs → Nat) (q0 : Nat) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  k ≤ n ∧ c.queries = q0 ∧
  c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xA = a ∧
  c.data.regs xD = d ∧ c.data.regs xE = 8 * n ∧ c.data.regs xB = 511 ∧
  c.data.regs xS = 9 * min (n - k) K ∧ c.data.regs xP = 8 * (n - k) ∧
  (∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xP → c.data.regs i = rs i) ∧
  (∀ x, x < d → c.data.mem x = m0 x) ∧
  (∀ t, t < 8 * (n - k) → sb w c.data.mem d t = dB bs t) ∧
  c.data.mem (d + 8 * (n - k) / w) < 2 ^ (8 * (n - k) % w)

/-- The loop body as a composition. -/
@[expose] def dbodyG (c : RAMCfg numRegs) : RAMCfg numRegs :=
  execs dstepCode (execs wrCode (execs dfixCode (execs rdCode c)))

theorem dbody_det (oB : Nat) (hb : BlockAt p oB dbodyCode) (a d n K : Nat) (bs : List (BitVec 8))
    (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 k : Nat) (hw : 16 ≤ w)
    (hfS0 : Fits w (9 * n)) (hfa : Fits w (a + 9 * K / w + 1)) (hfP0 : Fits w (8 * n))
    (hfd : Fits w (d + 8 * n / w + 1))
    (hsrc : ∀ t, t < 9 * K + 1 → a + t / w < d)
    (hfr : ∀ i, i < K → sb w m0 a (9 * i) = true)
    (hend : sb w m0 a (9 * K) = false)
    (hdat : ∀ i t, i < K → t < 8 → sb w m0 a (9 * i + 1 + t) = dB bs (8 * i + t))
    (hK : bs.length = K) :
    DetB (spec := spec) w M p oB 42 (DeconvInv w a d n K bs m0 rs q0 (k + 1)) dbodyG
      (fun _ c' => DeconvInv w a d n K bs m0 rs q0 k c') 42 := by
  have hw0 : 0 < w := by omega
  obtain ⟨hbR, r1⟩ := blkSplit (oB := oB + 19) (by simpa [dbodyCode, List.append_assoc] using hb) (by simp)
  obtain ⟨hbF, r2⟩ := blkSplit (oB := oB + 26) r1 (by simp)
  obtain ⟨hbW, hbS⟩ := blkSplit (oB := oB + 40) r2 (by simp)
  refine det_paramG _ (fun c => c.data.mem) (fun m c => DeconvInv w a d n K bs m0 rs q0 (k + 1) c ∧
    c.data.mem = m) _ _ (fun c hc => ⟨hc, rfl⟩) (fun m => ?_)
  by_cases hk : k + 1 ≤ n
  swap
  · exact (det_vac (spec := spec) (w := w) (M := M) (p := p) oB 42 42 dbodyG
      (fun _ _ => True)).mono' (fun c hc => hk hc.1.1) (fun _ _ hc _ => (hk hc.1.1).elim) le_rfl
  let j := n - (k + 1); have hj1 : n - k = j + 1 := by omega
  let S := 9 * min j K; let P := 8 * j
  let g := rdVal w (m (a + S / w)) (m (a + S / w + 1)) (S % w) 9
  have hSK : S ≤ 9 * K := by omega
  have hfa' : Fits w (a + S / w + 1) := fits_mono hfa (by have := Nat.div_le_div_right (c := w) hSK; omega)
  have hfd' : Fits w (d + P / w + 1) := fits_mono hfd (by have := Nat.div_le_div_right (c := w) (show P ≤ 8 * n by omega); omega)
  have hg9 : g < 2 ^ 9 := rdVal_lt _ _ _ 9 (by omega)
  let g' := (g >>> 1) * (g &&& 1)
  have hg' : g' < 2 ^ 8 := by
    have hf : g &&& 1 ≤ 1 := Nat.and_le_right
    have hsh : g >>> 1 < 2 ^ 8 := by rw [Nat.shiftRight_eq_div_pow]; omega
    exact lt_of_le_of_lt (le_trans (Nat.mul_le_mul_left _ hf) (Nat.mul_one _).le) hsh
  let FrD (c : RAMCfg numRegs) :=
    c.queries = q0 ∧ c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧
    c.data.regs xA = a ∧ c.data.regs xD = d ∧ c.data.regs xE = 8 * n ∧ c.data.regs xB = 511 ∧
    (∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xP → c.data.regs i = rs i)
  let MOk (c : RAMCfg numRegs) :=
    (∀ x, x < d → c.data.mem x = m0 x) ∧ (∀ t, t < P → sb w c.data.mem d t = dB bs t) ∧
    c.data.mem (d + P / w) < 2 ^ (P % w)
  have fr_keep : ∀ {c c' : RAMCfg numRegs}, FrD c → c'.queries = c.queries →
      (∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xP → c'.data.regs i = c.data.regs i) → FrD c' :=
    fun ⟨hq, hW, hM, hA, hD, hE, hB, hr⟩ sq sr =>
      ⟨sq.trans hq, (sr xW (by decide) (by decide) (by decide)).trans hW,
       (sr xMask (by decide) (by decide) (by decide)).trans hM, (sr xA (by decide) (by decide) (by decide)).trans hA,
       (sr xD (by decide) (by decide) (by decide)).trans hD, (sr xE (by decide) (by decide) (by decide)).trans hE,
       (sr xB (by decide) (by decide) (by decide)).trans hB, fun i hi h1 h2 => (sr i hi h1 h2).trans (hr i hi h1 h2)⟩
  have hR : DetB (spec := spec) w M p oB 19 (fun c => DeconvInv w a d n K bs m0 rs q0 (k + 1) c ∧ c.data.mem = m) (execs rdCode)
      (fun _ c' => FrD c' ∧ c'.data.mem = m ∧ MOk c' ∧ c'.data.regs xS = S ∧ c'.data.regs xP = P ∧ c'.data.regs u3 = g) 19 :=
    (rd_det oB hbR a S hw hfa' (fits_mono hfS0 (by omega))).mono'
      (fun _ ⟨⟨_, _, hW', hM', hA', _, _, hB', hS', _⟩, _⟩ => ⟨hW', hM', hA', hS', hB'⟩)
      (fun _ _ ⟨⟨_, hq0, hW', hM', hA', hD', hE', hB', hS', hP', hrs, hlo, hcp, hinv⟩, hm⟩ ⟨hq1, hm1, hk1, hu3⟩ =>
        ⟨fr_keep ⟨hq0, hW', hM', hA', hD', hE', hB', hrs⟩ hq1 (fun i hi _ _ => hk1 i hi),
         hm1.trans hm, by dsimp only [MOk]; rw [hm1]; exact ⟨hlo, hcp, hinv⟩,
         (hk1 xS (by decide)).trans hS', (hk1 xP (by decide)).trans hP', by rw [hu3, hm]⟩) le_rfl
  have hF : DetB (spec := spec) w M p (oB + 19) 7
      (fun c => FrD c ∧ c.data.mem = m ∧ MOk c ∧ c.data.regs xS = S ∧ c.data.regs xP = P ∧ c.data.regs u3 = g) (execs dfixCode)
      (fun _ c' => FrD c' ∧ c'.data.mem = m ∧ MOk c' ∧ c'.data.regs xS = S + (g &&& 1) * 9 ∧ c'.data.regs xP = P ∧ c'.data.regs u3 = g') 7 :=
    (dfix_det (oB + 19) hbF g S hw hg9 (fits_mono hfS0 (by omega))).mono'
      (fun _ ⟨_, _, _, hS, _, hu⟩ => ⟨hu, hS⟩)
      (fun _ _ ⟨hFr, hm, hMo, _, hP, _⟩ ⟨hq, hm', hS', hu', hk'⟩ =>
        ⟨fr_keep hFr hq (fun i hi h1 _ => hk' i hi h1), hm'.trans hm, by dsimp only [MOk]; rw [hm']; exact hMo,
         hS', (hk' xP (by decide) (by decide)).trans hP, hu'⟩) le_rfl
  have hW : DetB (spec := spec) w M p (oB + 26) 14
      (fun c => FrD c ∧ c.data.mem = m ∧ MOk c ∧ c.data.regs xS = S + (g &&& 1) * 9 ∧ c.data.regs xP = P ∧ c.data.regs u3 = g') (execs wrCode)
      (fun _ c' => FrD c' ∧ c'.data.mem = memW w m d P g' ∧ (∀ x, x < d → m x = m0 x) ∧
        (∀ t, t < P → sb w m d t = dB bs t) ∧ m (d + P / w) < 2 ^ (P % w) ∧
        c'.data.regs xS = S + (g &&& 1) * 9 ∧ c'.data.regs xP = P) 14 :=
    (wr_det (oB + 26) hbW d P g' hw (lt_trans hg' (by norm_num)) hfd' (fits_mono hfP0 (by omega))).mono'
      (fun _ ⟨⟨_, hW', _, _, hD', _, _, _⟩, _, ⟨_, _, hinv⟩, _, hP, hu⟩ => ⟨hW', hD', hP, hu, hinv⟩)
      (fun _ _ ⟨hFr, hm, ⟨hlo, hcp, hinv⟩, hS, hP, _⟩ ⟨hq, hm', hk'⟩ =>
        ⟨fr_keep hFr hq (fun i hi _ _ => hk' i hi), by rw [hm', hm], by rw [← hm]; exact hlo,
         by rw [← hm]; exact hcp, by rw [← hm]; exact hinv,
         (hk' xS (by decide)).trans hS, (hk' xP (by decide)).trans hP⟩) le_rfl
  have hS : DetB (spec := spec) w M p (oB + 40) 2
      (fun c => FrD c ∧ c.data.mem = memW w m d P g' ∧ (∀ x, x < d → m x = m0 x) ∧
        (∀ t, t < P → sb w m d t = dB bs t) ∧ m (d + P / w) < 2 ^ (P % w) ∧
        c.data.regs xS = S + (g &&& 1) * 9 ∧ c.data.regs xP = P) (execs dstepCode)
      (fun _ c' => DeconvInv w a d n K bs m0 rs q0 k c') 2 :=
    (dstep_det (oB + 40) hbS P hw (fits_mono hfP0 (by omega))).mono'
      (fun _ ⟨_, _, _, _, _, _, hP⟩ => hP)
      (fun _ _ ⟨hFr, hmW, hlow', hcopy', hinv', hS', _⟩ ⟨hq, hm', hP', hk'⟩ => by
        have hbit : ∀ t, t < 9 → S + t < 9 * K + 1 → g.testBit t = sb w m0 a (S + t) := fun t ht hst => by
          rw [rdVal_sb hw0 m a S 9 t (by omega) ht]; unfold sb; rw [hlow' _ (hsrc _ hst)]
        have hfix : g &&& 1 = if j < K then 1 else 0 := by
          rw [and_one_of_testBit]
          by_cases hjK : j < K
          · have h0 := hbit 0 (by omega) (by omega); rw [show S + 0 = 9 * j by omega, hfr j hjK] at h0; simp [h0, hjK]
          · have h0 := hbit 0 (by omega) (by omega); rw [show S + 0 = 9 * K by omega, hend] at h0; simp [h0, hjK]
        have ⟨hq', hW', hM', hA', hD', hE', hB', hrs'⟩ := fr_keep hFr hq (fun i hi _ h2 => hk' i hi h2)
        have hmemB : (execs dstepCode _).data.mem = memW w m d P g' := hm'.trans hmW
        refine ⟨by omega, hq', hW', hM', hA', hD', hE', hB',
          by rw [hk' xS (by decide) (by decide), hS', hfix, hj1]; split <;> omega,
          by rw [hP', show 8 * (n - k) = P + 8 by omega], hrs',
          fun x hx => by
            rw [hmemB, memW_other (w := w) m d P g' x (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)))
              (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))]
            exact hlow' x hx,
          fun t ht => by
            rw [hj1] at ht; rw [hmemB]
            by_cases htt : t < P
            · rw [sb_memW_lt hw0 _ _ _ _ _ htt]; exact hcopy' t htt
            · obtain ⟨t', rfl⟩ : ∃ t', t = P + t' := ⟨t - P, by omega⟩
              rw [sb_memW_field hw0 _ _ _ _ _ (by omega) hinv']; show ((g >>> 1) * (g &&& 1)).testBit t' = _; rw [hfix]
              by_cases hjK : j < K
              · simp only [hjK, ↓reduceIte, Nat.mul_one]
                rw [Nat.testBit_shiftRight, hbit (1 + t') (by omega) (by omega), show S + (1 + t') = 9 * j + 1 + t' by omega, hdat j t' hjK (by omega)]
              · simp only [hjK, ↓reduceIte, Nat.mul_zero, Nat.zero_testBit]; exact (dB_of_ge bs _ (by omega)).symm,
          by rw [hmemB, show 8 * (n - k) = P + 8 by omega]; exact memW_inv hw0 m d P g' 8 (by omega) hg' hinv'⟩) le_rfl
  have dseq : ∀ {o la lb tA tB : Nat} {Pre Mid Post : RAMCfg numRegs → Prop} {gA gB},
      DetB (spec := spec) w M p o la Pre gA (fun _ c' => Mid c') tA →
      DetB (spec := spec) w M p (o + la) lb Mid gB (fun _ c'' => Post c'') tB →
      DetB (spec := spec) w M p o (la + lb) Pre (fun c => gB (gA c)) (fun _ c'' => Post c'') (tA + tB) :=
    fun hA hB => (det_seq hA hB (fun _ _ _ hq => hq)).mono' (fun _ h => h) (fun _ _ _ hq => hq.2) le_rfl
  exact (dseq hR (dseq hF (dseq hW hS))).mono' (fun _ h => h) (fun _ _ _ hq _ => hq) le_rfl

theorem deconvLoop_det (oL : Nat) (hb : BlockAt p oL (deconvLoop oL)) (a d n K : Nat)
    (bs : List (BitVec 8)) (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 : Nat) (hw : 16 ≤ w)
    (hfS0 : Fits w (9 * n)) (hfa : Fits w (a + 9 * K / w + 1)) (hfP0 : Fits w (8 * n))
    (hfd : Fits w (d + 8 * n / w + 1))
    (hsrc : ∀ t, t < 9 * K + 1 → a + t / w < d)
    (hfr : ∀ i, i < K → sb w m0 a (9 * i) = true)
    (hend : sb w m0 a (9 * K) = false)
    (hdat : ∀ i t, i < K → t < 8 → sb w m0 a (9 * i + 1 + t) = dB bs (8 * i + t))
    (hK : bs.length = K) :
    ∃ g, DetB (spec := spec) w M p oL 44 (DeconvInv w a d n K bs m0 rs q0 n) g
      (fun _ c' => DeconvInv w a d n K bs m0 rs q0 0 c') (n * 44 + 1) := by
  obtain ⟨hbr, hbody, hj⟩ := loopParts 42 (by simpa [deconvLoop] using hb)
  exact ⟨_, det_loop (spec := spec) (w := w) (M := M) (p := p) (.eq xP xE)
    (DeconvInv w a d n K bs m0 rs q0) (gB := dbodyG) hbr hj (fun _ _ _ hI => hI)
    (fun _ _ ⟨_, _, _, _, _, _, hE, _, _, hP, _⟩ => by simp [condHolds, hE, hP])
    (fun _ _ _ ⟨hk, _, _, _, _, _, hE, _, _, hP, _⟩ => by simp [condHolds, hE, hP]; omega)
    (fun k => dbody_det (oL + 1) hbody a d n K bs m0 rs q0 k hw hfS0 hfa hfP0 hfd hsrc hfr hend hdat hK) n⟩

end Blocks

/-! ## 5. The finisher -/

section Fin

open Computational.Proofs.WordRAM.Compile.Interface (BlobAt)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (det_param)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (unpackWords_eq_iff_sb
  testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (frameF frameF_length frameF_getElem
  encode_bytes_frameF closeCode closeCode_length convExtra wordsFor_le_self div_le_wordsFor
  div_lt_wordsFor mask_eq)

/-- Prologue (24 instructions): as `ConvFin.openCode`, with result header `8 n`. -/
@[expose] def dopenCode (w n dst : Nat) : List (RAMInstr numRegs) :=
  [.const xB 1,
   .const u1 dst,
   .bin .add u1 regFp u1,
   .bin .add xA u1 xB,
   .load xA xA,
   .bin .add xA xA xB,
   .copy xF regHp,
   .const u2 (8 * n),
   .store xF u2,
   .bin .add xD xF xB,
   .const u2 0,
   .store xD u2,
   .const u2 (wordsFor w (8 * n) + 1),
   .bin .add regHp regHp u2,
   .const xW w,
   .const u2 (w - 1),
   .bin .shiftLeft xMask xB u2,
   .bin .sub xMask xMask xB,
   .bin .add xMask xMask xMask,
   .bin .add xMask xMask xB,
   .const xB 511,
   .const xE (8 * n),
   .const xS 0,
   .const xP 0]

/-- Complete relocatable finisher (71 instructions). -/
@[expose] def deconvFin (w n dst oF : Nat) : List (RAMInstr numRegs) :=
  dopenCode w n dst ++ (deconvLoop (oF + 24) ++ closeCode dst)

@[simp] theorem dopenCode_length (w n dst : Nat) : (dopenCode w n dst).length = 24 := rfl
@[simp] theorem deconvFin_length (w n dst oF : Nat) : (deconvFin w n dst oF).length = 71 := rfl

/-- The `8 n` raw bits of the first `n` bytes of `bs` (zero-padded). -/
@[expose] def deframe (n : Nat) (bs : List (BitVec 8)) : List Bool :=
  List.ofFn (fun t : Fin (8 * n) => dB bs t.val)

@[simp] theorem deframe_length (n : Nat) (bs : List (BitVec 8)) : (deframe n bs).length = 8 * n := by
  simp [deframe]

/-- Memory after the prologue: header `8 n` at `hp`, first body word zeroed. -/
@[expose] def dM1 (m0 : Nat → Nat) (hp n : Nat) : Nat → Nat :=
  Function.update (Function.update m0 hp (8 * n)) (hp + 1) 0

/-- Registers `< 11` after the prologue (`xS`, `xP` aside). -/
@[expose] def dRs (w n fp hp x : Nat) (i : Fin numRegs) : Nat :=
  if i = regHp then hp + (wordsFor w (8 * n) + 1) else if i = regFp then fp
  else if i = xW then w else if i = xMask then 2 ^ w - 1 else if i = xD then hp + 1
  else if i = xA then x + 1 else if i = xE then 8 * n else if i = xB then 511
  else if i = xF then hp else 0

/-- The byte-list codec, bit by bit. -/
theorem encode_bytes_dB (bs : List (BitVec 8)) :
    BitCodec.encode bs = frameF bs.length (dB bs) :=
  encode_bytes_frameF bs (dB bs) (fun j hj i hi => by
    unfold dB
    have e1 : (8 * j + i) / 8 = j := by omega
    have e2 : (8 * j + i) % 8 = i := by omega
    rw [e1, e2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some])

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

theorem dopen_det (n K : Nat) (bs : List (BitVec 8)) (dst oF : Nat)
    (hb : BlockAt p oF (dopenCode w n dst)) (q0 fp hp x : Nat)
    (m0 : Nat → Nat) (hw : 16 ≤ w) (hfit : Fits w (hp + convExtra n))
    (hdst : fp + dst + 2 ≤ hp) (hx : x + 1 ≤ hp) :
    DetB (spec := spec) w M p oF 24
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = x)
      (execs (dopenCode w n dst))
      (fun _ c' => DeconvInv w (x + 1) (hp + 1) n K bs (dM1 m0 hp n) (dRs w n fp hp x) q0 n c')
      24 := by
  have hw0 : 0 < w := by omega
  have hwf : Fits w w := Nat.lt_two_pow_self
  have hWl := wordsFor_le_self (w := w) (L := 8 * n) hw0
  have hfd1 : fp + dst + 1 = fp + (dst + 1) := by omega
  have hsh : 1 <<< (w - 1) = 2 ^ (w - 1) := Nat.one_shiftLeft _
  have hpw : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpw2 : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hmask := mask_eq (w := w) (by omega)
  unfold convExtra at hfit
  exact (det_straight (spec := spec) (w := w) (M := M) (p := p) (dopenCode w n dst) oF hb).mono'
    (fun c ⟨_, hfp, hhp, hm, hx0⟩ => by
      det_simp [dopenCode, hfp, hhp, hm, hfd1, hx0]
      and_intros
      all_goals first
        | exact fits_mono hfit (by omega)
        | exact fits_mono hwf (by omega)
        | (rw [hsh]; exact hpw)
        | (rw [hsh]; unfold Fits; omega)
        | exact fits_two_pow_le hw (by norm_num))
    (fun c _ ⟨hq, hfp, hhp, hm, hx0⟩ _ => by
      refine ⟨le_rfl, by rw [execs_queries, hq], by det_simp [dopenCode], by det_simp [dopenCode, hmask],
        by det_simp [dopenCode, hfp, hm, hfd1, hx0], by det_simp [dopenCode, hhp], by det_simp [dopenCode],
        by det_simp [dopenCode], by det_simp [dopenCode]; omega, by det_simp [dopenCode]; omega, ?_,
        fun y _ => by det_simp [dopenCode, dM1, hhp, hm], fun _ ht => by omega,
        by det_simp [dopenCode, hhp]; simp⟩
      rintro i hi h1 h2
      have hcase : i = regHp ∨ i = regFp ∨ i = xW ∨ i = xMask ∨ i = xD ∨ i = xA ∨ i = xE ∨ i = xB ∨ i = xF := by
        obtain ⟨k, hk⟩ := i; simp only at hi
        interval_cases k <;> first
          | exact absurd rfl h1 | exact absurd rfl h2
          | simp [Fin.ext_iff, regHp, regFp, xW, xMask, xD, xA, xE, xB, xF]
      rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        det_simp [dopenCode, dRs, hfp, hhp, hm, hfd1, hx0, hmask]) le_rfl

/-- Post-condition of `deconvFin` on a valid entry (parameters fixed). -/
@[expose] def DeconvPost (w n hb fp hp dst : Nat) (bs : List (BitVec 8)) (m0 : Nat → Nat)
    (q0 : Nat) (c' : RAMCfg numRegs) : Prop :=
  c'.queries = q0 ∧ c'.data.regs regFp = fp ∧
  c'.data.regs regHp = hp + (wordsFor w (8 * n) + 1) ∧
  (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
  c'.data.mem (fp + dst) = hp ∧
  BlobAt w c'.data.mem hb (c'.data.regs regHp) hp (deframe n bs)

theorem dclose_det (n K : Nat) (bs : List (BitVec 8)) (dst oC : Nat)
    (hb : BlockAt p oC (closeCode dst)) (hbase q0 fp hp x : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w)
    (hfit : Fits w (hp + convExtra n)) (hdst : fp + dst + 2 ≤ hbase) (hbh : hbase ≤ hp) :
    DetB (spec := spec) w M p oC 3
      (DeconvInv w (x + 1) (hp + 1) n K bs (dM1 m0 hp n) (dRs w n fp hp x) q0 0)
      (execs (closeCode dst))
      (fun _ c' => DeconvPost w n hbase fp hp dst bs m0 q0 c') 3 := by
  have hw0 : 0 < w := by omega
  unfold convExtra at hfit
  exact (det_straight (spec := spec) (w := w) (M := M) (p := p) (closeCode dst) oC hb).mono'
    (fun c ⟨_, _, _, _, _, _, _, _, _, _, hregs, _⟩ => by
      have hfp : c.data.regs regFp = fp := (hregs regFp (by decide) (by decide) (by decide)).trans (by rfl)
      det_simp [closeCode, hfp]; exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega)⟩)
    (fun c _ ⟨_, hq, _, _, _, _, _, _, _, _, hregs, hlow, hsb, _⟩ _ => by
      have hfp : c.data.regs regFp = fp := (hregs regFp (by decide) (by decide) (by decide)).trans (by rfl)
      have hhp : c.data.regs regHp = hp + (wordsFor w (8 * n) + 1) := (hregs regHp (by decide) (by decide) (by decide)).trans (by rfl)
      have hxF : c.data.regs xF = hp := (hregs xF (by decide) (by decide) (by decide)).trans (by rfl)
      have hm' : (execs (closeCode dst) c).data.mem = Function.update c.data.mem (fp + dst) hp := by det_simp [closeCode, hfp, hxF]
      have hhp' : (execs (closeCode dst) c).data.regs regHp = hp + (wordsFor w (8 * n) + 1) := by det_simp [closeCode, hhp]
      refine ⟨by rw [execs_queries, hq], by det_simp [closeCode, hfp], hhp',
        fun a ha hne => by rw [hm', Function.update_of_ne hne, hlow a (by omega)]; simp [dM1, show a ≠ hp + 1 by omega, show a ≠ hp by omega],
        by rw [hm', Function.update_self], ?_⟩
      rw [hhp']; have hFL := deframe_length n bs
      refine ⟨by rw [hm', Function.update_of_ne (by omega), hlow hp (by omega), hFL]; simp [dM1],
        hbh, by rw [hFL]; have := wordsFor_le_self (w := w) (L := 8 * n) hw0; omega, ?_⟩
      rw [unpackWords_eq_iff_sb hw0]
      intro i hi; rw [hFL] at hi; rw [hm']
      have hsbm : sb w (Function.update c.data.mem (fp + dst) hp) (hp + 1) i = sb w c.data.mem (hp + 1) i := by
        unfold sb; rw [Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (show fp + dst < hp + 1 by omega) (Nat.le_add_right _ _)))]
      rw [hsbm, hsb i (by omega)]; simp [deframe]) le_rfl

/-- **`deconvFin` runs deterministically** in `convExtra n` steps: from the byte-list blob of `bs`
it allocates the `8 n`-bit blob of the first `n` bytes of `bs` (zero-padded) at the old `hp` and
stores its pointer in slot `dst`. -/
theorem deconvFin_det (n : Nat) (bs : List (BitVec 8)) (hbase dst room oF : Nat)
    (hroom : 2 ≤ room) (hw : 16 ≤ w) (hblk : BlockAt p oF (deconvFin w n dst oF)) :
    ∃ g, DetB (spec := spec) w M p oF 71
      (fun c =>
        (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧
          hbase ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + convExtra n)) ∧
        BlobAt w c.data.mem hbase (c.data.regs regHp)
          (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode bs))
      g
      (fun c c' => DeconvPost w n hbase (c.data.regs regFp) (c.data.regs regHp) dst bs
        c.data.mem c.queries c')
      (convExtra n) := by
  obtain ⟨hOpen, r1⟩ := blkSplit (oB := oF + 24) (show BlockAt p oF (dopenCode w n dst ++ (deconvLoop (oF + 24) ++ closeCode dst)) from hblk) (by simp)
  obtain ⟨hLoop, hClose⟩ := blkSplit (oB := oF + 68) r1 (by simp)
  have hw0 : 0 < w := by omega
  let Pre (c : RAMCfg numRegs) :=
    (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧
      hbase ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + convExtra n)) ∧
    BlobAt w c.data.mem hbase (c.data.regs regHp) (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode bs)
  let param (c : RAMCfg numRegs) := (c.queries, c.data.regs regFp, c.data.regs regHp, c.data.mem (c.data.regs regFp + (dst + 1)), c.data.mem)
  refine det_param _ param (fun v c => Pre c ∧ param c = v) _ (fun _ h => ⟨h, rfl⟩) fun ⟨q0, fp, hp, x, m0⟩ => ?_
  by_cases hwit : ∃ cw, Pre cw ∧ param cw = (q0, fp, hp, x, m0)
  swap
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) oF 71 _ id (fun _ _ => False)).mono'
      (fun c hc => hwit ⟨c, hc⟩) (fun _ _ _ h => h.elim) le_rfl⟩
  obtain ⟨cw, ⟨⟨hdr, hb0, hbh, hfit⟩, _, hbx, hxp, hunp⟩, hpeq⟩ := hwit
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : cw.queries = q0 ∧ cw.data.regs regFp = fp ∧ cw.data.regs regHp = hp ∧
      cw.data.mem (cw.data.regs regFp + (dst + 1)) = x ∧ cw.data.mem = m0 := by
    simpa only [param, Prod.mk.injEq] using hpeq
  set x := cw.data.mem (cw.data.regs regFp + (dst + 1))
  have hfit' := hfit; unfold convExtra at hfit'; set K := bs.length with hK
  have hl : (BitCodec.encode bs).length = 9 * K + 1 := by rw [encode_bytes_dB, frameF_length]
  have hW8 := div_le_wordsFor (w := w) (L := 8 * n) hw0
  rw [hl] at hxp hunp
  have hsrcW : ∀ t, t < 9 * K + 1 → x + 1 + t / w < cw.data.regs regHp := fun t ht => by have := div_lt_wordsFor hw0 ht; omega
  have hbits : ∀ t (ht : t < 9 * K + 1), sb w (dM1 cw.data.mem (cw.data.regs regHp) n) (x + 1) t =
      (frameF K (dB bs))[t]'(by rw [frameF_length]; exact ht) := fun t ht => by
    have hsrc := (unpackWords_eq_iff_sb hw0 cw.data.mem (x + 1) (BitCodec.encode bs)).mp (hl ▸ hunp) t (hl ▸ ht)
    have e : (BitCodec.encode bs)[t]'(hl ▸ ht) = (frameF K (dB bs))[t]'(by rw [frameF_length]; exact ht) := by simp only [encode_bytes_dB, hK]
    rw [← e, ← hsrc]; unfold sb; have := hsrcW t ht
    simp [dM1, show x + 1 + t / w ≠ cw.data.regs regHp + 1 by omega, show x + 1 + t / w ≠ cw.data.regs regHp by omega]
  have hO := dopen_det (spec := spec) (M := M) n K bs dst oF hOpen cw.queries (cw.data.regs regFp) (cw.data.regs regHp) x cw.data.mem hw hfit (by omega) (by omega)
  have hL := deconvLoop_det (spec := spec) (M := M) (oF + 24) hLoop (x + 1) (cw.data.regs regHp + 1) n K bs (dM1 cw.data.mem (cw.data.regs regHp) n)
    (dRs w n (cw.data.regs regFp) (cw.data.regs regHp) x) cw.queries hw
    (fits_mono hfit' (by omega))
    (fits_mono hfit' (by have := div_lt_wordsFor hw0 (show 9 * K < 9 * K + 1 by omega); omega))
    (fits_mono hfit' (by omega)) (fits_mono hfit' (by have := Nat.div_le_self (8 * n) w; omega))
    (fun t ht => by have := hsrcW t ht; omega)
    (fun i hi => by rw [hbits _ (by omega), frameF_getElem]; simp [show 9 * i ≠ 9 * K by omega])
    (by rw [hbits _ (by omega), frameF_getElem]; simp)
    (fun i t hi ht => by
      rw [hbits _ (by omega), frameF_getElem]
      simp only [show 9 * i + 1 + t ≠ 9 * K by omega, ↓reduceIte, show (9 * i + 1 + t) % 9 = t + 1 by omega,
        show (9 * i + 1 + t) / 9 = i by omega, show t + 1 ≠ 0 by omega]; congr 1) hK.symm
  have hC := dclose_det (spec := spec) (M := M) n K bs dst (oF + 68) hClose hbase cw.queries (cw.data.regs regFp) (cw.data.regs regHp) x cw.data.mem hw hfit (by omega) hbh
  obtain ⟨g, hg⟩ := detSeqEx (l := 71) (t := convExtra n) ⟨_, hO⟩ (detSeqEx hL ⟨_, hC⟩ (by omega) rfl le_rfl)
    (by omega) rfl (by unfold convExtra; omega)
  exact ⟨g, hg.mono' (fun c ⟨_, hpe⟩ => by
      obtain ⟨h1, h2, h3, h4, h5⟩ : c.queries = cw.queries ∧ c.data.regs regFp = cw.data.regs regFp ∧
          c.data.regs regHp = cw.data.regs regHp ∧ c.data.mem (c.data.regs regFp + (dst + 1)) = x ∧ c.data.mem = cw.data.mem := by
        simpa only [param, Prod.mk.injEq] using hpe
      exact ⟨h1, h2, h3, h5, h5 ▸ h2 ▸ h4⟩)
    (fun c _ ⟨_, hpe⟩ hq _ => by
      obtain ⟨h1, h2, h3, _, h5⟩ : c.queries = cw.queries ∧ c.data.regs regFp = cw.data.regs regFp ∧
          c.data.regs regHp = cw.data.regs regHp ∧ c.data.mem (c.data.regs regFp + (dst + 1)) = x ∧ c.data.mem = cw.data.mem := by
        simpa only [param, Prod.mk.injEq] using hpe
      rw [h1, h2, h3, h5]; exact hq) le_rfl⟩

end Det

end Fin

end Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop
