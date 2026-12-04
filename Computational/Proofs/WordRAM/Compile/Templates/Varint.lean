/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.ConvFin -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.BytesFin -- proof-setup: allow-public-import

/-!
# Macro-free LEB128 `varint` finisher (`varFin`, lane L1c)

Untrusted. A relocatable word-RAM finisher turning the natural number `n` in slot `dst + 1` into a
fresh byte-list blob holding its LEB128 (`varint`) bytes, with no macro call (56 instructions):

* `openCode` (9): load `n`, set up the counting registers (`xMask = 128`, `xD = 9`);
* `cntLoop` (4, `4 (len - 1) + 1` steps): `xE := 9 len`, dividing a copy of `n` by `128` until it
  drops below `128`;
* `allocCode` (12): header `9 len + 1` at `hp`, first body word zeroed,
  `hp += 9 len / w + 2 = wordsFor w (9 len + 1) + 1`;
* `emitLoop` (28, `28 len + 1` steps): per byte, the 9-bit frame `2 b + 1` of
  `b = v % 128 + 128 [v ≥ 128]` (`[v ≥ 128] = 1 - (1 - v / 128)`), written by `BitCopy.wrCode`,
  then `v := v / 128`;
* `ConvFin.closeCode` (3): slot `dst := hp`.

Total time `vExtra len = 32 len + 23`. The byte values are `vbyte n j`, the bits `vF n`; the
result stream is `frameF len (vF n)` (`varFin_det`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.Varint

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries exec_queries)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_loop det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (det_param)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb memW memW_other sb_memW_lt
  sb_memW_field memW_inv unpackWords_eq_iff_sb testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3
  u4 u5 wrCode wr_det Keep det_paramG fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (frameF frameF_length frameF_getElem
  closeCode)
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (ProPre TailPost)

/-! ## 1. LEB128 arithmetic -/

section Arith

/-- Byte `j` of the LEB128 encoding of `n`: 7 value bits and the continuation bit. -/
@[expose] def vbyte (n j : Nat) : Nat :=
  n / 128 ^ j % 128 + (1 - (1 - n / 128 ^ (j + 1))) * 128

/-- Bit `m` of the LEB128 byte stream of `n` (byte `m / 8`, bit `m % 8`). -/
@[expose] def vF (n : Nat) (m : Nat) : Bool := (vbyte n (m / 8)).testBit (m % 8)

/-- Bit `t` of the framed stream (`9` bits per byte, frame bit first). -/
@[expose] def vB (n t : Nat) : Bool :=
  if t % 9 = 0 then true else (vbyte n (t / 9)).testBit (t % 9 - 1)

theorem div_pow_succ (n i : Nat) : n / 128 ^ (i + 1) = n / 128 ^ i / 128 := by
  rw [Nat.pow_succ, Nat.div_div_eq_div_mul]

theorem div_pow_succ' (n i : Nat) : n / 128 ^ (i + 1) = n / 128 / 128 ^ i := by
  rw [Nat.pow_succ', Nat.div_div_eq_div_mul]

theorem vbyte_lt (n j : Nat) : vbyte n j < 256 := by
  unfold vbyte
  generalize n / 128 ^ j = a
  generalize n / 128 ^ (j + 1) = b
  have : a % 128 < 128 := Nat.mod_lt _ (by norm_num)
  have : 1 - (1 - b) ≤ 1 := by omega
  have : (1 - (1 - b)) * 128 ≤ 128 := by omega
  omega

theorem vbyte_succ (n j : Nat) : vbyte (n / 128) j = vbyte n (j + 1) := by
  unfold vbyte
  rw [← div_pow_succ' n j, ← div_pow_succ' n (j + 1)]

theorem frame_lt (b : Nat) (hb : b < 256) : 2 * b + 1 < 2 ^ 9 := by
  have : (2 : Nat) ^ 9 = 512 := by norm_num
  omega

theorem frame_testBit_zero (b : Nat) : (2 * b + 1).testBit 0 = true := by
  simp [Nat.testBit_zero]

theorem frame_testBit_succ (b t : Nat) : (2 * b + 1).testBit (t + 1) = b.testBit t := by
  rw [Nat.testBit_succ]
  congr 1
  omega

theorem vF_frame (n t : Nat) (ht : t % 9 ≠ 0) :
    vF n (8 * (t / 9) + t % 9 - 1) = (vbyte n (t / 9)).testBit (t % 9 - 1) := by
  unfold vF
  have h1 : (8 * (t / 9) + t % 9 - 1) / 8 = t / 9 := by omega
  have h2 : (8 * (t / 9) + t % 9 - 1) % 8 = t % 9 - 1 := by omega
  rw [h1, h2]

/-- The framed stream of `len` LEB128 bytes, bitwise. -/
theorem frameF_vB (n len t : Nat) (ht : t < 9 * len) :
    (frameF len (vF n))[t]'(by rw [frameF_length]; omega) = vB n t := by
  rw [frameF_getElem]
  unfold vB
  simp only [show t ≠ 9 * len by omega, ite_false]
  split
  · rfl
  · rename_i h
    exact vF_frame n t h

end Arith

/-! ## 2. Code -/

section Template

/-- Prologue (9 instructions): `xA := n`, `xS := n`, `xMask = 128`, `xE = xD = 9`, `xB = 1`. -/
@[expose] def openCode (dst : Nat) : List (RAMInstr numRegs) :=
  [.const xB 1,
   .const u1 dst,
   .bin .add u1 regFp u1,
   .bin .add u1 u1 xB,
   .load xA u1,
   .copy xS xA,
   .const xMask 128,
   .const xE 9,
   .const xD 9]

/-- Counting loop body (2 instructions): `xS := xS / 128`, `xE += 9`. -/
@[expose] def cbodyCode : List (RAMInstr numRegs) :=
  [.bin .div xS xS xMask,
   .bin .add xE xE xD]

/-- Byte-counting loop (4 instructions, layout of `det_loop`): exit when `xS < 128`. -/
@[expose] def cntLoop (oC : Nat) : List (RAMInstr numRegs) :=
  .branch (.lt xS xMask) (oC + 4) :: cbodyCode ++ [.jump oC]

/-- Allocation (12 instructions): header `L = xE + 1` at `xF = hp`, `xD = hp + 1` zeroed,
`hp += xE / w + 2`, `xP = 0`. -/
@[expose] def allocCode (w : Nat) : List (RAMInstr numRegs) :=
  [.copy xF regHp,
   .bin .add u3 xE xB,
   .store xF u3,
   .bin .add xD xF xB,
   .const u4 0,
   .store xD u4,
   .const xW w,
   .bin .div u5 xE xW,
   .bin .add u5 u5 xB,
   .bin .add u5 u5 xB,
   .bin .add regHp regHp u5,
   .const xP 0]

/-- Frame computation (9 instructions): `u3 := 2 (v % 128 + 128 (1 - (1 - v / 128))) + 1`. -/
@[expose] def fieldCode : List (RAMInstr numRegs) :=
  [.bin .mod u3 xA xMask,
   .bin .div u4 xA xMask,
   .bin .sub u2 xB u4,
   .bin .sub u2 xB u2,
   .const u4 7,
   .bin .shiftLeft u2 u2 u4,
   .bin .add u3 u3 u2,
   .bin .add u3 u3 u3,
   .bin .add u3 u3 xB]

/-- Cursor step (3 instructions): `v := v / 128`, `P += 9`. -/
@[expose] def advCode : List (RAMInstr numRegs) :=
  [.bin .div xA xA xMask,
   .const u5 9,
   .bin .add xP xP u5]

/-- Emit loop body (26 instructions). -/
@[expose] def ebodyCode : List (RAMInstr numRegs) := fieldCode ++ wrCode ++ advCode

/-- Emit loop (28 instructions, layout of `det_loop`): exit when `P = E`. -/
@[expose] def emitLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xP xE) (oL + 28) :: ebodyCode ++ [.jump oL]

/-- Complete relocatable finisher (56 instructions). -/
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

/-- Finisher time on `len` bytes. -/
@[expose] def vExtra (len : Nat) : Nat := 32 * len + 23

/-! ## 3. Invariants -/

/-- Counting-loop invariant with `k` of `N` divisions remaining. -/
@[expose] def CntInv (fp hp n N : Nat) (m0 : Nat → Nat) (q0 k : Nat) (c : RAMCfg numRegs) :
    Prop :=
  k ≤ N ∧ c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
  c.data.regs xA = n ∧ c.data.regs xB = 1 ∧ c.data.regs xMask = 128 ∧ c.data.regs xD = 9 ∧
  c.data.regs xS = n / 128 ^ (N - k) ∧ c.data.regs xE = 9 * (N - k + 1)

/-- Memory after the allocation: header `9 len + 1` at `hp`, first body word zeroed. -/
@[expose] def varM1 (m0 : Nat → Nat) (hp len : Nat) : Nat → Nat :=
  Function.update (Function.update m0 hp (9 * len + 1)) (hp + 1) 0

/-- Emit-loop invariant with `k` of `N` bytes remaining (`d` is the body base). -/
@[expose] def EmitInv (w fp hp2 f d n N : Nat) (m1 : Nat → Nat) (q0 k : Nat)
    (c : RAMCfg numRegs) : Prop :=
  k ≤ N ∧ c.queries = q0 ∧
  c.data.regs regFp = fp ∧ c.data.regs regHp = hp2 ∧ c.data.regs xF = f ∧
  c.data.regs xW = w ∧ c.data.regs xMask = 128 ∧ c.data.regs xD = d ∧ c.data.regs xE = 9 * N ∧
  c.data.regs xB = 1 ∧
  c.data.regs xA = n / 128 ^ (N - k) ∧ c.data.regs xP = 9 * (N - k) ∧
  (∀ x, x < d → c.data.mem x = m1 x) ∧
  (∀ t, t < 9 * (N - k) → sb w c.data.mem d t = vB n t) ∧
  c.data.mem (d + 9 * (N - k) / w) < 2 ^ (9 * (N - k) % w)

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

set_option linter.unusedSimpArgs false in
theorem open_det (dst oF : Nat) (hb : BlockAt p oF (openCode dst)) (q0 fp hp n N : Nat)
    (m0 : Nat → Nat) (hw : 16 ≤ w) (hfd : Fits w (fp + dst + 1)) :
    DetB (spec := spec) w M p oF 9
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = n)
      (execs (openCode dst))
      (fun _ c' => CntInv fp hp n N m0 q0 N c') 9 := by
  have hfd1 : fp + dst + 1 = fp + (dst + 1) := by omega
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (openCode dst) oF hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨-, hfp, hhp, hm, hx0⟩ := hc
    simp +decide only [openCode, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
      set_regs, set_mem, Function.update_apply, ite_true, ite_false, hfp, hhp, hm, hfd1, hx0,
      true_and, and_true]
    exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfd (by omega), fits_mono hfd (by omega),
      by rw [← hfd1]; exact hfd, fits_two_pow_le hw (by norm_num),
      fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by norm_num)⟩
  · obtain ⟨hq, hfp, hhp, hm, hx0⟩ := hc
    simp +decide only [CntInv, openCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
      set_mem, Function.update_apply, ite_true, ite_false, hq, hfp, hhp, hm, hfd1, hx0,
      Nat.sub_self, pow_zero, Nat.div_one, true_and, exec_queries, execs_queries, le_refl]

set_option linter.unusedSimpArgs false in
theorem cbody_det (oB : Nat) (hb : BlockAt p oB cbodyCode) (fp hp n N : Nat) (m0 : Nat → Nat)
    (q0 k : Nat) (hn : Fits w n) (hE : Fits w (9 * (N + 1))) :
    DetB (spec := spec) w M p oB 2 (CntInv fp hp n N m0 q0 (k + 1)) (execs cbodyCode)
      (fun _ c' => CntInv fp hp n N m0 q0 k c') 2 := by
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) cbodyCode oB hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨hk, -, -, -, -, -, -, hM, hD, hS, hE'⟩ := hc
    simp +decide only [cbodyCode, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
      set_regs, set_mem, Function.update_apply, ite_true, ite_false, hM, hD, hS, hE',
      true_and, and_true]
    refine ⟨fits_mono hn ?_, fits_mono hE (by omega)⟩
    exact le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)
  · obtain ⟨hk, hq, hm, hfp, hhp, hA, hB, hM, hD, hS, hE'⟩ := hc
    have e1 : N - k = N - (k + 1) + 1 := by omega
    simp +decide only [CntInv, cbodyCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
      set_mem, Function.update_apply, ite_true, ite_false, hq, hm, hfp, hhp, hA, hB, hM, hD, hS,
      hE', true_and, exec_queries, execs_queries]
    refine ⟨by omega, ?_, ?_⟩
    · rw [e1, div_pow_succ]
    · omega

theorem cntLoop_det (oC : Nat) (hb : BlockAt p oC (cntLoop oC)) (fp hp n N : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (hn : Fits w n) (hE : Fits w (9 * (N + 1)))
    (hN0 : n / 128 ^ N < 128) (hNS : ∀ i, i < N → 128 ≤ n / 128 ^ i) :
    ∃ g, DetB (spec := spec) w M p oC 4 (CntInv fp hp n N m0 q0 N) g
      (fun _ c' => CntInv fp hp n N m0 q0 0 c') (N * 4 + 1) := by
  have hbr : p[oC]? = some (.branch (.lt xS xMask) (oC + 2 + 2)) :=
    (hb.left (b₁ := [_]) (b₂ := cbodyCode ++ [.jump oC])).singleton
  have hj : p[oC + 1 + 2]? = some (.jump oC) := by
    have := hb.get (i := 1 + cbodyCode.length) (by simp [cntLoop, cbodyCode])
    rw [← Nat.add_assoc] at this
    simpa [cntLoop, cbodyCode] using this
  have hbody : BlockAt p (oC + 1) cbodyCode := by
    have h' : BlockAt p oC ([RAMInstr.branch (.lt xS xMask) (oC + 4)] ++
        (cbodyCode ++ [.jump oC])) := by simpa [cntLoop] using hb
    exact h'.right.left
  refine ⟨_, det_loop (spec := spec) (w := w) (M := M) (p := p) (.lt xS xMask)
    (CntInv fp hp n N m0 q0) (gB := execs cbodyCode) hbr hj ?_ ?_ ?_
    (fun k => cbody_det (oC + 1) hbody fp hp n N m0 q0 k hn hE) N⟩
  · intro k c pc' hI
    simpa [CntInv, goto] using hI
  · intro c _ hI
    obtain ⟨-, -, -, -, -, -, -, hM, -, hS, -⟩ := hI
    simp [condHolds, hM, hS, hN0]
  · intro k c _ hI
    obtain ⟨hk, -, -, -, -, -, -, hM, -, hS, -⟩ := hI
    have := hNS (N - (k + 1)) (by omega)
    simp [condHolds, hM, hS]
    omega

theorem wordsFor_succ_mul (w E : Nat) (hw : 0 < w) : wordsFor w (E + 1) = E / w + 1 := by
  unfold wordsFor
  simp only [show w ≠ 0 by omega, ite_false]
  rw [show E + 1 + w - 1 = E + w * 1 by omega, Nat.add_mul_div_left _ _ hw]

set_option linter.unusedSimpArgs false in
theorem alloc_det (oA : Nat) (hb : BlockAt p oA (allocCode w)) (fp hp n N : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (hw : 16 ≤ w) (hfit : Fits w (hp + vExtra (N + 1))) :
    DetB (spec := spec) w M p oA 12 (CntInv fp hp n N m0 q0 0) (execs (allocCode w))
      (fun _ c' => EmitInv w fp (hp + 1 + wordsFor w (9 * (N + 1) + 1)) hp (hp + 1) n (N + 1)
        (varM1 m0 hp (N + 1)) q0 (N + 1) c') 12 := by
  have hw0 : 0 < w := by omega
  have hwf : Fits w w := Nat.lt_two_pow_self
  have hWd := Nat.div_le_self (9 * (N + 1)) w
  unfold vExtra at hfit
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (allocCode w) oA hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨-, -, -, -, hhp, -, hB, -, -, -, hE⟩ := hc
    simp +decide only [allocCode, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
      set_regs, set_mem, Function.update_apply, ite_true, ite_false, hhp, hB, hE, Nat.sub_zero,
      true_and, and_true]
    exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega), fits_two_pow_le hw (by norm_num),
      hwf, fits_mono hfit (by omega), fits_mono hfit (by omega), fits_mono hfit (by omega),
      fits_mono hfit (by omega), fits_two_pow_le hw (by norm_num)⟩
  · obtain ⟨-, hq, hm, hfp, hhp, hA, hB, hM, -, -, hE⟩ := hc
    rw [wordsFor_succ_mul w _ hw0]
    simp +decide only [EmitInv, allocCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
      set_mem, Function.update_apply, ite_true, ite_false, hq, hm, hfp, hhp, hA, hB, hM, hE,
      Nat.sub_zero, Nat.sub_self, Nat.mul_zero, Nat.zero_div, Nat.add_zero, pow_zero,
      Nat.div_one, true_and, exec_queries, execs_queries, le_refl]
    refine ⟨by omega, fun x hx => ?_, fun t ht => absurd ht (Nat.not_lt_zero _), by simp⟩
    simp [varM1, Function.update_apply]

/-! ### Emit-loop body -/

set_option linter.unusedSimpArgs false in
theorem field_det (o : Nat) (hb : BlockAt p o fieldCode) (v : Nat) (hw : 16 ≤ w)
    (hv : Fits w v) :
    DetB (spec := spec) w M p o 9
      (fun c => c.data.regs xA = v ∧ c.data.regs xMask = 128 ∧ c.data.regs xB = 1)
      (execs fieldCode)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u3 = 2 * (v % 128 + (1 - (1 - v / 128)) * 128) + 1)
      9 := by
  have h1 : v % 128 < 128 := Nat.mod_lt _ (by norm_num)
  have h2 : 1 - (1 - v / 128) ≤ 1 := by omega
  have h3 : (1 - (1 - v / 128)) <<< 7 ≤ 128 := by rw [Nat.shiftLeft_eq]; omega
  have h4 : (1 - (1 - v / 128)) <<< 7 = (1 - (1 - v / 128)) * 128 := by
    rw [Nat.shiftLeft_eq]
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) fieldCode o hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨hA, hM, hB⟩ := hc
    simp +decide only [fieldCode, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
      set_regs, set_mem, Function.update_apply, ite_true, ite_false, hA, hM, hB,
      true_and, and_true]
    exact ⟨fits_two_pow_le hw (by omega), fits_mono hv (Nat.div_le_self _ _),
      fits_two_pow_le hw (by omega), fits_two_pow_le hw (by omega),
      fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by omega),
      fits_two_pow_le hw (by omega), fits_two_pow_le hw (by omega),
      fits_two_pow_le hw (by omega)⟩
  · obtain ⟨hA, hM, hB⟩ := hc
    refine ⟨by simp [execs_queries], ?_, ?_, ?_⟩
    · simp +decide only [fieldCode, execs_cons, execs_nil, exec, set_mem]
    · intro i hi
      have h12 : i ≠ u2 := fun h => by subst h; simp at hi
      have h13 : i ≠ u3 := fun h => by subst h; simp at hi
      have h14 : i ≠ u4 := fun h => by subst h; simp at hi
      simp +decide only [fieldCode, execs_cons, execs_nil, exec, set_regs, Function.update_apply,
        h12, h13, h14, ite_false]
    · simp +decide only [fieldCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
        Function.update_apply, ite_true, ite_false, hA, hM, hB]
      rw [h4]
      omega

set_option linter.unusedSimpArgs false in
theorem adv_det (o : Nat) (hb : BlockAt p o advCode) (v P : Nat) (hw : 16 ≤ w)
    (hv : Fits w v) (hfP : Fits w (P + 9)) :
    DetB (spec := spec) w M p o 3
      (fun c => c.data.regs xA = v ∧ c.data.regs xMask = 128 ∧ c.data.regs xP = P)
      (execs advCode)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs xA = v / 128 ∧ c'.data.regs xP = P + 9 ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → i ≠ xP → c'.data.regs i = c.data.regs i)
      3 := by
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) advCode o hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨hA, hM, hP⟩ := hc
    simp +decide only [advCode, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
      set_regs, set_mem, Function.update_apply, ite_true, ite_false, hA, hM, hP, true_and, and_true]
    exact ⟨fits_mono hv (Nat.div_le_self _ _), fits_two_pow_le hw (by norm_num), hfP⟩
  · obtain ⟨hA, hM, hP⟩ := hc
    refine ⟨by simp [execs_queries], ?_, ?_, ?_, ?_⟩
    · simp +decide only [advCode, execs_cons, execs_nil, exec, set_mem]
    · simp +decide only [advCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
        Function.update_apply, ite_true, ite_false, hA, hM, hP]
    · simp +decide only [advCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
        Function.update_apply, ite_true, ite_false, hA, hM, hP]
    · intro i hi h1 h2
      have h15 : i ≠ u5 := fun h => by subst h; simp at hi
      simp +decide only [advCode, execs_cons, execs_nil, exec, set_regs, Function.update_apply,
        h1, h2, h15, ite_false]

/-- The emit-loop body as a composition. -/
@[expose] def ebodyG (c : RAMCfg numRegs) : RAMCfg numRegs :=
  execs advCode (execs wrCode (execs fieldCode c))

theorem ebody_det (oB : Nat) (hb : BlockAt p oB ebodyCode) (fp hp2 f d n N : Nat)
    (m1 : Nat → Nat) (q0 k : Nat) (hw : 16 ≤ w) (hn : Fits w n)
    (hfP0 : Fits w (9 * N)) (hfd : Fits w (d + 9 * N / w + 1)) :
    DetB (spec := spec) w M p oB 26 (EmitInv w fp hp2 f d n N m1 q0 (k + 1)) ebodyG
      (fun _ c' => EmitInv w fp hp2 f d n N m1 q0 k c') 26 := by
  have hw0 : 0 < w := by omega
  have hbF : BlockAt p oB fieldCode := hb.left.left
  have hbW : BlockAt p (oB + 9) wrCode := by simpa using hb.left.right
  have hbS : BlockAt p (oB + 9 + 14) advCode := by simpa [ebodyCode] using hb.right
  refine det_paramG _ (fun c => c.data.mem) (fun m c => EmitInv w fp hp2 f d n N m1 q0 (k + 1) c ∧
    c.data.mem = m) _ _ (fun c hc => ⟨hc, rfl⟩) (fun m => ?_)
  by_cases hk : k + 1 ≤ N
  swap
  · exact (det_vac (spec := spec) (w := w) (M := M) (p := p) oB 26 26 ebodyG
      (fun _ _ => True)).mono'
      (fun c hc => hk hc.1.1) (fun _ _ hc _ => (hk hc.1.1).elim) le_rfl
  let j := N - (k + 1)
  let P := 9 * j
  let v := n / 128 ^ j
  let g := 2 * vbyte n j + 1
  have hv : Fits w v := fits_mono hn (Nat.div_le_self _ _)
  have hfP : Fits w P := fits_mono hfP0 (by omega)
  have hfd' : Fits w (d + P / w + 1) := fits_mono hfd
    (by have := Nat.div_le_div_right (c := w) (show P ≤ 9 * N by omega); omega)
  have hg9 : g < 2 ^ 9 := frame_lt _ (vbyte_lt n j)
  have hgv : 2 * (v % 128 + (1 - (1 - v / 128)) * 128) + 1 = g := by
    show _ = 2 * vbyte n j + 1
    unfold vbyte
    rw [div_pow_succ]
  have hF := (field_det (spec := spec) (M := M) oB hbF v hw hv).mono'
    (Pre' := fun c => EmitInv w fp hp2 f d n N m1 q0 (k + 1) c ∧ c.data.mem = m)
    (Q' := fun c c' => (c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u3 = g) ∧
      EmitInv w fp hp2 f d n N m1 q0 (k + 1) c ∧ c.data.mem = m)
    (fun c hc => by
      obtain ⟨⟨_, _, _, _, _, _, hM', _, _, hB', hA', _⟩, _⟩ := hc
      exact ⟨hA', hM', hB'⟩)
    (fun c _ hc hq => ⟨⟨hq.1, hq.2.1, hq.2.2.1, by rw [hq.2.2.2, hgv]⟩, hc⟩) le_rfl
  have hW := wr_det (spec := spec) (M := M) (oB + 9) hbW d P g hw hg9 hfd' hfP
  have hFW := det_seq hF hW (fun c _ _ hq => by
    obtain ⟨⟨_, hmem1, hkeep1, hu3⟩, hI, hm⟩ := hq
    obtain ⟨_, _, _, _, _, hW', _, hD', _, _, _, hP', _, _, hinv⟩ := hI
    refine ⟨by rw [hkeep1 xW (by decide)]; exact hW',
      by rw [hkeep1 xD (by decide)]; exact hD',
      by rw [hkeep1 xP (by decide)]; exact hP', hu3, ?_⟩
    rw [hmem1]
    exact hinv)
  have hS := adv_det (spec := spec) (M := M) (oB + 9 + 14) hbS v P hw hv
    (fits_mono hfP0 (by omega))
  have hAll := det_seq hFW hS (fun c _ _ hq => by
    obtain ⟨⟨⟨_, _, hkeep1, _⟩, hI, _⟩, ⟨_, _, hkeep2⟩⟩ := hq
    obtain ⟨_, _, _, _, _, _, hM', _, _, _, hA', hP', _⟩ := hI
    refine ⟨?_, ?_, ?_⟩
    · rw [hkeep2 xA (by decide), hkeep1 xA (by decide)]; exact hA'
    · rw [hkeep2 xMask (by decide), hkeep1 xMask (by decide)]; exact hM'
    · rw [hkeep2 xP (by decide), hkeep1 xP (by decide)]; exact hP')
  refine hAll.mono' (fun c h => h) (fun c _ hc hq hcm => ?_) le_rfl
  clear hcm
  obtain ⟨⟨hF1, hW1⟩, hS1⟩ := hq
  obtain ⟨⟨hq1, hmem1, hkeep1, hu3⟩, hI, hm⟩ := hF1
  obtain ⟨hq2, hmem2, hkeep2⟩ := hW1
  obtain ⟨hq3, hmem3, hA3, hP3, hkeep3⟩ := hS1
  obtain ⟨hkN, hq0, hfp, hhp, hf, hW', hM', hD', hE', hB', hA', hP', hlow, hcopy, hinv⟩ := hI
  set c1 := execs fieldCode c
  set c2 := execs wrCode c1
  have hregs : ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → i ≠ xP →
      (execs advCode c2).data.regs i = c.data.regs i := by
    intro i hi h1 h2
    rw [hkeep3 i hi h1 h2, hkeep2 i hi, hkeep1 i hi]
  have hmemB : (execs advCode c2).data.mem = memW w m d P g := by
    rw [hmem3, hmem2, hmem1, hm]
  have hlow' : ∀ x, x < d → m x = m1 x := fun x hx => by rw [← hm]; exact hlow x hx
  have hinv' : m (d + P / w) < 2 ^ (P % w) := by
    rw [← hm]; exact hinv
  show EmitInv w fp hp2 f d n N m1 q0 k (execs advCode c2)
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hq3, hq2, hq1, hq0]
  · rw [hregs regFp (by decide) (by decide) (by decide)]; exact hfp
  · rw [hregs regHp (by decide) (by decide) (by decide)]; exact hhp
  · rw [hregs xF (by decide) (by decide) (by decide)]; exact hf
  · rw [hregs xW (by decide) (by decide) (by decide)]; exact hW'
  · rw [hregs xMask (by decide) (by decide) (by decide)]; exact hM'
  · rw [hregs xD (by decide) (by decide) (by decide)]; exact hD'
  · rw [hregs xE (by decide) (by decide) (by decide)]; exact hE'
  · rw [hregs xB (by decide) (by decide) (by decide)]; exact hB'
  · rw [hA3, show N - k = j + 1 by omega, div_pow_succ]
  · rw [hP3]; omega
  · intro x hx
    rw [hmemB, memW_other (w := w) m d P g x
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)))
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))]; exact hlow' x hx
  · intro t ht
    rw [hmemB]
    by_cases htt : t < P
    · rw [sb_memW_lt hw0 _ _ _ _ _ htt, ← hm]
      exact hcopy t (by omega)
    · obtain ⟨t', rfl⟩ : ∃ t', t = P + t' := ⟨t - P, by omega⟩
      have ht' : t' < 9 := by omega
      rw [sb_memW_field hw0 _ _ _ _ _ (by omega) hinv']
      have hdm : (P + t') % 9 = t' ∧ (P + t') / 9 = j := by
        constructor <;> omega
      unfold vB
      rw [hdm.1, hdm.2]
      rcases Nat.eq_zero_or_pos t' with h0 | hpos
      · subst h0
        simp only [ite_true]
        exact frame_testBit_zero (vbyte n j)
      · obtain ⟨t'', rfl⟩ : ∃ t'', t' = t'' + 1 := ⟨t' - 1, by omega⟩
        simp only [show t'' + 1 ≠ 0 by omega, ite_false]
        show (2 * vbyte n j + 1).testBit (t'' + 1) = _
        rw [frame_testBit_succ]
        rfl
  · rw [hmemB]
    have := memW_inv hw0 m d P g 9 (by omega) hg9 hinv'
    have e : 9 * (N - k) = P + 9 := by omega
    rw [e]; exact this

theorem emitLoop_det (oL : Nat) (hb : BlockAt p oL (emitLoop oL)) (fp hp2 f d n N : Nat)
    (m1 : Nat → Nat) (q0 : Nat) (hw : 16 ≤ w) (hn : Fits w n)
    (hfP0 : Fits w (9 * N)) (hfd : Fits w (d + 9 * N / w + 1)) :
    ∃ g, DetB (spec := spec) w M p oL 28 (EmitInv w fp hp2 f d n N m1 q0 N) g
      (fun _ c' => EmitInv w fp hp2 f d n N m1 q0 0 c') (N * 28 + 1) := by
  have hbr : p[oL]? = some (.branch (.eq xP xE) (oL + 26 + 2)) :=
    (hb.left (b₁ := [_]) (b₂ := ebodyCode ++ [.jump oL])).singleton
  have hj : p[oL + 1 + 26]? = some (.jump oL) := by
    have := hb.get (i := 1 + ebodyCode.length) (by simp [emitLoop])
    rw [← Nat.add_assoc] at this
    simpa [emitLoop, ebodyCode, fieldCode, wrCode, advCode] using this
  have hbody : BlockAt p (oL + 1) ebodyCode := by
    have h' : BlockAt p oL ([RAMInstr.branch (.eq xP xE) (oL + 28)] ++
        (ebodyCode ++ [.jump oL])) := by simpa [emitLoop] using hb
    exact h'.right.left
  refine ⟨_, det_loop (spec := spec) (w := w) (M := M) (p := p) (.eq xP xE)
    (EmitInv w fp hp2 f d n N m1 q0) (gB := ebodyG) hbr hj ?_ ?_ ?_
    (fun k => ebody_det (oL + 1) hbody fp hp2 f d n N m1 q0 k hw hn hfP0 hfd) N⟩
  · intro k c pc' hI
    simpa [EmitInv, goto] using hI
  · intro c _ hI
    obtain ⟨-, -, -, -, -, -, -, -, hE, -, -, hP, -⟩ := hI
    simp [condHolds, hE, hP]
  · intro k c _ hI
    obtain ⟨hk, -, -, -, -, -, -, -, hE, -, -, hP, -⟩ := hI
    simp [condHolds, hE, hP]
    omega

set_option linter.unusedSimpArgs false in
theorem close_det (dst oC : Nat) (hb : BlockAt p oC (closeCode dst)) (fp hp hb0 n N : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (hw : 16 ≤ w) (hfit : Fits w (hp + vExtra N))
    (hdst : fp + dst + 2 ≤ hb0) (hbh : hb0 ≤ hp) :
    DetB (spec := spec) w M p oC 3
      (EmitInv w fp (hp + 1 + wordsFor w (9 * N + 1)) hp (hp + 1) n N (varM1 m0 hp N) q0 0)
      (execs (closeCode dst))
      (fun _ c' => TailPost w fp hp hb0 dst m0 q0 (9 * N + 1) (frameF N (vF n)) c') 3 := by
  have hw0 : 0 < w := by omega
  unfold vExtra at hfit
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (closeCode dst) oC hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨-, -, hfp, -⟩ := hc
    simp +decide only [closeCode, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
      set_regs, set_mem, Function.update_apply, ite_true, ite_false, hfp, true_and, and_true]
    exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega)⟩
  · obtain ⟨-, hq, hfp, hhp, hxF, -, -, -, -, -, -, -, hlow, hsb, htop⟩ := hc
    have hhp0 : c.data.regs ⟨0, by decide⟩ = hp + 1 + wordsFor w (9 * N + 1) := hhp
    have hfp0 : c.data.regs ⟨1, by decide⟩ = fp := hfp
    have hm' : (execs (closeCode dst) c).data.mem = Function.update c.data.mem (fp + dst) hp := by
      simp +decide [closeCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
        Function.update_apply, hfp, hxF]
    have hhp' : (execs (closeCode dst) c).data.regs regHp = hp + 1 + wordsFor w (9 * N + 1) := by
      simp +decide [closeCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
        Function.update_apply, hhp, hhp0]
    have hfp' : (execs (closeCode dst) c).data.regs regFp = fp := by
      simp +decide [closeCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
        Function.update_apply, hfp, hfp0]
    refine ⟨by rw [execs_queries, hq], hfp', hhp', fun a ha hne => ?_, ?_, ?_⟩
    · rw [hm', Function.update_of_ne hne, hlow a (by omega)]
      simp [varM1, Function.update_apply, show a ≠ hp + 1 by omega, show a ≠ hp by omega]
    · rw [hm', Function.update_self]
    · have hFL := frameF_length N (vF n)
      refine ⟨?_, hbh, le_of_eq (by rw [hFL]), ?_⟩
      · rw [hm', Function.update_of_ne (by omega), hlow hp (by omega), hFL]
        simp [varM1, Function.update_apply]
      · rw [unpackWords_eq_iff_sb hw0]
        intro i hi
        rw [hFL] at hi
        have hsbm : sb w (Function.update c.data.mem (fp + dst) hp) (hp + 1) i =
            sb w c.data.mem (hp + 1) i := by
          unfold sb
          rw [Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le
            (show fp + dst < hp + 1 by omega) (Nat.le_add_right _ _)))]
        rw [hm', hsbm]
        by_cases hi9 : i = 9 * N
        · subst hi9
          rw [frameF_getElem]
          simp only [ite_true]
          simp only [Nat.sub_zero] at htop
          exact testBit_false_of_lt_pow htop le_rfl
        · rw [frameF_vB n N i (by omega)]
          exact hsb i (by omega)

/-- **`varFin` runs deterministically** in `vExtra N` steps (`N` the LEB128 length of the
number `n` in slot `dst + 1`): it allocates the framed byte-list blob of the bytes `vbyte n j`
(`j < N`) at the old `hp` and stores its pointer in slot `dst`. -/
theorem varFin_det (dst oF : Nat) (hblk : BlockAt p oF (varFin w dst oF)) (fp hp hb0 n N : Nat)
    (m0 : Nat → Nat) (q0 f0 : Nat) (hw : 16 ≤ w) (hn0 : m0 (fp + (dst + 1)) = n)
    (hn : Fits w n) (hN1 : 1 ≤ N) (hN0 : n / 128 ^ (N - 1) < 128)
    (hNS : ∀ i, i + 1 < N → 128 ≤ n / 128 ^ i)
    (hdst : fp + dst + 2 ≤ hb0) (hbh : hb0 ≤ hp) (hfit : Fits w (hp + vExtra N)) :
    ∃ g, DetB (spec := spec) w M p oF 56 (ProPre fp hp m0 q0 f0) g
      (fun _ c' => TailPost w fp hp hb0 dst m0 q0 (9 * N + 1) (frameF N (vF n)) c')
      (vExtra N) := by
  have h' : BlockAt p oF (openCode dst ++ (cntLoop (oF + 9) ++ (allocCode w ++
      (emitLoop (oF + 25) ++ closeCode dst)))) := hblk
  have hOpen : BlockAt p oF (openCode dst) := h'.left
  have hCnt : BlockAt p (oF + 9) (cntLoop (oF + 9)) := h'.right.left
  have hAlloc : BlockAt p (oF + 9 + 4) (allocCode w) := h'.right.right.left
  have hEmit : BlockAt p (oF + 9 + 4 + 12) (emitLoop (oF + 25)) := h'.right.right.right.left
  have hEmit' : BlockAt p (oF + 25) (emitLoop (oF + 25)) := by simpa using hEmit
  have hClose : BlockAt p (oF + 9 + 4 + 12 + 28) (closeCode dst) := h'.right.right.right.right
  have hw0 : 0 < w := by omega
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
  have hfit' := hfit
  unfold vExtra at hfit'
  have hW9 := Nat.div_le_self (9 * (K + 1)) w
  have hOpenDet := open_det (spec := spec) (M := M) dst oF hOpen q0 fp hp n K m0 hw
    (fits_mono hfit' (by omega))
  obtain ⟨gC, hCntDet⟩ := cntLoop_det (spec := spec) (M := M) (oF + 9) hCnt fp hp n K m0 q0 hn
    (fits_mono hfit' (by omega)) (by simpa using hN0) (fun i hi => hNS i (by omega))
  have hAllocDet := alloc_det (spec := spec) (M := M) (oF + 9 + 4) hAlloc fp hp n K m0 q0 hw hfit
  obtain ⟨gE, hEmitDet⟩ := emitLoop_det (spec := spec) (M := M) (oF + 25) hEmit' fp
    (hp + 1 + wordsFor w (9 * (K + 1) + 1)) hp (hp + 1) n (K + 1) (varM1 m0 hp (K + 1)) q0 hw hn
    (fits_mono hfit' (by omega)) (fits_mono hfit' (by omega))
  have e25 : oF + 9 + 4 + 12 = oF + 25 := by omega
  rw [← e25] at hEmitDet
  have hCloseDet := close_det (spec := spec) (M := M) dst (oF + 9 + 4 + 12 + 28) hClose fp hp hb0
    n (K + 1) m0 q0 hw hfit hdst hbh
  have hO1 := det_seq hOpenDet hCntDet (fun _ _ _ hq => hq)
  have hO2 := det_seq hO1 hAllocDet (fun _ _ _ hq => hq.2)
  have hO3 := det_seq hO2 hEmitDet (fun _ _ _ hq => hq.2)
  have hO4 := det_seq hO3 hCloseDet (fun _ _ _ hq => hq.2)
  refine ⟨_, hO4.mono' (fun c hc => ?_) (fun c _ _ hq => hq.2) (by simp only [vExtra]; omega)⟩
  obtain ⟨hq, hfp, hhp, hm, -⟩ := hc
  exact ⟨hq, hfp, hhp, hm, hn0⟩

end Det

end Template

end Computational.Proofs.WordRAM.Compile.Templates.Varint
