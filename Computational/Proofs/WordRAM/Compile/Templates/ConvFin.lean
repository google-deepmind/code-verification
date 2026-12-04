/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.ConvLoop -- proof-setup: allow-public-import

/-!
# Macro-free `BitVec (8 n) → bytes` conversion finisher (`convFin`, lane L1e)

Untrusted. `.op o a` for an op turning an `8 n`-bit blob into the byte-list blob of its `n`
little-endian bytes (`ConvSpec`; e.g. `bv256ToBytes32`, `bv128ToBytes16`) compiles to 71 relocatable
word-RAM instructions (`convFin`) with no macro call:

* `openCode` (24): load the operand pointer `x`, allocate the result at `hp` (header `9 n + 1`,
  first body word zeroed, `hp += wordsFor w (9 n + 1) + 1`), set up the `convLoop` registers
  (`xMask = 2 ^ w - 1` built as `2 (2 ^ (w-1) - 1) + 1`, no overflow);
* `convLoop` (44, `44 n + 1` steps): frames each source byte as `true :: 8 bits`;
* `closeCode` (3): slot `dst := hp` (the terminator bit `false` is the zero padding left by the
  writer invariant).

Total time `convExtra n = 44 n + 28`. Byte-list codec arithmetic: `frameF n f` is the
`List (BitVec 8)` codec of the bytes whose bits are `f` (`encode_bytes_frameF`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.ConvFin

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords)
open _root_.ReductionDsl (Sig Ty Env Ops Expr bits)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries exec_queries)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideBits wideSum wideSum_append wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP wideSum_of_smallP FinW
  GenW genW_un wideBits_const)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (det_param)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (le_wordsFor_mul)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb unpackWords_eq_iff_sb
  testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2)
open Computational.Proofs.WordRAM.Compile.Templates.ConvLoop (convLoop convLoop_length ConvInv
  convB convLoop_det)

/-! ## 1. Byte-list frame codec -/

section Frame

/-- The byte-list codec of `n` bytes whose bits are `f` (byte `j` bit `i` is `f (8 j + i)`):
per byte a `true` frame bit and its 8 bits, then the terminator `false`. -/
@[expose] def frameF : Nat → (Nat → Bool) → List Bool
  | 0, _ => [false]
  | n + 1, f => true :: (List.ofFn (fun i : Fin 8 => f i.val) ++ frameF n (fun j => f (j + 8)))

theorem frameF_length (n : Nat) (f : Nat → Bool) : (frameF n f).length = 9 * n + 1 := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [frameF, List.length_cons, List.length_append, List.length_ofFn, ih]; omega

theorem frameF_getElem (n : Nat) (f : Nat → Bool) (t : Nat) (ht : t < (frameF n f).length) :
    (frameF n f)[t] = if t = 9 * n then false else if t % 9 = 0 then true
      else f (8 * (t / 9) + t % 9 - 1) := by
  induction n generalizing f t with
  | zero =>
    have : t = 0 := by simp [frameF] at ht; omega
    subst this; simp [frameF]
  | succ n ih =>
    cases t with
    | zero => simp [frameF]
    | succ t =>
      simp only [frameF, List.getElem_cons_succ]
      by_cases h8 : t < 8
      · rw [List.getElem_append_left (by simpa using h8), List.getElem_ofFn]
        have e1 : (t + 1) % 9 = t + 1 := Nat.mod_eq_of_lt (by omega)
        have e2 : (t + 1) / 9 = 0 := Nat.div_eq_of_lt (by omega)
        simp only [e1, e2]
        simp only [show t + 1 ≠ 9 * (n + 1) by omega, show t + 1 ≠ 0 by omega, ite_false]
        congr 1
        omega
      · have hlen : (List.ofFn (fun i : Fin 8 => f i.val)).length = 8 := List.length_ofFn
        rw [List.getElem_append_right (by rw [hlen]; omega)]
        simp only [hlen]
        rw [ih]
        have e1 : (t + 1) % 9 = (t - 8) % 9 := by omega
        have e2 : (t + 1) / 9 = (t - 8) / 9 + 1 := by omega
        rw [e1, e2]
        by_cases hz : t - 8 = 9 * n
        · simp only [hz, ite_true, show t + 1 = 9 * (n + 1) by omega]
        · simp only [hz, ite_false, show t + 1 ≠ 9 * (n + 1) by omega]
          split
          · rfl
          · congr 1
            have : 1 ≤ (t - 8) % 9 := by omega
            omega

/-- The codec of a byte list is `frameF` of its bits. -/
theorem encode_bytes_frameF (l : List (BitVec 8)) (f : Nat → Bool)
    (h : ∀ j (hj : j < l.length) i, i < 8 → l[j].getLsbD i = f (8 * j + i)) :
    BitCodec.encode l = frameF l.length f := by
  induction l generalizing f with
  | nil => rfl
  | cons b l ih =>
    change true :: (BitCodec.encode b ++ BitCodec.encode l) = frameF (l.length + 1) f
    simp only [frameF]
    have hb : BitCodec.encode b = List.ofFn (fun i : Fin 8 => f i.val) := by
      change List.ofFn (fun i : Fin 8 => b.getLsbD i.val) = _
      congr 1
      funext i
      have := h 0 (by simp) i.val i.isLt
      simpa using this
    rw [hb, ih (fun j => f (j + 8))]
    intro j hj i hi
    have := h (j + 1) (by simp; omega) i hi
    simp only [List.getElem_cons_succ] at this
    rw [this]
    congr 1
    omega

/-- The codec of `v : BitVec k`, read with `getD`. -/
theorem encode_bv_getD {k : Nat} (v : BitVec k) (j : Nat) :
    (BitCodec.encode v).getD j false = v.getLsbD j := by
  change (List.ofFn fun (i : Fin k) => v.getLsbD i.val).getD j false = _
  by_cases hj : j < k
  · simp [List.getD_eq_getElem?_getD, hj]
  · simp [List.getD_eq_getElem?_getD, hj, BitVec.getLsbD_of_ge v j (by omega)]

theorem encode_bv_length {k : Nat} (v : BitVec k) : (BitCodec.encode v).length = k := by
  change (List.ofFn fun (i : Fin k) => v.getLsbD i.val).length = k
  simp

end Frame

/-! ## 2. Code -/

section Template

/-- Prologue (24 instructions). -/
@[expose] def openCode (w n dst : Nat) : List (RAMInstr numRegs) :=
  [.const xB 1,
   .const u1 dst,
   .bin .add u1 regFp u1,
   .bin .add xA u1 xB,
   .load xA xA,
   .bin .add xA xA xB,
   .copy xF regHp,
   .const u2 (9 * n + 1),
   .store xF u2,
   .bin .add xD xF xB,
   .const u2 0,
   .store xD u2,
   .const u2 (wordsFor w (9 * n + 1) + 1),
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

/-- Epilogue (3 instructions): slot `dst := xF` (the result pointer). -/
@[expose] def closeCode (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u1 dst, .bin .add u1 regFp u1, .store u1 xF]

/-- Complete relocatable finisher (71 instructions). -/
@[expose] def convFin (w n dst oF : Nat) : List (RAMInstr numRegs) :=
  openCode w n dst ++ (convLoop (oF + 24) ++ closeCode dst)

@[simp] theorem openCode_length (w n dst : Nat) : (openCode w n dst).length = 24 := rfl
@[simp] theorem closeCode_length (dst : Nat) : (closeCode dst).length = 3 := rfl
@[simp] theorem convFin_length (w n dst oF : Nat) : (convFin w n dst oF).length = 71 := rfl

/-- Finisher time on `n` bytes. -/
@[expose] def convExtra (n : Nat) : Nat := 44 * n + 28

/-- Memory after the prologue: header `9 n + 1` at `hp`, first body word zeroed. -/
@[expose] def convM1 (m0 : Nat → Nat) (hp n : Nat) : Nat → Nat :=
  Function.update (Function.update m0 hp (9 * n + 1)) (hp + 1) 0

/-- Registers `< 11` after the prologue (`xS`, `xP` aside). -/
@[expose] def convRs (w n fp hp x : Nat) (i : Fin numRegs) : Nat :=
  if i = regHp then hp + (wordsFor w (9 * n + 1) + 1) else if i = regFp then fp
  else if i = xW then w else if i = xMask then 2 ^ w - 1 else if i = xD then hp + 1
  else if i = xA then x + 1 else if i = xE then 8 * n else if i = xB then 511
  else if i = xF then hp else 0

theorem wordsFor_le_self {w L : Nat} (hw : 0 < w) : wordsFor w L ≤ L := by
  have hw' : w ≠ 0 := by omega
  unfold wordsFor
  simp only [hw', ↓reduceIte]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]
  · apply Nat.div_le_of_le_mul
    obtain ⟨a, rfl⟩ : ∃ a, w = a + 1 := ⟨w - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, L = b + 1 := ⟨L - 1, by omega⟩
    rw [show b + 1 + (a + 1) - 1 = b + a + 1 by omega]
    nlinarith

theorem div_le_wordsFor {w L : Nat} (hw : 0 < w) : L / w ≤ wordsFor w L := by
  have hw' : w ≠ 0 := by omega
  unfold wordsFor
  simp only [hw', ↓reduceIte]
  exact Nat.div_le_div_right (by omega)

theorem div_lt_wordsFor {w L i : Nat} (hw : 0 < w) (h : i < L) : i / w < wordsFor w L :=
  (Nat.div_lt_iff_lt_mul hw).mpr (lt_of_lt_of_le h (le_wordsFor_mul hw))

theorem mask_eq {w : Nat} (hw : 1 ≤ w) :
    (1 <<< (w - 1) - 1) + (1 <<< (w - 1) - 1) + 1 = 2 ^ w - 1 := by
  rw [Nat.one_shiftLeft]
  have h1 : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
  have h2 : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  omega

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

set_option linter.unusedSimpArgs false in
theorem open_det (n dst oF : Nat) (hb : BlockAt p oF (openCode w n dst)) (q0 fp hp x : Nat)
    (m0 : Nat → Nat) (hw : 16 ≤ w) (hfit : Fits w (hp + convExtra n))
    (hdst : fp + dst + 2 ≤ hp) (hx : x + 1 ≤ hp) :
    DetB (spec := spec) w M p oF 24
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = x)
      (execs (openCode w n dst))
      (fun _ c' => ConvInv w (x + 1) (hp + 1) n (convM1 m0 hp n) (convRs w n fp hp x) q0 n c')
      24 := by
  have hw0 : 0 < w := by omega
  have hwf : Fits w w := Nat.lt_two_pow_self
  have hWl := wordsFor_le_self (w := w) (L := 9 * n + 1) hw0
  have hfd1 : fp + dst + 1 = fp + (dst + 1) := by omega
  have hsh : 1 <<< (w - 1) = 2 ^ (w - 1) := Nat.one_shiftLeft _
  have hpw : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpw2 : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hmask := mask_eq (w := w) (by omega)
  unfold convExtra at hfit
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (openCode w n dst) oF hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨-, hfp, hhp, hm, hx0⟩ := hc
    simp +decide only [openCode, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
      set_regs, set_mem, Function.update_apply, ite_true, ite_false, hfp, hhp, hm, hfd1, hx0,
      true_and, and_true]
    exact ⟨fits_mono hwf (by omega), fits_mono hfit (by omega), fits_mono hfit (by omega),
      fits_mono hfit (by omega), fits_mono hfit (by omega), fits_mono hfit (by omega),
      fits_mono hfit (by omega), fits_mono hwf (by omega), fits_mono hfit (by omega),
      fits_mono hfit (by omega), hwf, fits_mono hwf (by omega), by rw [hsh]; exact hpw,
      by rw [hsh]; unfold Fits; omega, by rw [hsh]; unfold Fits; omega,
      by rw [hmask]; unfold Fits; omega,
      Computational.Proofs.WordRAM.Compile.Templates.BitCopy.fits_two_pow_le hw (by norm_num),
      fits_mono hfit (by omega), fits_mono hwf (by omega), fits_mono hwf (by omega)⟩
  · obtain ⟨hq, hfp, hhp, hm, hx0⟩ := hc
    simp +decide only [ConvInv, openCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
      set_mem, Function.update_apply, ite_true, ite_false, hq, hfp, hhp, hm, hfd1, hx0,
      Nat.sub_self, Nat.mul_zero, true_and, exec_queries, execs_queries, hmask, le_refl]
    refine ⟨?_, ?_, fun t ht => absurd ht (Nat.not_lt_zero _), by simp⟩
    · rintro ⟨k, hk⟩ hi h1 h2
      simp only at hi
      interval_cases k <;> simp_all [convRs, regHp, regFp, Fin.ext_iff]
    · intro y _
      simp [convM1, Function.update_apply]

/-- Post-condition of `convFin` on a valid entry (parameters fixed). -/
@[expose] def ConvPost (w n hb fp hp dst : Nat) (l : List Bool) (m0 : Nat → Nat) (q0 : Nat)
    (c' : RAMCfg numRegs) : Prop :=
  c'.queries = q0 ∧ c'.data.regs regFp = fp ∧
  c'.data.regs regHp = hp + (wordsFor w (9 * n + 1) + 1) ∧
  (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
  c'.data.mem (fp + dst) = hp ∧
  BlobAt w c'.data.mem hb (c'.data.regs regHp) hp (frameF n (fun j => l.getD j false))

set_option linter.unusedSimpArgs false in
theorem close_det (n dst oC : Nat) (hb : BlockAt p oC (closeCode dst)) (l : List Bool)
    (hl : l.length = 8 * n) (hbase q0 fp hp x : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w)
    (hfit : Fits w (hp + convExtra n)) (hdst : fp + dst + 2 ≤ hbase) (hbh : hbase ≤ hp)
    (hxp : x + 1 + wordsFor w l.length ≤ hp)
    (hunp : unpackWords w m0 (x + 1) l.length = l) :
    DetB (spec := spec) w M p oC 3
      (ConvInv w (x + 1) (hp + 1) n (convM1 m0 hp n) (convRs w n fp hp x) q0 0)
      (execs (closeCode dst))
      (fun _ c' => ConvPost w n hbase fp hp dst l m0 q0 c') 3 := by
  have hw0 : 0 < w := by omega
  unfold convExtra at hfit
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (closeCode dst) oC hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, hregs, -⟩ := hc
    have hfp : c.data.regs regFp = fp := by
      rw [hregs regFp (by decide) (by decide) (by decide)]; simp [convRs, regFp, regHp]
    simp +decide only [closeCode, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
      set_regs, set_mem, Function.update_apply, ite_true, ite_false, hfp, true_and, and_true]
    exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega)⟩
  · obtain ⟨-, hq, -, -, -, -, -, -, -, -, hregs, hlow, hsb, htop⟩ := hc
    have hfp : c.data.regs regFp = fp := by
      rw [hregs regFp (by decide) (by decide) (by decide)]; simp [convRs, regFp, regHp]
    have hhp : c.data.regs regHp = hp + (wordsFor w (9 * n + 1) + 1) := by
      rw [hregs regHp (by decide) (by decide) (by decide)]; simp [convRs, regFp, regHp]
    have hhp0 : c.data.regs ⟨0, by decide⟩ = hp + (wordsFor w (9 * n + 1) + 1) := hhp
    have hfp0 : c.data.regs ⟨1, by decide⟩ = fp := hfp
    have hxF : c.data.regs xF = hp := by
      rw [hregs xF (by decide) (by decide) (by decide)]; simp [convRs, regFp, regHp]
    have hm' : (execs (closeCode dst) c).data.mem = Function.update c.data.mem (fp + dst) hp := by
      simp +decide [closeCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
        Function.update_apply, hfp, hxF]
    have hhp' : (execs (closeCode dst) c).data.regs regHp = hp + (wordsFor w (9 * n + 1) + 1) := by
      simp +decide [closeCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
        Function.update_apply, hhp, hhp0]
    have hfp' : (execs (closeCode dst) c).data.regs regFp = fp := by
      simp +decide [closeCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
        Function.update_apply, hfp, hfp0]
    refine ⟨by rw [execs_queries, hq], hfp', hhp', fun a ha hne => ?_, ?_, ?_⟩
    · rw [hm', Function.update_of_ne hne, hlow a (by omega)]
      simp [convM1, Function.update_apply, show a ≠ hp + 1 by omega, show a ≠ hp by omega]
    · rw [hm', Function.update_self]
    · rw [hhp']
      have hFL := frameF_length n (fun j => l.getD j false)
      refine ⟨?_, hbh, by rw [hFL]; omega, ?_⟩
      · rw [hm', Function.update_of_ne (by omega), hlow hp (by omega), hFL]
        simp [convM1, Function.update_apply]
      · rw [unpackWords_eq_iff_sb hw0]
        intro i hi
        rw [hFL] at hi
        rw [frameF_getElem]
        have hsbm : sb w (Function.update c.data.mem (fp + dst) hp) (hp + 1) i =
            sb w c.data.mem (hp + 1) i := by
          unfold sb
          rw [Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le
            (show fp + dst < hp + 1 by omega) (Nat.le_add_right _ _)))]
        rw [hm', hsbm]
        by_cases hi9 : i = 9 * n
        · subst hi9
          simp only [ite_true]
          simp only [Nat.sub_zero] at htop
          exact testBit_false_of_lt_pow htop le_rfl
        · simp only [hi9, ite_false]
          rw [hsb i (by omega)]
          unfold convB
          split
          · rfl
          · have hj : 8 * (i / 9) + i % 9 - 1 < l.length := by rw [hl]; omega
            have hsrc := (unpackWords_eq_iff_sb hw0 m0 (x + 1) l).mp hunp _ hj
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
              ← hsrc]
            unfold sb
            have hlt : x + 1 + (8 * (i / 9) + i % 9 - 1) / w < hp :=
              lt_of_lt_of_le (Nat.add_lt_add_left (div_lt_wordsFor hw0 hj) _) hxp
            simp [convM1, Function.update_apply, show x + 1 + (8 * (i / 9) + i % 9 - 1) / w ≠
              hp + 1 by omega, show x + 1 + (8 * (i / 9) + i % 9 - 1) / w ≠ hp by omega]

/-- **`convFin` runs deterministically** in `convExtra n` steps: it allocates the framed byte-list
blob of the `8 n`-bit operand blob `l` at the old `hp` and stores its pointer in slot `dst`. -/
theorem convFin_det (n : Nat) (l : List Bool) (hl : l.length = 8 * n) (hbase dst room oF : Nat)
    (hroom : 2 ≤ room) (hw : 16 ≤ w) (hblk : BlockAt p oF (convFin w n dst oF)) :
    ∃ g, DetB (spec := spec) w M p oF 71
      (fun c =>
        (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧
          hbase ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + convExtra n)) ∧
        BlobAt w c.data.mem hbase (c.data.regs regHp)
          (c.data.mem (c.data.regs regFp + (dst + 1))) l)
      g
      (fun c c' => ConvPost w n hbase (c.data.regs regFp) (c.data.regs regHp) dst l c.data.mem
        c.queries c')
      (convExtra n) := by
  have h' : BlockAt p oF (openCode w n dst ++ (convLoop (oF + 24) ++ closeCode dst)) := hblk
  have hOpen : BlockAt p oF (openCode w n dst) := h'.left
  have hLoop : BlockAt p (oF + 24) (convLoop (oF + 24)) := h'.right.left
  have hClose : BlockAt p (oF + 24 + 44) (closeCode dst) := h'.right.right
  have hw0 : 0 < w := by omega
  refine det_param _
    (fun c => (c.queries, c.data.regs regFp, c.data.regs regHp,
      c.data.mem (c.data.regs regFp + (dst + 1)), c.data.mem))
    (fun ⟨q0, fp, hp, x, m0⟩ c =>
      c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧
      m0 (fp + (dst + 1)) = x ∧
      (fp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ hp ∧ Fits w (hp + convExtra n)) ∧
      BlobAt w m0 hbase hp x l)
    _
    (fun c ⟨hP, hB⟩ => ⟨rfl, rfl, rfl, rfl, rfl, hP, hB⟩)
    (fun ⟨q0, fp, hp, x, m0⟩ => ?_)
  by_cases hValid : (fp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ hp ∧
      Fits w (hp + convExtra n)) ∧ BlobAt w m0 hbase hp x l
  · obtain ⟨⟨hdr, hb0, hbh, hfit⟩, -, hbx, hxp, hunp⟩ := hValid
    have hfit' := hfit
    unfold convExtra at hfit'
    have hW8 := div_le_wordsFor (w := w) (L := 8 * n) hw0
    have hW9 := div_le_wordsFor (w := w) (L := 9 * n) hw0
    have hW9' := wordsFor_le_self (w := w) (L := 9 * n) hw0
    rw [hl] at hxp
    have hOpenDet := open_det (spec := spec) (M := M) n dst oF hOpen q0 fp hp x m0 hw hfit
      (by omega) (by omega)
    obtain ⟨gL, hLoopDet⟩ := convLoop_det (spec := spec) (w := w) (M := M) (p := p) (oF + 24)
      hLoop (x + 1) (hp + 1) n (convM1 m0 hp n) (convRs w n fp hp x) q0 hw
      (fits_mono hfit' (by omega)) (fits_mono hfit' (by omega)) (fits_mono hfit' (by omega))
      (fits_mono hfit' (by omega))
      (fun i hi => by
        have := div_lt_wordsFor hw0 hi
        omega)
    rw [← hl] at hxp
    have hCloseDet := close_det (spec := spec) (M := M) n dst (oF + 24 + 44) hClose l hl hbase q0
      fp hp x m0 hw hfit (by omega) hbh hxp hunp
    have hO1 := det_seq hOpenDet hLoopDet (fun _ _ _ hq => hq)
    have hO2 := det_seq hO1 hCloseDet (fun _ _ _ hq => hq.2)
    refine ⟨_, hO2.mono' (fun c hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩)
      (fun c _ hc hq => ?_) (by simp only [convExtra]; omega)⟩
    obtain ⟨hq0, hfp, hhp, hm, -⟩ := hc
    intro _
    rw [hq0, hfp, hhp, hm]
    exact hq.2
  · refine ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) oF 71 _ id
      (fun _ _ => False)).mono' (fun c hc => hValid ?_) (fun _ _ _ h => h.elim) le_rfl⟩
    obtain ⟨-, -, -, -, -, hP, hB⟩ := hc
    exact ⟨hP, hB⟩

end Det

end Template

end Computational.Proofs.WordRAM.Compile.Templates.ConvFin
