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
# Macro-free lexicographic byte-list comparison (`ltFin`, lane L1e)

Untrusted. `.op (bytesLtOp m n) a` compiles to 85 relocatable word-RAM instructions (`ltFin`)
with no macro call. Both operands are byte-list blobs (`List (BitVec 8)` codec: per byte a `true`
frame bit and its 8 bits, then the terminator `false`). The loop walks both streams 9 bits at a
time with lane L1c's field reader `BitCopy.rdCode`. A field whose frame bit is `0` (the
terminator; the following bits may be garbage) is zeroed, so field `i` reads as
`fv x i = 2 x[i] + 1` for `i < |x|` and `0` at `i = |x|`. Lexicographic `<` with "proper prefix is
smaller" is then the order of the first pair of differing field values.

* `ltOpen` (19): load the pair pointer from slot `dst + 1`, both blob bodies, `xMask`, and set
  `xF := 512` (continue), `xS := 0`.
* `ltLoop` (63, `63 K + 1` steps, `K = ltIters x y`): the body (61 instructions) reads both fields,
  masks them, and sets `xF := cmpV ga gb` (`512` to continue on equal non-terminator fields,
  otherwise `[ga < gb]`). The loop exits when `xF < xB = 511`.
* `ltClose` (3): slot `dst := xF`.

Total time `ltExtra x y = 63 ltIters x y + 23`, with `ltIters x y ≤ min |x| |y| + 1`.

`ltFin_det`: from a frame with slot `dst + 1` holding a pointer to the pair `(px, py)` of blob
pointers for `encode x`, `encode y`, `ltFin` runs in `ltExtra x y` steps and sets slot
`dst := ansV x y = [bytesLt x y]`, keeping queries, `fp`, `hp` and the rest of memory.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.BytesLt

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
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb rdVal rdVal_lt rdVal_sb
  unpackWords_eq_iff_sb testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3
  u4 u5 rdCode rd_det Keep fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (frameF frameF_length frameF_getElem
  encode_bytes_frameF mask_eq div_lt_wordsFor div_le_wordsFor)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore (RegOnlyAvoid execs_regOnly
  blkSplit loopParts detParamWit detSeqEx)

/-! ## 1. Field values and the iteration count -/

section Pure

/-- Field value of byte `i` of `x` as read from its frame: `2 x[i] + 1` (frame bit `1`), `0` past
the end. -/
@[expose] def fv (x : List (BitVec 8)) (i : Nat) : Nat :=
  if h : i < x.length then 2 * x[i].toNat + 1 else 0

/-- Number of loop iterations: one per equal leading byte, plus the deciding one. -/
@[expose] def ltIters : List (BitVec 8) → List (BitVec 8) → Nat
  | a :: xs, b :: ys => if a = b then ltIters xs ys + 1 else 1
  | [], _ => 1
  | _ :: _, [] => 1

/-- The comparison flag: `512` (continue) on equal non-zero fields, otherwise `[ga < gb]`. -/
@[expose] def cmpV (ga gb : Nat) : Nat :=
  if ga = gb ∧ ga ≠ 0 then 512 else if ga < gb then 1 else 0

theorem fv_lt (x : List (BitVec 8)) (i : Nat) : fv x i < 512 := by
  unfold fv
  split
  · rename_i h
    have : x[i].toNat < 256 := x[i].isLt
    omega
  · omega

theorem fv_cons_zero (a : BitVec 8) (xs : List (BitVec 8)) : fv (a :: xs) 0 = 2 * a.toNat + 1 := by
  simp [fv]

theorem fv_cons_succ (a : BitVec 8) (xs : List (BitVec 8)) (i : Nat) :
    fv (a :: xs) (i + 1) = fv xs i := by
  unfold fv
  by_cases h : i < xs.length
  · simp [h]
  · simp [h]

theorem ltIters_spec : ∀ (x y : List (BitVec 8)),
    1 ≤ ltIters x y ∧ ltIters x y ≤ x.length + 1 ∧ ltIters x y ≤ y.length + 1 ∧
    (∀ i, i + 1 < ltIters x y → fv x i = fv y i ∧ fv x i ≠ 0) ∧
    ¬(fv x (ltIters x y - 1) = fv y (ltIters x y - 1) ∧ fv x (ltIters x y - 1) ≠ 0) ∧
    CryptoVerification.LibsignalSpqrV1.bytesLt x y =
      decide (fv x (ltIters x y - 1) < fv y (ltIters x y - 1))
  | [], [] => by simp [ltIters, fv, CryptoVerification.LibsignalSpqrV1.bytesLt]
  | [], b :: ys => by simp [ltIters, fv, CryptoVerification.LibsignalSpqrV1.bytesLt]
  | a :: xs, [] => by simp [ltIters, fv, CryptoVerification.LibsignalSpqrV1.bytesLt]
  | a :: xs, b :: ys => by
    by_cases hab : a = b
    · subst hab
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ltIters_spec xs ys
      have hK : ltIters (a :: xs) (a :: ys) = ltIters xs ys + 1 := by simp [ltIters]
      rw [hK]
      obtain ⟨K, hKe⟩ : ∃ K, ltIters xs ys = K + 1 := ⟨ltIters xs ys - 1, by omega⟩
      rw [hKe] at h2 h3 h4 h5 h6 ⊢
      simp only [Nat.add_sub_cancel] at h5 h6 ⊢
      rw [fv_cons_succ, fv_cons_succ]
      refine ⟨by omega, by simp only [List.length_cons]; omega,
        by simp only [List.length_cons]; omega, ?_, h5, ?_⟩
      · intro i hi
        cases i with
        | zero => simp [fv_cons_zero]
        | succ i => rw [fv_cons_succ, fv_cons_succ]; exact h4 i (by omega)
      · have : CryptoVerification.LibsignalSpqrV1.bytesLt (a :: xs) (a :: ys) =
            CryptoVerification.LibsignalSpqrV1.bytesLt xs ys := by
          simp [CryptoVerification.LibsignalSpqrV1.bytesLt]
        rw [this, h6]
    · have hK : ltIters (a :: xs) (b :: ys) = 1 := by simp [ltIters, hab]
      rw [hK]
      have hne : a.toNat ≠ b.toNat := fun h => hab (BitVec.eq_of_toNat_eq h)
      simp only [Nat.sub_self, fv_cons_zero]
      refine ⟨le_rfl, by simp, by simp, fun i hi => by omega, by omega, ?_⟩
      simp only [CryptoVerification.LibsignalSpqrV1.bytesLt, BitVec.lt_def]
      by_cases h1 : a.toNat < b.toNat
      · simp [h1]
      · have h2 : b.toNat < a.toNat := by omega
        simp [h1, h2]

theorem ltIters_pos (x y : List (BitVec 8)) : 1 ≤ ltIters x y := (ltIters_spec x y).1

theorem ltIters_le_left (x y : List (BitVec 8)) : ltIters x y ≤ x.length + 1 :=
  (ltIters_spec x y).2.1

theorem ltIters_le_right (x y : List (BitVec 8)) : ltIters x y ≤ y.length + 1 :=
  (ltIters_spec x y).2.2.1

/-- On a non-final iteration the flag is `512`; on the final one it is the answer. -/
theorem cmpV_iter (x y : List (BitVec 8)) (i : Nat) (hi : i + 1 ≤ ltIters x y) :
    cmpV (fv x i) (fv y i) = if i + 1 = ltIters x y then
      (if CryptoVerification.LibsignalSpqrV1.bytesLt x y then 1 else 0) else 512 := by
  obtain ⟨_, _, _, h4, h5, h6⟩ := ltIters_spec x y
  unfold cmpV
  by_cases hl : i + 1 = ltIters x y
  · have hi' : i = ltIters x y - 1 := by omega
    subst hi'
    simp only [h5, hl, h6, ↓reduceIte]
    by_cases h : fv x (ltIters x y - 1) < fv y (ltIters x y - 1) <;> simp [h]
  · obtain ⟨e, ne⟩ := h4 i (by omega)
    simp only [hl, ↓reduceIte, e]
    rw [e] at ne
    simp [ne]

/-- The machine form of the comparison. -/
theorem cmp_eq (ga gb : Nat) (ha : ga < 512) (hb : gb < 512) :
    ((ga + 511) >>> 9 - (ga - gb + (gb - ga) + 511) >>> 9) <<< 9 + (gb - ga + 511) >>> 9 =
      cmpV ga gb := by
  simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reducePow]
  unfold cmpV
  split_ifs <;> omega

theorem msk_eq (g : Nat) : g * (g &&& 1) = if g % 2 = 1 then g else 0 := by
  rw [Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one g with h | h <;> simp [h]

end Pure

/-! ## 2. Reading a field of a byte-list blob -/

section Read

theorem encode_bytes_eq (x : List (BitVec 8)) :
    BitCodec.encode x = frameF x.length (fun j => (x.getD (j / 8) 0).getLsbD (j % 8)) :=
  encode_bytes_frameF x _ (fun j hj i hi => by
    rw [show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some])

theorem enc_getD (x : List (BitVec 8)) (t : Nat) (ht : t < 9 * x.length + 1) :
    (BitCodec.encode x).getD t false = if t = 9 * x.length then false else if t % 9 = 0 then true
      else (x.getD ((8 * (t / 9) + t % 9 - 1) / 8) 0).getLsbD ((8 * (t / 9) + t % 9 - 1) % 8) := by
  rw [encode_bytes_eq]
  have hl := frameF_length x.length (fun j => (x.getD (j / 8) 0).getLsbD (j % 8))
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
    frameF_getElem]

/-- The masked field read at bit `9 i` of the codec of `x` is `fv x i` (`i ≤ |x|`). -/
theorem read_fv {w : Nat} (hw : 9 ≤ w) (mem : Nat → Nat) (a : Nat) (x : List (BitVec 8))
    (hsb : ∀ j, j < 9 * x.length + 1 → sb w mem a j = (BitCodec.encode x).getD j false)
    (i : Nat) (hi : i ≤ x.length) :
    rdVal w (mem (a + 9 * i / w)) (mem (a + 9 * i / w + 1)) (9 * i % w) 9 *
      (rdVal w (mem (a + 9 * i / w)) (mem (a + 9 * i / w + 1)) (9 * i % w) 9 &&& 1) = fv x i := by
  have hw0 : 0 < w := by omega
  have hbit : ∀ t, t < 9 →
      (rdVal w (mem (a + 9 * i / w)) (mem (a + 9 * i / w + 1)) (9 * i % w) 9).testBit t =
        sb w mem a (9 * i + t) := fun t ht => rdVal_sb hw0 mem a (9 * i) 9 t hw ht
  have hglt := rdVal_lt (w := w) (mem (a + 9 * i / w)) (mem (a + 9 * i / w + 1)) (9 * i % w) 9 hw
  generalize rdVal w (mem (a + 9 * i / w)) (mem (a + 9 * i / w + 1)) (9 * i % w) 9 = g at hbit hglt ⊢
  have h0 : g.testBit 0 = decide (i < x.length) := by
    rw [hbit 0 (by norm_num), Nat.add_zero, hsb _ (by omega), enc_getD x _ (by omega)]
    by_cases h : i = x.length
    · subst h; simp
    · simp [show 9 * i ≠ 9 * x.length by omega, show i < x.length by omega]
  rw [msk_eq]
  rcases Nat.lt_or_ge i x.length with hlt | hge
  · have hodd : g % 2 = 1 := by
      have := h0
      simp only [hlt, decide_true, Nat.testBit_zero] at this
      simpa using this
    have hb8 : x[i].toNat < 256 := x[i].isLt
    have hgv : g = 2 * x[i].toNat + 1 := by
      apply Nat.eq_of_testBit_eq
      intro t
      rcases Nat.lt_or_ge t 9 with ht | ht
      · rcases t with _ | s
        · rw [h0]; simp [hlt, Nat.testBit_zero]
        · rw [hbit _ ht, hsb _ (by omega), enc_getD x _ (by omega)]
          simp only [show 9 * i + (s + 1) ≠ 9 * x.length by omega,
            show (9 * i + (s + 1)) % 9 ≠ 0 by omega, ↓reduceIte]
          rw [show 8 * ((9 * i + (s + 1)) / 9) + (9 * i + (s + 1)) % 9 - 1 = 8 * i + s by omega,
            show (8 * i + s) / 8 = i by omega, show (8 * i + s) % 8 = s by omega,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
            Nat.testBit_succ,
            show (2 * x[i].toNat + 1) / 2 = x[i].toNat by omega]
          rfl
      · rw [testBit_false_of_lt_pow hglt ht,
          testBit_false_of_lt_pow (R := 9) (by norm_num; omega) ht]
    simp only [hodd, ↓reduceIte]
    rw [hgv]
    simp [fv, hlt]
  · have hi' : i = x.length := by omega
    have heven : g % 2 ≠ 1 := by
      have := h0
      simp only [show ¬ i < x.length by omega, decide_false, Nat.testBit_zero] at this
      simpa using this
    simp only [heven, ↓reduceIte]
    simp [fv, hi']

end Read

/-! ## 3. Code -/

section Code

/-- Prologue (19 instructions). -/
@[expose] def ltOpen (w dst : Nat) : List (RAMInstr numRegs) :=
  [.const u1 dst,
   .bin .add u1 regFp u1,
   .const u2 1,
   .bin .add u1 u1 u2,
   .load u1 u1,
   .load xD u1,
   .bin .add xD xD u2,
   .bin .add u1 u1 u2,
   .load xE u1,
   .bin .add xE xE u2,
   .const xW w,
   .const u3 (w - 1),
   .bin .shiftLeft xMask u2 u3,
   .bin .sub xMask xMask u2,
   .bin .add xMask xMask xMask,
   .bin .add xMask xMask u2,
   .const xB 511,
   .const xF 512,
   .const xS 0]

/-- Select the first stream (1 instruction). -/
@[expose] def selX : List (RAMInstr numRegs) := [.copy xA xD]

/-- Save the first field, select the second stream (2 instructions). -/
@[expose] def midCode : List (RAMInstr numRegs) := [.copy xP u3, .copy xA xE]

/-- Zero both fields unless their frame bit is set (5 instructions). -/
@[expose] def mskCode : List (RAMInstr numRegs) :=
  [.const u4 1,
   .bin .and u5 xP u4,
   .bin .mul xP xP u5,
   .bin .and u5 u3 u4,
   .bin .mul u3 u3 u5]

/-- `xF := cmpV xP u3` (13 instructions). -/
@[expose] def cmpCode : List (RAMInstr numRegs) :=
  [.bin .sub u1 u3 xP,
   .bin .sub u2 xP u3,
   .bin .add u2 u2 u1,
   .const u4 9,
   .bin .add u1 u1 xB,
   .bin .shiftRight u1 u1 u4,
   .bin .add u2 u2 xB,
   .bin .shiftRight u2 u2 u4,
   .bin .add u3 xP xB,
   .bin .shiftRight u3 u3 u4,
   .bin .sub u3 u3 u2,
   .bin .shiftLeft u3 u3 u4,
   .bin .add xF u3 u1]

/-- Cursor step (2 instructions): `S += 9`. -/
@[expose] def stepS : List (RAMInstr numRegs) := [.const u5 9, .bin .add xS xS u5]

/-- Loop body (61 instructions). -/
@[expose] def lbody : List (RAMInstr numRegs) :=
  selX ++ rdCode ++ midCode ++ rdCode ++ mskCode ++ cmpCode ++ stepS

/-- Comparison loop (63 instructions, layout of `det_loop`): exit when `xF < xB`. -/
@[expose] def ltLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.lt xF xB) (oL + 63) :: lbody ++ [.jump oL]

/-- Epilogue (3 instructions): slot `dst := xF`. -/
@[expose] def ltClose (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u1 dst, .bin .add u1 regFp u1, .store u1 xF]

/-- Complete relocatable finisher (85 instructions). -/
@[expose] def ltFin (w dst oF : Nat) : List (RAMInstr numRegs) :=
  ltOpen w dst ++ (ltLoop (oF + 19) ++ ltClose dst)

@[simp] theorem ltOpen_length (w dst : Nat) : (ltOpen w dst).length = 19 := rfl
@[simp] theorem lbody_length : lbody.length = 61 := rfl
@[simp] theorem ltLoop_length (oL : Nat) : (ltLoop oL).length = 63 := rfl
@[simp] theorem ltClose_length (dst : Nat) : (ltClose dst).length = 3 := rfl
@[simp] theorem ltFin_length (w dst oF : Nat) : (ltFin w dst oF).length = 85 := rfl

/-- Finisher time on byte lists `x`, `y`. -/
@[expose] def ltExtra (x y : List (BitVec 8)) : Nat := 63 * ltIters x y + 23

end Code

/-! ## 4. Straight-line blocks -/

section Blocks

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-- Registers `< 11` other than the loop scratch `xA`, `xP`, `xS`, `xF` agree, as do `mem` and
`queries`. -/
@[expose] def Same (c c' : RAMCfg numRegs) : Prop :=
  c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
  ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → i ≠ xP → i ≠ xS → i ≠ xF → c'.data.regs i = c.data.regs i

/-- The loop frame: fixed memory, queries and registers. -/
@[expose] def Fr (w ax ay : Nat) (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 : Nat)
    (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧
  c.data.regs xD = ax ∧ c.data.regs xE = ay ∧ c.data.regs xB = 511 ∧
  ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → i ≠ xP → i ≠ xS → i ≠ xF → c.data.regs i = rs i

theorem fr_same {ax ay : Nat} {m0 : Nat → Nat} {rs : Fin numRegs → Nat} {q0 : Nat}
    {c c' : RAMCfg numRegs} (h : Fr w ax ay m0 rs q0 c) (hs : Same c c') :
    Fr w ax ay m0 rs q0 c' := by
  obtain ⟨hq, hm, hW, hM, hD, hE, hB, hr⟩ := h
  obtain ⟨sq, sm, sr⟩ := hs
  refine ⟨by rw [sq, hq], by rw [sm, hm], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sr xW (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hW
  · rw [sr xMask (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hM
  · rw [sr xD (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hD
  · rw [sr xE (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hE
  · rw [sr xB (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hB
  · intro i hi h1 h2 h3 h4
    rw [sr i hi h1 h2 h3 h4]; exact hr i hi h1 h2 h3 h4

theorem same_of_keep {c c' : RAMCfg numRegs} (hq : c'.queries = c.queries)
    (hm : c'.data.mem = c.data.mem) (hk : Keep c c') : Same c c' :=
  ⟨hq, hm, fun i hi _ _ _ _ => hk i hi⟩

private theorem same_regOnly {code : List (RAMInstr numRegs)} {c : RAMCfg numRegs}
    (h : RegOnlyAvoid [regHp, regFp, xW, xMask, xD, xE, xB] code = true) :
    Same c (execs code c) := by
  have ⟨hm, hr⟩ := execs_regOnly [regHp, regFp, xW, xMask, xD, xE, xB] code c h
  refine ⟨execs_queries .., hm, fun i hlt h1 h2 h3 h4 => ?_⟩
  have hmem : i ∈ [regHp, regFp, xW, xMask, xD, xE, xB] := by
    obtain ⟨k, hk⟩ := i; simp only at hlt
    interval_cases k
    all_goals first
      | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h4
      | simp [regHp, regFp, xW, xMask, xD, xE, xB]
  exact hr i hmem

local macro_rules
  | `(tactic| det_frame) => `(tactic| exact same_regOnly (by first | rfl | decide))

theorem selX_det (o : Nat) (hb : BlockAt p o selX) :
    DetB (spec := spec) w M p o 1 (fun _ => True) (execs selX)
      (fun c c' => Same c c' ∧ c'.data.regs xA = c.data.regs xD ∧
        c'.data.regs xS = c.data.regs xS)
      1 := by
  det_blk hb [selX]; exact same_regOnly (by decide)

theorem mid_det (o : Nat) (hb : BlockAt p o midCode) :
    DetB (spec := spec) w M p o 2 (fun _ => True) (execs midCode)
      (fun c c' => Same c c' ∧ c'.data.regs xP = c.data.regs u3 ∧
        c'.data.regs xA = c.data.regs xE ∧ c'.data.regs xS = c.data.regs xS)
      2 := by
  det_blk hb [midCode]; exact same_regOnly (by decide)

theorem msk_det (o : Nat) (hb : BlockAt p o mskCode) (gx gy : Nat) (hw : 16 ≤ w)
    (hx : gx < 512) (hy : gy < 512) :
    DetB (spec := spec) w M p o 5
      (fun c => c.data.regs xP = gx ∧ c.data.regs u3 = gy) (execs mskCode)
      (fun c c' => Same c c' ∧ c'.data.regs xP = gx * (gx &&& 1) ∧
        c'.data.regs u3 = gy * (gy &&& 1) ∧ c'.data.regs xS = c.data.regs xS ∧
        c'.data.regs xF = c.data.regs xF)
      5 := by
  have hx1 : gx &&& 1 ≤ 1 := Nat.and_le_right
  have hy1 : gy &&& 1 ≤ 1 := Nat.and_le_right
  have hmx : gx * (gx &&& 1) < 512 := by rw [msk_eq]; split <;> omega
  have hmy : gy * (gy &&& 1) < 512 := by rw [msk_eq]; split <;> omega
  exact (det_straight (spec := spec) (w := w) (M := M) (p := p) mskCode o hb).mono'
    (fun c ⟨hP, h3⟩ => by det_simp [mskCode, hP, h3]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact fits_two_pow_le hw (by omega))
    (fun c _ ⟨hP, h3⟩ _ => ⟨same_regOnly (by decide), by det_simp [mskCode, hP], by det_simp [mskCode, h3],
      by det_simp [mskCode], by det_simp [mskCode]⟩) le_rfl

theorem cmp_det (o : Nat) (hb : BlockAt p o cmpCode) (ga gb : Nat) (hw : 16 ≤ w)
    (ha : ga < 512) (hgb : gb < 512) :
    DetB (spec := spec) w M p o 13
      (fun c => c.data.regs xB = 511 ∧ c.data.regs xP = ga ∧ c.data.regs u3 = gb)
      (execs cmpCode)
      (fun c c' => Same c c' ∧ c'.data.regs xF = cmpV ga gb ∧ c'.data.regs xS = c.data.regs xS)
      13 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) cmpCode o hb).mono'
    (fun c ⟨hB, hP, h3⟩ => by
      det_simp [cmpCode, hB, hP, h3]
      simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reducePow]
      and_intros <;> exact fits_two_pow_le hw (by omega))
    (fun c _ ⟨hB, hP, h3⟩ _ => ⟨same_regOnly (by decide),
      by det_simp [cmpCode, hB, hP, h3]; exact cmp_eq ga gb ha hgb, by det_simp [cmpCode]⟩) le_rfl

theorem stepS_det (o : Nat) (hb : BlockAt p o stepS) (S : Nat) (hw : 16 ≤ w)
    (hfS : Fits w (S + 9)) :
    DetB (spec := spec) w M p o 2 (fun c => c.data.regs xS = S) (execs stepS)
      (fun c c' => Same c c' ∧ c'.data.regs xS = S + 9 ∧ c'.data.regs xF = c.data.regs xF)
      2 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) stepS o hb).mono'
    (fun c hc => by det_simp [stepS, hc]; exact ⟨fits_two_pow_le hw (by norm_num), hfS⟩)
    (fun c _ hc _ => ⟨same_regOnly (by decide), by det_simp [stepS, hc], by det_simp [stepS]⟩) le_rfl

end Blocks

/-! ## 5. The loop -/

section Loop

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-- The answer slot value. -/
@[expose] def ansV (x y : List (BitVec 8)) : Nat :=
  if CryptoVerification.LibsignalSpqrV1.bytesLt x y then 1 else 0

/-- Loop invariant with `k` of `ltIters x y` iterations remaining. -/
@[expose] def LtInv (w ax ay : Nat) (x y : List (BitVec 8)) (m0 : Nat → Nat)
    (rs : Fin numRegs → Nat) (q0 : Nat) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  k ≤ ltIters x y ∧ Fr w ax ay m0 rs q0 c ∧ c.data.regs xS = 9 * (ltIters x y - k) ∧
  c.data.regs xF = (if k = 0 then ansV x y else 512)

/-- The loop body as a composition. -/
@[expose] def lbodyG (c : RAMCfg numRegs) : RAMCfg numRegs :=
  execs stepS (execs cmpCode (execs mskCode (execs rdCode (execs midCode (execs rdCode
    (execs selX c))))))

theorem lbody_det (oB : Nat) (hb : BlockAt p oB lbody) (ax ay : Nat) (x y : List (BitVec 8))
    (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 k : Nat) (hw : 16 ≤ w)
    (hfK : Fits w (9 * ltIters x y)) (hfx : Fits w (ax + 9 * ltIters x y / w + 1))
    (hfy : Fits w (ay + 9 * ltIters x y / w + 1))
    (hsbx : ∀ j, j < 9 * x.length + 1 → sb w m0 ax j = (BitCodec.encode x).getD j false)
    (hsby : ∀ j, j < 9 * y.length + 1 → sb w m0 ay j = (BitCodec.encode y).getD j false) :
    DetB (spec := spec) w M p oB 61 (LtInv w ax ay x y m0 rs q0 (k + 1)) lbodyG
      (fun _ c' => LtInv w ax ay x y m0 rs q0 k c') 61 := by
  by_cases hk : k + 1 ≤ ltIters x y
  swap
  · exact (det_vac (spec := spec) (w := w) (M := M) (p := p) oB 61 61 lbodyG
      (fun _ _ => True)).mono' (fun c hc => hk hc.1) (fun _ _ hc _ => (hk hc.1).elim) le_rfl
  obtain ⟨hb0, r1⟩ := blkSplit (oB := oB + 1) (by simpa [lbody, List.append_assoc] using hb) (by simp [selX])
  obtain ⟨hb1, r2⟩ := blkSplit (oB := oB + 20) r1 (by simp)
  obtain ⟨hb2, r3⟩ := blkSplit (oB := oB + 22) r2 (by simp [midCode])
  obtain ⟨hb3, r4⟩ := blkSplit (oB := oB + 41) r3 (by simp)
  obtain ⟨hb4, r5⟩ := blkSplit (oB := oB + 46) r4 (by simp [mskCode])
  obtain ⟨hb5, hb6⟩ := blkSplit (oB := oB + 59) r5 (by simp [cmpCode])
  set K := ltIters x y; set i := K - (k + 1)
  have hix : i ≤ x.length := by have := ltIters_le_left x y; omega
  have hiy : i ≤ y.length := by have := ltIters_le_right x y; omega
  have hfS : Fits w (9 * i) := fits_mono hfK (by omega)
  have hSK : 9 * i / w ≤ 9 * K / w := Nat.div_le_div_right (by omega)
  have hfax : Fits w (ax + 9 * i / w + 1) := fits_mono hfx (by omega)
  have hfay : Fits w (ay + 9 * i / w + 1) := fits_mono hfy (by omega)
  have hfS9 : Fits w (9 * i + 9) := fits_mono hfK (by omega)
  set gx := rdVal w (m0 (ax + 9 * i / w)) (m0 (ax + 9 * i / w + 1)) (9 * i % w) 9
  set gy := rdVal w (m0 (ay + 9 * i / w)) (m0 (ay + 9 * i / w + 1)) (9 * i % w) 9
  have hmx : gx * (gx &&& 1) = fv x i := read_fv (by omega) m0 ax x hsbx i hix
  have hmy : gy * (gy &&& 1) = fv y i := read_fv (by omega) m0 ay y hsby i hiy
  let F (c : RAMCfg numRegs) := Fr w ax ay m0 rs q0 c ∧ c.data.regs xS = 9 * i
  have b1 : DetB (spec := spec) w M p oB 1 F (execs selX) (fun _ c' => F c' ∧ c'.data.regs xA = ax) 1 :=
    (selX_det oB hb0).mono' (fun _ _ => trivial) (fun _ _ ⟨hF, hS⟩ ⟨hs, hA, hS'⟩ =>
      ⟨⟨fr_same hF hs, hS'.trans hS⟩, hA.trans hF.2.2.2.2.1⟩) le_rfl
  have b2 : DetB (spec := spec) w M p (oB + 1) 19 (fun c => F c ∧ c.data.regs xA = ax) (execs rdCode)
      (fun _ c' => F c' ∧ c'.data.regs u3 = gx) 19 :=
    (rd_det (oB + 1) hb1 ax (9 * i) hw hfax hfS).mono'
      (fun _ ⟨⟨hF, hS⟩, hA⟩ => ⟨hF.2.2.1, hF.2.2.2.1, hA, hS, hF.2.2.2.2.2.2.1⟩)
      (fun _ _ ⟨⟨hF, hS⟩, _⟩ ⟨hq', hm, hkp, hu⟩ =>
        ⟨⟨fr_same hF (same_of_keep hq' hm hkp), (hkp xS (by decide)).trans hS⟩, by rw [hu, hF.2.1]⟩) le_rfl
  have b3 : DetB (spec := spec) w M p (oB + 20) 2 (fun c => F c ∧ c.data.regs u3 = gx) (execs midCode)
      (fun _ c' => F c' ∧ c'.data.regs xP = gx ∧ c'.data.regs xA = ay) 2 :=
    (mid_det (oB + 20) hb2).mono' (fun _ _ => trivial) (fun _ _ ⟨⟨hF, hS⟩, hu⟩ ⟨hs, hP, hA, hS'⟩ =>
      ⟨⟨fr_same hF hs, hS'.trans hS⟩, hP.trans hu, hA.trans hF.2.2.2.2.2.1⟩) le_rfl
  have b4 : DetB (spec := spec) w M p (oB + 22) 19 (fun c => F c ∧ c.data.regs xP = gx ∧ c.data.regs xA = ay) (execs rdCode)
      (fun _ c' => F c' ∧ c'.data.regs xP = gx ∧ c'.data.regs u3 = gy) 19 :=
    (rd_det (oB + 22) hb3 ay (9 * i) hw hfay hfS).mono'
      (fun _ ⟨⟨hF, hS⟩, _, hA⟩ => ⟨hF.2.2.1, hF.2.2.2.1, hA, hS, hF.2.2.2.2.2.2.1⟩)
      (fun _ _ ⟨⟨hF, hS⟩, hP, _⟩ ⟨hq', hm, hkp, hu⟩ =>
        ⟨⟨fr_same hF (same_of_keep hq' hm hkp), (hkp xS (by decide)).trans hS⟩,
         (hkp xP (by decide)).trans hP, by rw [hu, hF.2.1]⟩) le_rfl
  have b5 : DetB (spec := spec) w M p (oB + 41) 5 (fun c => F c ∧ c.data.regs xP = gx ∧ c.data.regs u3 = gy) (execs mskCode)
      (fun _ c' => F c' ∧ c'.data.regs xP = fv x i ∧ c'.data.regs u3 = fv y i) 5 :=
    (msk_det (oB + 41) hb4 gx gy hw (rdVal_lt _ _ _ 9 (by omega)) (rdVal_lt _ _ _ 9 (by omega))).mono'
      (fun _ ⟨_, hP, hu⟩ => ⟨hP, hu⟩)
      (fun _ _ ⟨⟨hF, hS⟩, _, _⟩ ⟨hs, hP, hu, hS', _⟩ => ⟨⟨fr_same hF hs, hS'.trans hS⟩, hP.trans hmx, hu.trans hmy⟩) le_rfl
  have b6 : DetB (spec := spec) w M p (oB + 46) 13 (fun c => F c ∧ c.data.regs xP = fv x i ∧ c.data.regs u3 = fv y i) (execs cmpCode)
      (fun _ c' => F c' ∧ c'.data.regs xF = cmpV (fv x i) (fv y i)) 13 :=
    (cmp_det (oB + 46) hb5 (fv x i) (fv y i) hw (fv_lt _ _) (fv_lt _ _)).mono'
      (fun _ ⟨⟨hF, _⟩, hP, hu⟩ => ⟨hF.2.2.2.2.2.2.1, hP, hu⟩)
      (fun _ _ ⟨⟨hF, hS⟩, _, _⟩ ⟨hs, hFv, hS'⟩ => ⟨⟨fr_same hF hs, hS'.trans hS⟩, hFv⟩) le_rfl
  have b7 : DetB (spec := spec) w M p (oB + 59) 2 (fun c => F c ∧ c.data.regs xF = cmpV (fv x i) (fv y i)) (execs stepS)
      (fun _ c' => LtInv w ax ay x y m0 rs q0 k c') 2 :=
    (stepS_det (oB + 59) hb6 (9 * i) hw hfS9).mono'
      (fun _ ⟨⟨_, hS⟩, _⟩ => hS)
      (fun _ _ ⟨⟨hF, _⟩, hFv⟩ ⟨hs, hS', hF'⟩ => by
        refine ⟨by omega, fr_same hF hs, by rw [hS']; omega, ?_⟩
        rw [hF', hFv, cmpV_iter x y i (by omega)]
        by_cases h0 : k = 0 <;> simp [h0, ansV, show i + 1 = ltIters x y ↔ k = 0 by omega]) le_rfl
  have dseq : ∀ {o la lb tA tB : Nat} {Pre Mid Post : RAMCfg numRegs → Prop} {gA gB},
      DetB (spec := spec) w M p o la Pre gA (fun _ c' => Mid c') tA →
      DetB (spec := spec) w M p (o + la) lb Mid gB (fun _ c'' => Post c'') tB →
      DetB (spec := spec) w M p o (la + lb) Pre (fun c => gB (gA c)) (fun _ c'' => Post c'') (tA + tB) :=
    fun hA hB => (det_seq hA hB (fun _ _ _ hq => hq)).mono' (fun _ h => h) (fun _ _ _ hq => hq.2) le_rfl
  exact (dseq b1 (dseq b2 (dseq b3 (dseq b4 (dseq b5 (dseq b6 b7)))))).mono'
    (fun _ hc => ⟨hc.2.1, hc.2.2.1⟩) (fun _ _ _ hq => hq) le_rfl

theorem ltLoop_det (oL : Nat) (hb : BlockAt p oL (ltLoop oL)) (ax ay : Nat)
    (x y : List (BitVec 8)) (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 : Nat) (hw : 16 ≤ w)
    (hfK : Fits w (9 * ltIters x y)) (hfx : Fits w (ax + 9 * ltIters x y / w + 1))
    (hfy : Fits w (ay + 9 * ltIters x y / w + 1))
    (hsbx : ∀ j, j < 9 * x.length + 1 → sb w m0 ax j = (BitCodec.encode x).getD j false)
    (hsby : ∀ j, j < 9 * y.length + 1 → sb w m0 ay j = (BitCodec.encode y).getD j false) :
    ∃ g, DetB (spec := spec) w M p oL 63 (LtInv w ax ay x y m0 rs q0 (ltIters x y)) g
      (fun _ c' => LtInv w ax ay x y m0 rs q0 0 c') (ltIters x y * 63 + 1) := by
  obtain ⟨hbr, hbody, hj⟩ := loopParts 61 (by simpa [ltLoop] using hb)
  refine ⟨_, det_loop (spec := spec) (w := w) (M := M) (p := p) (.lt xF xB)
    (LtInv w ax ay x y m0 rs q0) (gB := lbodyG) hbr hj (fun _ _ _ hI => hI)
    (fun _ _ ⟨_, ⟨_, _, _, _, _, _, hB, _⟩, _, hF⟩ => by
      have ha : ansV x y < 511 := by unfold ansV; split <;> omega
      simp [condHolds, hF, hB, ha])
    (fun _ _ _ ⟨_, ⟨_, _, _, _, _, _, hB, _⟩, _, hF⟩ => by simp [condHolds, hF, hB])
    (fun k => lbody_det (oL + 1) hbody ax ay x y m0 rs q0 k hw hfK hfx hfy hsbx hsby)
    (ltIters x y)⟩

end Loop

/-! ## 6. Prologue, epilogue and the finisher -/

section Fin

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-- Registers `< 11` after the prologue (`xA`, `xP`, `xS`, `xF` aside). -/
@[expose] def ltRs (w fp hp px py : Nat) (i : Fin numRegs) : Nat :=
  if i = regHp then hp else if i = regFp then fp else if i = xW then w
  else if i = xMask then 2 ^ w - 1 else if i = xD then px + 1 else if i = xE then py + 1
  else if i = xB then 511 else 0

theorem encode_bytes_length (x : List (BitVec 8)) :
    (BitCodec.encode x).length = 9 * x.length + 1 := by
  rw [encode_bytes_eq, frameF_length]

theorem nineK_div_le {w n K : Nat} (hw : 16 ≤ w) (hK : K ≤ n + 1) :
    9 * K / w ≤ wordsFor w (9 * n + 1) + 1 := by
  have hw0 : 0 < w := by omega
  have h1 : 9 * K / w ≤ (9 * n + 1 + w) / w := Nat.div_le_div_right (by omega)
  rw [Nat.add_div_right _ hw0] at h1
  have h2 := div_le_wordsFor (w := w) (L := 9 * n + 1) hw0
  omega

theorem ltOpen_det (dst oF : Nat) (hb : BlockAt p oF (ltOpen w dst)) (q0 fp hp xp : Nat)
    (m0 : Nat → Nat) (x y : List (BitVec 8)) (hw : 16 ≤ w) (hfit : Fits w (hp + ltExtra x y))
    (hdst : fp + dst + 2 ≤ hp) (hxp : xp + 2 ≤ hp) (hpx : m0 xp + 1 ≤ hp)
    (hpy : m0 (xp + 1) + 1 ≤ hp) :
    DetB (spec := spec) w M p oF 19
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = xp)
      (execs (ltOpen w dst))
      (fun _ c' => LtInv w (m0 xp + 1) (m0 (xp + 1) + 1) x y m0
        (ltRs w fp hp (m0 xp) (m0 (xp + 1))) q0 (ltIters x y) c')
      19 := by
  have hwf : Fits w w := Nat.lt_two_pow_self
  have hfd1 : fp + dst + 1 = fp + (dst + 1) := by omega
  have hsh : 1 <<< (w - 1) = 2 ^ (w - 1) := Nat.one_shiftLeft _
  have hpw : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpw2 : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hmask := mask_eq (w := w) (by omega)
  have hK0 : ltIters x y ≠ 0 := by have := ltIters_pos x y; omega
  unfold ltExtra at hfit
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (ltOpen w dst) oF hb).mono'
    (fun c ⟨_, hfp, _, hm, hx0⟩ => by
      det_simp [ltOpen, hfp, hm, hfd1, hx0]
      and_intros
      all_goals first
        | exact fits_mono hfit (by omega)
        | exact fits_mono hwf (by omega)
        | (rw [hsh]; exact hpw)
        | (rw [hsh]; unfold Fits; omega)
        | exact fits_two_pow_le hw (by norm_num))
    (fun c _ ⟨hq, hfp, hhp, hm, hx0⟩ _ => by
      refine ⟨le_rfl, ⟨by rw [execs_queries, hq], by det_simp [ltOpen, hm],
        by det_simp [ltOpen], by det_simp [ltOpen, hmask], by det_simp [ltOpen, hfp, hm, hfd1, hx0],
        by det_simp [ltOpen, hfp, hm, hfd1, hx0], by det_simp [ltOpen], ?_⟩,
        by det_simp [ltOpen]; omega, by det_simp [ltOpen, hK0]⟩
      rintro i hi h1 h2 h3 h4
      have hcase : i = regHp ∨ i = regFp ∨ i = xW ∨ i = xMask ∨ i = xD ∨ i = xE ∨ i = xB := by
        obtain ⟨k, hk⟩ := i; simp only at hi
        interval_cases k <;> first
          | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h4
          | simp [Fin.ext_iff, regHp, regFp, xW, xMask, xD, xE, xB]
      rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        det_simp [ltOpen, ltRs, hfp, hhp, hm, hfd1, hx0, hmask]) le_rfl

theorem ltClose_det (dst oC : Nat) (hb : BlockAt p oC (ltClose dst)) (ax ay : Nat)
    (x y : List (BitVec 8)) (m0 : Nat → Nat) (q0 fp hp px py : Nat) (hfit : Fits w (fp + dst)) :
    DetB (spec := spec) w M p oC 3
      (LtInv w ax ay x y m0 (ltRs w fp hp px py) q0 0)
      (execs (ltClose dst))
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp ∧
        c'.data.mem = Function.update m0 (fp + dst) (ansV x y))
      3 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) (ltClose dst) oC hb).mono'
    (fun c ⟨_, ⟨_, _, _, _, _, _, _, hr⟩, _⟩ => by
      have hfp : c.data.regs regFp = fp := (hr regFp (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by rfl)
      det_simp [ltClose, hfp]; exact ⟨fits_mono hfit (by omega), hfit⟩)
    (fun c _ ⟨_, ⟨hq, hm, _, _, _, _, _, hr⟩, _, hF⟩ _ => by
      have hfp : c.data.regs regFp = fp := (hr regFp (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by rfl)
      have hhp : c.data.regs regHp = hp := (hr regHp (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by rfl)
      simp only [↓reduceIte] at hF
      exact ⟨by rw [execs_queries, hq], by det_simp [ltClose, hfp], by det_simp [ltClose, hhp], by det_simp [ltClose, hfp, hF, hm]⟩) le_rfl

/-- **`ltFin` runs deterministically** in `ltExtra x y` steps: slot `dst := [bytesLt x y]`. -/
theorem ltFin_det (x y : List (BitVec 8)) (hbase dst room oF : Nat) (hroom : 2 ≤ room)
    (hw : 16 ≤ w) (hblk : BlockAt p oF (ltFin w dst oF)) :
    ∃ g, DetB (spec := spec) w M p oF 85
      (fun c =>
        (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧
          hbase ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + ltExtra x y)) ∧
        (hbase ≤ c.data.mem (c.data.regs regFp + (dst + 1)) ∧
          c.data.mem (c.data.regs regFp + (dst + 1)) + 2 ≤ c.data.regs regHp ∧
          BlobAt w c.data.mem hbase (c.data.regs regHp)
            (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)))) (BitCodec.encode x) ∧
          BlobAt w c.data.mem hbase (c.data.regs regHp)
            (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1)) (BitCodec.encode y)))
      g
      (fun c c' => c'.queries = c.queries ∧ c'.data.regs regFp = c.data.regs regFp ∧
        c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.mem = Function.update c.data.mem (c.data.regs regFp + dst) (ansV x y))
      (ltExtra x y) := by
  obtain ⟨hOpen, r1⟩ := blkSplit (oB := oF + 19) (show BlockAt p oF (ltOpen w dst ++ (ltLoop (oF + 19) ++ ltClose dst)) from hblk) (by simp)
  obtain ⟨hLoop, hClose⟩ := blkSplit (oB := oF + 82) r1 (by simp)
  have hw0 : 0 < w := by omega
  let Pre (c : RAMCfg numRegs) :=
    (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧
      hbase ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + ltExtra x y)) ∧
    (hbase ≤ c.data.mem (c.data.regs regFp + (dst + 1)) ∧
      c.data.mem (c.data.regs regFp + (dst + 1)) + 2 ≤ c.data.regs regHp ∧
      BlobAt w c.data.mem hbase (c.data.regs regHp) (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)))) (BitCodec.encode x) ∧
      BlobAt w c.data.mem hbase (c.data.regs regHp) (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1)) (BitCodec.encode y))
  let param (c : RAMCfg numRegs) := (c.queries, c.data.regs regFp, c.data.regs regHp, c.data.mem (c.data.regs regFp + (dst + 1)), c.data.mem)
  refine det_param _ param (fun v c => Pre c ∧ param c = v) _ (fun _ h => ⟨h, rfl⟩) fun ⟨q0, fp, hp, xp, m0⟩ => ?_
  by_cases hwit : ∃ cw, Pre cw ∧ param cw = (q0, fp, hp, xp, m0)
  swap
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) oF 85 _ id (fun _ _ => False)).mono'
      (fun c hc => hwit ⟨c, hc⟩) (fun _ _ _ h => h.elim) le_rfl⟩
  obtain ⟨cw, ⟨⟨hdr, hb0, hbh, hfit⟩, hbx, hxp2, ⟨_, _, hxe, hunx⟩, ⟨_, _, hye, huny⟩⟩, hpeq⟩ := hwit
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : cw.queries = q0 ∧ cw.data.regs regFp = fp ∧ cw.data.regs regHp = hp ∧
      cw.data.mem (cw.data.regs regFp + (dst + 1)) = xp ∧ cw.data.mem = m0 := by
    simpa only [param, Prod.mk.injEq] using hpeq
  set xp := cw.data.mem (cw.data.regs regFp + (dst + 1))
  rw [encode_bytes_length] at hxe hye hunx huny
  have hfit' := hfit; unfold ltExtra at hfit'
  have hdx := nineK_div_le (w := w) hw (ltIters_le_left x y)
  have hdy := nineK_div_le (w := w) hw (ltIters_le_right x y)
  have hsb : ∀ (a : Nat) (z : List (BitVec 8)), unpackWords w cw.data.mem a (9 * z.length + 1) = BitCodec.encode z →
      ∀ j, j < 9 * z.length + 1 → sb w cw.data.mem a j = (BitCodec.encode z).getD j false := fun a z hu j hj => by
    have hl := encode_bytes_length z
    rw [(unpackWords_eq_iff_sb hw0 cw.data.mem a (BitCodec.encode z)).mp (hl ▸ hu) j (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hO := ltOpen_det (spec := spec) (M := M) dst oF hOpen cw.queries (cw.data.regs regFp) (cw.data.regs regHp) xp cw.data.mem x y hw hfit
    (by omega) hxp2 (by omega) (by omega)
  have hL := ltLoop_det (spec := spec) (M := M) (oF + 19) hLoop (cw.data.mem xp + 1) (cw.data.mem (xp + 1) + 1) x y cw.data.mem
    (ltRs w (cw.data.regs regFp) (cw.data.regs regHp) (cw.data.mem xp) (cw.data.mem (xp + 1))) cw.queries hw
    (fits_mono hfit' (by omega)) (fits_mono hfit' (by omega)) (fits_mono hfit' (by omega)) (hsb _ x hunx) (hsb _ y huny)
  have hC := ltClose_det (spec := spec) (M := M) dst (oF + 82) hClose (cw.data.mem xp + 1) (cw.data.mem (xp + 1) + 1) x y cw.data.mem
    cw.queries (cw.data.regs regFp) (cw.data.regs regHp) (cw.data.mem xp) (cw.data.mem (xp + 1)) (fits_mono hfit' (by omega))
  obtain ⟨g, hg⟩ := detSeqEx (l := 85) (t := ltExtra x y) ⟨_, hO⟩ (detSeqEx hL ⟨_, hC⟩ (by omega) rfl le_rfl)
    (by omega) rfl (by unfold ltExtra; omega)
  exact ⟨g, hg.mono' (fun c ⟨_, hpe⟩ => by
      obtain ⟨h1, h2, h3, h4, h5⟩ : c.queries = cw.queries ∧ c.data.regs regFp = cw.data.regs regFp ∧
          c.data.regs regHp = cw.data.regs regHp ∧ c.data.mem (c.data.regs regFp + (dst + 1)) = xp ∧ c.data.mem = cw.data.mem := by
        simpa only [param, Prod.mk.injEq] using hpe
      exact ⟨h1, h2, h3, h5, h5 ▸ h2 ▸ h4⟩)
    (fun c _ ⟨_, hpe⟩ ⟨hq1, hfp1, hhp1, hm1⟩ _ => by
      obtain ⟨h1, h2, h3, _, h5⟩ : c.queries = cw.queries ∧ c.data.regs regFp = cw.data.regs regFp ∧
          c.data.regs regHp = cw.data.regs regHp ∧ c.data.mem (c.data.regs regFp + (dst + 1)) = xp ∧ c.data.mem = cw.data.mem := by
        simpa only [param, Prod.mk.injEq] using hpe
      exact ⟨hq1.trans h1.symm, hfp1.trans h2.symm, hhp1.trans h3.symm, by rw [hm1, h5, h2]⟩) le_rfl⟩

end Fin


end Computational.Proofs.WordRAM.Compile.Templates.BytesLt
