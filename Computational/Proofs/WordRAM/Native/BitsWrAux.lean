/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.LeafSpec  -- proof-setup: allow-public-import

/-!
# Native bit codecs: the bit writer `putBit` (NativeDes)

**Not trusted.** The word-level effect of appending one bit to a packed stream
(`writeWords_packBits_snoc`), and the deterministic block contract of `Code.putBit` (`putBit_det`),
for any base register `rb`, length register `rk` and offset flag `e` (base `rb + e`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Native.BitsWrAux

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp Fits wordsFor
  packBits packBitsAux writeWords bitsToNat)
open OracleComp OracleSpec
open Computational.Proofs.WordRAM.Compile.SpecG (WordsAt)

/-! ## 1. Packing one more bit -/

theorem bitsToNat_append_single (xs : List Bool) (b : Bool) :
    bitsToNat (xs ++ [b]) = bitsToNat xs ||| ((if b then 1 else 0) <<< xs.length) := by
  have h : bitsToNat (xs ++ [b]) = (if b then 1 else 0) * 2 ^ xs.length + bitsToNat xs := by
    induction xs with
    | nil => cases b <;> simp [bitsToNat]
    | cons x xs ih =>
        simp only [List.cons_append, bitsToNat, ih, List.length_cons, Nat.pow_succ]
        cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true, Nat.one_mul, Nat.zero_mul,
          Nat.zero_add]
        all_goals omega
  rw [h, ← Nat.shiftLeft_eq,
    Nat.shiftLeft_add_eq_or_of_lt
      (Computational.Proofs.MainSecurity.BitCodecProofs.bitsToNat_lt_two_pow xs), Nat.or_comm]

theorem packBitsAux_getElem {w : Nat} : ∀ (fuel : Nat) (bs : List Bool) (j : Nat)
    (h : j < (packBitsAux w fuel bs).length),
    (packBitsAux w fuel bs)[j] = bitsToNat ((bs.drop (j * w)).take w)
  | 0, _, _, h => by simp [packBitsAux] at h
  | _ + 1, [], _, h => by simp [packBitsAux] at h
  | fuel + 1, b :: bs, j, h => by
      have hp : packBitsAux w (fuel + 1) (b :: bs) =
          bitsToNat ((b :: bs).take w) :: packBitsAux w fuel ((b :: bs).drop w) := rfl
      cases j with
      | zero => simp [hp]
      | succ j =>
          have h' : j < (packBitsAux w fuel ((b :: bs).drop w)).length := by
            rw [hp] at h; simpa using h
          simp only [hp, List.getElem_cons_succ]
          rw [packBitsAux_getElem fuel _ j h', List.drop_drop, Nat.succ_mul, Nat.add_comm w]

theorem packBits_getElem {w : Nat} (bs : List Bool) (j : Nat) (h : j < (packBits w bs).length) :
    (packBits w bs)[j] = bitsToNat ((bs.drop (j * w)).take w) :=
  packBitsAux_getElem _ bs j h

theorem wordsFor_ge {w : Nat} (hw : 0 < w) (n : Nat) : n / w ≤ wordsFor w n := by
  simp only [wordsFor, show ¬ w = 0 by omega, ite_false]
  exact Nat.div_le_div_right (by omega)

theorem wordsFor_le {w : Nat} (hw : 0 < w) (n : Nat) : wordsFor w n ≤ n / w + 1 := by
  simp only [wordsFor, show ¬ w = 0 by omega, ite_false]
  calc (n + w - 1) / w ≤ (n + w) / w := Nat.div_le_div_right (by omega)
    _ = n / w + 1 := Nat.add_div_right n hw

theorem wordsFor_succ {w : Nat} (hw : 0 < w) (n : Nat) : wordsFor w (n + 1) = n / w + 1 := by
  simp only [wordsFor, show ¬ w = 0 by omega, ite_false, show n + 1 + w - 1 = n + w by omega]
  exact Nat.add_div_right n hw

theorem wordsFor_of_mod_ne {w : Nat} (hw : 0 < w) (n : Nat) (h : n % w ≠ 0) :
    n / w < wordsFor w n := by
  simp only [wordsFor, show ¬ w = 0 by omega, ite_false]
  have h1 := Nat.div_add_mod n w
  have h2 : n / w * w + w ≤ n + w - 1 := by
    rw [Nat.mul_comm]; omega
  have := Nat.div_le_div_right (c := w) h2
  rw [Nat.add_div_right _ hw, Nat.mul_div_cancel _ hw] at this
  omega

/-- The bits of the last (partial) word of `acc`. -/
abbrev tailBits (w : Nat) (acc : List Bool) : List Bool := acc.drop (acc.length / w * w)

theorem tailBits_length (w : Nat) (acc : List Bool) :
    (tailBits w acc).length = acc.length % w := by
  simp only [tailBits, List.length_drop]
  have := Nat.div_add_mod acc.length w
  rw [Nat.mul_comm] at this; omega

/-- **Appending one bit**: the word `|acc| / w` becomes `tailBits acc ++ [b]`, all other words
stay. -/
theorem writeWords_packBits_snoc {w : Nat} (hw : 0 < w) (m : Nat → Nat) (a : Nat)
    (acc : List Bool) (b : Bool) :
    writeWords m a (packBits w (acc ++ [b])) =
      Function.update (writeWords m a (packBits w acc)) (a + acc.length / w)
        (bitsToNat (tailBits w acc ++ [b])) := by
  open Computational.Proofs.WordRAM.Compile.MacroExtIface (packBits_length wordsFor_succ) in
  have hl1 := packBits_length hw acc
  have hl2 := packBits_length hw (acc ++ [b])
  rw [List.length_append, List.length_singleton, wordsFor_succ hw] at hl2
  have hge := wordsFor_ge hw acc.length; have hle := wordsFor_le hw acc.length
  have hqw : acc.length / w * w ≤ acc.length := Nat.div_mul_le_self _ _
  have htl := tailBits_length w acc; have hmod := Nat.mod_lt acc.length hw
  funext x; by_cases hx : x = a + acc.length / w
  · subst hx; rw [Function.update_self]
    simp only [writeWords, Nat.le_add_right, hl2, Nat.add_lt_add_left (Nat.lt_succ_self _) a,
      and_self, ite_true, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some, packBits_getElem,
      List.drop_append_of_le_length hqw, List.take_of_length_le]
    simp only [List.length_append, List.length_singleton, htl]; omega
  · rw [Function.update_of_ne hx]
    by_cases hin : a ≤ x ∧ x < a + acc.length / w
    · obtain ⟨j, rfl⟩ : ∃ j, x = a + j := ⟨x - a, by omega⟩
      have hjw : j * w + w ≤ acc.length := by
        have := Nat.mul_le_mul_right w (show j + 1 ≤ acc.length / w by omega)
        rw [Nat.succ_mul] at this; omega
      simp only [writeWords, show a ≤ a + j by omega, hl2, hl1,
        show a + j < a + (acc.length / w + 1) by omega,
        show a + j < a + wordsFor w acc.length by omega, and_self, ite_true,
        Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
        Option.getD_some, Option.getD_some, packBits_getElem, packBits_getElem,
        List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
      simp only [List.length_drop]; omega
    · simp only [writeWords, show ¬ (a ≤ x ∧ x < a + (packBits w (acc ++ [b])).length) by rw [hl2]; omega,
        show ¬ (a ≤ x ∧ x < a + (packBits w acc).length) by rw [hl1]; omega, ite_false]

theorem writeWords_self {m : Nat → Nat} {a : Nat} {L : List Nat} (h : WordsAt m a L) :
    writeWords m a L = m := by
  funext x
  unfold writeWords
  split
  · rename_i hx
    obtain ⟨j, rfl⟩ : ∃ j, x = a + j := ⟨x - a, by omega⟩
    rw [Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some, h j (by omega)]
  · rfl

theorem writeWords_writeWords_le (m : Nat → Nat) (a : Nat) {L1 L2 : List Nat}
    (h : L1.length ≤ L2.length) : writeWords (writeWords m a L1) a L2 = writeWords m a L2 := by
  funext x
  unfold writeWords
  split
  · rfl
  · rename_i hx
    split
    · rename_i h1; exact absurd ⟨h1.1, by omega⟩ hx
    · rfl

theorem wordsAt_writeWords (m : Nat → Nat) (a : Nat) (L : List Nat) :
    WordsAt (writeWords m a L) a L := fun k hk =>
  Computational.Proofs.WordRAM.Compile.MacroWord.Words.writeWords_in m a L k hk

/-- The current last word of a packed stream (or `0` when a fresh word starts). -/
theorem tail_word {w : Nat} (hw : 0 < w) {m : Nat → Nat} {a : Nat} {acc : List Bool}
    (h : WordsAt m a (packBits w acc)) (hr : acc.length % w ≠ 0) :
    m (a + acc.length / w) = bitsToNat (tailBits w acc) := by
  open Computational.Proofs.WordRAM.Compile.MacroExtIface (packBits_length wordsFor_succ) in
  have hl1 := packBits_length hw acc
  have hlt := wordsFor_of_mod_ne hw _ hr
  rw [h _ (by omega), packBits_getElem, List.take_of_length_le]
  rw [tailBits_length w]; exact (Nat.mod_lt _ hw).le

theorem tailBits_nil {w : Nat} {acc : List Bool} (hr : acc.length % w = 0) :
    tailBits w acc = [] := by
  rw [← List.length_eq_zero_iff, tailBits_length w, hr]

theorem tail_word_lt {w : Nat} (hw : 0 < w) (acc : List Bool) (b : Bool) :
    bitsToNat (tailBits w acc ++ [b]) < 2 ^ w := by
  have := Computational.Proofs.MainSecurity.BitCodecProofs.bitsToNat_lt_two_pow
    (tailBits w acc ++ [b])
  simp only [List.length_append, List.length_singleton, tailBits_length w] at this
  exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (Nat.mod_lt _ hw))

/-! ## 2. The `putBit` block -/

open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds goto_data)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe safeAll_append
  execs_append execs_nil execs_cons)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_ite_true
  det_ite_false)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC iteC_parts det_param)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rX rT rONE rZ rWR rD fits_mono set_regs
  set_mem)
open Computational.Proofs.WordRAM.Native.Code (putBit)

/-- Register side conditions of `putBit rb rk`. -/
structure PBRegs (rb rk : Fin numRegs) : Prop where
  b_D : rb ≠ rD
  b_X : rb ≠ rX
  b_T : rb ≠ rT
  k_D : rk ≠ rD
  k_X : rk ≠ rX
  k_T : rk ≠ rT

/-- Entry of `putBit rb rk e` appending the bit `b` (in `rT`) to the packed `acc` at base
`rb + e`, of length `rk`. -/
structure PBPre (w : Nat) (rb rk : Fin numRegs) (e : Bool) (acc : List Bool) (b : Bool)
    (c : RAMCfg numRegs) : Prop where
  wpos : 0 < w
  one : c.data.regs rONE = 1
  zero : c.data.regs rZ = 0
  wr : c.data.regs rWR = w
  bit : c.data.regs rT = if b then 1 else 0
  words : WordsAt c.data.mem (c.data.regs rb + if e then 1 else 0) (packBits w acc)
  len : c.data.regs rk = acc.length
  fit : Fits w (c.data.regs rb + (if e then 1 else 0) + acc.length + 1)

/-- Exit of `putBit`: `rk = |acc| + 1`, the packed `acc ++ [b]` written at the base, registers
other than `rD rX rT rk` unchanged. -/
@[expose] def PBPost (w : Nat) (rb rk : Fin numRegs) (e : Bool) (acc : List Bool) (b : Bool)
    (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs rk = acc.length + 1 ∧
    c'.data.mem = writeWords c.data.mem (c.data.regs rb + if e then 1 else 0)
      (packBits w (acc ++ [b])) ∧
    ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ rk → c'.data.regs i = c.data.regs i

/-- The address computation of `putBit`. -/
@[expose] def preL (rb rk : Fin numRegs) (e : Bool) : List (RAMInstr numRegs) :=
  [.bin .div rD rk rWR, .bin .add rD rD rb] ++ (if e then [.bin .add rD rD rONE] else []) ++
    [.bin .mod rX rk rWR]

/-- The bit insertion of `putBit`. -/
@[expose] def tailL (rk : Fin numRegs) : List (RAMInstr numRegs) :=
  [.bin .shiftLeft rT rT rX, .load rX rD, .bin .or rX rX rT, .store rD rX, .bin .add rk rk rONE]

theorem putBit_eq (rb rk : Fin numRegs) (e : Bool) (o : Nat) :
    putBit rb rk e o = preL rb rk e ++ (iteC (.eq rX rZ) (o + (preL rb rk e).length)
      (fun _ => []) (fun _ => [.store rD rZ]) ++ tailL rk) := rfl

theorem preL_length (rb rk : Fin numRegs) (e : Bool) :
    (preL rb rk e).length = (if e then 1 else 0) + 3 := by
  cases e <;> simp [preL]

theorem preL_regs (rb rk : Fin numRegs) (e : Bool) (hr : PBRegs rb rk) (c : RAMCfg numRegs)
    (h1 : c.data.regs rONE = 1) :
    (execs (preL rb rk e) c).data.regs = Function.update (Function.update c.data.regs rD
      (c.data.regs rb + (if e then 1 else 0) + c.data.regs rk / c.data.regs rWR)) rX
      (c.data.regs rk % c.data.regs rWR) := by
  have := hr.k_D; have := hr.b_D
  funext i
  cases e <;> simp [preL, exec, RAMBinOp.eval, Function.update_apply, *] <;> split_ifs <;> omega

theorem preL_mem (rb rk : Fin numRegs) (e : Bool) (c : RAMCfg numRegs) :
    (execs (preL rb rk e) c).data.mem = c.data.mem := by
  cases e <;> simp [preL, exec]

theorem preL_safe {w : Nat} (rb rk : Fin numRegs) (e : Bool) (hr : PBRegs rb rk)
    (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1)
    (hfit : Fits w (c.data.regs rb + (if e then 1 else 0) + c.data.regs rk)) :
    SafeAll w (preL rb rk e) c := by
  have := hr.k_D; have := hr.b_D
  have hd := Nat.div_le_self (c.data.regs rk) (c.data.regs rWR)
  have hm := Nat.mod_le (c.data.regs rk) (c.data.regs rWR)
  cases e <;> simp [preL, SafeAll, Safe, exec, RAMBinOp.eval, *] at hfit ⊢
  · exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega), fits_mono hfit (by omega)⟩
  · exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega), fits_mono hfit (by omega), fits_mono hfit (by omega)⟩

theorem tailL_mem (rk : Fin numRegs) (c : RAMCfg numRegs) :
    (execs (tailL rk) c).data.mem = Function.update c.data.mem (c.data.regs rD)
      (c.data.mem (c.data.regs rD) ||| (c.data.regs rT <<< c.data.regs rX)) := by
  simp [tailL, exec, RAMBinOp.eval, Function.update_apply]

theorem tailL_regs (rk : Fin numRegs) (hX : rk ≠ rX) (hT : rk ≠ rT) (c : RAMCfg numRegs)
    (i : Fin numRegs) (hiX : i ≠ rX) (hiT : i ≠ rT) :
    (execs (tailL rk) c).data.regs i =
      if i = rk then c.data.regs rk + c.data.regs rONE else c.data.regs i := by
  simp [tailL, exec, RAMBinOp.eval, Function.update_apply, hX, hT, hiX, hiT]

theorem tailL_safe {w : Nat} (rk : Fin numRegs) (hX : rk ≠ rX) (hT : rk ≠ rT)
    (c : RAMCfg numRegs)
    (h1 : Fits w (c.data.regs rT <<< c.data.regs rX))
    (h2 : Fits w (c.data.mem (c.data.regs rD) ||| (c.data.regs rT <<< c.data.regs rX)))
    (h3 : Fits w (c.data.regs rk + c.data.regs rONE)) :
    SafeAll w (tailL rk) c := by
  simp [tailL, SafeAll, Safe, exec, RAMBinOp.eval, hX, hT]
  exact ⟨h1, h2, h3⟩

theorem new_word {w : Nat} (hw : 0 < w) {m : Nat → Nat} {a : Nat} {acc : List Bool} (b : Bool)
    (h : WordsAt m a (packBits w acc)) (hr : acc.length % w ≠ 0) :
    m (a + acc.length / w) ||| ((if b then 1 else 0) <<< (acc.length % w)) =
      bitsToNat (tailBits w acc ++ [b]) := by
  rw [tail_word hw h hr, bitsToNat_append_single, tailBits_length]

theorem new_word0 {w : Nat} {acc : List Bool} (b : Bool) (hr : acc.length % w = 0) :
    0 ||| ((if b then 1 else 0) <<< (acc.length % w)) = bitsToNat (tailBits w acc ++ [b]) := by
  rw [tailBits_nil hr, hr]
  cases b <;> simp [bitsToNat]

theorem bit_fits {w : Nat} (b : Bool) {r : Nat} (hr : r < w) :
    Fits w ((if b then 1 else 0) <<< r) := by
  unfold Fits
  cases b
  · simp
  · simp only [ite_true, Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by omega) hr

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private theorem putBit_tail_det (rb rk : Fin numRegs) (e a : Bool) (hr : PBRegs rb rk)
    (o tAI : Nat) {gAI : RAMCfg numRegs → RAMCfg numRegs}
    (htail : BlockAt p (o + (preL rb rk e).length + (0 + 2 + 1)) (tailL rk))
    (hlen : (putBit rb rk e o).length = (preL rb rk e).length + (0 + 2 + 1) + (tailL rk).length)
    (htAI : tAI + (tailL rk).length ≤ (if e then 1 else 0) + 11)
    (hAI : DetB (spec := spec) w M p o ((preL rb rk e).length + (0 + 2 + 1))
      (fun c => (∃ acc b, PBPre w rb rk e acc b c) ∧ decide (c.data.regs rk % w = 0) = a) gAI
      (fun c c1 => ∀ acc b, PBPre w rb rk e acc b c →
        c1.data.regs = (execs (preL rb rk e) c).data.regs ∧
        c1.data.mem = if a then Function.update c.data.mem
          (c.data.regs rb + (if e then 1 else 0) + acc.length / w) 0 else c.data.mem) tAI) :
    ∃ g, DetB (spec := spec) w M p o (putBit rb rk e o).length
      (fun c => (∃ acc b, PBPre w rb rk e acc b c) ∧ decide (c.data.regs rk % w = 0) = a) g
      (fun c c' => decide (c.data.regs rk % w = 0) = a →
        ∀ acc b, PBPre w rb rk e acc b c → PBPost w rb rk e acc b c c')
      ((if e then 1 else 0) + 11) := by
  have hk_D := hr.k_D; have hk_X := hr.k_X; have hk_T := hr.k_T
  have hC := det_straight (spec := spec) (w := w) (M := M) (p := p) (tailL rk) _ htail
  have hMemBit : ∀ (c c1 : RAMCfg numRegs) acc b (h : PBPre w rb rk e acc b c),
      decide (c.data.regs rk % w = 0) = a →
      c1.data.regs = (execs (preL rb rk e) c).data.regs →
      c1.data.mem = (if a then Function.update c.data.mem
        (c.data.regs rb + (if e then 1 else 0) + acc.length / w) 0 else c.data.mem) →
      c1.data.mem (c1.data.regs rD) ||| (c1.data.regs rT <<< c1.data.regs rX) =
        bitsToNat (tailBits w acc ++ [b]) ∧
      Function.update c1.data.mem (c1.data.regs rD) (bitsToNat (tailBits w acc ++ [b])) =
        writeWords c.data.mem (c.data.regs rb + if e then 1 else 0) (packBits w (acc ++ [b])) := by
    intro c c1 acc b h hd hR1 hM1
    have hrD : c1.data.regs rD = c.data.regs rb + (if e then 1 else 0) + acc.length / w := by
      rw [hR1, preL_regs rb rk e hr c h.one]; simp [h.len, h.wr]
    have hrX : c1.data.regs rX = acc.length % w := by
      rw [hR1, preL_regs rb rk e hr c h.one]; simp [h.len, h.wr]
    have hrT : c1.data.regs rT = if b then 1 else 0 := by
      rw [hR1, preL_regs rb rk e hr c h.one]; simp [h.bit]
    rw [hrD, hrX, hrT, hM1, writeWords_packBits_snoc h.wpos, writeWords_self h.words]
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte, h.len, decide_eq_false_iff_not] at hd ⊢
      exact ⟨new_word h.wpos b h.words hd, trivial⟩
    · simp only [↓reduceIte, h.len, decide_eq_true_eq] at hd ⊢
      exact ⟨by rw [Function.update_self]; exact new_word0 b hd, Function.update_idem _ _ _⟩
  have hAll := det_seq hAI hC (fun c _ hc hq => by
    obtain ⟨⟨acc, b, h⟩, hd⟩ := hc; obtain ⟨hR1, hM1⟩ := hq acc b h
    have hMB := (hMemBit c _ acc b h hd hR1 hM1).1
    have hrX : (gAI c).data.regs rX = acc.length % w := by
      rw [hR1, preL_regs rb rk e hr c h.one]; simp [h.len, h.wr]
    have hrT : (gAI c).data.regs rT = if b then 1 else 0 := by
      rw [hR1, preL_regs rb rk e hr c h.one]; simp [h.bit]
    have hrK : (gAI c).data.regs rk = acc.length := by
      rw [hR1, preL_regs rb rk e hr c h.one]; simp [hk_X, hk_D, h.len]
    have hr1 : (gAI c).data.regs rONE = 1 := by
      rw [hR1, preL_regs rb rk e hr c h.one]; simp [h.one]
    exact tailL_safe rk hk_X hk_T _ (by rw [hrT, hrX]; exact bit_fits b (Nat.mod_lt _ h.wpos))
      (by rw [hMB]; exact tail_word_lt h.wpos acc b) (by rw [hrK, hr1]; exact fits_mono h.fit (by omega)))
  refine ⟨_, Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq
    (hAll.mono' (fun c h => h) (fun c _ hc hq _ acc b h => ?_) htAI) hlen.symm⟩
  obtain ⟨hR1, hM1⟩ := hq.1 acc b h
  obtain ⟨hMB1, hMB2⟩ := hMemBit c _ acc b h hc.2 hR1 hM1
  refine ⟨?_, ?_, fun i i1 i2 i3 i4 => ?_⟩
  · rw [tailL_regs rk hk_X hk_T _ rk hk_X hk_T, hR1, preL_regs rb rk e hr c h.one]
    simp [hk_X, hk_D, h.len, h.one]
  · rw [tailL_mem, hMB1, hMB2]
  · rw [tailL_regs rk hk_X hk_T _ i i2 i3, hR1, preL_regs rb rk e hr c h.one]
    simp [i1, i2, i4]

theorem putBit_det (rb rk : Fin numRegs) (e : Bool) (hr : PBRegs rb rk) (o : Nat)
    (hb : BlockAt p o (putBit rb rk e o)) :
    ∃ g, DetB (spec := spec) w M p o (putBit rb rk e o).length
      (fun c => ∃ acc b, PBPre w rb rk e acc b c) g
      (fun c c' => ∀ acc b, PBPre w rb rk e acc b c → PBPost w rb rk e acc b c c')
      ((if e then 1 else 0) + 11) := by
  have hb' : BlockAt p o (preL rb rk e ++ (iteC (.eq rX rZ) (o + (preL rb rk e).length)
      (fun _ => []) (fun _ => [.store rD rZ]) ++ tailL rk)) := by
    rw [← putBit_eq]; exact hb
  obtain ⟨hbr, hj, hEb, hTb⟩ := iteC_parts hb'.right.left
  have hilen : (iteC (.eq rX rZ) (o + (preL rb rk e).length) (fun _ => [])
      (fun _ => [.store rD rZ])).length = 0 + 2 + 1 := by simp [iteC]
  have htail := hb'.right.right; rw [hilen, Nat.add_assoc] at htail
  have hlen : (putBit rb rk e o).length = (preL rb rk e).length + (0 + 2 + 1) + (tailL rk).length := by
    rw [putBit_eq]; simp only [List.length_append, hilen]; omega
  have htime : (preL rb rk e).length + (0 + 2 + 1) + (tailL rk).length ≤ (if e then 1 else 0) + 11 := by
    rw [preL_length]; simp only [tailL, List.length_cons, List.length_nil]; split <;> omega
  refine det_param _ (fun c => decide (c.data.regs rk % w = 0))
    (fun a c => (∃ acc b, PBPre w rb rk e acc b c) ∧ decide (c.data.regs rk % w = 0) = a) _
    (fun c hc => ⟨hc, rfl⟩) (fun a => ?_)
  have hA := (det_straight (spec := spec) (w := w) (M := M) (p := p) (preL rb rk e) o hb'.left).mono'
    (Pre' := fun c => (∃ acc b, PBPre w rb rk e acc b c) ∧ decide (c.data.regs rk % w = 0) = a)
    (Q' := fun _ _ => True)
    (fun c ⟨⟨acc, b, h⟩, _⟩ => preL_safe rb rk e hr c h.one (by rw [h.len]; exact fits_mono h.fit (by omega)))
    (fun _ _ _ q => q) le_rfl
  cases a
  · have hI := det_ite_false (spec := spec) (w := w) (M := M) (p := p) (o := o + (preL rb rk e).length)
      (le := 0) (lt := 1) (.eq rX rZ) (Pre := fun c => condHolds c (.eq rX rZ) = false)
      hbr hj (det_straight (spec := spec) (w := w) (M := M) (p := p) [] _ hEb)
      (fun _ _ h => h) (fun _ _ _ => trivial)
    refine putBit_tail_det rb rk e false hr o _ htail hlen (by simp at htime ⊢; omega)
      ((det_seq hA hI (fun c _ ⟨⟨acc, b, h⟩, hd⟩ _ => by
        simp only [h.len, decide_eq_false_iff_not] at hd
        simp [condHolds, preL_regs rb rk e hr c h.one, h.zero, h.len, h.wr, hd])).mono'
        (fun _ h => h) (fun c _ _ _ acc b _ => ⟨rfl, preL_mem rb rk e c⟩) le_rfl)
  · have hI := det_ite_true (spec := spec) (w := w) (M := M) (p := p) (o := o + (preL rb rk e).length)
      (le := 0) (lt := 1) (.eq rX rZ) (Pre := fun c => condHolds c (.eq rX rZ) = true)
      hbr hj (det_straight (spec := spec) (w := w) (M := M) (p := p) [.store rD rZ] _ hTb)
      (fun _ _ h => h) (fun _ _ _ => by simp [SafeAll, Safe])
    refine putBit_tail_det rb rk e true hr o _ htail hlen (by simp at htime ⊢; omega)
      ((det_seq hA hI (fun c _ ⟨⟨acc, b, h⟩, hd⟩ _ => by
        simp only [h.len, decide_eq_true_eq] at hd
        simp [condHolds, preL_regs rb rk e hr c h.one, h.zero, h.len, h.wr, hd])).mono'
        (fun _ h => h) (fun c _ _ _ acc b h => ⟨by simp [goto_data, exec], by
          simp [goto_data, exec, preL_regs rb rk e hr c h.one, preL_mem, h.len, h.wr, h.zero]⟩) le_rfl)

end Computational.Proofs.WordRAM.Native.BitsWrAux
