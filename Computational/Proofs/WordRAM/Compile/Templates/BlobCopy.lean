/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.BitCopy -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4 -- proof-setup: allow-public-import

/-! # Blob-allocating byte-string finishers, generic blocks (lane L1c) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.BlobCopy

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits wordsFor)
open RamLib.Spec (BlockAt)
open Interface (numRegs regHp regFp BlobAt)
open Prims (execs SafeAll Safe exec execs_queries)
open MacroExtDet (DetB)
open MacroWord.Nav (fits_mono)
open Templates.BlobEqW (shift_mask_full shift_mask_full_lt shift_one_lt)
open Templates.BitStream (sb unpackWords_eq_iff_sb testBit_false_of_lt_pow)
open Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3 copyLoop copyLoop_detBT4 fits_two_pow_le seqC monoNC)
open Touched.Basic (InstrsTouchedBelow InstrTouchedBelow)
open RamSymExec.DetBT4 (DetBT4 DetBT4Ex maxFields smallP_of_maxFields_le qfree_of_check detBT4_param_wit detBT4_straight_reflective)

local notation "Cfg" => RAMCfg numRegs
local notation "Instr" => RAMInstr numRegs
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "rg" c:term:max r:term:max : term => `(($c).data.regs $r)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

local macro "bc_ev" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp +decide only [SafeAll, Safe, InstrsTouchedBelow, InstrTouchedBelow, execs, exec,
    _root_.MainSecurity.RAMData.set, _root_.MainSecurity.RAMBinOp.eval,
    Function.update_apply, ite_true, ite_false, true_and, and_true, $ls,*])

section Fl

@[expose] def fl (xs : List (BitVec 8)) : List Bool := xs.flatMap (fun a => true :: BitCodec.encode a)
theorem enc8_length (a : BitVec 8) : (BitCodec.encode a).length = 8 := by simp [BitCodec.encode]
theorem fl_nil : fl [] = [] := rfl
theorem fl_cons (a : BitVec 8) (xs : List (BitVec 8)) : fl (a :: xs) = (true :: BitCodec.encode a) ++ fl xs := by simp [fl]
theorem fl_append (xs ys : List (BitVec 8)) : fl (xs ++ ys) = fl xs ++ fl ys := List.flatMap_append
theorem fl_length (xs : List (BitVec 8)) : (fl xs).length = 9 * xs.length := by
  induction xs with | nil => rfl | cons _ _ ih => simp [fl_cons, ih]; omega
theorem encode_eq_fl (xs : List (BitVec 8)) : BitCodec.encode xs = fl xs ++ [false] := by
  induction xs with | nil => rfl | cons a xs ih => show true :: (BitCodec.encode a ++ BitCodec.encode xs) = _; simp [ih, fl_cons]
theorem fl_take (xs : List (BitVec 8)) (n : Nat) : fl (xs.take n) = (fl xs).take (9 * n) := by
  induction xs generalizing n with
  | nil => simp [fl_nil]
  | cons a xs ih => cases n with | zero => simp [fl_nil] | succ n =>
      rw [List.take_succ_cons, fl_cons, fl_cons, ih,
        show 9 * (n + 1) = (true :: BitCodec.encode a).length + 9 * n by simp; omega, List.take_length_add_append]
theorem fl_drop (xs : List (BitVec 8)) (n : Nat) : fl (xs.drop n) = (fl xs).drop (9 * n) := by
  induction xs generalizing n with
  | nil => simp [fl_nil]
  | cons a xs ih => cases n with | zero => simp | succ n =>
      rw [List.drop_succ_cons, fl_cons, ih,
        show 9 * (n + 1) = (true :: BitCodec.encode a).length + 9 * n by simp; omega, List.drop_length_add_append]

end Fl

@[expose] def setupCode (w : Nat) : List Instr :=
  [.store regHp u3, .const u1 1, .bin .add xD regHp u1, .const xP 0, .store xD xP, .const xW w,
   .bin .sub xMask xW u1, .bin .shiftLeft u2 u1 xMask, .bin .sub xMask u2 u1,
   .bin .add xMask u2 xMask, .const xB 9, .bin .shiftLeft xB u1 xB, .bin .sub xB xB u1]
@[expose] def finCode (dst : Nat) : List Instr :=
  [.load u1 regHp, .const u2 1, .bin .sub u1 u1 u2, .bin .div u1 u1 xW, .const u3 dst,
   .bin .add u3 regFp u3, .store u3 regHp, .bin .add regHp regHp u1, .bin .add regHp regHp u2, .bin .add regHp regHp u2]
@[expose] def tailCode (oL dst : Nat) : List Instr := copyLoop oL ++ finCode dst
@[simp] theorem setupCode_length (w : Nat) : (setupCode w).length = 13 := rfl
@[simp] theorem finCode_length (dst : Nat) : (finCode dst).length = 10 := rfl
@[simp] theorem tailCode_length (oL dst : Nat) : (tailCode oL dst).length = 48 := rfl

theorem wordsFor_eq {w L : Nat} (hw : 0 < w) (hL : 1 ≤ L) : wordsFor w L = (L - 1) / w + 1 := by
  unfold wordsFor; rw [ite_eq_right (by omega), show L + w - 1 = (L - 1) + w * 1 by omega, Nat.add_mul_div_left _ _ hw]

section Blocks

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

local notation "D4" => DetBT4 (spec := spec) w M p
local notation "D4E" => DetBT4Ex (spec := spec) w M p

@[expose] def SegSt (w fp hp L : Nat) (m0 : Nat → Nat) (q0 : Nat) (cont : Nat → Bool) (P : Nat) (c : Cfg) : Prop :=
  c.queries = q0 ∧ rfp c = fp ∧ rhp c = hp ∧ rg c xW = w ∧ rg c xMask = 2 ^ w - 1 ∧
  rg c xB = 511 ∧ rg c xD = hp + 1 ∧ rg c xP = P ∧ (∀ x, x < hp → mm c x = m0 x) ∧
  mm c hp = L ∧ (∀ i, i < P → sb w (mm c) (hp + 1) i = cont i) ∧ mm c (hp + 1 + P / w) < 2 ^ (P % w)
abbrev SetupPre (fp hp L a S E f : Nat) (m0 : Nat → Nat) (q0 : Nat) (c : Cfg) : Prop :=
  c.queries = q0 ∧ rfp c = fp ∧ rhp c = hp ∧ mm c = m0 ∧ rg c u3 = L ∧ rg c xA = a ∧ rg c xS = S ∧ rg c xE = E ∧ rg c xF = f
abbrev SegPre (w fp hp L : Nat) (m0 : Nat → Nat) (q0 : Nat) (cont : Nat → Bool) (P a S E f : Nat) (c : Cfg) : Prop :=
  SegSt w fp hp L m0 q0 cont P c ∧ rg c xA = a ∧ rg c xS = S ∧ rg c xE = E ∧ rg c xF = f
abbrev SegPost (w fp hp L : Nat) (m0 : Nat → Nat) (q0 : Nat) (cont : Nat → Bool) (P a S0 N f : Nat) (c' : Cfg) : Prop :=
  SegSt w fp hp L m0 q0 (fun i => if i < P then cont i else sb w m0 a (S0 + (i - P))) (P + 9 * N) c' ∧ rg c' xF = f
abbrev FinPre (w fp hp L : Nat) (c : Cfg) : Prop := rfp c = fp ∧ rhp c = hp ∧ rg c xW = w ∧ mm c hp = L
abbrev FinOut (w fp hp dst L : Nat) (c c' : Cfg) : Prop :=
  c'.queries = c.queries ∧ rfp c' = fp ∧ rhp c' = hp + 1 + wordsFor w L ∧ mm c' = Function.update (mm c) (fp + dst) hp
abbrev TailOut (w fp hp L hb0 dst : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List Bool) (c' : Cfg) : Prop :=
  c'.queries = q0 ∧ rfp c' = fp ∧ rhp c' = hp + 1 + wordsFor w L ∧
  (∀ x, x < hp → x ≠ fp + dst → mm c' x = m0 x) ∧ mm c' (fp + dst) = hp ∧ BlobAt w (mm c') hb0 (hp + 1 + wordsFor w L) hp bs

theorem setupCore_detBT4 (o B : Nat) (hb : BlockAt p o (setupCode w)) (fp hp L : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (cont : Nat → Bool) (hw : 16 ≤ w) (hfh : Fits w (hp + 1)) (hB : hp + 1 < B) :
    D4 o (setupCode w) (maxFields (setupCode w))
      (fun c => c.queries = q0 ∧ rfp c = fp ∧ rhp c = hp ∧ mm c = m0 ∧ rg c u3 = L) (execs (setupCode w))
      (fun c c' => SegSt w fp hp L m0 q0 cont 0 c' ∧ rg c' u1 = 1 ∧ ∀ r ∈ [xA, xS, xE, xF], rg c' r = rg c r) 13 (fun _ => B) := by
  have hw1 : 1 ≤ w := by omega
  have hwf : Fits w w := Nat.lt_two_pow_self
  refine detBT4_straight_reflective (setupCode w) o (maxFields (setupCode w)) hb rfl le_rfl
    (fun _ ⟨_, _, hH, _⟩ => by
      bc_ev [setupCode, hH]
      exact ⟨fits_two_pow_le hw (by decide), hfh, fits_two_pow_le hw (by decide), hwf,
        fits_mono hwf (Nat.sub_le _ _), shift_one_lt (by omega), fits_mono (shift_one_lt (by omega)) (Nat.sub_le _ _),
        shift_mask_full_lt hw1, fits_two_pow_le hw (by decide), fits_two_pow_le hw (by decide), fits_two_pow_le hw (by decide)⟩)
    (fun _ ⟨_, _, hH, _⟩ => by bc_ev [setupCode, hH]; exact ⟨by omega, hB⟩)
    (fun c _ ⟨hq, hF, hH, hm, h3⟩ => by
      bc_ev [SegSt, setupCode, hq, hF, hH, hm, h3]
      exact ⟨⟨shift_mask_full hw1, fun x hx => by simp [show x ≠ hp + 1 by omega, show x ≠ hp by omega],
        by simp, fun _ hi => by omega, by simp⟩,
        fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> simp +decide⟩)

theorem setup_detBT4 (o B : Nat) (hb : BlockAt p o (setupCode w)) (fp hp L a S E f : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (cont : Nat → Bool) (hw : 16 ≤ w) (hfh : Fits w (hp + 1)) (hB : hp + 1 < B) :
    D4 o (setupCode w) (maxFields (setupCode w)) (SetupPre fp hp L a S E f m0 q0) (execs (setupCode w))
      (fun _ => SegPre w fp hp L m0 q0 cont 0 a S E f) 13 (fun _ => B) :=
  (setupCore_detBT4 o B hb fp hp L m0 q0 cont hw hfh hB).mono' (fun _ ⟨hq, hF, hH, hm, h3, _⟩ => ⟨hq, hF, hH, hm, h3⟩)
    (fun _ _ ⟨_, _, _, _, _, hA, hS, hE, hFf⟩ ⟨hSeg, _, hK⟩ =>
      ⟨hSeg, (hK xA (by simp)).trans hA, (hK xS (by simp)).trans hS, (hK xE (by simp)).trans hE, (hK xF (by simp)).trans hFf⟩) le_rfl

theorem setup_det (o : Nat) (hb : BlockAt p o (setupCode w)) (fp hp L a S E f : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (cont : Nat → Bool) (hw : 16 ≤ w) (hfh : Fits w (hp + 1)) :
    DetB (spec := spec) w M p o 13 (SetupPre fp hp L a S E f m0 q0) (execs (setupCode w))
      (fun _ => SegPre w fp hp L m0 q0 cont 0 a S E f) 13 :=
  (setup_detBT4 o (hp + 2) hb fp hp L a S E f m0 q0 cont hw hfh (by omega)).toDetB

theorem fin_detBT4 (o dst B : Nat) (hb : BlockAt p o (finCode dst)) (fp hp L : Nat) (hw : 16 ≤ w)
    (hL : 1 ≤ L) (hfL : Fits w L) (hfd : Fits w (fp + dst)) (hfh : Fits w (hp + (L - 1) / w + 1 + 1))
    (hB1 : fp + dst < B) (hB2 : hp < B) :
    D4 o (finCode dst) (maxFields (finCode dst)) (FinPre w fp hp L) (execs (finCode dst)) (FinOut w fp hp dst L) 10 (fun _ => B) :=
  detBT4_straight_reflective (finCode dst) o (maxFields (finCode dst)) hb rfl le_rfl
    (fun _ ⟨hF, hH, hW, hm⟩ => by
      bc_ev [finCode, hF, hH, hW, hm]
      exact ⟨fits_two_pow_le hw (by decide), fits_mono hfL (Nat.sub_le _ _),
        fits_mono hfL (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)), fits_mono hfd (by omega), hfd,
        fits_mono hfh (by omega), fits_mono hfh (by omega), hfh⟩)
    (fun _ ⟨hF, hH, _, _⟩ => by bc_ev [finCode, hF, hH]; exact ⟨hB2, hB1⟩)
    (fun c _ ⟨hF, hH, hW, hm⟩ => by
      bc_ev [FinOut, finCode, hF, hH, hW, hm, execs_queries]; rw [wordsFor_eq (by omega) hL]; omega)

theorem fin_det (o dst : Nat) (hb : BlockAt p o (finCode dst)) (fp hp L : Nat) (hw : 16 ≤ w)
    (hL : 1 ≤ L) (hfL : Fits w L) (hfd : Fits w (fp + dst)) (hfh : Fits w (hp + (L - 1) / w + 1 + 1)) :
    DetB (spec := spec) w M p o 10 (FinPre w fp hp L) (execs (finCode dst)) (FinOut w fp hp dst L) 10 :=
  (fin_detBT4 o dst (max (fp + dst) hp + 1) hb fp hp L hw hL hfL hfd hfh (by omega) (by omega)).toDetB

theorem fin_to_tailOut {fp hp L hb0 dst : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs : List Bool}
    {cont : Nat → Bool} {c1 c2 : Cfg} (hw : 0 < w) (hL : bs.length = L) (hL1 : 1 ≤ L)
    (hcont : ∀ i, i < L - 1 → cont i = bs.getD i false) (hlast : bs.getD (L - 1) false = false)
    (hdst : fp + dst < hb0) (hhb : hb0 ≤ hp) (hSeg : SegSt w fp hp L m0 q0 cont (L - 1) c1)
    (hFin : FinOut w fp hp dst L c1 c2) : TailOut w fp hp L hb0 dst m0 q0 bs c2 := by
  obtain ⟨hq1, _, _, _, _, _, _, _, hlow1, hhd1, hbits1, hinv1⟩ := hSeg; obtain ⟨hq2, hF2, hH2, hm2⟩ := hFin
  refine ⟨hq2.trans hq1, hF2, hH2, fun x hx hx' => by rw [hm2, Function.update_of_ne hx', hlow1 x hx],
    by rw [hm2, Function.update_self], ⟨by rw [hm2, Function.update_of_ne (by omega), hhd1, hL], hhb, by rw [hL], ?_⟩⟩
  rw [unpackWords_eq_iff_sb hw]; intro i hi
  have hsbe : sb w (mm c2) (hp + 1) i = sb w (mm c1) (hp + 1) i := by
    unfold sb; have := Nat.zero_le (i / w); rw [hm2, Function.update_of_ne (by omega)]
  rw [hsbe, show bs[i] = bs.getD i false by simp [List.getD, List.getElem?_eq_getElem hi]]
  by_cases hiL : i < L - 1
  · exact (hbits1 i hiL).trans (hcont i hiL)
  · rw [show i = L - 1 by omega, hlast]; exact testBit_false_of_lt_pow hinv1 le_rfl

theorem seg_loop_detBT4 (oL B : Nat) (hb : BlockAt p oL (copyLoop oL)) (fp hp L : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (cont : Nat → Bool) (P a S0 N f : Nat) (hw : 16 ≤ w)
    (hfS0 : Fits w (S0 + 9 * N)) (hfa : Fits w (a + (S0 + 9 * N) / w + 1)) (hfP0 : Fits w (P + 9 * N))
    (hfd : Fits w (hp + 1 + (P + 9 * N) / w + 1)) (hsrc : ∀ i, i < S0 + 9 * N → a + i / w < hp)
    (hB : hp + 1 + (P + 9 * N) / w + 1 < B) :
    D4E oL (copyLoop oL) (maxFields (copyLoop oL)) (SegPre w fp hp L m0 q0 cont P a S0 (S0 + 9 * N) f)
      (fun _ => SegPost w fp hp L m0 q0 cont P a S0 N f) (N * 38 + 1) (fun _ => B) :=
  detBT4_param_wit hb (smallP_of_maxFields_le le_rfl) (qfree_of_check rfl) (fun c => (mm c, c.data.regs)) fun ⟨m1, rs1⟩ _ =>
    (copyLoop_detBT4 (spec := spec) (M := M) oL (maxFields (copyLoop oL)) B hb a (hp + 1) S0 P N m1 rs1 q0 hw
      hfS0 hfa hfP0 hfd (fun i hi => Nat.lt_succ_of_lt (hsrc i hi))
      (fun t ht => by have := Nat.div_le_div_right (c := w) (show P + t ≤ P + 9 * N by omega); omega) le_rfl).mono
      (fun _ ⟨⟨⟨hq, _, _, hW, hM, hB', hD, hP, _, _, _, hinv⟩, hA, hS, hE, _⟩, heqc⟩ => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heqc
        exact ⟨le_rfl, hq, hW, hM, hA, hD, hE, hB', by simp [hS], by simp [hP],
          fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ ht => by omega, by simpa using hinv⟩)
      (fun _ _ _ ⟨⟨⟨_, hF, hH, _, _, _, _, _, hlow, hhd, hbits, _⟩, _, _, _, hFf⟩, heqc⟩
          ⟨_, hq', hW', hM', _, hD', _, hB', _, hP', hrs', hlow', hpre', hcopy', hinv'⟩ => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heqc
        refine ⟨⟨hq', (hrs' regFp (by decide) (by decide) (by decide)).trans hF,
          (hrs' regHp (by decide) (by decide) (by decide)).trans hH, hW', hM', hB', hD', by simpa using hP',
          fun x hx => (hlow' x (by omega)).trans (hlow x hx), (hlow' hp (by omega)).trans hhd, fun i hi => by
            dsimp only; split_ifs with hiP
            · exact (hpre' i hiP).trans (hbits i hiP)
            · obtain ⟨t, rfl⟩ : ∃ t, i = P + t := ⟨i - P, by omega⟩
              rw [hcopy' t (by omega), Nat.add_sub_cancel_left]; dsimp only; unfold sb; rw [hlow _ (hsrc _ (by omega))],
          by simpa using hinv'⟩, (hrs' xF (by decide) (by decide) (by decide)).trans hFf⟩)
      le_rfl (fun _ _ _ => le_rfl) le_rfl

theorem seg_loop (oL : Nat) (hb : BlockAt p oL (copyLoop oL)) (fp hp L : Nat) (m0 : Nat → Nat)
    (q0 : Nat) (cont : Nat → Bool) (P a S0 N f : Nat) (hw : 16 ≤ w) (hfS0 : Fits w (S0 + 9 * N))
    (hfa : Fits w (a + (S0 + 9 * N) / w + 1)) (hfP0 : Fits w (P + 9 * N)) (hfd : Fits w (hp + 1 + (P + 9 * N) / w + 1))
    (hsrc : ∀ i, i < S0 + 9 * N → a + i / w < hp) :
    ∃ g, DetB (spec := spec) w M p oL 38 (SegPre w fp hp L m0 q0 cont P a S0 (S0 + 9 * N) f) g
      (fun _ => SegPost w fp hp L m0 q0 cont P a S0 N f) (N * 38 + 1) :=
  (seg_loop_detBT4 oL (hp + 1 + (P + 9 * N) / w + 2) hb fp hp L m0 q0 cont P a S0 N f hw hfS0 hfa hfP0 hfd hsrc (by omega)).toDetB

theorem tail_detBT4 (oL dst B : Nat) (hb : BlockAt p oL (tailCode oL dst)) (fp hp L hb0 : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (cont : Nat → Bool) (P a S N f : Nat) (bs : List Bool) (hw : 16 ≤ w)
    (hL : bs.length = L) (hPN : P + 9 * N + 1 = L) (hcont : ∀ i, i < P → cont i = bs.getD i false)
    (hsb : ∀ t, t < 9 * N → sb w m0 a (S + t) = bs.getD (P + t) false) (hlast : bs.getD (L - 1) false = false)
    (hdst : fp + dst < hb0) (hhb : hb0 ≤ hp) (hfS : Fits w (S + 9 * N)) (hfa : Fits w (a + (S + 9 * N) / w + 1))
    (hfL : Fits w L) (hfh : Fits w (hp + (L - 1) / w + 1 + 1)) (hfdst : Fits w (fp + dst))
    (hsrc : ∀ i, i < S + 9 * N → a + i / w < hp) (hB : hp + 1 + (P + 9 * N) / w + 1 < B) :
    D4E oL (tailCode oL dst) (maxFields (tailCode oL dst)) (SegPre w fp hp L m0 q0 cont P a S (S + 9 * N) f)
      (fun _ => TailOut w fp hp L hb0 dst m0 q0 bs) (N * 38 + 1 + 10) (fun _ => B) := by
  have hz := Nat.zero_le ((P + 9 * N) / w); have hb' : BlockAt p oL (copyLoop oL ++ finCode dst) := hb
  have h1 := monoNC (N' := maxFields (tailCode oL dst)) (seg_loop_detBT4 (spec := spec) (M := M) oL B hb'.left fp hp L m0 q0 cont P a S N f hw hfS hfa
    (fits_mono hfL (by omega)) (fits_mono hfh (by rw [show P + 9 * N = L - 1 by omega]; omega)) hsrc hB) (by simp [tailCode])
  have h2 := (fin_detBT4 (spec := spec) (M := M) (oL + 38) dst B hb'.right fp hp L hw (by omega)
    hfL hfdst hfh (by omega) (by omega)).mono_N (N' := maxFields (tailCode oL dst)) (by simp [tailCode])
  refine (seqC h1 (h2.mono' (Pre' := SegPost w fp hp L m0 q0 cont P a S N f)
      (Q' := fun _ => TailOut w fp hp L hb0 dst m0 q0 bs)
      (fun _ ⟨⟨_, hF1, hH1, hW1, _, _, _, _, _, hhd1, _, _⟩, _⟩ => ⟨hF1, hH1, hW1, hhd1⟩)
      (fun _ _ ⟨hSeg, _⟩ hFin => fin_to_tailOut (cont := fun i => if i < P then cont i else sb w m0 a (S + (i - P)))
        (by omega) hL (by omega) (fun i hi => by
          by_cases hi2 : i < P
          · simp only [hi2, ↓reduceIte]; exact hcont i hi2
          · simp only [hi2, ↓reduceIte]; obtain ⟨t, rfl⟩ : ∃ t, i = P + t := ⟨i - P, by omega⟩; rw [Nat.add_sub_cancel_left, hsb t (by omega)])
        hlast hdst hhb (by rwa [show P + 9 * N = L - 1 by omega] at hSeg) hFin) le_rfl).toEx (by simp) le_rfl).eq_blk rfl

theorem tail_det (oL dst : Nat) (hb : BlockAt p oL (tailCode oL dst)) (fp hp L hb0 : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (cont : Nat → Bool) (P a S N f : Nat) (bs : List Bool) (hw : 16 ≤ w)
    (hL : bs.length = L) (hPN : P + 9 * N + 1 = L) (hcont : ∀ i, i < P → cont i = bs.getD i false)
    (hsb : ∀ t, t < 9 * N → sb w m0 a (S + t) = bs.getD (P + t) false) (hlast : bs.getD (L - 1) false = false)
    (hdst : fp + dst < hb0) (hhb : hb0 ≤ hp) (hfS : Fits w (S + 9 * N)) (hfa : Fits w (a + (S + 9 * N) / w + 1))
    (hfL : Fits w L) (hfh : Fits w (hp + (L - 1) / w + 1 + 1)) (hfdst : Fits w (fp + dst))
    (hsrc : ∀ i, i < S + 9 * N → a + i / w < hp) :
    ∃ g, DetB (spec := spec) w M p oL 48 (SegPre w fp hp L m0 q0 cont P a S (S + 9 * N) f) g
      (fun _ => TailOut w fp hp L hb0 dst m0 q0 bs) (N * 38 + 1 + 10) :=
  (tail_detBT4 oL dst (hp + 1 + (P + 9 * N) / w + 2) hb fp hp L hb0 m0 q0 cont P a S N f bs hw hL hPN hcont hsb hlast
    hdst hhb hfS hfa hfL hfh hfdst hsrc (by omega)).toDetB

end Blocks
end Computational.Proofs.WordRAM.Compile.Templates.BlobCopy
