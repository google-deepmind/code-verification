/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.BitCopy -- proof-setup: allow-public-import

/-!
# Blob-allocating byte-string finishers, generic blocks (lane L1c)

Untrusted. Generic pieces of the macro-free byte-string finishers (`cat`, `cons`, `take`,
`drop`, `takeK`): a fresh blob is allocated at `hp`, filled by `BitCopy.copyLoop` passes, closed by
the terminator `false` (the stream invariant leaves the next bit `0`), and `hp` is bumped by
`1 + wordsFor w L`.

* `setupCode w` (13 instructions): header `mem[hp] := L`, `mem[hp+1] := 0`, `xD := hp + 1`,
  `xP := 0`, constants `xW = w`, `xMask = 2^w - 1`, `xB = 511` (built from small constants);
* `finCode dst` (10 instructions): `mem[fp + dst] := hp`, `hp += 2 + (L - 1) / w`;
* `SegSt`: the fill state; `seg_loop` (one `copyLoop` pass) and `tail_det` (`copyLoop ++ finCode`);
* `fl`: the field stream of a byte list (`encode xs = fl xs ++ [false]`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.BlobCopy

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords)
open _root_.ReductionDsl (Sig Ty)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_loop det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (det_param)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (shift_mask_full shift_mask_full_lt
  shift_one_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb unpackWords_eq_iff_sb
  testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2
  u3 u4 u5 copyLoop CopyInv copyLoop_det fits_two_pow_le)

/-! ## 1. Field streams of byte lists -/

section Fl

/-- The field stream of a byte list: each byte contributes `true` and its 8 LSB-first bits. -/
@[expose] def fl (xs : List (BitVec 8)) : List Bool :=
  xs.flatMap (fun a => true :: BitCodec.encode a)

theorem enc8_length (a : BitVec 8) : (BitCodec.encode a).length = 8 := by
  simp [BitCodec.encode]

theorem fl_nil : fl [] = [] := rfl

theorem fl_cons (a : BitVec 8) (xs : List (BitVec 8)) :
    fl (a :: xs) = (true :: BitCodec.encode a) ++ fl xs := by
  simp [fl]

theorem fl_length (xs : List (BitVec 8)) : (fl xs).length = 9 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [fl_cons, List.length_append, List.length_cons, enc8_length, ih, List.length_cons]
    omega

theorem encode_eq_fl (xs : List (BitVec 8)) : BitCodec.encode xs = fl xs ++ [false] := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    show true :: (BitCodec.encode a ++ BitCodec.encode xs) = _
    rw [ih, fl_cons]; simp

theorem fl_append (xs ys : List (BitVec 8)) : fl (xs ++ ys) = fl xs ++ fl ys :=
  List.flatMap_append

theorem fl_take (xs : List (BitVec 8)) (n : Nat) : fl (xs.take n) = (fl xs).take (9 * n) := by
  induction xs generalizing n with
  | nil => simp [fl_nil]
  | cons a xs ih =>
    cases n with
    | zero => simp [fl_nil]
    | succ n =>
      rw [List.take_succ_cons, fl_cons, fl_cons, ih]
      have h9 : (true :: BitCodec.encode a).length = 9 := by
        rw [List.length_cons, enc8_length]
      rw [show 9 * (n + 1) = (true :: BitCodec.encode a).length + 9 * n by rw [h9]; ring,
        List.take_length_add_append]

theorem fl_drop (xs : List (BitVec 8)) (n : Nat) : fl (xs.drop n) = (fl xs).drop (9 * n) := by
  induction xs generalizing n with
  | nil => simp [fl_nil]
  | cons a xs ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [List.drop_succ_cons, fl_cons, ih]
      have h9 : (true :: BitCodec.encode a).length = 9 := by
        rw [List.length_cons, enc8_length]
      rw [show 9 * (n + 1) = (true :: BitCodec.encode a).length + 9 * n by rw [h9]; ring,
        List.drop_length_add_append]

end Fl

/-! ## 2. Code -/

/-- Allocation setup (13 instructions; `u3` holds the result bit length `L`). -/
@[expose] def setupCode (w : Nat) : List (RAMInstr numRegs) :=
  [.store regHp u3,
   .const u1 1,
   .bin .add xD regHp u1,
   .const xP 0,
   .store xD xP,
   .const xW w,
   .bin .sub xMask xW u1,
   .bin .shiftLeft u2 u1 xMask,
   .bin .sub xMask u2 u1,
   .bin .add xMask u2 xMask,
   .const xB 9,
   .bin .shiftLeft xB u1 xB,
   .bin .sub xB xB u1]

/-- Result store and heap bump (10 instructions): `mem[fp + dst] := hp`,
`hp := hp + (L - 1) / w + 2` (`= hp + 1 + wordsFor w L` for `1 ≤ L`). -/
@[expose] def finCode (dst : Nat) : List (RAMInstr numRegs) :=
  [.load u1 regHp,
   .const u2 1,
   .bin .sub u1 u1 u2,
   .bin .div u1 u1 xW,
   .const u3 dst,
   .bin .add u3 regFp u3,
   .store u3 regHp,
   .bin .add regHp regHp u1,
   .bin .add regHp regHp u2,
   .bin .add regHp regHp u2]

/-- Loop pass then result store (48 instructions). -/
@[expose] def tailCode (oL dst : Nat) : List (RAMInstr numRegs) := copyLoop oL ++ finCode dst

@[simp] theorem setupCode_length (w : Nat) : (setupCode w).length = 13 := rfl
@[simp] theorem finCode_length (dst : Nat) : (finCode dst).length = 10 := rfl
@[simp] theorem tailCode_length (oL dst : Nat) : (tailCode oL dst).length = 48 := rfl

theorem wordsFor_eq {w L : Nat} (hw : 0 < w) (hL : 1 ≤ L) : wordsFor w L = (L - 1) / w + 1 := by
  unfold wordsFor
  rw [ite_eq_right (by omega), show L + w - 1 = (L - 1) + w * 1 by omega, Nat.add_mul_div_left _ _ hw]

/-! ## 3. Blocks -/

section Blocks

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-- Fill state of a fresh blob at `hp` (data from `hp + 1`), `P` bits written so far. -/
@[expose] def SegSt (w fp hp L : Nat) (m0 : Nat → Nat) (q0 : Nat) (cont : Nat → Bool) (P : Nat)
    (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xW = w ∧
  c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 511 ∧ c.data.regs xD = hp + 1 ∧
  c.data.regs xP = P ∧ (∀ x, x < hp → c.data.mem x = m0 x) ∧ c.data.mem hp = L ∧
  (∀ i, i < P → sb w c.data.mem (hp + 1) i = cont i) ∧
  c.data.mem (hp + 1 + P / w) < 2 ^ (P % w)

set_option linter.unusedSimpArgs false in
theorem setup_det (o : Nat) (hb : BlockAt p o (setupCode w)) (fp hp L a S E f : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (cont : Nat → Bool) (hw : 16 ≤ w) (hfh : Fits w (hp + 1)) :
    DetB (spec := spec) w M p o 13
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem = m0 ∧ c.data.regs u3 = L ∧ c.data.regs xA = a ∧ c.data.regs xS = S ∧
        c.data.regs xE = E ∧ c.data.regs xF = f)
      (execs (setupCode w))
      (fun _ c' => SegSt w fp hp L m0 q0 cont 0 c' ∧ c'.data.regs xA = a ∧
        c'.data.regs xS = S ∧ c'.data.regs xE = E ∧ c'.data.regs xF = f)
      13 := by
  have hw1 : 1 ≤ w := by omega
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (setupCode w) o hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨_, _, hH, _, _, _, _, _, _⟩ := hc
    simp +decide only [setupCode, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
      set_regs, set_mem, Function.update_apply, ite_true, ite_false, hH, true_and, and_true]
    have hwfit : Fits w w := Nat.lt_two_pow_self
    exact ⟨fits_two_pow_le hw (by norm_num), hfh, fits_two_pow_le hw (by norm_num), hwfit,
      fits_mono hwfit (Nat.sub_le _ _), shift_one_lt (by omega),
      fits_mono (shift_one_lt (by omega)) (Nat.sub_le _ _), shift_mask_full_lt hw1,
      fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by decide),
      fits_two_pow_le hw (by decide)⟩
  · obtain ⟨hq, hF, hH, hm, h3, hA, hS, hE, hFf⟩ := hc
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    all_goals simp +decide only [setupCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
      set_mem, Function.update_apply, ite_true, ite_false, hH, hF, hm, h3, hA, hS, hE, hFf,
      execs_queries, hq]
    · exact shift_mask_full hw1
    · intro x hx
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · simp
    · intro i hi; omega
    · simp

set_option linter.unusedSimpArgs false in
theorem fin_det (o dst : Nat) (hb : BlockAt p o (finCode dst)) (fp hp L : Nat)
    (hw : 16 ≤ w) (hL : 1 ≤ L) (hfL : Fits w L) (hfd : Fits w (fp + dst))
    (hfh : Fits w (hp + (L - 1) / w + 1 + 1)) :
    DetB (spec := spec) w M p o 10
      (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xW = w ∧
        c.data.mem hp = L)
      (execs (finCode dst))
      (fun c c' => c'.queries = c.queries ∧ c'.data.regs regFp = fp ∧
        c'.data.regs regHp = hp + 1 + wordsFor w L ∧
        c'.data.mem = Function.update c.data.mem (fp + dst) hp)
      10 := by
  have hw0 : 0 < w := by omega
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (finCode dst) o hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨hF, hH, hW, hmL⟩ := hc
    simp +decide only [finCode, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
      set_regs, set_mem, Function.update_apply, ite_true, ite_false, hH, hF, hW, hmL,
      true_and, and_true]
    exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfL (Nat.sub_le _ _),
      fits_mono hfL (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)),
      fits_mono hfd (by omega), hfd, fits_mono hfh (by omega), fits_mono hfh (by omega),
      hfh⟩
  · obtain ⟨hF, hH, hW, hmL⟩ := hc
    refine ⟨by simp [execs_queries], ?_, ?_, ?_⟩
    · simp +decide only [finCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
        Function.update_apply, ite_true, ite_false, hF]
    · simp +decide only [finCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
        Function.update_apply, ite_true, ite_false, hH, hW, hmL]
      rw [wordsFor_eq hw0 hL]; omega
    · simp +decide only [finCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
        Function.update_apply, ite_true, ite_false, hH, hF, hW]

/-- One `copyLoop` pass on the fill state: appends `N` fields of the stream at `(a, S0)`. -/
theorem seg_loop (oL : Nat) (hb : BlockAt p oL (copyLoop oL)) (fp hp L : Nat) (m0 : Nat → Nat)
    (q0 : Nat) (cont : Nat → Bool) (P a S0 N f : Nat) (hw : 16 ≤ w)
    (hfS0 : Fits w (S0 + 9 * N)) (hfa : Fits w (a + (S0 + 9 * N) / w + 1))
    (hfP0 : Fits w (P + 9 * N)) (hfd : Fits w (hp + 1 + (P + 9 * N) / w + 1))
    (hsrc : ∀ i, i < S0 + 9 * N → a + i / w < hp) :
    ∃ g, DetB (spec := spec) w M p oL 38
      (fun c => SegSt w fp hp L m0 q0 cont P c ∧ c.data.regs xA = a ∧ c.data.regs xS = S0 ∧
        c.data.regs xE = S0 + 9 * N ∧ c.data.regs xF = f)
      g (fun _ c' => SegSt w fp hp L m0 q0
          (fun i => if i < P then cont i else sb w m0 a (S0 + (i - P))) (P + 9 * N) c' ∧
          c'.data.regs xF = f) (N * 38 + 1) := by
  refine det_param _ (fun c => (c.data.mem, c.data.regs))
    (fun ms c => (SegSt w fp hp L m0 q0 cont P c ∧ c.data.regs xA = a ∧ c.data.regs xS = S0 ∧
        c.data.regs xE = S0 + 9 * N ∧ c.data.regs xF = f) ∧ c.data.mem = ms.1 ∧
        c.data.regs = ms.2)
    _ (fun c hc => ⟨hc, rfl, rfl⟩) (fun ⟨m, rs⟩ => ?_)
  obtain ⟨g, hg⟩ := copyLoop_det (spec := spec) (M := M) oL hb a (hp + 1) S0 P N m rs q0 hw
    hfS0 hfa hfP0 hfd (fun i hi => Nat.lt_succ_of_lt (hsrc i hi))
  refine ⟨g, hg.mono' (fun c hc => ?_) (fun c _ hc hpost hcm => ?_) le_rfl⟩
  · obtain ⟨⟨⟨hq, hF, hH, hW, hM, hB, hD, hP, hlow, hhd, hbits, hinv⟩, hA, hS, hE, hFf⟩, hm,
      hr⟩ := hc
    refine ⟨le_rfl, hq, hW, hM, hA, hD, hE, hB, by rw [hS]; simp, by rw [hP]; simp,
      fun i _ _ _ => by rw [hr], fun x _ => by rw [hm], fun i _ => by rw [hm],
      fun t ht => by omega, ?_⟩
    simpa using hinv
  · obtain ⟨⟨⟨hq, hF, hH, hW, hM, hB, hD, hP, hlow, hhd, hbits, hinv⟩, hA, hS, hE, hFf⟩, hm,
      hr⟩ := hc
    simp only [Prod.mk.injEq] at hcm
    obtain ⟨hcm1, hcm2⟩ := hcm
    obtain ⟨_, hq', hW', hM', hA', hD', hE', hB', hS', hP', hrs', hlow', hpre', hcopy', hinv'⟩ :=
      hpost
    have hkeep : ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xP →
        (g c).data.regs i = c.data.regs i := fun i hi h1 h2 => by rw [hrs' i hi h1 h2, hr]
    refine ⟨⟨hq', by rw [hkeep regFp (by decide) (by decide) (by decide)]; exact hF,
      by rw [hkeep regHp (by decide) (by decide) (by decide)]; exact hH, hW', hM', hB', hD',
      by rw [hP']; simp, fun x hx => ?_, ?_, fun i hi => ?_, by simpa using hinv'⟩,
      by rw [hkeep xF (by decide) (by decide) (by decide)]; exact hFf⟩
    · rw [hlow' x (by omega), ← hcm1]; exact hlow x hx
    · rw [hlow' hp (by omega), ← hcm1]; exact hhd
    · beta_reduce
      by_cases hiP : i < P
      · rw [ite_eq_left hiP, hpre' i hiP, ← hcm1]; exact hbits i hiP
      · rw [ite_eq_right hiP]
        obtain ⟨t, rfl⟩ : ∃ t, i = P + t := ⟨i - P, by omega⟩
        rw [hcopy' t (by simp at hi ⊢; omega), Nat.add_sub_cancel_left]
        unfold sb
        rw [← hcm1, hlow (a + (S0 + t) / w) (hsrc _ (by omega))]

/-- Loop pass then result store: closes the fresh blob as `bs` (the last bit `false` comes from
the writer invariant). -/
theorem tail_det (oL dst : Nat) (hb : BlockAt p oL (tailCode oL dst)) (fp hp L hb0 : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (cont : Nat → Bool) (P a S N f : Nat) (bs : List Bool)
    (hw : 16 ≤ w) (hL : bs.length = L) (hPN : P + 9 * N + 1 = L)
    (hcont : ∀ i, i < P → cont i = bs.getD i false)
    (hsb : ∀ t, t < 9 * N → sb w m0 a (S + t) = bs.getD (P + t) false)
    (hlast : bs.getD (L - 1) false = false)
    (hdst : fp + dst < hb0) (hhb : hb0 ≤ hp)
    (hfS : Fits w (S + 9 * N)) (hfa : Fits w (a + (S + 9 * N) / w + 1)) (hfL : Fits w L)
    (hfh : Fits w (hp + (L - 1) / w + 1 + 1)) (hfdst : Fits w (fp + dst))
    (hsrc : ∀ i, i < S + 9 * N → a + i / w < hp) :
    ∃ g, DetB (spec := spec) w M p oL 48
      (fun c => SegSt w fp hp L m0 q0 cont P c ∧ c.data.regs xA = a ∧ c.data.regs xS = S ∧
        c.data.regs xE = S + 9 * N ∧ c.data.regs xF = f)
      g (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧
          c'.data.regs regHp = hp + 1 + wordsFor w L ∧
          (∀ x, x < hp → x ≠ fp + dst → c'.data.mem x = m0 x) ∧ c'.data.mem (fp + dst) = hp ∧
          BlobAt w c'.data.mem hb0 (hp + 1 + wordsFor w L) hp bs)
      (N * 38 + 1 + 10) := by
  have hw0 : 0 < w := by omega
  have hb' : BlockAt p oL (copyLoop oL ++ finCode dst) := hb
  obtain ⟨g1, hg1⟩ := seg_loop (spec := spec) (M := M) oL hb'.left fp hp L m0 q0 cont P a S N f
    hw hfS hfa (fits_mono hfL (by omega))
    (fits_mono hfh (by rw [show P + 9 * N = L - 1 by omega]; omega)) hsrc
  have hF := fin_det (spec := spec) (M := M) (oL + 38) dst hb'.right fp hp L hw (by omega) hfL
    hfdst hfh
  refine ⟨_, (det_seq hg1 hF (fun c _ _ hq => ?_)).mono' (fun c h => h)
    (fun c _ _ hq => ?_) le_rfl⟩
  · obtain ⟨⟨_, hF', hH', hW', _, _, _, _, _, hhd, _, _⟩, _⟩ := hq
    exact ⟨hF', hH', hW', hhd⟩
  · obtain ⟨⟨⟨hq1, _, _, _, _, _, _, hP1, hlow1, hhd1, hbits1, hinv1⟩, _⟩, hq2, hF2, hH2, hm2⟩ :=
      hq
    have hne : ∀ x, hp ≤ x → x ≠ fp + dst := fun x hx => by omega
    refine ⟨by rw [hq2, hq1], hF2, hH2, fun x hx hx' => ?_, ?_, ?_⟩
    · rw [hm2, Function.update_of_ne hx', hlow1 x hx]
    · rw [hm2, Function.update_self]
    · refine ⟨?_, le_rfl.trans' hhb |>.trans' le_rfl, by rw [hL], ?_⟩
      · rw [hm2, Function.update_of_ne (hne hp le_rfl), hhd1, hL]
      · rw [unpackWords_eq_iff_sb hw0]
        intro i hi
        have hsbe : sb w (Function.update (g1 c).data.mem (fp + dst) hp)
            (hp + 1) i = sb w (g1 c).data.mem (hp + 1) i := by
          unfold sb; rw [Function.update_of_ne (hne _ (Nat.le_add_right_of_le (Nat.le_succ hp)))]
        have hgd : bs[i] = bs.getD i false := by
          simp [List.getD, List.getElem?_eq_getElem hi]
        rw [hm2, hsbe, hgd]
        by_cases hiP : i < P + 9 * N
        · rw [hbits1 i hiP]; beta_reduce
          by_cases hi2 : i < P
          · rw [ite_eq_left hi2, hcont i hi2]
          · rw [ite_eq_right hi2]
            obtain ⟨t, rfl⟩ : ∃ t, i = P + t := ⟨i - P, by omega⟩
            rw [Nat.add_sub_cancel_left, hsb t (by omega)]
        · have hiL : i = P + 9 * N := by omega
          subst hiL
          rw [show P + 9 * N = L - 1 by omega, hlast]
          unfold sb
          rw [← show P + 9 * N = L - 1 by omega]
          exact testBit_false_of_lt_pow hinv1 le_rfl

end Blocks

end Computational.Proofs.WordRAM.Compile.Templates.BlobCopy
