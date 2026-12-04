/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.BlobCopy -- proof-setup: allow-public-import

/-!
# Byte-string finishers `cat` / `cons` / `takeK` / `drop` (lane L1c), RAM level

Untrusted. Each finisher has the shape `pro ++ setupCode w ++ mid ++ tailCode oT dst`:

* `pro` (straight line) reads the operand slot `mem[fp + dst + 1]` and sets `u3 := L` (result bit
  length), `xA, xS, xE` (the source stream and the bit window of the last copy pass) and `xF`;
* `setupCode w` opens a fresh blob at `hp` (`BlobCopy.setup_det`);
* `mid` brings the fill state from `P = 0` to the start of the last pass: empty (`takeK`, `drop`),
  one literal field (`cons`, `litCode`), or a first `copyLoop` pass plus a re-load (`cat`);
* `tailCode` is the last pass plus the result store (`BlobCopy.tail_det`).

`shape_det` composes the four pieces; `proCons_det`, `proTakeK_det`, `proDrop_det`, `proCat_det`,
`lit_det`, `catMid_det` are the op-specific blocks.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.BytesFin

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2
  u3 u4 u5 copyLoop fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (setupCode finCode tailCode SegSt
  setup_det seg_loop tail_det setupCode_length tailCode_length)

/-! ## 1. Code -/

/-- Literal first field `g` (3 instructions; `g < 512`): `mem[hp + 1] := g`, `xP := 9`. -/
@[expose] def litCode (g : Nat) : List (RAMInstr numRegs) :=
  [.const u1 g, .store xD u1, .const xP 9]

/-- Operand pointer `u1 := mem[fp + dst + 1]` (3 instructions). -/
@[expose] def ldArg (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u1 (dst + 1), .bin .add u1 regFp u1, .load u1 u1]

/-- `cons` prologue (10 instructions): blob `x` at `v`; `L = Lx + 9`, window `[0, Lx - 1)`. -/
@[expose] def proCons (dst : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++
  [.load u2 u1, .const u4 1, .bin .sub xE u2 u4, .const xS 0, .bin .add xA u1 u4,
   .const u5 9, .bin .add u3 u2 u5]

/-- `takeK` prologue (16 instructions; `K = min k (2^w - 1)`): `n = min K ((Lx - 1) / 9)`,
window `[0, 9n)`, `L = 9n + 1`. -/
@[expose] def proTakeK (dst K : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++
  [.load u2 u1, .const u4 1, .bin .sub u2 u2 u4, .const u5 9, .bin .div u3 u2 u5,
   .const xS K, .bin .sub u5 xS u3, .bin .sub xS xS u5, .const u5 9, .bin .mul xE xS u5,
   .const xS 0, .bin .add u3 xE u4, .bin .add xA u1 u4]

/-- `drop` prologue (18 instructions): pair `v = (n, pa)`; `t = min n ((Lx - 1) / 9)`, window
`[9t, Lx - 1)`, `L = Lx - 9t`. -/
@[expose] def proDrop (dst : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++
  [.load xS u1, .const u4 1, .bin .add u1 u1 u4, .load u1 u1, .load u2 u1, .bin .sub xE u2 u4,
   .const u5 9, .bin .div u3 xE u5, .bin .sub u5 xS u3, .bin .sub xS xS u5, .const u5 9,
   .bin .mul xS xS u5, .bin .sub u3 xE xS, .bin .add u3 u3 u4, .bin .add xA u1 u4]

/-- `take` (dynamic `n`) prologue (18 instructions): pair `v = (n, pa)`; `t = min n ((Lx - 1) / 9)`,
window `[0, 9t)` of `pa`, `L = 9t + 1`. -/
@[expose] def proTake (dst : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++
  [.load xS u1, .const u4 1, .bin .add u1 u1 u4, .load u1 u1, .load u2 u1, .bin .sub xE u2 u4,
   .const u5 9, .bin .div u3 xE u5, .bin .sub u5 xS u3, .bin .sub xS xS u5, .const u5 9,
   .bin .mul xE xS u5, .const xS 0, .bin .add u3 xE u4, .bin .add xA u1 u4]

/-- `cat` prologue (13 instructions): pair `v = (pa, pb)`; `xF := pb`, window `[0, Lx - 1)` of
`pa`, `L = Lx - 1 + Ly`. -/
@[expose] def proCat (dst : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++
  [.const u4 1, .bin .add u2 u1 u4, .load xF u2, .load u1 u1, .load u2 u1, .bin .sub xE u2 u4,
   .const xS 0, .bin .add xA u1 u4, .load u5 xF, .bin .add u3 xE u5]

/-- `cat` re-load between the passes (5 instructions): source `pb = xF`, window `[0, Ly - 1)`. -/
@[expose] def catLd : List (RAMInstr numRegs) :=
  [.const u1 1, .load u2 xF, .bin .sub xE u2 u1, .bin .add xA xF u1, .const xS 0]

/-- `cat` middle: first pass then re-load (43 instructions). -/
@[expose] def catMid (oM : Nat) : List (RAMInstr numRegs) := copyLoop oM ++ catLd

@[simp] theorem litCode_length (g : Nat) : (litCode g).length = 3 := rfl
@[simp] theorem proCons_length (dst : Nat) : (proCons dst).length = 10 := rfl
@[simp] theorem proTakeK_length (dst K : Nat) : (proTakeK dst K).length = 16 := rfl
@[simp] theorem proDrop_length (dst : Nat) : (proDrop dst).length = 18 := rfl
@[simp] theorem proTake_length (dst : Nat) : (proTake dst).length = 18 := rfl
@[simp] theorem proCat_length (dst : Nat) : (proCat dst).length = 13 := rfl
@[simp] theorem catMid_length (oM : Nat) : (catMid oM).length = 43 := rfl

/-- The generic finisher shape. -/
@[expose] def shape (w : Nat) (pro : List (RAMInstr numRegs))
    (mid : Nat → List (RAMInstr numRegs))
    (ml dst o : Nat) : List (RAMInstr numRegs) :=
  pro ++ setupCode w ++ mid (o + pro.length + 13) ++ tailCode (o + pro.length + 13 + ml) dst

/-! ## 2. Blocks -/

section Blocks

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-- Post of a prologue: frame unchanged, the pass registers set. -/
@[expose] def ProPost (fp hp : Nat) (m0 : Nat → Nat) (q0 L a S E f : Nat) (c : RAMCfg numRegs) :
    Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧
  c.data.regs u3 = L ∧ c.data.regs xA = a ∧ c.data.regs xS = S ∧ c.data.regs xE = E ∧
  c.data.regs xF = f

/-- Pass registers alongside a fill state. -/
@[expose] def PassSt (w fp hp L : Nat) (m0 : Nat → Nat) (q0 : Nat) (cont : Nat → Bool)
    (P a S E f : Nat)
    (c : RAMCfg numRegs) : Prop :=
  SegSt w fp hp L m0 q0 cont P c ∧ c.data.regs xA = a ∧ c.data.regs xS = S ∧ c.data.regs xE = E ∧
  c.data.regs xF = f

/-- Post of the tail. -/
@[expose] def TailPost (w fp hp hb0 dst : Nat) (m0 : Nat → Nat) (q0 L : Nat) (bs : List Bool)
    (c' : RAMCfg numRegs) : Prop :=
  c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp + 1 + wordsFor w L ∧
  (∀ x, x < hp → x ≠ fp + dst → c'.data.mem x = m0 x) ∧ c'.data.mem (fp + dst) = hp ∧
  BlobAt w c'.data.mem hb0 (hp + 1 + wordsFor w L) hp bs

/-- **Composition** of prologue, setup, middle and tail. -/
theorem shape_det (dst o : Nat) (pro : List (RAMInstr numRegs))
    (mid : Nat → List (RAMInstr numRegs))
    (ml : Nat) (hml : (mid (o + pro.length + 13)).length = ml)
    (hb : BlockAt p o (shape w pro mid ml dst o))
    (Pre : RAMCfg numRegs → Prop) (fp hp L hb0 : Nat) (m0 : Nat → Nat) (q0 : Nat)
    (a0 S0 E0 f0 : Nat) (cont : Nat → Bool) (P a S N f : Nat) (bs : List Bool) (tp tm : Nat)
    (gm : RAMCfg numRegs → RAMCfg numRegs)
    (hpro : DetB (spec := spec) w M p o pro.length Pre (execs pro)
      (fun _ c' => ProPost fp hp m0 q0 L a0 S0 E0 f0 c') tp)
    (hmid : DetB (spec := spec) w M p (o + pro.length + 13) ml
      (PassSt w fp hp L m0 q0 (fun _ => false) 0 a0 S0 E0 f0) gm
      (fun _ c' => PassSt w fp hp L m0 q0 cont P a S (S + 9 * N) f c') tm)
    (hw : 16 ≤ w) (hL : bs.length = L) (hPN : P + 9 * N + 1 = L)
    (hcont : ∀ i, i < P → cont i = bs.getD i false)
    (hsb : ∀ t, t < 9 * N → sb w m0 a (S + t) = bs.getD (P + t) false)
    (hlast : bs.getD (L - 1) false = false)
    (hdst : fp + dst < hb0) (hhb : hb0 ≤ hp)
    (hfS : Fits w (S + 9 * N)) (hfa : Fits w (a + (S + 9 * N) / w + 1)) (hfL : Fits w L)
    (hfh : Fits w (hp + (L - 1) / w + 1 + 1)) (hfdst : Fits w (fp + dst))
    (hsrc : ∀ i, i < S + 9 * N → a + i / w < hp) :
    ∃ g, DetB (spec := spec) w M p o (pro.length + 13 + ml + 48) Pre g
      (fun _ c' => TailPost w fp hp hb0 dst m0 q0 L bs c') (tp + 13 + tm + (N * 38 + 1 + 10)) := by
  unfold shape at hb
  have hbP : BlockAt p o pro := hb.left.left.left
  have hbS : BlockAt p (o + pro.length) (setupCode w) := hb.left.left.right
  have hbT : BlockAt p (o + (pro.length + 13 + ml)) (tailCode (o + pro.length + 13 + ml) dst) := by
    have e : (pro ++ setupCode w ++ mid (o + pro.length + 13)).length = pro.length + 13 + ml := by
      simp [hml]; omega
    have h := hb.right
    rw [e] at h
    exact h
  obtain ⟨gT, hT⟩ := tail_det (spec := spec) (M := M) (o + pro.length + 13 + ml) dst
    (by rw [show o + (pro.length + 13 + ml) = o + pro.length + 13 + ml by omega] at hbT; exact hbT)
    fp hp L hb0 m0 q0 cont P a S N f bs hw hL hPN
    hcont hsb hlast hdst hhb hfS hfa hfL hfh hfdst hsrc
  have hS := setup_det (spec := spec) (M := M) (o + pro.length) hbS fp hp L a0 S0 E0 f0 m0 q0
    (fun _ => false) hw (fits_mono hfh (by have := Nat.zero_le ((L - 1) / w); omega))
  have hmid' : DetB (spec := spec) w M p (o + (pro.length + 13)) ml
      (PassSt w fp hp L m0 q0 (fun _ => false) 0 a0 S0 E0 f0) gm
      (fun _ c' => PassSt w fp hp L m0 q0 cont P a S (S + 9 * N) f c') tm := by
    rw [← Nat.add_assoc]; exact hmid
  have hT' : DetB (spec := spec) w M p (o + (pro.length + 13 + ml)) 48
      (fun c => PassSt w fp hp L m0 q0 cont P a S (S + 9 * N) f c) gT
      (fun _ c' => TailPost w fp hp hb0 dst m0 q0 L bs c') (N * 38 + 1 + 10) := by
    rw [show o + (pro.length + 13 + ml) = o + pro.length + 13 + ml by omega]
    exact hT
  have h1 := det_seq hpro hS (fun c _ _ hq => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hq
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩)
  have h2 := det_seq h1 hmid' (fun c _ _ hq => hq.2)
  have h3 := det_seq h2 hT' (fun c _ _ hq => hq.2)
  exact ⟨_, h3.mono' (fun c h => h) (fun c _ _ hq => hq.2) le_rfl⟩

set_option linter.unusedSimpArgs false in
/-- Literal first field. -/
theorem lit_det (o g : Nat) (hb : BlockAt p o (litCode g)) (fp hp L : Nat) (m0 : Nat → Nat)
    (q0 a S E f : Nat) (hw : 16 ≤ w) (hg : g < 512) :
    DetB (spec := spec) w M p o 3 (PassSt w fp hp L m0 q0 (fun _ => false) 0 a S E f)
      (execs (litCode g)) (fun _ c' => PassSt w fp hp L m0 q0 (fun i => g.testBit i) 9 a S E f c')
      3 := by
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (litCode g) o hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · simp +decide only [litCode, SafeAll, Safe, execs_cons, execs_nil, exec, set_regs, set_mem,
      Function.update_apply, ite_true, ite_false, true_and, and_true]
    exact ⟨fits_two_pow_le hw (by omega), fits_two_pow_le hw (by norm_num)⟩
  · obtain ⟨⟨hq, hF, hH, hW, hM, hB, hD, hP, hlow, hhd, -, hinv⟩, hA, hS, hE, hFf⟩ := hc
    have h0 : c.data.mem (hp + 1) = 0 := by
      simp only [hP, Nat.zero_div, Nat.add_zero, Nat.zero_mod, pow_zero] at hinv; omega
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    all_goals simp +decide only [litCode, execs_cons, execs_nil, exec, set_regs, set_mem,
      Function.update_apply, ite_true, ite_false, hH, hF, hW, hM, hB, hD, hA, hS, hE, hFf,
      execs_queries, hq]
    · intro x hx; rw [ite_eq_right (by omega), hlow x hx]
    · rw [ite_eq_right (by omega), hhd]
    · intro i hi
      unfold sb
      rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_zero]
      simp only [Function.update_self, ite_true]
    · rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_zero]
      simp only [Function.update_self, ite_true]
      exact hg


/-- Pre of a prologue. -/
@[expose] def ProPre (fp hp : Nat) (m0 : Nat → Nat) (q0 f0 : Nat) (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧
  c.data.regs xF = f0

set_option linter.unusedSimpArgs false in
theorem proCons_det (o dst : Nat) (hb : BlockAt p o (proCons dst)) (fp hp v Lx f0 : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (hw : 16 ≤ w) (hv : m0 (fp + (dst + 1)) = v) (hLx : m0 v = Lx)
    (hf1 : Fits w (fp + (dst + 1))) (hf2 : Fits w (v + 1)) (hf3 : Fits w (Lx + 9)) :
    DetB (spec := spec) w M p o 10 (ProPre fp hp m0 q0 f0) (execs (proCons dst))
      (fun _ c' => ProPost fp hp m0 q0 (Lx + 9) (v + 1) 0 (Lx - 1) f0 c') 10 := by
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (proCons dst) o hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨hq, hF, hH, hm, hFf⟩ := hc
    simp +decide only [proCons, ldArg, List.cons_append, List.nil_append, SafeAll, Safe,
      execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
      ite_true, ite_false, hF, hm, hv, hLx, true_and, and_true]
    and_intros
    all_goals first
      | (refine fits_two_pow_le hw ?_; norm_num; done)
      | (refine fits_mono hf1 ?_; omega)
      | (refine fits_mono hf2 ?_; omega)
      | (refine fits_mono hf3 ?_; omega)
  · obtain ⟨hq, hF, hH, hm, hFf⟩ := hc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp +decide only [proCons, ldArg, List.cons_append, List.nil_append, execs_cons,
      execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true,
      ite_false, hH, hF, hm, hv, hLx, hFf, execs_queries, hq]

set_option linter.unusedSimpArgs false in
theorem proTakeK_det (o dst K : Nat) (hb : BlockAt p o (proTakeK dst K)) (fp hp v Lx f0 : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (hw : 16 ≤ w) (hv : m0 (fp + (dst + 1)) = v) (hLx : m0 v = Lx)
    (hf1 : Fits w (fp + (dst + 1))) (hf2 : Fits w (v + 1)) (hfL : Fits w Lx) (hK : Fits w K)
    (hL1 : 1 ≤ Lx) :
    DetB (spec := spec) w M p o 16 (ProPre fp hp m0 q0 f0) (execs (proTakeK dst K))
      (fun _ c' => ProPost fp hp m0 q0 ((K - (K - (Lx - 1) / 9)) * 9 + 1) (v + 1) 0
        ((K - (K - (Lx - 1) / 9)) * 9) f0 c') 16 := by
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (proTakeK dst K) o hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨hq, hF, hH, hm, hFf⟩ := hc
    simp +decide only [proTakeK, ldArg, List.cons_append, List.nil_append, SafeAll, Safe,
      execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
      ite_true, ite_false, hF, hm, hv, hLx, true_and, and_true]
    and_intros
    all_goals first
      | (refine fits_two_pow_le hw ?_; norm_num; done)
      | (refine fits_mono hf1 ?_; omega)
      | (refine fits_mono hf2 ?_; omega)
      | (refine fits_mono hfL ?_; omega)
      | (refine fits_mono hK ?_; omega)
  · obtain ⟨hq, hF, hH, hm, hFf⟩ := hc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp +decide only [proTakeK, ldArg, List.cons_append, List.nil_append, execs_cons,
      execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true,
      ite_false, hH, hF, hm, hv, hLx, hFf, execs_queries, hq]

set_option linter.unusedSimpArgs false in
theorem proDrop_det (o dst : Nat) (hb : BlockAt p o (proDrop dst)) (fp hp v nv pa Lx f0 : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (hw : 16 ≤ w) (hv : m0 (fp + (dst + 1)) = v) (hnv : m0 v = nv)
    (hpa : m0 (v + 1) = pa) (hLx : m0 pa = Lx)
    (hf1 : Fits w (fp + (dst + 1))) (hf2 : Fits w (v + 1)) (hf3 : Fits w (pa + 1))
    (hfL : Fits w Lx) (hfn : Fits w nv) (hL1 : 1 ≤ Lx) :
    DetB (spec := spec) w M p o 18 (ProPre fp hp m0 q0 f0) (execs (proDrop dst))
      (fun _ c' => ProPost fp hp m0 q0 (Lx - 1 - (nv - (nv - (Lx - 1) / 9)) * 9 + 1) (pa + 1)
        ((nv - (nv - (Lx - 1) / 9)) * 9) (Lx - 1) f0 c') 18 := by
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (proDrop dst) o hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨hq, hF, hH, hm, hFf⟩ := hc
    simp +decide only [proDrop, ldArg, List.cons_append, List.nil_append, SafeAll, Safe,
      execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
      ite_true, ite_false, hF, hm, hv, hnv, hpa, hLx, true_and, and_true]
    and_intros
    all_goals first
      | (refine fits_two_pow_le hw ?_; norm_num; done)
      | (refine fits_mono hf1 ?_; omega)
      | (refine fits_mono hf2 ?_; omega)
      | (refine fits_mono hf3 ?_; omega)
      | (refine fits_mono hfL ?_; omega)
      | (refine fits_mono hfn ?_; omega)
  · obtain ⟨hq, hF, hH, hm, hFf⟩ := hc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp +decide only [proDrop, ldArg, List.cons_append, List.nil_append, execs_cons,
      execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true,
      ite_false, hH, hF, hm, hv, hnv, hpa, hLx, hFf, execs_queries, hq]

set_option linter.unusedSimpArgs false in
theorem proTake_det (o dst : Nat) (hb : BlockAt p o (proTake dst)) (fp hp v nv pa Lx f0 : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (hw : 16 ≤ w) (hv : m0 (fp + (dst + 1)) = v) (hnv : m0 v = nv)
    (hpa : m0 (v + 1) = pa) (hLx : m0 pa = Lx)
    (hf1 : Fits w (fp + (dst + 1))) (hf2 : Fits w (v + 1)) (hf3 : Fits w (pa + 1))
    (hfL : Fits w Lx) (hfn : Fits w nv) (hL1 : 1 ≤ Lx) :
    DetB (spec := spec) w M p o 18 (ProPre fp hp m0 q0 f0) (execs (proTake dst))
      (fun _ c' => ProPost fp hp m0 q0 ((nv - (nv - (Lx - 1) / 9)) * 9 + 1) (pa + 1) 0
        ((nv - (nv - (Lx - 1) / 9)) * 9) f0 c') 18 := by
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (proTake dst) o hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨hq, hF, hH, hm, hFf⟩ := hc
    simp +decide only [proTake, ldArg, List.cons_append, List.nil_append, SafeAll, Safe,
      execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
      ite_true, ite_false, hF, hm, hv, hnv, hpa, hLx, true_and, and_true]
    and_intros
    all_goals first
      | (refine fits_two_pow_le hw ?_; norm_num; done)
      | (refine fits_mono hf1 ?_; omega)
      | (refine fits_mono hf2 ?_; omega)
      | (refine fits_mono hf3 ?_; omega)
      | (refine fits_mono hfL ?_; omega)
      | (refine fits_mono hfn ?_; omega)
  · obtain ⟨hq, hF, hH, hm, hFf⟩ := hc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp +decide only [proTake, ldArg, List.cons_append, List.nil_append, execs_cons,
      execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true,
      ite_false, hH, hF, hm, hv, hnv, hpa, hLx, hFf, execs_queries, hq]

set_option linter.unusedSimpArgs false in
theorem proCat_det (o dst : Nat) (hb : BlockAt p o (proCat dst)) (fp hp v pa pb Lx Ly f0 : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (hw : 16 ≤ w) (hv : m0 (fp + (dst + 1)) = v) (hpa : m0 v = pa)
    (hpb : m0 (v + 1) = pb) (hLx : m0 pa = Lx) (hLy : m0 pb = Ly)
    (hf1 : Fits w (fp + (dst + 1))) (hf2 : Fits w (v + 1)) (hf3 : Fits w (pa + 1))
    (hfL : Fits w (Lx - 1 + Ly)) :
    DetB (spec := spec) w M p o 13 (ProPre fp hp m0 q0 f0) (execs (proCat dst))
      (fun _ c' => ProPost fp hp m0 q0 (Lx - 1 + Ly) (pa + 1) 0 (Lx - 1) pb c') 13 := by
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (proCat dst) o hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨hq, hF, hH, hm, hFf⟩ := hc
    simp +decide only [proCat, ldArg, List.cons_append, List.nil_append, SafeAll, Safe,
      execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
      ite_true, ite_false, hF, hm, hv, hpa, hpb, hLx, hLy, true_and, and_true]
    and_intros
    all_goals first
      | (refine fits_two_pow_le hw ?_; norm_num; done)
      | (refine fits_mono hf1 ?_; omega)
      | (refine fits_mono hf2 ?_; omega)
      | (refine fits_mono hf3 ?_; omega)
      | (refine fits_mono hfL ?_; omega)
  · obtain ⟨hq, hF, hH, hm, hFf⟩ := hc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp +decide only [proCat, ldArg, List.cons_append, List.nil_append, execs_cons,
      execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true,
      ite_false, hH, hF, hm, hv, hpa, hpb, hLx, hLy, hFf, execs_queries, hq]

set_option linter.unusedSimpArgs false in
/-- `cat` re-load: next source `pb`, window `[0, Ly - 1)`. -/
theorem catLd_det (o : Nat) (hb : BlockAt p o catLd) (fp hp L : Nat) (m0 : Nat → Nat) (q0 : Nat)
    (cont : Nat → Bool) (P pb Ly : Nat) (hw : 16 ≤ w) (hpb : pb < hp) (hLy : m0 pb = Ly)
    (hf3 : Fits w (pb + 1)) (hfy : Fits w Ly) :
    DetB (spec := spec) w M p o 5
      (fun c => SegSt w fp hp L m0 q0 cont P c ∧ c.data.regs xF = pb) (execs catLd)
      (fun _ c' => PassSt w fp hp L m0 q0 cont P (pb + 1) 0 (Ly - 1) pb c') 5 := by
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) catLd o hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨⟨-, -, -, -, -, -, -, -, hlow, -⟩, hFf⟩ := hc
    have hmpb : c.data.mem pb = Ly := by rw [hlow pb hpb, hLy]
    simp +decide only [catLd, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
      set_mem, Function.update_apply, ite_true, ite_false, hFf, hmpb, true_and, and_true]
    and_intros
    all_goals first
      | (refine fits_two_pow_le hw ?_; norm_num; done)
      | (refine fits_mono hf3 ?_; omega)
      | (refine fits_mono hfy ?_; omega)
  · obtain ⟨⟨hq, hF, hH, hW, hMk, hB, hD, hP, hlow, hhd, hbits, hinv⟩, hFf⟩ := hc
    have hmpb : c.data.mem pb = Ly := by rw [hlow pb hpb, hLy]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    all_goals simp +decide only [catLd, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
      set_mem, Function.update_apply, ite_true, ite_false, hH, hF, hW, hMk, hB, hD, hP, hFf, hmpb,
      execs_queries, hq]
    · exact hlow
    · exact hhd
    · exact hbits
    · exact hinv

/-- `cat` middle: first pass over `pa`'s fields, then the re-load for `pb`. -/
theorem catMid_det (oM : Nat) (hb : BlockAt p oM (catMid oM)) (fp hp L : Nat) (m0 : Nat → Nat)
    (q0 pa pb Nx Ly Ny : Nat) (hw : 16 ≤ w) (hpb : pb < hp) (hLy : m0 pb = Ly)
    (hLyN : Ly - 1 = 0 + 9 * Ny) (hf3 : Fits w (pb + 1)) (hfy : Fits w Ly)
    (hfS0 : Fits w (0 + 9 * Nx)) (hfa : Fits w (pa + 1 + (0 + 9 * Nx) / w + 1))
    (hfd : Fits w (hp + 1 + (0 + 9 * Nx) / w + 1))
    (hsrc : ∀ i, i < 0 + 9 * Nx → pa + 1 + i / w < hp) :
    ∃ g, DetB (spec := spec) w M p oM 43
      (PassSt w fp hp L m0 q0 (fun _ => false) 0 (pa + 1) 0 (0 + 9 * Nx) pb) g
      (fun _ c' => PassSt w fp hp L m0 q0
        (fun i => if i < 0 then (fun _ => false) i else sb w m0 (pa + 1) (0 + (i - 0)))
        (0 + 9 * Nx) (pb + 1) 0 (0 + 9 * Ny) pb c') (Nx * 38 + 1 + 5) := by
  obtain ⟨g1, h1⟩ := seg_loop (spec := spec) (M := M) oM hb.left fp hp L m0 q0 (fun _ => false) 0
    (pa + 1) 0 Nx pb hw hfS0 hfa (by simpa using hfS0) hfd hsrc
  have h2 := catLd_det (spec := spec) (M := M) (oM + 38) hb.right fp hp L m0 q0
    (fun i => if i < 0 then (fun _ => false) i else sb w m0 (pa + 1) (0 + (i - 0)))
    (0 + 9 * Nx) pb Ly hw hpb hLy hf3 hfy
  rw [hLyN] at h2
  exact ⟨_, (det_seq h1 h2 (fun c _ _ hq => hq)).mono' (fun c h => h) (fun c _ _ hq => hq.2)
    le_rfl⟩

end Blocks

end Computational.Proofs.WordRAM.Compile.Templates.BytesFin
