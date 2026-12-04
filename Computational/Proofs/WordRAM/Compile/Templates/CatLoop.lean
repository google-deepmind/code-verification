/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.BytesOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.LoopV -- proof-setup: allow-public-import

/-!
# Shared-loop `cat` finisher (lane L1c), RAM level

Untrusted. `catFin2 w dst o` (87 instructions) concatenates the two blobs of the pair
`(pa, pb)` at `v = mem[fp + dst + 1]` into a fresh blob, with a **single** `copyLoop`:

* `proCat2` (12): `u3 := L = Lx - 1 + Ly`, counter `xF := 0`;
* `setupCode w` (13): fresh blob at `hp` (leaves `u1 = 1`, `setup1_det`);
* `catLoop` (52): `while xF ≠ u1 { catRe; copyLoop; u1 := 2 }`, where `catRe` (11) loads source
  `mem[v + xF]` into the pass registers and bumps `xF`; two iterations (`det_loopK`);
* `finCode dst` (10): result store (`catEnd_det`).

Time `38 (|xs| + |ys|) + 66` (`cat2_det`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.CatLoop

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT loopT_zero loopT_succ det_loopK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (shift_mask_full shift_mask_full_lt
  shift_one_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb unpackWords_eq_iff_sb
  testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2
  u3 u4 u5 copyLoop copyLoop_length fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (setupCode finCode SegSt seg_loop
  fin_det setupCode_length finCode_length fl_append fl_length)
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (ldArg ProPre TailPost)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len enc_gD_fl enc_gD_last
  sb_blob_fl blob_facts gD_app_l gD_app_r)

/-! ## 1. Code -/

/-- Prologue (12 instructions): `u3 := Lx - 1 + Ly`, `xF := 0`. -/
@[expose] def proCat2 (dst : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++
  [.load u2 u1, .load u2 u2, .const u4 1, .bin .add u1 u1 u4, .load u1 u1, .load u1 u1,
   .bin .sub u3 u2 u4, .bin .add u3 u3 u1, .const xF 0]

/-- Re-load (11 instructions): source `s = mem[v + xF]`, window `[0, Ls - 1)`, `xF += 1`. -/
@[expose] def catRe (dst : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++
  [.bin .add u1 u1 xF, .load u1 u1, .load u2 u1, .const u4 1, .bin .sub xE u2 u4,
   .bin .add xA u1 u4, .const xS 0, .bin .add xF xF u4]

/-- Loop body (50 instructions). -/
@[expose] def catBody (oB dst : Nat) : List (RAMInstr numRegs) :=
  catRe dst ++ copyLoop (oB + 11) ++ [.const u1 2]

/-- The outer loop (52 instructions): exit once `xF = u1`. -/
@[expose] def catLoop (oH dst : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xF u1) (oH + 50 + 2) :: catBody (oH + 1) dst ++ [.jump oH]

/-- The shared-loop `cat` finisher (87 instructions). -/
@[expose] def catFin2 (w dst o : Nat) : List (RAMInstr numRegs) :=
  proCat2 dst ++ setupCode w ++ catLoop (o + 25) dst ++ finCode dst

@[simp] theorem proCat2_length (dst : Nat) : (proCat2 dst).length = 12 := rfl
@[simp] theorem catRe_length (dst : Nat) : (catRe dst).length = 11 := rfl
@[simp] theorem catBody_length (oB dst : Nat) : (catBody oB dst).length = 50 := rfl
@[simp] theorem catLoop_length (oH dst : Nat) : (catLoop oH dst).length = 52 := rfl
@[simp] theorem catFin2_length (w dst o : Nat) : (catFin2 w dst o).length = 87 := rfl

/-! ## 2. Blocks -/

section Blocks

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-- Change the recorded prefix of a fill state. -/
theorem segSt_congr {fp hp L : Nat} {m0 : Nat → Nat} {q0 : Nat} {c1 c2 : Nat → Bool}
    {P P' : Nat} {c : RAMCfg numRegs} (h : SegSt w fp hp L m0 q0 c1 P c) (hP : P = P')
    (hc : ∀ j, j < P → c1 j = c2 j) : SegSt w fp hp L m0 q0 c2 P' c := by
  subst hP
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun j hj => (h11 j hj).trans (hc j hj), h12⟩

set_option linter.unusedSimpArgs false in
theorem proCat2_det (o dst : Nat) (hb : BlockAt p o (proCat2 dst)) (fp hp v pa pb Lx Ly f0 : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (hw : 16 ≤ w) (hv : m0 (fp + (dst + 1)) = v) (hpa : m0 v = pa)
    (hpb : m0 (v + 1) = pb) (hLx : m0 pa = Lx) (hLy : m0 pb = Ly)
    (hf1 : Fits w (fp + (dst + 1))) (hf2 : Fits w (v + 1)) (hfL : Fits w (Lx - 1 + Ly)) :
    DetB (spec := spec) w M p o 12 (ProPre fp hp m0 q0 f0) (execs (proCat2 dst))
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp ∧
        c'.data.mem = m0 ∧ c'.data.regs u3 = Lx - 1 + Ly ∧ c'.data.regs xF = 0) 12 := by
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (proCat2 dst) o hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨hq, hF, hH, hm, hFf⟩ := hc
    simp +decide only [proCat2, ldArg, List.cons_append, List.nil_append, SafeAll, Safe,
      execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
      ite_true, ite_false, hF, hm, hv, hpa, hpb, hLx, hLy, true_and, and_true]
    all_goals (try and_intros)
    all_goals first
      | (refine fits_two_pow_le hw ?_; norm_num; done)
      | (refine fits_mono hf1 ?_; omega)
      | (refine fits_mono hf2 ?_; omega)
      | (refine fits_mono hfL ?_; omega)
  · obtain ⟨hq, hF, hH, hm, hFf⟩ := hc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp +decide only [proCat2, ldArg, List.cons_append, List.nil_append, execs_cons,
      execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true,
      ite_false, hH, hF, hm, hv, hpa, hpb, hLx, hLy, hFf, execs_queries, hq]

set_option linter.unusedSimpArgs false in
/-- `setupCode` from a bare prologue post; also records `u1 = 1`. -/
theorem setup1_det (o : Nat) (hb : BlockAt p o (setupCode w)) (fp hp L f : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (cont : Nat → Bool) (hw : 16 ≤ w) (hfh : Fits w (hp + 1)) :
    DetB (spec := spec) w M p o 13
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem = m0 ∧ c.data.regs u3 = L ∧ c.data.regs xF = f)
      (execs (setupCode w))
      (fun _ c' => SegSt w fp hp L m0 q0 cont 0 c' ∧ c'.data.regs xF = f ∧ c'.data.regs u1 = 1)
      13 := by
  have hw1 : 1 ≤ w := by omega
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (setupCode w) o hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨_, _, hH, _, _, _⟩ := hc
    simp +decide only [setupCode, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
      set_regs, set_mem, Function.update_apply, ite_true, ite_false, hH, true_and, and_true]
    have hwfit : Fits w w := Nat.lt_two_pow_self
    exact ⟨fits_two_pow_le hw (by norm_num), hfh, fits_two_pow_le hw (by norm_num), hwfit,
      fits_mono hwfit (Nat.sub_le _ _), shift_one_lt (by omega),
      fits_mono (shift_one_lt (by omega)) (Nat.sub_le _ _), shift_mask_full_lt hw1,
      fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by decide),
      fits_two_pow_le hw (by decide)⟩
  · obtain ⟨hq, hF, hH, hm, h3, hFf⟩ := hc
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals simp +decide only [setupCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
      set_mem, Function.update_apply, ite_true, ite_false, hH, hF, hm, h3, hFf,
      execs_queries, hq]
    · exact shift_mask_full hw1
    · intro x hx
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · simp
    · intro i hi; omega
    · simp

set_option linter.unusedSimpArgs false in
/-- Re-load: source `s = mem[v + i]` with `Ls = 9 n + 1`. -/
theorem catRe_det (o dst : Nat) (hb : BlockAt p o (catRe dst)) (fp hp L : Nat) (m0 : Nat → Nat)
    (q0 : Nat) (cont : Nat → Bool) (P i v s n : Nat) (hw : 16 ≤ w)
    (hv : m0 (fp + (dst + 1)) = v) (hs : m0 (v + i) = s) (hn : m0 s = 9 * n + 1)
    (hd1 : fp + (dst + 1) < hp) (hvi : v + i < hp) (hsp : s < hp)
    (hf1 : Fits w (fp + (dst + 1))) (hfvi : Fits w (v + i)) (hfs : Fits w (s + 1))
    (hfn : Fits w (9 * n + 1)) (hfi : Fits w (i + 1)) :
    DetB (spec := spec) w M p o 11
      (fun c => SegSt w fp hp L m0 q0 cont P c ∧ c.data.regs xF = i) (execs (catRe dst))
      (fun _ c' => SegSt w fp hp L m0 q0 cont P c' ∧ c'.data.regs xA = s + 1 ∧
        c'.data.regs xS = 0 ∧ c'.data.regs xE = 0 + 9 * n ∧ c'.data.regs xF = i + 1) 11 := by
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (catRe dst) o hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨⟨-, hF, -, -, -, -, -, -, hlow, -⟩, hFf⟩ := hc
    have h1 : c.data.mem (fp + (dst + 1)) = v := by rw [hlow _ hd1, hv]
    have h2 : c.data.mem (v + i) = s := by rw [hlow _ hvi, hs]
    have h3 : c.data.mem s = 9 * n + 1 := by rw [hlow _ hsp, hn]
    simp +decide only [catRe, ldArg, List.cons_append, List.nil_append, SafeAll, Safe,
      execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
      ite_true, ite_false, hF, hFf, h1, h2, h3, true_and, and_true]
    all_goals (try and_intros)
    all_goals first
      | (refine fits_two_pow_le hw ?_; norm_num; done)
      | (refine fits_mono hf1 ?_; omega)
      | (refine fits_mono hfvi ?_; omega)
      | (refine fits_mono hfs ?_; omega)
      | (refine fits_mono hfn ?_; omega)
      | (refine fits_mono hfi ?_; omega)
  · obtain ⟨⟨hq, hF, hH, hW, hMk, hB, hD, hP, hlow, hhd, hbits, hinv⟩, hFf⟩ := hc
    have h1 : c.data.mem (fp + (dst + 1)) = v := by rw [hlow _ hd1, hv]
    have h2 : c.data.mem (v + i) = s := by rw [hlow _ hvi, hs]
    have h3 : c.data.mem s = 9 * n + 1 := by rw [hlow _ hsp, hn]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    all_goals (try simp +decide only [catRe, ldArg, List.cons_append, List.nil_append,
      execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
      ite_true, ite_false, hq, hF, hH, hW, hMk, hB, hD, hP, hFf, h1, h2, h3, execs_queries])
    all_goals (try assumption)
    all_goals omega

set_option linter.unusedSimpArgs false in
/-- One loop iteration: re-load source `s = mem[v + i]`, copy its `9 n` field bits. -/
theorem catBody_det (oB dst : Nat) (hb : BlockAt p oB (catBody oB dst)) (fp hp L : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (cont : Nat → Bool) (P i v s n : Nat) (hw : 16 ≤ w)
    (hv : m0 (fp + (dst + 1)) = v) (hs : m0 (v + i) = s) (hn : m0 s = 9 * n + 1)
    (hd1 : fp + (dst + 1) < hp) (hvi : v + i < hp) (hsp : s < hp)
    (hf1 : Fits w (fp + (dst + 1))) (hfvi : Fits w (v + i)) (hfs : Fits w (s + 1))
    (hfn : Fits w (9 * n + 1)) (hfi : Fits w (i + 1))
    (hfa : Fits w (s + 1 + 9 * n / w + 1)) (hfP : Fits w (P + 9 * n))
    (hfd : Fits w (hp + 1 + (P + 9 * n) / w + 1))
    (hsrc : ∀ j, j < 9 * n → s + 1 + j / w < hp) :
    ∃ g, DetB (spec := spec) w M p oB 50
      (fun c => SegSt w fp hp L m0 q0 cont P c ∧ c.data.regs xF = i) g
      (fun _ c' => SegSt w fp hp L m0 q0
          (fun j => if j < P then cont j else sb w m0 (s + 1) (0 + (j - P))) (P + 9 * n) c' ∧
        c'.data.regs xF = i + 1 ∧ c'.data.regs u1 = 2) (n * 38 + 13) := by
  have hb1 : BlockAt p oB (catRe dst) := hb.left.left
  have hb2 : BlockAt p (oB + 11) (copyLoop (oB + 11)) := by
    have h := hb.left.right
    rwa [catRe_length] at h
  have hb3 : BlockAt p (oB + 49) [RAMInstr.const u1 2] := by
    have h := hb.right
    simp only [List.length_append, catRe_length, copyLoop_length] at h
    exact h
  have h1 := catRe_det (spec := spec) (M := M) oB dst hb1 fp hp L m0 q0 cont P i v s n hw hv hs
    hn hd1 hvi hsp hf1 hfvi hfs hfn hfi
  obtain ⟨g2, h2⟩ := seg_loop (spec := spec) (M := M) (oB + 11) hb2 fp hp L m0 q0 cont P (s + 1)
    0 n (i + 1) hw (by rw [Nat.zero_add]; exact fits_mono hfn (by omega))
    (by rw [Nat.zero_add]; exact hfa) hfP hfd (fun j hj => hsrc j (by omega))
  have h3 : DetB (spec := spec) w M p (oB + 49) 1
      (fun c => SegSt w fp hp L m0 q0
          (fun j => if j < P then cont j else sb w m0 (s + 1) (0 + (j - P))) (P + 9 * n) c ∧
        c.data.regs xF = i + 1)
      (execs [RAMInstr.const u1 2])
      (fun _ c' => SegSt w fp hp L m0 q0
          (fun j => if j < P then cont j else sb w m0 (s + 1) (0 + (j - P))) (P + 9 * n) c' ∧
        c'.data.regs xF = i + 1 ∧ c'.data.regs u1 = 2) 1 := by
    refine (det_straight (spec := spec) (w := w) (M := M) (p := p) [RAMInstr.const u1 2]
      (oB + 49) hb3).mono' (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
    · simp +decide only [SafeAll, Safe, execs_cons, execs_nil, exec, set_regs,
        Function.update_apply, ite_true, ite_false, true_and, and_true]
      all_goals exact fits_two_pow_le hw (by norm_num)
    · obtain ⟨⟨hq, hF, hH, hW, hMk, hB, hD, hP, hlow, hhd, hbits, hinv⟩, hFf⟩ := hc
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      all_goals (try simp +decide only [execs_cons, execs_nil, exec, set_regs, set_mem,
        Function.update_apply, ite_true, ite_false, hq, hF, hH, hW, hMk, hB, hD, hP, hFf,
        execs_queries])
      all_goals (try assumption)
  have h12 := det_seq h1 h2 (fun c _ _ hq => hq)
  have h123 := det_seq h12 h3 (fun c _ _ hq => hq.2)
  exact ⟨_, h123.mono' (fun c h => h) (fun c _ _ hq => hq.2) (by omega)⟩

/-- **The outer loop**: two iterations, over `pa` (`9 nx` field bits) then `pb` (`9 ny`). -/
theorem catLoop_det (oH dst : Nat) (hb : BlockAt p oH (catLoop oH dst))
    (fp hp L v pa pb nx ny : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List Bool) (hw : 16 ≤ w)
    (hv : m0 (fp + (dst + 1)) = v) (hpa : m0 v = pa) (hpb : m0 (v + 1) = pb)
    (hLx : m0 pa = 9 * nx + 1) (hLy : m0 pb = 9 * ny + 1)
    (hd1 : fp + (dst + 1) < hp) (hvp : v + 2 ≤ hp)
    (hpah : pa + 1 + 9 * nx / w + 1 ≤ hp) (hpbh : pb + 1 + 9 * ny / w + 1 ≤ hp)
    (hfh : Fits w (hp + 1 + (9 * nx + 9 * ny) / w + 1)) (hfL : Fits w (9 * nx + 9 * ny + 1))
    (hbx : ∀ t, t < 9 * nx → sb w m0 (pa + 1) t = bs.getD t false)
    (hby : ∀ t, t < 9 * ny → sb w m0 (pb + 1) t = bs.getD (9 * nx + t) false) :
    ∃ g, DetB (spec := spec) w M p oH 52
      (fun c => SegSt w fp hp L m0 q0 (fun j => bs.getD j false) 0 c ∧ c.data.regs xF = 0 ∧
        c.data.regs u1 = 1) g
      (fun _ c' => SegSt w fp hp L m0 q0 (fun j => bs.getD j false) (9 * nx + 9 * ny) c' ∧
        c'.data.regs xF = 2 ∧ c'.data.regs u1 = 2)
      ((nx + ny) * 38 + 31) := by
  have hb' : BlockAt p oH ([RAMInstr.branch (.eq xF u1) (oH + 50 + 2)] ++
      (catBody (oH + 1) dst ++ [RAMInstr.jump oH])) := hb
  have hbr : p[oH]? = some (.branch (.eq xF u1) (oH + 50 + 2)) := hb'.left.singleton
  have hj : p[oH + 1 + 50]? = some (.jump oH) := by
    have h := hb'.right.right
    simp only [List.length_singleton, catBody_length] at h
    exact h.singleton
  have hbody : BlockAt p (oH + 1) (catBody (oH + 1) dst) := by
    have h := hb'.right.left
    simp only [List.length_singleton] at h
    exact h
  have hz1 := Nat.zero_le (9 * nx / w)
  have hz2 := Nat.zero_le (9 * ny / w)
  have hz3 := Nat.zero_le ((9 * nx + 9 * ny) / w)
  have hz4 := Nat.zero_le ((0 + 9 * nx) / w)
  have hfp : Fits w hp := fits_mono hfh (by omega)
  obtain ⟨Inv, hI0, hI1, hI2, hI3⟩ : ∃ Inv : Nat → RAMCfg numRegs → Prop,
      (∀ c, Inv 0 c ↔ (SegSt w fp hp L m0 q0 (fun j => bs.getD j false) (9 * nx + 9 * ny) c ∧
        c.data.regs xF = 2 ∧ c.data.regs u1 = 2)) ∧
      (∀ c, Inv 1 c ↔ (SegSt w fp hp L m0 q0 (fun j => bs.getD j false) (9 * nx) c ∧
        c.data.regs xF = 1 ∧ c.data.regs u1 = 2)) ∧
      (∀ c, Inv 2 c ↔ (SegSt w fp hp L m0 q0 (fun j => bs.getD j false) 0 c ∧
        c.data.regs xF = 0 ∧ c.data.regs u1 = 1)) ∧
      (∀ k c, Inv (k + 3) c ↔ False) :=
    ⟨fun k c => match k with
      | 0 => SegSt w fp hp L m0 q0 (fun j => bs.getD j false) (9 * nx + 9 * ny) c ∧
          c.data.regs xF = 2 ∧ c.data.regs u1 = 2
      | 1 => SegSt w fp hp L m0 q0 (fun j => bs.getD j false) (9 * nx) c ∧
          c.data.regs xF = 1 ∧ c.data.regs u1 = 2
      | 2 => SegSt w fp hp L m0 q0 (fun j => bs.getD j false) 0 c ∧
          c.data.regs xF = 0 ∧ c.data.regs u1 = 1
      | _ + 3 => False,
     fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  have hgoto : ∀ k c pc', Inv k c → Inv k (goto c pc') := by
    intro k c pc' h
    match k, h with
    | 0, h => exact (hI0 _).2 ((hI0 c).1 h)
    | 1, h => exact (hI1 _).2 ((hI1 c).1 h)
    | 2, h => exact (hI2 _).2 ((hI2 c).1 h)
    | k + 3, h => exact ((hI3 k c).1 h).elim
  have hcnd0 : ∀ c, c.pc = oH → Inv 0 c → condHolds c (.eq xF u1) = true := by
    intro c _ h
    obtain ⟨-, h1, h2⟩ := (hI0 c).1 h
    simp [condHolds, h1, h2]
  have hcndS : ∀ k c, c.pc = oH → Inv (k + 1) c → condHolds c (.eq xF u1) = false := by
    intro k c _ h
    match k, h with
    | 0, h =>
      obtain ⟨-, h1, h2⟩ := (hI1 c).1 h
      simp [condHolds, h1, h2]
    | 1, h =>
      obtain ⟨-, h1, h2⟩ := (hI2 c).1 h
      simp [condHolds, h1, h2]
    | k + 2, h => exact ((hI3 k c).1 h).elim
  have hκ : ∀ k c, Inv (k + 1) c → (fun c : RAMCfg numRegs => 2 - c.data.regs xF) c = k + 1 := by
    intro k c h
    match k, h with
    | 0, h =>
      obtain ⟨-, h1, -⟩ := (hI1 c).1 h
      simp only [h1]
    | 1, h =>
      obtain ⟨-, h1, -⟩ := (hI2 c).1 h
      simp only [h1]
    | k + 2, h => exact ((hI3 k c).1 h).elim
  have hB : ∀ k, ∃ g, DetB (spec := spec) w M p (oH + 1) 50 (Inv (k + 1)) g
      (fun _ c' => Inv k c') ((fun k => if k = 0 then ny * 38 + 13 else nx * 38 + 13) k) := by
    intro k
    match k with
    | 0 =>
      have hdy : (9 * nx + 9 * ny) / w ≤ (9 * nx + 9 * ny) / w := le_rfl
      obtain ⟨g, hg⟩ := catBody_det (spec := spec) (M := M) (oH + 1) dst hbody fp hp L m0 q0
        (fun j => bs.getD j false) (9 * nx) 1 v pb ny hw hv hpb hLy hd1 (by omega) (by omega)
        (fits_mono hfp (by omega)) (fits_mono hfp (by omega)) (fits_mono hfp (by omega))
        (fits_mono hfL (by omega)) (fits_two_pow_le hw (by norm_num))
        (fits_mono hfp (by omega)) (fits_mono hfL (by omega)) hfh
        (fun j hj => by
          have : j / w ≤ 9 * ny / w := Nat.div_le_div_right (by omega)
          omega)
      refine ⟨g, hg.mono' (fun c h => ?_) (fun c _ _ hq => ?_) (by simp)⟩
      · obtain ⟨h1, h2, -⟩ := (hI1 c).1 h
        exact ⟨h1, h2⟩
      · obtain ⟨hS, h1, h2⟩ := hq
        refine (hI0 _).2 ⟨segSt_congr hS rfl (fun j hj => ?_), h1, h2⟩
        by_cases hjx : j < 9 * nx
        · simp only [hjx, ite_true]
        · simp only [hjx, ite_false]
          rw [Nat.zero_add, hby (j - 9 * nx) (by omega),
            show 9 * nx + (j - 9 * nx) = j by omega]
    | 1 =>
      have hdx : (0 + 9 * nx) / w ≤ (9 * nx + 9 * ny) / w := Nat.div_le_div_right (by omega)
      obtain ⟨g, hg⟩ := catBody_det (spec := spec) (M := M) (oH + 1) dst hbody fp hp L m0 q0
        (fun j => bs.getD j false) 0 0 v pa nx hw hv (by rw [Nat.add_zero]; exact hpa) hLx hd1
        (by omega) (by omega)
        (fits_mono hfp (by omega)) (fits_mono hfp (by omega)) (fits_mono hfp (by omega))
        (fits_mono hfL (by omega)) (fits_two_pow_le hw (by norm_num))
        (fits_mono hfp (by omega)) (fits_mono hfL (by omega)) (fits_mono hfh (by omega))
        (fun j hj => by
          have : j / w ≤ 9 * nx / w := Nat.div_le_div_right (by omega)
          omega)
      refine ⟨g, hg.mono' (fun c h => ?_) (fun c _ _ hq => ?_) (by simp)⟩
      · obtain ⟨h1, h2, -⟩ := (hI2 c).1 h
        exact ⟨h1, h2⟩
      · obtain ⟨hS, h1, h2⟩ := hq
        refine (hI1 _).2 ⟨segSt_congr hS (Nat.zero_add _) (fun j hj => ?_), h1, h2⟩
        simp only [Nat.not_lt_zero, ite_false]
        rw [Nat.zero_add, Nat.sub_zero, hbx j (by omega)]
    | k + 2 =>
      exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) (oH + 1) 50 _ id
        (fun _ c' => Inv (k + 2) c')).mono' (fun c h => ((hI3 k c).1 h).elim)
        (fun _ _ _ h => h) le_rfl⟩
  obtain ⟨g, hg⟩ := det_loopK (spec := spec) (w := w) (M := M) (p := p)
    (fun k => if k = 0 then ny * 38 + 13 else nx * 38 + 13) (.eq xF u1) Inv
    (fun c => 2 - c.data.regs xF) hbr hj hgoto hcnd0 hcndS hκ hB 2
  refine ⟨g, hg.mono' (fun c h => (hI2 c).2 h) (fun c _ _ h => (hI0 _).1 h) ?_⟩
  rw [show (2 : Nat) = 0 + 1 + 1 from rfl, loopT_succ, loopT_succ, loopT_zero]
  simp
  omega

/-- Result store from a full fill state. -/
theorem catEnd_det (oF dst : Nat) (hb : BlockAt p oF (finCode dst)) (fp hp L hb0 : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (bs : List Bool) (f u : Nat) (hw : 16 ≤ w)
    (hL : bs.length = L) (hL1 : 1 ≤ L) (hlast : bs.getD (L - 1) false = false)
    (hdst : fp + dst < hb0) (hhb : hb0 ≤ hp) (hfL : Fits w L)
    (hfh : Fits w (hp + (L - 1) / w + 1 + 1)) (hfdst : Fits w (fp + dst)) :
    DetB (spec := spec) w M p oF 10
      (fun c => SegSt w fp hp L m0 q0 (fun j => bs.getD j false) (L - 1) c ∧
        c.data.regs xF = f ∧ c.data.regs u1 = u)
      (execs (finCode dst)) (fun _ c' => TailPost w fp hp hb0 dst m0 q0 L bs c') 10 := by
  have hw0 : 0 < w := by omega
  refine (fin_det (spec := spec) (M := M) oF dst hb fp hp L hw hL1 hfL hfdst hfh).mono'
    (fun c hc => ?_) (fun c _ hc hq => ?_) le_rfl
  · obtain ⟨⟨_, hF, hH, hW, _, _, _, _, _, hhd, _, _⟩, _, _⟩ := hc
    exact ⟨hF, hH, hW, hhd⟩
  · obtain ⟨⟨hq1, _, _, _, _, _, _, hP1, hlow1, hhd1, hbits1, hinv1⟩, _, _⟩ := hc
    obtain ⟨hq2, hF2, hH2, hm2⟩ := hq
    have hne : ∀ x, hp ≤ x → x ≠ fp + dst := fun x hx => by omega
    refine ⟨by rw [hq2, hq1], hF2, hH2, fun x hx hx' => ?_, ?_, ?_⟩
    · rw [hm2, Function.update_of_ne hx', hlow1 x hx]
    · rw [hm2, Function.update_self]
    · refine ⟨?_, le_rfl.trans' hhb |>.trans' le_rfl, by rw [hL], ?_⟩
      · rw [hm2, Function.update_of_ne (hne hp le_rfl), hhd1, hL]
      · rw [unpackWords_eq_iff_sb hw0]
        intro i hi
        have hsbe : sb w (Function.update c.data.mem (fp + dst) hp) (hp + 1) i =
            sb w c.data.mem (hp + 1) i := by
          unfold sb; rw [Function.update_of_ne (hne _ (Nat.le_add_right_of_le (Nat.le_succ hp)))]
        have hgd : bs[i] = bs.getD i false := by
          simp [List.getD, List.getElem?_eq_getElem hi]
        rw [hm2, hsbe, hgd]
        by_cases hiP : i < L - 1
        · rw [hbits1 i hiP]
        · have hiL : i = L - 1 := by omega
          subst hiL
          rw [hlast]
          unfold sb
          exact testBit_false_of_lt_pow hinv1 le_rfl

/-- **`cat`, shared loop**: pair `(pa, pb)` at `v = mem[fp + dst + 1]` with blobs `encode xs`,
`encode ys` ↦ fresh blob `encode (xs ++ ys)`. -/
theorem cat2_det (dst o : Nat) (hb : BlockAt p o (catFin2 w dst o))
    (fp hp hb0 v pa pb : Nat) (m0 : Nat → Nat) (q0 f0 : Nat) (xs ys : List (BitVec 8))
    (hw : 16 ≤ w) (hv : m0 (fp + (dst + 1)) = v) (hpa : m0 v = pa) (hpb : m0 (v + 1) = pb)
    (hvp : v + 2 ≤ hp)
    (hbx : BlobAt w m0 hb0 hp pa (BitCodec.encode xs))
    (hby : BlobAt w m0 hb0 hp pb (BitCodec.encode ys))
    (hdst : fp + (dst + 1) < hb0) (hhb : hb0 ≤ hp)
    (hfL : Fits w (9 * (xs.length + ys.length) + 1))
    (hfh : Fits w (hp + 9 * (xs.length + ys.length) / w + 1 + 1)) :
    ∃ g, DetB (spec := spec) w M p o 87 (ProPre fp hp m0 q0 f0) g
      (fun _ c' => TailPost w fp hp hb0 dst m0 q0 (9 * (xs ++ ys).length + 1)
        (BitCodec.encode (xs ++ ys)) c') ((xs.length + ys.length) * 38 + 66) := by
  have hw0 : 0 < w := by omega
  obtain ⟨hLx, hbx', hxh⟩ := blob_facts hw0 hbx
  obtain ⟨hLy, hby', hyh⟩ := blob_facts hw0 hby
  have hla : (xs ++ ys).length = xs.length + ys.length := List.length_append
  have hz3 := Nat.zero_le (9 * (xs.length + ys.length) / w)
  have hfp : Fits w hp := fits_mono hfh (by omega)
  have e9 : 9 * xs.length + 9 * ys.length = 9 * (xs.length + ys.length) := by omega
  rw [show 9 * (xs ++ ys).length + 1 = 9 * xs.length + 9 * ys.length + 1 by rw [hla]; omega]
  have hbP : BlockAt p o (proCat2 dst) := hb.left.left.left
  have hbS : BlockAt p (o + 12) (setupCode w) := by
    have h := hb.left.left.right
    rwa [proCat2_length] at h
  have hbL : BlockAt p (o + 25) (catLoop (o + 25) dst) := by
    have h := hb.left.right
    simp only [List.length_append, proCat2_length, setupCode_length] at h
    exact h
  have hbF : BlockAt p (o + 77) (finCode dst) := by
    have h := hb.right
    simp only [List.length_append, proCat2_length, setupCode_length, catLoop_length] at h
    exact h
  have hP := proCat2_det (spec := spec) (M := M) o dst hbP fp hp v pa pb
    (9 * xs.length + 1) (9 * ys.length + 1) f0 m0 q0 hw hv hpa hpb hLx hLy
    (fits_mono hfp (by omega)) (fits_mono hfp (by omega)) (fits_mono hfL (by omega))
  have hS := setup1_det (spec := spec) (M := M) (o + 12) hbS fp hp
    (9 * xs.length + 9 * ys.length + 1) 0 m0 q0 (fun j => (BitCodec.encode (xs ++ ys)).getD j false)
    hw (fits_mono hfh (by omega))
  obtain ⟨gL, hL⟩ := catLoop_det (spec := spec) (M := M) (o + 25) dst hbL fp hp
    (9 * xs.length + 9 * ys.length + 1) v pa pb xs.length ys.length m0 q0
    (BitCodec.encode (xs ++ ys)) hw hv hpa hpb hLx hLy (by omega) hvp hxh hyh
    (fits_mono hfh (by rw [e9]; omega)) (fits_mono hfL (by omega))
    (fun t ht => by
      rw [sb_blob_fl hw0 hbx t ht, enc_gD_fl _ (by rw [hla]; omega), fl_append,
        gD_app_l (by rw [fl_length]; omega)])
    (fun t ht => by
      rw [sb_blob_fl hw0 hby t ht, enc_gD_fl _ (by rw [hla]; omega), fl_append,
        gD_app_r (by rw [fl_length]; omega), fl_length,
        show 9 * xs.length + t - 9 * xs.length = t by omega])
  have hF := catEnd_det (spec := spec) (M := M) (o + 77) dst hbF fp hp
    (9 * xs.length + 9 * ys.length + 1) hb0 m0 q0 (BitCodec.encode (xs ++ ys)) 2 2 hw
    (by rw [enc_len, hla]; omega) (by omega)
    (by
      have := enc_gD_last (xs ++ ys)
      rw [hla] at this
      rw [show 9 * xs.length + 9 * ys.length + 1 - 1 = 9 * (xs.length + ys.length) by omega]
      exact this)
    (by omega) hhb (fits_mono hfL (by omega))
    (by rw [show 9 * xs.length + 9 * ys.length + 1 - 1 = 9 * (xs.length + ys.length) by omega]
        exact hfh)
    (fits_mono hfp (by omega))
  have h1 := det_seq hP hS (fun c _ _ hq => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq
    exact ⟨h1, h2, h3, h4, by rw [h5]; omega, h6⟩)
  have h2 := det_seq h1 hL (fun c _ _ hq => hq.2)
  have h3 := det_seq h2 hF (fun c _ _ hq => by
    obtain ⟨hS', h1', h2'⟩ := hq.2
    exact ⟨segSt_congr hS' (by omega) (fun _ _ => rfl), h1', h2'⟩)
  exact ⟨_, h3.mono' (fun c h => h) (fun c _ _ hq => hq.2) (by omega)⟩

end Blocks

end Computational.Proofs.WordRAM.Compile.Templates.CatLoop
