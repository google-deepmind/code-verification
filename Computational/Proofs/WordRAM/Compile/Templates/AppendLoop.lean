/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.CatLoop -- proof-setup: allow-public-import

/-!
# Shared-loop clamped `append` finisher (lane L1c), RAM level

Untrusted. `appFin K w dst o` (94 instructions) maps the pair `(pa, pb)` at
`v = mem[fp + dst + 1]` with blobs `encode xs`, `encode ys` to a fresh blob
`encode (xs ++ ys.take K)`. It is `Templates.CatLoop.catFin2` with the second count clamped:

* `proApp K` (15): `u3 := Lx + min (Ly - 1) (9 K)`, counter `xF := 0`;
* `setupCode w` (13): fresh blob at `hp`;
* `appLoop K` (56): `while xF ≠ u1 { appRe K; copyLoop; u1 := 2 }`, where `appRe K` (15) loads the
  source `mem[v + xF]` and sets the copy count `xE := e - (e - 9 K) * xF` (`e = 9 n` the source
  field bits), so pass `0` copies all of `xs` and pass `1` copies `9 min |ys| K` bits;
* `finCode dst` (10): result store (`CatLoop.catEnd_det`).

Time `38 (|xs| + min |ys| K) + 77` (`app2_det`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.AppendLoop

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond
  Fits)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT loopT_zero loopT_succ det_loopK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2
  u3 u4 u5 copyLoop copyLoop_length fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (setupCode finCode SegSt seg_loop
  setupCode_length finCode_length fl fl_append fl_length fl_take)
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (ldArg ProPre TailPost)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len enc_gD_fl enc_gD_last
  sb_blob_fl blob_facts gD_app_l gD_app_r)
open Computational.Proofs.WordRAM.Compile.Templates.CatLoop (segSt_congr setup1_det catEnd_det)

/-! ## 1. Code -/

/-- Prologue (15 instructions): `u3 := Lx + min (Ly - 1) (9 K)`, `xF := 0`. -/
@[expose] def proApp (K dst : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++
  [.load u2 u1, .load u2 u2, .const u4 1, .bin .add u1 u1 u4, .load u1 u1, .load u1 u1,
   .bin .sub u1 u1 u4, .const u5 (9 * K), .bin .sub u5 u1 u5, .bin .sub u1 u1 u5,
   .bin .add u3 u2 u1, .const xF 0]

/-- Re-load (15 instructions): source `s = mem[v + xF]`, window `[0, e - (e - 9 K) xF)` with
`e = Ls - 1`, `xF += 1`. -/
@[expose] def appRe (K dst : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++
  [.bin .add u1 u1 xF, .load u1 u1, .load u2 u1, .const u4 1, .bin .sub xE u2 u4,
   .const u2 (9 * K), .bin .sub u2 xE u2, .bin .mul u2 u2 xF, .bin .sub xE xE u2,
   .bin .add xA u1 u4, .const xS 0, .bin .add xF xF u4]

/-- Loop body (54 instructions). -/
@[expose] def appBody (K oB dst : Nat) : List (RAMInstr numRegs) :=
  appRe K dst ++ copyLoop (oB + 15) ++ [.const u1 2]

/-- The outer loop (56 instructions): exit once `xF = u1`. -/
@[expose] def appLoop (K oH dst : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xF u1) (oH + 54 + 2) :: appBody K (oH + 1) dst ++ [.jump oH]

/-- The clamped shared-loop `append` finisher (94 instructions). -/
@[expose] def appFin (K w dst o : Nat) : List (RAMInstr numRegs) :=
  proApp K dst ++ setupCode w ++ appLoop K (o + 28) dst ++ finCode dst

@[simp] theorem proApp_length (K dst : Nat) : (proApp K dst).length = 15 := rfl
@[simp] theorem appRe_length (K dst : Nat) : (appRe K dst).length = 15 := rfl
@[simp] theorem appBody_length (K oB dst : Nat) : (appBody K oB dst).length = 54 := rfl
@[simp] theorem appLoop_length (K oH dst : Nat) : (appLoop K oH dst).length = 56 := rfl
@[simp] theorem appFin_length (K w dst o : Nat) : (appFin K w dst o).length = 94 := rfl

theorem gD_take {l : List Bool} {n t : Nat} (h : t < n) :
    (l.take n).getD t false = l.getD t false := by
  simp [List.getD, List.getElem?_take_of_lt h]

/-! ## 2. Blocks -/

section Blocks

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

set_option linter.unusedSimpArgs false in
theorem proApp_det (K o dst : Nat) (hb : BlockAt p o (proApp K dst))
    (fp hp v pa pb Lx Ly m f0 : Nat) (m0 : Nat → Nat) (q0 : Nat) (hw : 16 ≤ w)
    (hv : m0 (fp + (dst + 1)) = v) (hpa : m0 v = pa)
    (hpb : m0 (v + 1) = pb) (hLx : m0 pa = Lx) (hLy : m0 pb = Ly)
    (hm : m = Ly - 1 - (Ly - 1 - 9 * K)) (hLy1 : 1 ≤ Ly)
    (hf1 : Fits w (fp + (dst + 1))) (hf2 : Fits w (v + 1)) (hfL : Fits w (Lx - 1 + Ly))
    (hfK : Fits w (9 * K)) :
    DetB (spec := spec) w M p o 15 (ProPre fp hp m0 q0 f0) (execs (proApp K dst))
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp ∧
        c'.data.mem = m0 ∧ c'.data.regs u3 = Lx + m ∧ c'.data.regs xF = 0) 15 := by
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (proApp K dst) o hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨hq, hF, hH, hm', hFf⟩ := hc
    simp +decide only [proApp, ldArg, List.cons_append, List.nil_append, SafeAll, Safe,
      execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
      ite_true, ite_false, hF, hm', hv, hpa, hpb, hLx, hLy, true_and, and_true]
    all_goals (try and_intros)
    all_goals first
      | (refine fits_two_pow_le hw ?_; norm_num; done)
      | exact hfK
      | (refine fits_mono hf1 ?_; omega)
      | (refine fits_mono hf2 ?_; omega)
      | (refine fits_mono hfL ?_; omega)
  · obtain ⟨hq, hF, hH, hm', hFf⟩ := hc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp +decide only [proApp, ldArg, List.cons_append, List.nil_append, execs_cons,
      execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true,
      ite_false, hH, hF, hm', hv, hpa, hpb, hLx, hLy, hFf, execs_queries, hq]
    omega

set_option linter.unusedSimpArgs false in
/-- Re-load: source `s = mem[v + i]` with `Ls = 9 n + 1`, pass `i ≤ 1`, window `9 n'`. -/
theorem appRe_det (K o dst : Nat) (hb : BlockAt p o (appRe K dst)) (fp hp L : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (cont : Nat → Bool) (P i v s n n' : Nat) (hw : 16 ≤ w)
    (hi : i ≤ 1) (hn' : 9 * n' = 9 * n - (9 * n - 9 * K) * i)
    (hv : m0 (fp + (dst + 1)) = v) (hs : m0 (v + i) = s) (hn : m0 s = 9 * n + 1)
    (hd1 : fp + (dst + 1) < hp) (hvi : v + i < hp) (hsp : s < hp)
    (hf1 : Fits w (fp + (dst + 1))) (hfvi : Fits w (v + i)) (hfs : Fits w (s + 1))
    (hfn : Fits w (9 * n + 1)) (hfK : Fits w (9 * K)) :
    DetB (spec := spec) w M p o 15
      (fun c => SegSt w fp hp L m0 q0 cont P c ∧ c.data.regs xF = i) (execs (appRe K dst))
      (fun _ c' => SegSt w fp hp L m0 q0 cont P c' ∧ c'.data.regs xA = s + 1 ∧
        c'.data.regs xS = 0 ∧ c'.data.regs xE = 0 + 9 * n' ∧ c'.data.regs xF = i + 1) 15 := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals
    refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (appRe K dst) o hb).mono'
      (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
    · obtain ⟨⟨-, hF, -, -, -, -, -, -, hlow, -⟩, hFf⟩ := hc
      have h1 : c.data.mem (fp + (dst + 1)) = v := by rw [hlow _ hd1, hv]
      have h2 := hlow _ hvi
      have h3 : c.data.mem s = 9 * n + 1 := by rw [hlow _ hsp, hn]
      rw [hs] at h2
      simp +decide only [appRe, ldArg, List.cons_append, List.nil_append, SafeAll, Safe,
        execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
        ite_true, ite_false, hF, hFf, h1, h2, h3, Nat.mul_zero, Nat.mul_one,
        true_and, and_true]
      all_goals (try and_intros)
      all_goals first
        | (refine fits_two_pow_le hw ?_; norm_num; done)
        | exact hfK
        | (refine fits_mono hf1 ?_; omega)
        | (refine fits_mono hfvi ?_; omega)
        | (refine fits_mono hfs ?_; omega)
        | (refine fits_mono hfn ?_; omega)
    · obtain ⟨⟨hq, hF, hH, hW, hMk, hB, hD, hP, hlow, hhd, hbits, hinv⟩, hFf⟩ := hc
      have h1 : c.data.mem (fp + (dst + 1)) = v := by rw [hlow _ hd1, hv]
      have h2 := hlow _ hvi
      have h3 : c.data.mem s = 9 * n + 1 := by rw [hlow _ hsp, hn]
      rw [hs] at h2
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      all_goals (try simp +decide only [appRe, ldArg, List.cons_append, List.nil_append,
        execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
        ite_true, ite_false, hq, hF, hH, hW, hMk, hB, hD, hP, hFf, h1, h2, h3,
        Nat.mul_zero, Nat.mul_one, execs_queries])
      all_goals (try assumption)
      all_goals omega

set_option linter.unusedSimpArgs false in
/-- One loop iteration: re-load source `s = mem[v + i]`, copy its first `9 n'` field bits. -/
theorem appBody_det (K oB dst : Nat) (hb : BlockAt p oB (appBody K oB dst)) (fp hp L : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (cont : Nat → Bool) (P i v s n n' : Nat) (hw : 16 ≤ w)
    (hi : i ≤ 1) (hn' : 9 * n' = 9 * n - (9 * n - 9 * K) * i) (hnn : n' ≤ n)
    (hv : m0 (fp + (dst + 1)) = v) (hs : m0 (v + i) = s) (hn : m0 s = 9 * n + 1)
    (hd1 : fp + (dst + 1) < hp) (hvi : v + i < hp) (hsp : s < hp)
    (hf1 : Fits w (fp + (dst + 1))) (hfvi : Fits w (v + i)) (hfs : Fits w (s + 1))
    (hfn : Fits w (9 * n + 1)) (hfK : Fits w (9 * K))
    (hfa : Fits w (s + 1 + 9 * n' / w + 1)) (hfP : Fits w (P + 9 * n'))
    (hfd : Fits w (hp + 1 + (P + 9 * n') / w + 1))
    (hsrc : ∀ j, j < 9 * n' → s + 1 + j / w < hp) :
    ∃ g, DetB (spec := spec) w M p oB 54
      (fun c => SegSt w fp hp L m0 q0 cont P c ∧ c.data.regs xF = i) g
      (fun _ c' => SegSt w fp hp L m0 q0
          (fun j => if j < P then cont j else sb w m0 (s + 1) (0 + (j - P))) (P + 9 * n') c' ∧
        c'.data.regs xF = i + 1 ∧ c'.data.regs u1 = 2) (n' * 38 + 17) := by
  have hb1 : BlockAt p oB (appRe K dst) := hb.left.left
  have hb2 : BlockAt p (oB + 15) (copyLoop (oB + 15)) := by
    have h := hb.left.right
    rwa [appRe_length] at h
  have hb3 : BlockAt p (oB + 53) [RAMInstr.const u1 2] := by
    have h := hb.right
    simp only [List.length_append, appRe_length, copyLoop_length] at h
    exact h
  have h1 := appRe_det (spec := spec) (M := M) K oB dst hb1 fp hp L m0 q0 cont P i v s n n' hw hi
    hn' hv hs hn hd1 hvi hsp hf1 hfvi hfs hfn hfK
  obtain ⟨g2, h2⟩ := seg_loop (spec := spec) (M := M) (oB + 15) hb2 fp hp L m0 q0 cont P (s + 1)
    0 n' (i + 1) hw (by rw [Nat.zero_add]; exact fits_mono hfn (by omega))
    (by rw [Nat.zero_add]; exact hfa) hfP hfd (fun j hj => hsrc j (by omega))
  have h3 : DetB (spec := spec) w M p (oB + 53) 1
      (fun c => SegSt w fp hp L m0 q0
          (fun j => if j < P then cont j else sb w m0 (s + 1) (0 + (j - P))) (P + 9 * n') c ∧
        c.data.regs xF = i + 1)
      (execs [RAMInstr.const u1 2])
      (fun _ c' => SegSt w fp hp L m0 q0
          (fun j => if j < P then cont j else sb w m0 (s + 1) (0 + (j - P))) (P + 9 * n') c' ∧
        c'.data.regs xF = i + 1 ∧ c'.data.regs u1 = 2) 1 := by
    refine (det_straight (spec := spec) (w := w) (M := M) (p := p) [RAMInstr.const u1 2]
      (oB + 53) hb3).mono' (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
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

/-- **The outer loop**: two iterations, over `pa` (`9 nx` field bits) then the first `9 ny'` field
bits of `pb` (`ny' = min ny K`). -/
theorem appLoop_det (K oH dst : Nat) (hb : BlockAt p oH (appLoop K oH dst))
    (fp hp L v pa pb nx ny : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List Bool) (hw : 16 ≤ w)
    (hv : m0 (fp + (dst + 1)) = v) (hpa : m0 v = pa) (hpb : m0 (v + 1) = pb)
    (hLx : m0 pa = 9 * nx + 1) (hLy : m0 pb = 9 * ny + 1)
    (hd1 : fp + (dst + 1) < hp) (hvp : v + 2 ≤ hp)
    (hpah : pa + 1 + 9 * nx / w + 1 ≤ hp) (hpbh : pb + 1 + 9 * ny / w + 1 ≤ hp)
    (hfh : Fits w (hp + 1 + (9 * nx + 9 * min ny K) / w + 1))
    (hfL : Fits w (9 * nx + 9 * ny + 1)) (hfK : Fits w (9 * K))
    (hbx : ∀ t, t < 9 * nx → sb w m0 (pa + 1) t = bs.getD t false)
    (hby : ∀ t, t < 9 * min ny K → sb w m0 (pb + 1) t = bs.getD (9 * nx + t) false) :
    ∃ g, DetB (spec := spec) w M p oH 56
      (fun c => SegSt w fp hp L m0 q0 (fun j => bs.getD j false) 0 c ∧ c.data.regs xF = 0 ∧
        c.data.regs u1 = 1) g
      (fun _ c' => SegSt w fp hp L m0 q0 (fun j => bs.getD j false) (9 * nx + 9 * min ny K) c' ∧
        c'.data.regs xF = 2 ∧ c'.data.regs u1 = 2)
      ((nx + min ny K) * 38 + 39) := by
  have hb' : BlockAt p oH ([RAMInstr.branch (.eq xF u1) (oH + 54 + 2)] ++
      (appBody K (oH + 1) dst ++ [RAMInstr.jump oH])) := hb
  have hbr : p[oH]? = some (.branch (.eq xF u1) (oH + 54 + 2)) := hb'.left.singleton
  have hj : p[oH + 1 + 54]? = some (.jump oH) := by
    have h := hb'.right.right
    simp only [List.length_singleton, appBody_length] at h
    exact h.singleton
  have hbody : BlockAt p (oH + 1) (appBody K (oH + 1) dst) := by
    have h := hb'.right.left
    simp only [List.length_singleton] at h
    exact h
  have hmn := Nat.min_le_left ny K
  have hmK := Nat.min_le_right ny K
  have hz1 := Nat.zero_le (9 * nx / w)
  have hz2 := Nat.zero_le (9 * ny / w)
  have hz3 := Nat.zero_le ((9 * nx + 9 * min ny K) / w)
  have hz4 := Nat.zero_le ((0 + 9 * nx) / w)
  have hfp : Fits w hp := fits_mono hfh (by omega)
  obtain ⟨Inv, hI0, hI1, hI2, hI3⟩ : ∃ Inv : Nat → RAMCfg numRegs → Prop,
      (∀ c, Inv 0 c ↔ (SegSt w fp hp L m0 q0 (fun j => bs.getD j false) (9 * nx + 9 * min ny K) c ∧
        c.data.regs xF = 2 ∧ c.data.regs u1 = 2)) ∧
      (∀ c, Inv 1 c ↔ (SegSt w fp hp L m0 q0 (fun j => bs.getD j false) (9 * nx) c ∧
        c.data.regs xF = 1 ∧ c.data.regs u1 = 2)) ∧
      (∀ c, Inv 2 c ↔ (SegSt w fp hp L m0 q0 (fun j => bs.getD j false) 0 c ∧
        c.data.regs xF = 0 ∧ c.data.regs u1 = 1)) ∧
      (∀ k c, Inv (k + 3) c ↔ False) :=
    ⟨fun k c => match k with
      | 0 => SegSt w fp hp L m0 q0 (fun j => bs.getD j false) (9 * nx + 9 * min ny K) c ∧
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
  have hB : ∀ k, ∃ g, DetB (spec := spec) w M p (oH + 1) 54 (Inv (k + 1)) g
      (fun _ c' => Inv k c')
      ((fun k => if k = 0 then min ny K * 38 + 17 else nx * 38 + 17) k) := by
    intro k
    match k with
    | 0 =>
      have hdy : (9 * nx + 9 * min ny K) / w ≤ (9 * nx + 9 * min ny K) / w := le_rfl
      have hdy' : 9 * min ny K / w ≤ 9 * ny / w := Nat.div_le_div_right (by omega)
      obtain ⟨g, hg⟩ := appBody_det (spec := spec) (M := M) K (oH + 1) dst hbody fp hp L m0 q0
        (fun j => bs.getD j false) (9 * nx) 1 v pb ny (min ny K) hw le_rfl (by omega) hmn
        hv hpb hLy hd1 (by omega) (by omega)
        (fits_mono hfp (by omega)) (fits_mono hfp (by omega)) (fits_mono hfp (by omega))
        (fits_mono hfL (by omega)) hfK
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
      have hdx : (0 + 9 * nx) / w ≤ (9 * nx + 9 * min ny K) / w := Nat.div_le_div_right (by omega)
      obtain ⟨g, hg⟩ := appBody_det (spec := spec) (M := M) K (oH + 1) dst hbody fp hp L m0 q0
        (fun j => bs.getD j false) 0 0 v pa nx nx hw (Nat.zero_le _) (by omega) le_rfl hv
        (by rw [Nat.add_zero]; exact hpa) hLx hd1
        (by omega) (by omega)
        (fits_mono hfp (by omega)) (fits_mono hfp (by omega)) (fits_mono hfp (by omega))
        (fits_mono hfL (by omega)) hfK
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
      exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) (oH + 1) 54 _ id
        (fun _ c' => Inv (k + 2) c')).mono' (fun c h => ((hI3 k c).1 h).elim)
        (fun _ _ _ h => h) le_rfl⟩
  obtain ⟨g, hg⟩ := det_loopK (spec := spec) (w := w) (M := M) (p := p)
    (fun k => if k = 0 then min ny K * 38 + 17 else nx * 38 + 17) (.eq xF u1) Inv
    (fun c => 2 - c.data.regs xF) hbr hj hgoto hcnd0 hcndS hκ hB 2
  refine ⟨g, hg.mono' (fun c h => (hI2 c).2 h) (fun c _ _ h => (hI0 _).1 h) ?_⟩
  rw [show (2 : Nat) = 0 + 1 + 1 from rfl, loopT_succ, loopT_succ, loopT_zero]
  simp
  omega

/-- **Clamped `append`, shared loop**: pair `(pa, pb)` at `v = mem[fp + dst + 1]` with blobs
`encode xs`, `encode ys` ↦ fresh blob `encode (xs ++ ys.take K)`. -/
theorem app2_det (K dst o : Nat) (hb : BlockAt p o (appFin K w dst o))
    (fp hp hb0 v pa pb : Nat) (m0 : Nat → Nat) (q0 f0 : Nat) (xs ys : List (BitVec 8))
    (hw : 16 ≤ w) (hv : m0 (fp + (dst + 1)) = v) (hpa : m0 v = pa) (hpb : m0 (v + 1) = pb)
    (hvp : v + 2 ≤ hp)
    (hbx : BlobAt w m0 hb0 hp pa (BitCodec.encode xs))
    (hby : BlobAt w m0 hb0 hp pb (BitCodec.encode ys))
    (hdst : fp + (dst + 1) < hb0) (hhb : hb0 ≤ hp)
    (hfL : Fits w (9 * (xs.length + ys.length) + 1)) (hfK : Fits w (9 * K))
    (hfh : Fits w (hp + 9 * (xs.length + ys.length) / w + 1 + 1)) :
    ∃ g, DetB (spec := spec) w M p o 94 (ProPre fp hp m0 q0 f0) g
      (fun _ c' => TailPost w fp hp hb0 dst m0 q0 (9 * (xs ++ ys.take K).length + 1)
        (BitCodec.encode (xs ++ ys.take K)) c') ((xs.length + min ys.length K) * 38 + 77) := by
  have hw0 : 0 < w := by omega
  obtain ⟨hLx, hbx', hxh⟩ := blob_facts hw0 hbx
  obtain ⟨hLy, hby', hyh⟩ := blob_facts hw0 hby
  set ny' := min ys.length K with hny'
  have hmn : ny' ≤ ys.length := Nat.min_le_left _ _
  have hmK : ny' ≤ K := Nat.min_le_right _ _
  have htk : (ys.take K).length = ny' := by rw [List.length_take, Nat.min_comm]
  have hla : (xs ++ ys.take K).length = xs.length + ny' := by rw [List.length_append, htk]
  have hz3 := Nat.zero_le (9 * (xs.length + ys.length) / w)
  have hdv : 9 * (xs.length + ny') / w ≤ 9 * (xs.length + ys.length) / w :=
    Nat.div_le_div_right (by omega)
  have hfp : Fits w hp := fits_mono hfh (by omega)
  have e9 : 9 * xs.length + 9 * ny' = 9 * (xs.length + ny') := by omega
  rw [show 9 * (xs ++ ys.take K).length + 1 = 9 * xs.length + 9 * ny' + 1 by rw [hla]; omega]
  have hbP : BlockAt p o (proApp K dst) := hb.left.left.left
  have hbS : BlockAt p (o + 15) (setupCode w) := by
    have h := hb.left.left.right
    rwa [proApp_length] at h
  have hbL : BlockAt p (o + 28) (appLoop K (o + 28) dst) := by
    have h := hb.left.right
    simp only [List.length_append, proApp_length, setupCode_length] at h
    exact h
  have hbF : BlockAt p (o + 84) (finCode dst) := by
    have h := hb.right
    simp only [List.length_append, proApp_length, setupCode_length, appLoop_length] at h
    exact h
  have hP := proApp_det (spec := spec) (M := M) K o dst hbP fp hp v pa pb
    (9 * xs.length + 1) (9 * ys.length + 1) (9 * ny') f0 m0 q0 hw hv hpa hpb hLx hLy
    (by omega) (by omega) (fits_mono hfp (by omega)) (fits_mono hfp (by omega))
    (fits_mono hfL (by omega))
    hfK
  have hS := setup1_det (spec := spec) (M := M) (o + 15) hbS fp hp
    (9 * xs.length + 9 * ny' + 1) 0 m0 q0
    (fun j => (BitCodec.encode (xs ++ ys.take K)).getD j false) hw (fits_mono hfh (by omega))
  obtain ⟨gL, hL⟩ := appLoop_det (spec := spec) (M := M) K (o + 28) dst hbL fp hp
    (9 * xs.length + 9 * ny' + 1) v pa pb xs.length ys.length m0 q0
    (BitCodec.encode (xs ++ ys.take K)) hw hv hpa hpb hLx hLy (by omega) hvp hxh hyh
    (fits_mono hfh (by rw [e9]; omega)) (fits_mono hfL (by omega)) hfK
    (fun t ht => by
      rw [sb_blob_fl hw0 hbx t ht, enc_gD_fl _ (by rw [hla]; omega), fl_append,
        gD_app_l (by rw [fl_length]; omega)])
    (fun t ht => by
      rw [sb_blob_fl hw0 hby t (by omega), enc_gD_fl _ (by rw [hla]; omega), fl_append,
        gD_app_r (by rw [fl_length]; omega), fl_length,
        show 9 * xs.length + t - 9 * xs.length = t by omega, fl_take, gD_take (by omega)])
  have hF := catEnd_det (spec := spec) (M := M) (o + 84) dst hbF fp hp
    (9 * xs.length + 9 * ny' + 1) hb0 m0 q0 (BitCodec.encode (xs ++ ys.take K)) 2 2 hw
    (by rw [enc_len, hla]; omega) (by omega)
    (by
      have := enc_gD_last (xs ++ ys.take K)
      rw [hla] at this
      rw [show 9 * xs.length + 9 * ny' + 1 - 1 = 9 * (xs.length + ny') by omega]
      exact this)
    (by omega) hhb (fits_mono hfL (by omega))
    (by rw [show 9 * xs.length + 9 * ny' + 1 - 1 = 9 * (xs.length + ny') by omega]
        exact fits_mono hfh (by omega))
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

end Computational.Proofs.WordRAM.Compile.Templates.AppendLoop
