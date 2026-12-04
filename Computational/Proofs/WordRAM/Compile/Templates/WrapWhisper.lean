/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.BytesOps -- proof-setup: allow-public-import

/-!
# Macro-free `wrapWhisperWire` finisher (`wrapFin`, lane L1c), RAM level

Untrusted. `wrapFin w C c8 dst o` (85 instructions, `16 ≤ w`) maps the byte-list blob `xs` at
`v = mem[fp + dst + 1]` to a fresh byte-list blob encoding
`if xs.isEmpty then [] else c8 :: xs.take C`:

* `proWrap dst C` (19): loads `Lx = 9 n + 1`, computes `n = (Lx - 1) / 9`, non-emptiness bit
  `z = 1 - (1 - n)`, clamped count `n' = C - (C - n) = min C n`, result bit length
  `L = 9 n' + 9 z + 1`, and sets `xA = v + 1`, `xS = 0`, `xE = 9 n'`, `xF = z`;
* `setupCode w` (13): allocates the fresh blob header at `hp` (`xP = 0`);
* `midWrap c8` (5): skips `litCode (1 + 2 c8)` when `xF = xP` (`z = 0`, empty `xs`), or emits
  the literal prefix byte `c8` (`P = 9`) when `z = 1`;
* `tailCode` (48): copies `n'` fields (`0` when empty) and closes the blob.

Step bound `xs.length * 38 + 48` (`≤ bx xs.length = 38 * xs.length + 66`, `wrap_det`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.WrapWhisper

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xP xA xS xE xF u1 u2 u3 u4 u5
  fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_cons fl_length encode_eq_fl
  fl_take enc8_length SegSt)
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (ldArg litCode shape ProPre ProPost
  PassSt TailPost shape_det lit_det)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len enc_gD_fl enc_gD_last
  sb_blob_fl cons_lit gD_app_l gD_app_r gD_take blob_facts shape_pro shape_mid nil_mid)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode ite_true_det
  ite_false_det)

/-! ## 1. Code -/

/-- Prologue (19 instructions): compute `n = (Lx - 1) / 9`, `z = 1 - (1 - n)`, `n' = min C n`,
`L = 9 n' + 9 z + 1`, `xA = v + 1`, `xS = 0`, `xE = 9 n'`, `xF = z`. -/
@[expose] def proWrap (dst C : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++
  [.load u2 u1, .const u4 1, .bin .sub u2 u2 u4, .const u5 9, .bin .div u3 u2 u5,
   .bin .sub xF u4 u3, .bin .sub xF u4 xF,
   .const xS C, .bin .sub u2 xS u3, .bin .sub xS xS u2,
   .bin .mul xE xS u5, .bin .mul u2 xF u5,
   .bin .add u3 xE u2, .bin .add u3 u3 u4,
   .const xS 0, .bin .add xA u1 u4]

/-- Middle (5 instructions): skip `litCode` when `xF = xP` (`0`), else emit `c8`. -/
@[expose] def midWrap (c8 : BitVec 8) (oM : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq xF xP) (litCode (1 + 2 * c8.toNat)) [] oM

/-- Complete `wrapWhisperWire` finisher (85 instructions). -/
@[expose] def wrapFin (w C : Nat) (c8 : BitVec 8) (dst o : Nat) : List (RAMInstr numRegs) :=
  shape w (proWrap dst C) (midWrap c8) 5 dst o

@[simp] theorem proWrap_length (dst C : Nat) : (proWrap dst C).length = 19 := rfl
@[simp] theorem midWrap_length (c8 : BitVec 8) (oM : Nat) : (midWrap c8 oM).length = 5 := rfl
@[simp] theorem wrapFin_length (w C : Nat) (c8 : BitVec 8) (dst o : Nat) :
    (wrapFin w C c8 dst o).length = 85 := by simp [wrapFin, shape]

/-! ## 2. Blocks and finisher theorem -/

section Blocks

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private theorem passSt_goto {fp hp L : Nat} {m0 : Nat → Nat} {q0 : Nat} {cont : Nat → Bool}
    {P a S E f : Nat} (c : RAMCfg numRegs) (pc' : Nat)
    (h : PassSt w fp hp L m0 q0 cont P a S E f c) :
    PassSt w fp hp L m0 q0 cont P a S E f (goto c pc') := by
  simpa [PassSt, SegSt] using h

set_option linter.unusedSimpArgs false in
theorem proWrap_det (o dst C : Nat) (hb : BlockAt p o (proWrap dst C))
    (fp hp v n f0 : Nat) (m0 : Nat → Nat) (q0 : Nat) (hw : 16 ≤ w)
    (hv : m0 (fp + (dst + 1)) = v) (hLv : m0 v = 9 * n + 1)
    (hf1 : Fits w (fp + (dst + 1))) (hf2 : Fits w (v + 1))
    (hfL : Fits w (9 * n + 10)) (hfC : Fits w C) :
    let n' := C - (C - n)
    let z := 1 - (1 - n)
    DetB (spec := spec) w M p o 19 (ProPre fp hp m0 q0 f0) (execs (proWrap dst C))
      (fun _ c' => ProPost fp hp m0 q0 (9 * n' + 9 * z + 1) (v + 1) 0 (9 * n') z c') 19 := by
  intro n' z
  have hn_div : (9 * n + 1 - 1) / 9 = n := by omega
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (proWrap dst C) o hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨_, hF, _, hm, _⟩ := hc
    simp +decide only [proWrap, ldArg, List.cons_append, List.nil_append, SafeAll, Safe,
      execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
      ite_true, ite_false, hF, hm, hv, hLv, hn_div, true_and, and_true]
    exact ⟨fits_mono hf1 (by omega), hf1, fits_two_pow_le hw (by norm_num),
      fits_mono hfL (by omega), fits_two_pow_le hw (by norm_num), fits_mono hfL (by omega),
      fits_two_pow_le hw (by omega), fits_two_pow_le hw (by omega), hfC,
      fits_mono hfC (by omega), fits_mono hfC (by omega),
      fits_mono hfL (by omega), fits_two_pow_le hw (by omega),
      fits_mono hfL (by omega), fits_mono hfL (by omega),
      fits_two_pow_le hw (by norm_num), hf2⟩
  · obtain ⟨hq, hF, hH, hm, _⟩ := hc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (try simp +decide only [proWrap, ldArg, List.cons_append, List.nil_append,
      execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
      ite_true, ite_false, hH, hF, hm, hv, hLv, hn_div, execs_queries, hq])
    all_goals (dsimp only [n', z]; try omega)

theorem midWrap_empty_det (oM : Nat) (c8 : BitVec 8) (hb : BlockAt p oM (midWrap c8 oM))
    (fp hp : Nat) (m0 : Nat → Nat) (q0 a : Nat) :
    ∃ gm, DetB (spec := spec) w M p oM 5
      (PassSt w fp hp 1 m0 q0 (fun _ => false) 0 a 0 0 0) gm
      (fun _ c' => PassSt w fp hp 1 m0 q0 (fun _ => false) 0 a 0 (0 + 9 * 0) 0 c') 5 := by
  have hT := nil_mid (spec := spec) (w := w) (M := M) (p := p) (oM + 3 + 2) fp hp 1 m0 q0 a 0 0 0 0
    rfl
  obtain ⟨gm, hgm⟩ := ite_true_det (Pre := PassSt w fp hp 1 m0 q0 (fun _ => false) 0 a 0 0 0)
    (.eq xF xP) (litCode (1 + 2 * c8.toNat)) [] oM hb hT
    (fun c _ hc => by
      have hP := hc.1.2.2.2.2.2.2.2.1
      have hF := hc.2.2.2.2
      simp [condHolds, hF, hP])
    (fun c _ hc => passSt_goto c _ hc)
  exact ⟨gm, hgm.mono' (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩

theorem midWrap_cons_det (oM : Nat) (c8 : BitVec 8) (hb : BlockAt p oM (midWrap c8 oM))
    (fp hp L : Nat) (m0 : Nat → Nat) (q0 a N : Nat) (hw : 16 ≤ w) :
    ∃ gm, DetB (spec := spec) w M p oM 5
      (PassSt w fp hp L m0 q0 (fun _ => false) 0 a 0 (9 * N) 1) gm
      (fun _ c' => PassSt w fp hp L m0 q0 (fun i => (1 + 2 * c8.toNat).testBit i) 9 a 0 (0 + 9 * N)
        1 c') 5 := by
  have hg : 1 + 2 * c8.toNat < 512 := by have := c8.isLt; omega
  have hbE : BlockAt p (oM + 1) (litCode (1 + 2 * c8.toNat)) := by
    have h' : BlockAt p oM ([RAMInstr.branch (.eq xF xP) (oM + 3 + 2)] ++
        (litCode (1 + 2 * c8.toNat) ++ ([RAMInstr.jump (oM + 5)] ++ []))) := hb
    exact h'.right.left
  have hE := (lit_det (spec := spec) (M := M) (p := p) (oM + 1) (1 + 2 * c8.toNat) hbE fp hp L m0
    q0 a 0 (0 + 9 * N) 1 hw hg).mono'
    (Pre' := PassSt w fp hp L m0 q0 (fun _ => false) 0 a 0 (9 * N) 1)
    (fun c h => by rwa [Nat.zero_add])
    (fun _ _ _ h => h) le_rfl
  exact ite_false_det (Pre := PassSt w fp hp L m0 q0 (fun _ => false) 0 a 0 (9 * N) 1)
    (.eq xF xP) (litCode (1 + 2 * c8.toNat)) [] oM hb (fun c pc' h => passSt_goto c pc' h) hE
    (fun c _ hc => by
      have hP := hc.1.2.2.2.2.2.2.2.1
      have hF := hc.2.2.2.2
      simp [condHolds, hF, hP])
    (fun c _ hc => passSt_goto c _ hc)

/-- **`wrapFin`**: blob `encode xs` at `v = mem[fp + dst + 1]` ↦ fresh blob
`encode (if xs.isEmpty then [] else c8 :: xs.take C)`. -/
theorem wrap_det (dst o C : Nat) (c8 : BitVec 8) (hb : BlockAt p o (wrapFin w C c8 dst o))
    (fp hp hb0 v : Nat) (m0 : Nat → Nat) (q0 f0 : Nat) (xs : List (BitVec 8))
    (hw : 16 ≤ w) (hv : m0 (fp + (dst + 1)) = v)
    (hblob : BlobAt w m0 hb0 hp v (BitCodec.encode xs))
    (hdst : fp + dst < hb0) (hhb : hb0 ≤ hp)
    (hfL : Fits w (9 * xs.length + 10)) (hfC : Fits w C)
    (hfh : Fits w (hp + (9 * xs.length + 9) / w + 1 + 1)) :
    let out := if xs.isEmpty then [] else c8 :: xs.take C
    ∃ g, DetB (spec := spec) w M p o 85 (ProPre fp hp m0 q0 f0) g
      (fun _ c' => TailPost w fp hp hb0 dst m0 q0 (9 * out.length + 1) (BitCodec.encode out) c')
      (xs.length * 38 + 48) := by
  intro out
  have hw0 : 0 < w := by omega
  obtain ⟨hLv, hbv, hvh⟩ := blob_facts hw0 hblob
  have hz1 := Nat.zero_le ((9 * xs.length + 9) / w)
  have hz2 := Nat.zero_le (9 * xs.length / w)
  have hfp : Fits w hp := fits_mono hfh (by omega)
  have hpro := proWrap_det (spec := spec) (M := M) (p := p) o dst C (shape_pro hb) fp hp v
    xs.length f0 m0 q0 hw hv hLv (fits_mono hfp (by omega)) (fits_mono hfp (by omega)) hfL hfC
  cases xs with
  | nil =>
    simp only [List.length_nil, Nat.sub_zero, Nat.sub_self, Nat.mul_zero, Nat.add_zero] at hpro
    obtain ⟨gm, hmid⟩ := midWrap_empty_det (spec := spec) (w := w) (M := M) (p := p)
      (o + (proWrap dst C).length + 13) c8 (shape_mid hb) fp hp m0 q0 (v + 1)
    obtain ⟨g, hg'⟩ := shape_det (spec := spec) (M := M) (p := p) dst o (proWrap dst C)
      (midWrap c8) 5 rfl hb (ProPre fp hp m0 q0 f0) fp hp 1 hb0 m0 q0 (v + 1) 0 0 0
      (fun _ => false) 0 (v + 1) 0 0 0 (BitCodec.encode ([] : List (BitVec 8))) 19 5 gm
      hpro hmid hw (by rw [enc_len]; rfl) rfl
      (fun i hi => absurd hi (Nat.not_lt_zero _))
      (fun t ht => absurd ht (Nat.not_lt_zero _))
      (by have := enc_gD_last ([] : List (BitVec 8)); simpa using this)
      hdst hhb (fits_two_pow_le hw (by norm_num))
      (fits_mono hfp (by
        simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.zero_div] at hvh ⊢; omega))
      (fits_two_pow_le hw (by norm_num))
      (fits_mono hfh (by simp only [Nat.sub_self, Nat.zero_div]; omega))
      (fits_mono hfp (by omega))
      (fun i hi => absurd hi (Nat.not_lt_zero _))
    exact ⟨g, hg'.mono' (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩
  | cons x₀ tl =>
    set xs := x₀ :: tl
    have hn_pos : 1 ≤ xs.length := by simp [xs]
    have hz_eq : 1 - (1 - xs.length) = 1 := by omega
    set n' := C - (C - xs.length)
    have hn'_le : n' ≤ xs.length := by dsimp only [n']; omega
    have htk_len : (xs.take C).length = n' := by rw [List.length_take]; dsimp only [n']; omega
    have hout_eq : out = c8 :: xs.take C := rfl
    have hout_len : 9 * out.length + 1 = 9 * n' + 10 := by
      rw [hout_eq, List.length_cons, htk_len]; omega
    dsimp only at hpro
    rw [hz_eq, show 9 * n' + 9 * 1 + 1 = 9 * n' + 10 by omega] at hpro
    obtain ⟨gm, hmid⟩ := midWrap_cons_det (spec := spec) (w := w) (M := M) (p := p)
      (o + (proWrap dst C).length + 13) c8 (shape_mid hb) fp hp (9 * n' + 10) m0 q0 (v + 1) n' hw
    have hdiv1 : (9 * n' + 9) / w ≤ (9 * xs.length + 9) / w := Nat.div_le_div_right (by omega)
    have hdiv2 : 9 * n' / w ≤ 9 * xs.length / w := Nat.div_le_div_right (by omega)
    obtain ⟨g, hg'⟩ := shape_det (spec := spec) (M := M) (p := p) dst o (proWrap dst C)
      (midWrap c8) 5 rfl hb (ProPre fp hp m0 q0 f0) fp hp (9 * n' + 10) hb0 m0 q0 (v + 1) 0
      (9 * n') 1 (fun i => (1 + 2 * c8.toNat).testBit i) 9 (v + 1) 0 n' 1
      (BitCodec.encode (c8 :: xs.take C)) 19 5 gm hpro hmid hw
      (by rw [enc_len, List.length_cons, htk_len]; omega) (by omega)
      (fun i hi => cons_lit c8 (xs.take C) i hi)
      (fun t ht => by
        rw [Nat.zero_add, sb_blob_fl hw0 hblob t (by omega), encode_eq_fl (c8 :: xs.take C),
          fl_cons c8 (xs.take C), List.append_assoc,
          gD_app_r (by rw [List.length_cons, enc8_length]; omega),
          List.length_cons, enc8_length, show 9 + t - (8 + 1) = t by omega,
          gD_app_l (by rw [fl_length, htk_len]; omega), fl_take,
          gD_take (by dsimp only [n'] at ht; omega)])
      (by
        have := enc_gD_last (c8 :: xs.take C)
        rw [List.length_cons, htk_len] at this
        rw [show 9 * n' + 10 - 1 = 9 * (n' + 1) by omega]; exact this)
      hdst hhb
      (by rw [Nat.zero_add]; exact fits_mono hfL (by omega))
      (fits_mono hfp (by rw [Nat.zero_add]; omega))
      (fits_mono hfL (by omega))
      (by rw [show 9 * n' + 10 - 1 = 9 * n' + 9 by omega]; exact fits_mono hfh (by omega))
      (fits_mono hfp (by omega))
      (fun i hi => by
        have : i / w ≤ 9 * xs.length / w := Nat.div_le_div_right (by omega)
        omega)
    rw [hout_len, hout_eq]
    exact ⟨g, hg'.mono' (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩

end Blocks

end Computational.Proofs.WordRAM.Compile.Templates.WrapWhisper
