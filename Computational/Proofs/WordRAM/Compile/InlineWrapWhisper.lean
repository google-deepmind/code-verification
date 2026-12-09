/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBytesOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Basic -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline
meta import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec

/-!
# Inline `wrapWhisperWire` entry & unified `DetBT4` finisher (lane L1c)

Untrusted. Macro-free inline entry for `AtomicPureOp.wrapWhisperWire`, combining `wrapFin`
(85 instructions, `16 ≤ w`) with a unified `DetBT4` proof (`wrap_detBT4`) yielding `OK` and `OKT`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineWrapWhisper

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp atomicSig atomicPureOps bits)
open CryptoVerification.E2E (wireWhisper)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regFp regHp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP GenW genW_un)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (genW_mono_L)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (QFree)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.Templates.FinVal (castDomBase)
open Computational.Proofs.WordRAM.Compile.InlineConvOps (castCodBase)
open Computational.Proofs.WordRAM.Compile.InlineBytesOps (bx capK take_capK fits_capK bx_le_io
  det_lift finPost_of_tail)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xP xA xS xE xF u1 u2 u3 u4 u5
  fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl_cons fl_length encode_eq_fl
  fl_take enc8_length SegSt)
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (ldArg litCode shape ProPre ProPost
  PassSt TailPost)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len enc_gD_last sb_blob_fl
  cons_lit gD_app_l gD_app_r gD_take blob_facts shape_pro shape_mid)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode detBT4Ex_of_detTAt
  detTAt_done detTAt_ite_true detTAt_ite_false detTAt_step_detBT4_end litCode_detBT4
  shape_detBT4 csym_reg_keep detTAt_csym_ns_end)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (GenOKT GenOKT.of_genOK genTouched_un
  InlineOp.OKT InlineTbl.OKT)
open Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4 (DetBT4Ex)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline (singleTbl_OK singleTbl_bnd)

/-! ## 1. Finisher code & unified `DetBT4` proof -/

section Finisher

@[expose] def proWrap (dst C : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++
  [.load u2 u1, .const u4 1, .bin .sub u2 u2 u4, .const u5 9, .bin .div u3 u2 u5,
   .bin .sub xF u4 u3, .bin .sub xF u4 xF, .const xS C, .bin .sub u2 xS u3, .bin .sub xS xS u2,
   .bin .mul xE xS u5, .bin .mul u2 xF u5, .bin .add u3 xE u2, .bin .add u3 u3 u4,
   .const xS 0, .bin .add xA u1 u4]

@[expose] def midWrap (c8 : BitVec 8) (oM : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq xF xP) (litCode (1 + 2 * c8.toNat)) [] oM

@[expose] def wrapFin (w C : Nat) (c8 : BitVec 8) (dst o : Nat) : List (RAMInstr numRegs) :=
  shape w (proWrap dst C) (midWrap c8) 5 dst o

@[simp] theorem proWrap_length (dst C : Nat) : (proWrap dst C).length = 19 := rfl
@[simp] theorem midWrap_length (c8 : BitVec 8) (oM : Nat) : (midWrap c8 oM).length = 5 := rfl
@[simp] theorem wrapFin_length (w C : Nat) (c8 : BitVec 8) (dst o : Nat) :
    (wrapFin w C c8 dst o).length = 85 := by simp [wrapFin, shape]

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

private theorem passSt_goto {fp hp L : Nat} {m0 : Nat → Nat} {q0 : Nat} {cont : Nat → Bool}
    {P a S E f : Nat} (c : RAMCfg numRegs) (pc' : Nat)
    (h : PassSt w fp hp L m0 q0 cont P a S E f c) :
    PassSt w fp hp L m0 q0 cont P a S E f (goto c pc') := by
  simpa [PassSt, Templates.BlobCopy.SegPre, SegSt, goto] using h

private theorem proWrap_detBT4Ex {Nbound : Nat} (o dst C : Nat) (hb : BlockAt p o (proWrap dst C))
    (fp hp v n f0 B : Nat) (m0 : Nat → Nat) (q0 : Nat) (hw : 16 ≤ w)
    (hv : m0 (fp + (dst + 1)) = v) (hLv : m0 v = 9 * n + 1)
    (hf1 : Fits w (fp + (dst + 1))) (hf2 : Fits w (v + 1))
    (hfL : Fits w (9 * n + 10)) (hfC : Fits w C)
    (hB1 : fp + (dst + 1) < B) (hBv : v < B) (hN : max (max (dst + 1) C) 9 ≤ Nbound) :
    let n' := C - (C - n); let z := 1 - (1 - n)
    DetBT4Ex (spec := spec) w M p o (proWrap dst C) Nbound (ProPre fp hp m0 q0 f0)
      (fun _ c' => ProPost fp hp m0 q0 (9 * n' + 9 * z + 1) (v + 1) 0 (9 * n') z c')
      19 (fun _ => B) := by
  intro n' z; have hn_div : (9 * n + 1 - 1) / 9 = n := by omega
  refine detBT4Ex_of_detTAt hb (by ram_smallp [proWrap, ldArg]) (by ram_qfree [proWrap, ldArg])
    fun c ⟨hq, hF, hH, hm, _⟩ => detTAt_csym_ns_end (L := (proWrap dst C).length) hb
      (by dsimp only [proWrap, ldArg]; csym_run)
      (by csym_eval [hF, hm, hv, hLv, hn_div]
          (try repeat' with_reducible refine And.intro ?_ ?_)
          all_goals first
            | exact hf2 | exact hf1 | exact hfC | (apply fits_two_pow_le hw; omega)
            | (apply fits_mono hfL; omega) | (apply fits_mono hfC; omega) | (apply fits_mono hf1; omega))
      (by csym_eval [hF, hm, hv]; exact ⟨hBv, hB1⟩)
      (fun c' hq' hr' hm' => ⟨hq'.trans hq, (csym_reg_keep hr' regFp).trans hF,
        (csym_reg_keep hr' regHp).trans hH, hm'.trans hm,
        by csym_reg hr' [hF, hm, hv, hLv, hn_div]; dsimp only [n', z]; omega,
        by csym_reg hr' [hF, hm, hv], by csym_reg hr' [],
        by csym_reg hr' [hF, hm, hv, hLv, hn_div]; dsimp only [n']; omega,
        by csym_reg hr' [hF, hm, hv, hLv, hn_div]; rfl⟩)
      (by rfl) rfl (by simp [proWrap, ldArg])

private theorem wrap_detBT4 (dst o C : Nat) (c8 : BitVec 8) (hb : BlockAt p o (wrapFin w C c8 dst o))
    (fp hp hb0 v : Nat) (m0 : Nat → Nat) (q0 f0 : Nat) (xs : List (BitVec 8))
    (hw : 16 ≤ w) (hv : m0 (fp + (dst + 1)) = v)
    (hblob : BlobAt w m0 hb0 hp v (BitCodec.encode xs)) (hdst : fp + dst + 2 ≤ hb0) (hhb : hb0 ≤ hp)
    (hfL : Fits w (9 * xs.length + 10)) (hfC : Fits w C)
    (hfh : Fits w (hp + (9 * xs.length + 9) / w + 1 + 1)) :
    let out := if xs.isEmpty then [] else c8 :: xs.take C
    let Nmax := max (max w (max (max (dst + 1) C) (o + 85))) (1 + 2 * c8.toNat + 9)
    DetBT4Ex (spec := spec) w M p o (wrapFin w C c8 dst o) Nmax (ProPre fp hp m0 q0 f0)
      (fun _ c' => TailPost w fp hp hb0 dst m0 q0 (9 * out.length + 1) (BitCodec.encode out) c')
      (xs.length * 38 + 48) (fun _ => hp + bx xs.length) := by
  intro out Nmax; have hw0 : 0 < w := by omega
  obtain ⟨hLv, _, hvh⟩ := blob_facts hw0 hblob
  have hz1 := Nat.zero_le ((9 * xs.length + 9) / w); have hz2 := Nat.zero_le (9 * xs.length / w)
  have hd_le := Nat.div_le_self (9 * xs.length + 9) w; have hfp : Fits w hp := fits_mono hfh (by omega)
  have hpro := proWrap_detBT4Ex (spec := spec) (M := M) (Nbound := Nmax) o dst C (shape_pro hb)
    fp hp v xs.length f0 (hp + bx xs.length) m0 q0 hw hv hLv (fits_mono hfp (by omega))
    (fits_mono hfp (by omega)) hfL hfC (by unfold bx; omega) (by unfold bx; omega) (by omega)
  have hmidS : SmallP Nmax (midWrap c8 (o + (proWrap dst C).length + 13)) := by
    dsimp only [Nmax]; ram_smallp [midWrap, iteCode, litCode, proWrap, ldArg]
  have hmidQ : QFree (midWrap c8 (o + (proWrap dst C).length + 13)) := by
    ram_qfree [midWrap, iteCode, litCode]
  cases xs with
  | nil =>
    simp only [List.length_nil, Nat.sub_zero, Nat.sub_self, Nat.mul_zero, Nat.add_zero] at hpro
    have hmid := detBT4Ex_of_detTAt (w := w) (spec := spec) (M := M) (shape_mid hb) hmidS hmidQ
      (Pre := PassSt w fp hp 1 m0 q0 (fun _ => false) 0 (v + 1) 0 0 0)
      (Q := fun _ c' => PassSt w fp hp 1 m0 q0 (fun _ => false) 0 (v + 1) 0 (0 + 9 * 0) 0 c')
      (T := 5) (B := fun _ => hp + bx 0) fun _ hc =>
        detTAt_ite_true (w := w) (spec := spec) (M := M) (shape_mid hb) (by simp [condHolds, hc.1.2.2.2.2.2.2.2.1, hc.2.2.2.2])
          (fun _ => detTAt_done (passSt_goto _ _ hc)) rfl (by omega)
    exact (shape_detBT4 (spec := spec) (M := M) (Nbound := Nmax) dst o (proWrap dst C)
      (midWrap c8) 5 rfl hb (ProPre fp hp m0 q0 f0) fp hp 1 hb0 (hp + bx 0) m0 q0 (v + 1) 0 0 0
      (fun _ => false) 0 (v + 1) 0 0 0 (BitCodec.encode ([] : List (BitVec 8))) 19 5 hpro hmid hw
      (by rw [enc_len]; rfl) rfl (fun _ hi => absurd hi (Nat.not_lt_zero _))
      (fun _ ht => absurd ht (Nat.not_lt_zero _)) (by simpa using enc_gD_last ([] : List (BitVec 8)))
      (by omega) hhb (fits_two_pow_le hw (by decide))
      (fits_mono hfp (by simp at hvh ⊢; omega)) (fits_two_pow_le hw (by decide))
      (fits_mono hfh (by simp)) (fits_mono hfp (by omega))
      (fun _ hi => absurd hi (Nat.not_lt_zero _)) (by unfold bx; simp)
      (by dsimp only [Nmax]; simp [proWrap, ldArg]; omega)).mono
      (fun _ h => h) (fun _ _ _ _ h => h) (by omega) (fun _ _ _ => le_rfl) le_rfl
  | cons x₀ tl =>
    set xs := x₀ :: tl; set n' := C - (C - xs.length)
    have hn_pos : 1 ≤ xs.length := by simp [xs]
    have htk_len : (xs.take C).length = n' := by rw [List.length_take]; dsimp only [n']; omega
    have hout_len : 9 * out.length + 1 = 9 * n' + 10 := by dsimp only [out, n', xs]; rw [List.isEmpty_cons]; simp [List.length_take]; omega
    dsimp only at hpro; rw [show 1 - (1 - xs.length) = 1 by omega, show 9 * n' + 9 * 1 + 1 = 9 * n' + 10 by omega] at hpro
    have hmid := detBT4Ex_of_detTAt (shape_mid hb) hmidS hmidQ
      (Pre := PassSt w fp hp (9 * n' + 10) m0 q0 (fun _ => false) 0 (v + 1) 0 (9 * n') 1)
      (Q := fun _ c' => PassSt w fp hp (9 * n' + 10) m0 q0 (fun i => (1 + 2 * c8.toNat).testBit i)
        9 (v + 1) 0 (0 + 9 * n') 1 c') (T := 5) (B := fun _ => hp + bx xs.length) fun _ hc =>
        detTAt_ite_false (shape_mid hb) (by simp [condHolds, hc.1.2.2.2.2.2.2.2.1, hc.2.2.2.2])
          (fun hbE => detTAt_step_detBT4_end
            (litCode_detBT4 (spec := spec) (M := M) (N := Nmax) (1 + 2 * c8.toNat) hbE fp hp
              (9 * n' + 10) (hp + bx xs.length) m0 q0 (v + 1) 0 (0 + 9 * n') 1 hw
              (by have := c8.isLt; omega) (by unfold bx; omega) (by dsimp only [Nmax]; omega))
            (by simpa [Nat.zero_add] using passSt_goto _ _ hc) le_rfl (fun _ h => passSt_goto _ _ h)
            rfl rfl le_rfl) rfl (by omega)
    have hdiv1 : (9 * n' + 9) / w ≤ (9 * xs.length + 9) / w := Nat.div_le_div_right (by dsimp only [n']; omega)
    have hdiv2 : 9 * n' / w ≤ 9 * xs.length / w := Nat.div_le_div_right (by dsimp only [n']; omega)
    rw [hout_len]; change DetBT4Ex _ _ _ _ _ _ _ (fun _ c' => TailPost w fp hp hb0 dst m0 q0 _ (BitCodec.encode (c8 :: xs.take C)) c') _ _
    exact (shape_detBT4 (spec := spec) (M := M) (Nbound := Nmax) dst o (proWrap dst C)
      (midWrap c8) 5 rfl hb (ProPre fp hp m0 q0 f0) fp hp (9 * n' + 10) hb0 (hp + bx xs.length)
      m0 q0 (v + 1) 0 (9 * n') 1 (fun i => (1 + 2 * c8.toNat).testBit i) 9 (v + 1) 0 n' 1
      (BitCodec.encode (c8 :: xs.take C)) 19 5 hpro hmid hw
      (by rw [enc_len, List.length_cons, htk_len]; omega) (by omega) (fun i hi => cons_lit c8 (xs.take C) i hi)
      (fun t ht => by
        rw [Nat.zero_add, sb_blob_fl hw0 hblob t (by dsimp only [n'] at ht; omega),
          encode_eq_fl (c8 :: xs.take C), fl_cons c8 (xs.take C), List.append_assoc,
          gD_app_r (by rw [List.length_cons, enc8_length]; omega), List.length_cons, enc8_length,
          show 9 + t - (8 + 1) = t by omega, gD_app_l (by rw [fl_length, htk_len]; omega),
          fl_take, gD_take (by dsimp only [n'] at ht; omega)])
      (by have := enc_gD_last (c8 :: xs.take C); rw [List.length_cons, htk_len] at this
          rwa [show 9 * n' + 10 - 1 = 9 * (n' + 1) by omega])
      (by omega) hhb (by rw [Nat.zero_add]; exact fits_mono hfL (by dsimp only [n']; omega))
      (fits_mono hfp (by rw [Nat.zero_add]; omega)) (fits_mono hfL (by dsimp only [n']; omega))
      (by rw [show 9 * n' + 10 - 1 = 9 * n' + 9 by omega]; exact fits_mono hfh (by omega))
      (fits_mono hfp (by omega))
      (fun i hi => by have : i / w ≤ 9 * xs.length / w := Nat.div_le_div_right (by dsimp only [n'] at hi; omega); omega)
      (by rw [show 9 * n' + 10 - 1 = 9 * n' + 9 by omega]; unfold bx; omega)
      (by dsimp only [Nmax]; simp [proWrap, ldArg]; omega)).mono
      (fun _ h => h) (fun _ _ _ _ h => h) (by omega) (fun _ _ _ => le_rfl) le_rfl

end Finisher

/-! ## 2. Generic entry, wide-field accounting, & `wrapWhisperWire` table -/

section Entries

variable {S : Sig} {O : Ops S}

private theorem repr_cast_base {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp : Nat} {mem : Nat → Nat} {ta : Ty S} {b : S.Base} (h : ta = .base b)
    (v : ta.denote) (x : Nat) :
    Repr w enc hb hp mem ta v x ↔ Repr w enc hb hp mem (.base b) (castDomBase h v) x := by
  cases h; rfl

structure WrapSpec (enc : (b : S.Base) → S.den b → List Bool) (o : O.Op) where
  b : S.Base
  c : S.Base
  c8 : BitVec 8
  k : Nat
  bl : S.den b → List (BitVec 8)
  hdom : O.dom o = .base b
  hcod : O.cod o = .base c
  enc_eq : ∀ x, enc b x = BitCodec.encode (bl x)
  eval_eq : ∀ v, let xs := bl (castDomBase hdom v)
    enc c (castCodBase hcod (O.eval o v)) = BitCodec.encode (if xs.isEmpty then [] else c8 :: xs.take k)

variable {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op}

@[expose] def WrapSpec.src (sp : WrapSpec enc o) (v : (O.dom o).denote) : Nat :=
  (sp.bl (castDomBase sp.hdom v)).length

@[expose] def codeWrap (w k : Nat) (c8 : BitVec 8) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => wrapFin w (capK w k) c8 dst oF)

private theorem wrap_eval_detBT4 {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} (hw : 16 ≤ w) (sp : WrapSpec enc o) (dst oF fp hp hb q0 f0 : Nat)
    (m0 : Nat → Nat) (v : (O.dom o).denote)
    (hblk : BlockAt p oF (wrapFin w (capK w sp.k) sp.c8 dst oF))
    (hdr : fp + dst + 2 ≤ hb) (hbh : hb ≤ hp) (hfit : Fits w (hp + bx (sp.src v)))
    (hR : Repr w enc hb hp m0 (O.dom o) v (m0 (fp + (dst + 1)))) :
    let xs := sp.bl (castDomBase sp.hdom v)
    let out := if xs.isEmpty then [] else sp.c8 :: xs.take sp.k
    ∃ Nmax, DetBT4Ex (spec := spec) w M p oF (wrapFin w (capK w sp.k) sp.c8 dst oF) Nmax
      (ProPre fp hp m0 q0 f0)
      (fun _ c' => TailPost w fp hp hb dst m0 q0 (9 * out.length + 1) (BitCodec.encode out) c')
      (xs.length * 38 + 48) (fun _ => hp + bx xs.length) := by
  obtain ⟨-, -, hblob⟩ := (repr_cast_base sp.hdom v _).mp hR; rw [sp.enc_eq] at hblob
  set xs := sp.bl (castDomBase sp.hdom v)
  have hsrc : sp.src v = xs.length := rfl; rw [hsrc] at hfit; unfold bx at hfit
  have hd := Nat.div_le_self (9 * xs.length + 9) w
  have hfL10 : Fits w (9 * xs.length + 10) := fits_mono hfit (by omega)
  have htk : xs.take (capK w sp.k) = xs.take sp.k := take_capK xs (by unfold Fits at hfL10; omega)
  exact ⟨_, htk ▸ wrap_detBT4 (spec := spec) (w := w) (M := M) (p := p) dst oF (capK w sp.k) sp.c8
    hblk fp hp hb _ m0 q0 f0 xs hw rfl hblob hdr hbh hfL10 fits_capK (fits_mono hfit (by omega))⟩

private theorem gen_wrap {w B : Nat} {M : RAMMacros} {Γ : List (Ty S)} (hw : 16 ≤ w)
    (sp : WrapSpec enc o) (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M enc B ga la ra Xa a) :
    GenOK w M enc B (codeWrap w sp.k sp.c8 ga la) (la + 85) (opReq ra)
      (fun ρ => Xa ρ + bx (sp.src (a.eval ρ))) (Expr.op o a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp only [codeWrap, codeUn, List.length_append, hlA, wrapFin_length],
    fun ρ => tA ρ + bx (sp.src (a.eval ρ)), fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codeWrap, codeUn] at hblk
  refine ExprOK.unaryDet (Expr.op o a) a offs dst room oP la 85 tA (fun ρ => bx (sp.src (a.eval ρ)))
    (by omega) (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (fun _ h => h.1)
    (fun ρ hb {ι} {spec} _ _ => det_lift _ _ fun q0 fp hp m0 f0 hex => ?_)
  obtain ⟨c0, ⟨hq0, hfp0, hhp0, hm0, -⟩, ⟨_, _, hb0, hdr, hbh, hfit, _⟩, -, hR⟩ := hex
  simp only [hfp0, hhp0, hm0] at hdr hbh hfit hR
  obtain ⟨_, hEx⟩ := wrap_eval_detBT4 (spec := spec) (M := M) hw sp dst (oP + la) fp hp hb q0 f0 m0
    (a.eval ρ) (hlA offs (dst + 1) oP ▸ hblk.right) (by omega) hbh hfit hR
  obtain ⟨g, hg⟩ := hEx.toDetB; rw [wrapFin_length] at hg
  set xs := sp.bl (castDomBase sp.hdom (a.eval ρ))
  set out := if xs.isEmpty then [] else sp.c8 :: xs.take sp.k
  have hout_le : out.length ≤ xs.length + 1 := by
    dsimp only [out]; split <;> [simp; (rw [List.length_cons, List.length_take]; omega)]
  have hsrc : sp.src (a.eval ρ) = xs.length := rfl; rw [hsrc] at hfit ⊢; unfold bx at hfit ⊢
  exact ⟨g, hg.mono' (fun _ hc => hc) (fun c _ hc hT =>
    finPost_of_tail sp.hcod _ (sp.eval_eq (a.eval ρ)) (enc_len out) (by omega) (by omega)
      hb0 hbh (fits_mono hfit (by omega)) hc hT) (by omega)⟩

private theorem gen_wrap_OKT {w B : Nat} {M : RAMMacros} {Γ : List (Ty S)} (hw : 16 ≤ w)
    (sp : WrapSpec enc o) (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOKT w M enc B ga la ra Xa a) :
    GenOKT w M enc B (codeWrap w sp.k sp.c8 ga la) (la + 85) (opReq ra)
      (fun ρ => Xa ρ + bx (sp.src (a.eval ρ))) (Expr.op o a) :=
  GenOKT.of_genOK (gen_wrap hw sp a ga la ra Xa hA.toGenOK)
    (genTouched_un (Expr.op o a) a (fun _ dst oF => wrapFin w (capK w sp.k) sp.c8 dst oF) 85
      (fun ρ => bx (sp.src (a.eval ρ))) hA le_rfl (fun _ => by simp only [Expr.cost, Nat.mul_add]; omega)
      (fun _ h => h.1) fun p _ dst room oP hrf hblk ρ hb ι spec _ _ T c c' hpc ⟨⟨_, _, _, hdr, hbh, hfit, _⟩, _, hR⟩ hc' => by
        obtain ⟨_, hEx⟩ := wrap_eval_detBT4 (spec := spec) (M := M) hw sp dst (oP + la)
          (c.data.regs regFp) (c.data.regs regHp) hb c.queries (c.data.regs xF) c.data.mem
          (a.eval ρ) hblk (by omega) hbh hfit hR
        have hT := hEx.toBlockExitsTouched; rw [wrapFin_length] at hT
        exact hT T c c' hpc ⟨rfl, rfl, rfl, rfl, rfl⟩ hc')

@[expose] def wrapOp (w : Nat) (sp : WrapSpec enc o) : InlineOp O o where
  code := codeWrap w sp.k sp.c8; len := fun la => la + 85; req := opReq; x := fun v => bx (sp.src v)

end Entries

section Table

private theorem two_pow_add_ten_gt : ∀ x : Nat, 64 * x + 831 < 2 ^ (x + 10)
  | 0 => by decide
  | x + 1 => by have := two_pow_add_ten_gt x; rw [show x + 1 + 10 = (x + 10) + 1 by omega, Nat.pow_succ]; omega

private theorem bits_capK_wrap_le (w ℓ : Nat) : bits (capK w (32 * (2 * (ℓ / 32) + 26) - 1)) ≤ ℓ / 32 + 10 := by
  set C := capK w (32 * (2 * (ℓ / 32) + 26) - 1)
  have hlt : C < 2 ^ (ℓ / 32 + 10) := lt_of_le_of_lt
    (by have := Nat.min_le_left (32 * (2 * (ℓ / 32) + 26) - 1) (2 ^ w - 1); dsimp only [C, capK]; omega)
    (two_pow_add_ten_gt (ℓ / 32))
  unfold bits; rcases Nat.eq_zero_or_pos C with h0 | hpos
  · simp [h0]
  · have := Nat.log_lt_of_lt_pow (b := 2) (by omega : C ≠ 0) hlt; omega

set_option linter.unusedSimpArgs false in
private theorem wideSum_wrapFin_small {N w C dst o : Nat} {c8 : BitVec 8} (hN : 15 ≤ N) (hwN : w ≤ N)
    (hc8 : 1 + 2 * c8.toNat ≤ N) (hd : dst + 1 ≤ N) (ho : o + 85 ≤ N) :
    wideSum N (wrapFin w C c8 dst o) ≤ 2 * bits C + 2 := by have _ := hc8; widesum_auto

theorem genW_wrap_small {N w k : Nat} {c8 : BitVec 8} (hN : 15 ≤ N) (hwN : w ≤ N)
    (hc8 : 1 + 2 * c8.toNat ≤ 15) (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeWrap w k c8 ga la) (la + 85) (opReq ra) (La + (2 * bits (capK w k) + 2)) :=
  genW_un hA (fun _ dst oF hd ho =>
    ⟨wrapFin_length w (capK w k) c8 dst oF, wideSum_wrapFin_small hN hwN (by omega) (by omega) ho⟩) le_rfl

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

@[expose] def wrapWhisperWireSpec :
    WrapSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) AtomicPureOp.wrapWhisperWire where
  b := .bytes 32; c := .bytes 32; c8 := wireWhisper; k := 32 * (2 * (ℓ / 32) + 26) - 1; bl := id
  hdom := rfl; hcod := rfl; enc_eq := fun _ => rfl
  eval_eq := fun ct => by
    show BitCodec.encode (if ct.isEmpty then [] else (wireWhisper :: ct).take (32 * (2 * (ℓ / 32) + 26))) = _
    conv_lhs => rw [show 32 * (2 * (ℓ / 32) + 26) = (32 * (2 * (ℓ / 32) + 26) - 1) + 1 by omega, List.take_succ_cons]
    rfl

@[expose] def atomicWrapWhisperTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .wrapWhisperWire => some (wrapOp w (wrapWhisperWireSpec ℓ Pt))
  | _ => none

private theorem atomicWrapWhisperTbl_supp (w : Nat) :
    ∀ o io, atomicWrapWhisperTbl ℓ Pt w o = some io → ∃ h : o = .wrapWhisperWire, h ▸ io = wrapOp w (wrapWhisperWireSpec ℓ Pt) := by
  intro o io h; cases o with | wrapWhisperWire => cases h; exact ⟨rfl, rfl⟩ | _ => cases h

theorem atomicWrapWhisperTbl_OK (w B : Nat) (hw : 16 ≤ w) :
    (atomicWrapWhisperTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  singleTbl_OK (atomicWrapWhisperTbl_supp ℓ Pt w) fun _ _ a ga la ra Xa hA => gen_wrap hw _ a ga la ra Xa hA

theorem atomicWrapWhisperTbl_OKT (w B : Nat) (hw : 16 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicWrapWhisperTbl ℓ Pt w) := by
  intro o io h; cases o with | wrapWhisperWire => cases h; exact fun _ _ a ga la ra Xa hA => gen_wrap_OKT hw _ a ga la ra Xa hA | _ => cases h

theorem atomicWrapWhisperTbl_covers_wrapWhisperWire (w : Nat) :
    (atomicWrapWhisperTbl ℓ Pt w).Covers AtomicPureOp.wrapWhisperWire := Option.some_ne_none _

theorem atomicWrapWhisperTbl_bnd (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ o v, (atomicWrapWhisperTbl ℓ Pt w o).isSome = true → (atomicPureOps ℓ Pt).ioW o v ≤ s o v) :
    TblBnd (atomicWrapWhisperTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 85 N
      (fun o => (atomicPureOps ℓ Pt).cost o) :=
  singleTbl_bnd (atomicWrapWhisperTbl_supp ℓ Pt w)
    (fun v => bx_le_io (by show 1 ≤ 2 * (ℓ / 32) + 28; omega)
      (by show (v.length + 31) / 32 + 1 ≤ ((v.length + 31) / 32 + 1) + _; omega) (hs .wrapWhisperWire v rfl))
    (fun ra => by dsimp only [wrapOp, opReq]; omega) (fun _ => le_rfl)
    (fun _ _ _ _ hA => genW_mono_L (genW_wrap_small hN hwN (by show 1 + 2 * wireWhisper.toNat ≤ 15; decide) _ _ _ _ hA)
      (by have := bits_capK_wrap_le w ℓ; dsimp only [wrapWhisperWireSpec, AtomicPureOp.cost]; omega))

end Table

end Computational.Proofs.WordRAM.Compile.InlineWrapWhisper
