/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineDeconvOps  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-!
# Inline `Plain ℓ` entries (`plainDefault`, `plainToBytes`, `fitPlain`, `bytesToPlain`, lane L1e)

Untrusted. Inline (macro-free) entries for `plainDefault`, `plainToBytes`, `fitPlain`, and
`bytesToPlain`, unconditionally covering every `ℓ : Nat` at `16 ≤ w`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlinePlainOps

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps bits)
open _root_.CryptoGames.Ratchet (padOrTruncatePlain)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries exec_queries)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW genW_un)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (genW_mono_L)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_loop det_vac
  det_ite_true det_ite_false)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc det_param)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb unpackWords_eq_iff_sb)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3
  u4 fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (frameF frameF_length frameF_getElem
  convFin convFin_length convExtra closeCode wordsFor_le_self div_lt_wordsFor mask_eq)
open Computational.Proofs.WordRAM.Compile.InlineConvOps (ConvSpec codeConv gen_conv)
open Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop (dB dB_of_ge deframe deframe_length
  deconvLoop deconvLoop_det DeconvInv deconvFin deconvFin_length encode_bytes_dB)
open Computational.Proofs.WordRAM.Compile.InlineDeconvOps (DeconvSpec codeDeconv deconvOp
  deconvOp_OK flatMap_encode_deframe deframe_fit)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline (det_straight_both)

/-! ## 1. `Plain ℓ` codec facts & logarithmic wide-bit bound -/

private theorem encode_plain_eq_deframe (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (m : (atomicSig ℓ Pt).den .plain) :
    @sEnc (atomicSig ℓ Pt) _ .plain m = deframe ℓ m.toList := by
  change m.toList.flatMap BitCodec.encode = deframe ℓ m.toList
  rw [flatMap_encode_deframe, List.Vector.toList_length]

theorem encode_plain_length (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (m : (atomicSig ℓ Pt).den .plain) :
    (@sEnc (atomicSig ℓ Pt) _ .plain m).length = 8 * ℓ := by
  rw [encode_plain_eq_deframe ℓ Pt m, deframe_length]

private theorem encode_plainDefault (ℓ : Nat) (Pt : Type) [BitCodec Pt] :
    @sEnc (atomicSig ℓ Pt) _ .plain (List.Vector.replicate ℓ 0#8) =
      List.replicate (8 * ℓ) false := by
  rw [encode_plain_eq_deframe]
  change deframe ℓ (List.replicate ℓ 0#8) = List.replicate (8 * ℓ) false
  apply List.ext_getElem
  · simp [deframe_length]
  · intro i h1 _; simp only [deframe, List.getElem_ofFn, List.getElem_replicate, dB]
    by_cases hi : i / 8 < ℓ <;> simp [List.getD_eq_getElem?_getD, hi]

private theorem three_mul_succ_le_pow : ∀ k : Nat, 3 * (k + 1) ≤ 2 ^ (k + 2)
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
    have ih := three_mul_succ_le_pow (k + 1)
    rw [show k + 1 + 2 = k + 3 by omega] at ih
    rw [show k + 2 + 2 = (k + 3) + 1 by omega, Nat.pow_succ]; omega

private theorem bits_mono_le {a b : Nat} (h : a ≤ b) : bits a ≤ bits b := by
  unfold bits; have := Nat.log_mono_right (b := 2) h; omega

private theorem bits_nine_add_two_le (ℓ : Nat) : bits (9 * ℓ + 2) ≤ (ℓ / 32) / 3 + 11 := by
  let q := ℓ / 32; let k := q / 3
  have hlt : 9 * ℓ + 2 < 2 ^ (k + 11) :=
    calc 9 * ℓ + 2 < 512 * (q + 1) := by omega
      _ ≤ 512 * (3 * (k + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 512 * 2 ^ (k + 2) := Nat.mul_le_mul_left _ (three_mul_succ_le_pow k)
      _ = 2 ^ (k + 11) := by rw [show (512 : Nat) = 2 ^ 9 by norm_num, ← Nat.pow_add]; congr 1; omega
  unfold bits; have := Nat.log_lt_of_lt_pow (b := 2) (by omega : 9 * ℓ + 2 ≠ 0) hlt; omega

private theorem wide_three_le (ℓ : Nat) {v1 v2 v3 : Nat} (h1 : v1 ≤ 9 * ℓ + 2)
    (h2 : v2 ≤ 9 * ℓ + 2) (h3 : v3 ≤ 9 * ℓ + 2) :
    (2 * bits v1 + 2) + (2 * bits v2 + 2) + (2 * bits v3 + 2) + 20 ≤ 88 + 2 * (ℓ / 32 + 2) := by
  have := bits_mono_le h1; have := bits_mono_le h2; have := bits_mono_le h3
  have := bits_nine_add_two_le ℓ; omega

/-! ## 2. `plainToBytes` (`ConvSpec`) and `fitPlain` (`DeconvSpec`) -/

section ConvDeconv

private theorem wideSum_convFin_plain {N w ℓ dst oF : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hw : 0 < w)
    (hd : dst ≤ N) (ho : oF + 71 ≤ N) :
    wideSum N (convFin w ℓ dst oF) ≤ 88 + 2 * (ℓ / 32 + 2) := by
  have hWl := wordsFor_le_self (w := w) (L := 9 * ℓ + 1) hw
  have := wide_three_le ℓ (v1 := 9 * ℓ + 1) (v2 := wordsFor w (9 * ℓ + 1) + 1) (v3 := 8 * ℓ)
    (by omega) (by omega) (by omega)
  widesum_auto

private theorem wideSum_deconvFin_plain {N w ℓ dst oF : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hw : 0 < w)
    (hd : dst ≤ N) (ho : oF + 71 ≤ N) :
    wideSum N (deconvFin w ℓ dst oF) ≤ 88 + 2 * (ℓ / 32 + 2) := by
  have hWl := wordsFor_le_self (w := w) (L := 8 * ℓ) hw
  have := wide_three_le ℓ (v1 := 8 * ℓ) (v2 := wordsFor w (8 * ℓ) + 1) (v3 := 8 * ℓ)
    (by omega) (by omega) (by omega)
  widesum_auto

private theorem getD_deframe_eq_dB (ℓ : Nat) (l : List (BitVec 8)) (hl : l.length = ℓ) :
    (fun j => (deframe ℓ l).getD j false) = dB l := by
  funext j
  by_cases hj : j < 8 * ℓ
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [deframe_length]; exact hj)]
    simp only [Option.getD_some, deframe, List.getElem_ofFn]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [deframe_length]; omega)]
    exact (dB_of_ge l j (by omega)).symm

@[expose] def plainToBytesSpec (ℓ : Nat) (Pt : Type) [BitCodec Pt] :
    ConvSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) AtomicPureOp.plainToBytes where
  b := .plain; c := .bytes 32; n := ℓ; hdom := rfl; hcod := rfl
  len_eq m := by rw [encode_plain_eq_deframe ℓ Pt m, deframe_length]
  eval_eq m := by
    change BitCodec.encode m.toList = frameF ℓ (fun j => (@sEnc (atomicSig ℓ Pt) _ .plain m).getD j false)
    rw [encode_plain_eq_deframe ℓ Pt m, getD_deframe_eq_dB ℓ m.toList m.toList_length,
      encode_bytes_dB, m.toList_length]

@[expose] def fitPlainSpec (ℓ : Nat) (Pt : Type) [BitCodec Pt] :
    DeconvSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) AtomicPureOp.fitPlain where
  b := .bytes 32; c := .plain; n := ℓ; hdom := rfl; hcod := rfl
  src bs := bs; enc_src _ := rfl
  eval_eq bs := by
    change @sEnc (atomicSig ℓ Pt) _ .plain (padOrTruncatePlain ℓ bs) = deframe ℓ bs
    rw [encode_plain_eq_deframe]; exact deframe_fit ℓ bs

end ConvDeconv

/-! ## 3. `plainDefault` (15-instruction zero-fill finisher) -/

section PlainDefault

@[expose] def plainDefaultExtra (ℓ : Nat) : Nat := 9 * ℓ + 16

@[expose] def zeroBodyCode : List (RAMInstr numRegs) :=
  [.store xD u2, .bin .add xD xD xB]

@[expose] def zeroLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xD regHp) (oL + 4) :: zeroBodyCode ++ [.jump oL]

@[expose] def plainDefaultSetup (w ℓ : Nat) : List (RAMInstr numRegs) :=
  [.const xB 1, .copy xF regHp, .const u2 (8 * ℓ), .store xF u2, .bin .add xD xF xB,
   .const u2 (wordsFor w (8 * ℓ) + 1), .bin .add regHp regHp u2, .const u2 0]

@[expose] def plainDefaultFin (w ℓ dst oF : Nat) : List (RAMInstr numRegs) :=
  plainDefaultSetup w ℓ ++ (zeroLoop (oF + 8) ++ closeCode dst)

@[simp] theorem zeroBodyCode_length : zeroBodyCode.length = 2 := rfl
@[simp] theorem zeroLoop_length (oL : Nat) : (zeroLoop oL).length = 4 := rfl
@[simp] theorem plainDefaultSetup_length (w ℓ : Nat) : (plainDefaultSetup w ℓ).length = 8 := rfl
@[simp] theorem plainDefaultFin_length (w ℓ dst oF : Nat) :
    (plainDefaultFin w ℓ dst oF).length = 15 := rfl

theorem wordsFor_eight_le {w ℓ : Nat} (hw : 16 ≤ w) : wordsFor w (8 * ℓ) ≤ ℓ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · unfold wordsFor; simp [show w ≠ 0 by omega]; omega
  · unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    have : 16 * ℓ ≤ w * ℓ := Nat.mul_le_mul_right ℓ hw; omega

@[expose] def ZeroInv (fp hp L W : Nat) (m0 : Nat → Nat) (q0 k : Nat) (c : RAMCfg numRegs) : Prop :=
  k ≤ W ∧ c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp + (W + 1) ∧
  c.data.regs xF = hp ∧ c.data.regs xB = 1 ∧ c.data.regs u2 = 0 ∧
  c.data.regs xD = hp + 1 + (W - k) ∧ (∀ a, a < hp → c.data.mem a = m0 a) ∧
  c.data.mem hp = L ∧ (∀ j, j < W - k → c.data.mem (hp + 1 + j) = 0)

section DetDefault

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

set_option linter.unusedSimpArgs false in
private theorem zeroBody_det (oB : Nat) (hb : BlockAt p oB zeroBodyCode) (fp hp L W : Nat)
    (m0 : Nat → Nat) (q0 k : Nat) (hfit : Fits w (hp + (W + 1))) :
    DetB (spec := spec) w M p oB 2 (ZeroInv fp hp L W m0 q0 (k + 1)) (execs zeroBodyCode)
      (fun _ c' => ZeroInv fp hp L W m0 q0 k c') 2 :=
  det_straight_both zeroBodyCode oB hb fun c ⟨hk, hq, hfp, hhp, hxF, hxB, hu2, hxD, hlow, hhd, hz⟩ => by
    exec_simp [zeroBodyCode, ZeroInv, hq, hfp, hhp, hxF, hxB, hu2, hxD]
    refine ⟨fits_mono hfit (by omega), by omega, by omega,
      fun a ha => by rw [ite_eq_right (by omega)]; exact hlow a ha,
      by rw [ite_eq_right (by omega)]; exact hhd, fun j hj => ?_⟩
    by_cases hjeq : hp + 1 + j = hp + 1 + (W - (k + 1))
    · rw [ite_eq_left hjeq]
    · rw [ite_eq_right hjeq]; exact hz j (by omega)

private theorem zeroLoop_det (oL : Nat) (hb : BlockAt p oL (zeroLoop oL)) (fp hp L W : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (hfit : Fits w (hp + (W + 1))) :
    ∃ g, DetB (spec := spec) w M p oL 4 (ZeroInv fp hp L W m0 q0 W) g
      (fun _ c' => ZeroInv fp hp L W m0 q0 0 c') (W * 4 + 1) := by
  have hbr : p[oL]? = some (.branch (.eq xD regHp) (oL + 2 + 2)) :=
    (hb.left (b₁ := [_]) (b₂ := zeroBodyCode ++ [.jump oL])).singleton
  have hj : p[oL + 1 + 2]? = some (.jump oL) := by
    have := hb.get (i := 1 + zeroBodyCode.length) (by simp [zeroLoop, zeroBodyCode])
    rw [← Nat.add_assoc] at this; simpa [zeroLoop, zeroBodyCode] using this
  have hbody : BlockAt p (oL + 1) zeroBodyCode :=
    (show BlockAt p oL ([RAMInstr.branch (.eq xD regHp) (oL + 4)] ++ (zeroBodyCode ++ [.jump oL])) from
      by simpa [zeroLoop] using hb).right.left
  exact ⟨_, det_loop (spec := spec) (w := w) (M := M) (p := p) (.eq xD regHp)
    (ZeroInv fp hp L W m0 q0) (gB := execs zeroBodyCode) hbr hj
    (fun _ _ _ hI => by simpa [ZeroInv, goto] using hI)
    (fun _ _ hI => by simp [condHolds, hI.2.2.2.1, hI.2.2.2.2.2.2.2.1]; omega)
    (fun _ _ _ hI => by have := hI.1; simp [condHolds, hI.2.2.2.1, hI.2.2.2.2.2.2.2.1]; omega)
    (fun k => zeroBody_det (oL + 1) hbody fp hp L W m0 q0 k hfit) W⟩

set_option linter.unusedSimpArgs false in
private theorem plainDefaultSetup_det (ℓ oS : Nat) (hb : BlockAt p oS (plainDefaultSetup w ℓ))
    (q0 fp hp : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w) (hfit : Fits w (hp + plainDefaultExtra ℓ)) :
    DetB (spec := spec) w M p oS 8
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0)
      (execs (plainDefaultSetup w ℓ))
      (fun _ c' => ZeroInv fp hp (8 * ℓ) (wordsFor w (8 * ℓ)) m0 q0 (wordsFor w (8 * ℓ)) c')
      8 := by
  have hW := wordsFor_eight_le (w := w) (ℓ := ℓ) hw; unfold plainDefaultExtra at hfit
  exact det_straight_both (plainDefaultSetup w ℓ) oS hb fun c ⟨hq, hfp, hhp, hm⟩ => by
    exec_simp [plainDefaultSetup, ZeroInv, hq, hfp, hhp, hm, Nat.sub_self, Nat.add_zero, le_refl]
    refine ⟨by det_fits, fun a ha => by rw [ite_eq_right (by omega)], fun j hj => absurd hj (Nat.not_lt_zero _)⟩

private def PlainDefaultPost {ℓ : Nat} {Pt : Type} (w : Nat)
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (hb fp hp dst : Nat) (m0 : Nat → Nat) (q0 : Nat) (c' : RAMCfg numRegs) : Prop :=
  c'.queries = q0 ∧ c'.data.regs regFp = fp ∧
  hp ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ hp + plainDefaultExtra ℓ ∧
  (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
  Repr (S := atomicSig ℓ Pt) w enc hb (c'.data.regs regHp) c'.data.mem (.base .plain)
    (List.Vector.replicate ℓ 0#8) (c'.data.mem (fp + dst))

set_option linter.unusedSimpArgs false in
private theorem plainDefaultClose_det (ℓ : Nat) (Pt : Type) [BitCodec Pt] (dst oC : Nat)
    (hb : BlockAt p oC (closeCode dst)) (hbase q0 fp hp : Nat) (m0 : Nat → Nat)
    (hw : 16 ≤ w) (hfit : Fits w (hp + plainDefaultExtra ℓ)) (hdst : fp + dst + 2 ≤ hbase)
    (hbh : hbase ≤ hp) :
    DetB (spec := spec) w M p oC 3
      (ZeroInv fp hp (8 * ℓ) (wordsFor w (8 * ℓ)) m0 q0 0)
      (execs (closeCode dst))
      (fun _ c' => PlainDefaultPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp
        dst m0 q0 c') 3 := by
  have hw0 : 0 < w := by omega
  have hW := wordsFor_eight_le (w := w) (ℓ := ℓ) hw
  have hfit' := hfit; unfold plainDefaultExtra at hfit'
  exact det_straight_both (closeCode dst) oC hb fun c ⟨_, hq, hfp, hhp, hxF, _, _, _, hlow, hhd, hz⟩ => by
    refine ⟨by exec_simp [closeCode, hfp]; det_fits, ?_⟩
    have hm' : (execs (closeCode dst) c).data.mem = Function.update c.data.mem (fp + dst) hp := by
      exec_simp [closeCode, hfp, hxF]
    have hhp' : (execs (closeCode dst) c).data.regs regHp = hp + (wordsFor w (8 * ℓ) + 1) := by
      simp only [regHp] at hhp ⊢; exec_simp [closeCode, hhp]
    have hfp' : (execs (closeCode dst) c).data.regs regFp = fp := by
      simp only [regFp] at hfp ⊢; exec_simp [closeCode, hfp]
    refine ⟨by rw [execs_queries, hq], hfp', by rw [hhp']; omega,
      by rw [hhp']; unfold plainDefaultExtra; omega,
      fun a ha hne => by rw [hm', Function.update_of_ne hne, hlow a ha], ?_⟩
    simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr]
    rw [hhp', hm', Function.update_self, encode_plainDefault ℓ Pt]
    refine ⟨by omega, by rw [List.length_replicate]; exact fits_mono hfit' (by omega),
      by rw [Function.update_of_ne (by omega), hhd, List.length_replicate], hbh,
      by rw [List.length_replicate]; omega, ?_⟩
    rw [unpackWords_eq_iff_sb hw0]; intro i hi
    rw [List.length_replicate] at hi; rw [List.getElem_replicate]; unfold sb
    rw [Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (show fp + dst < hp + 1 by omega) (Nat.le_add_right _ _)))]
    rw [hz (i / w) (by simpa using div_lt_wordsFor hw0 hi), Nat.zero_testBit]

private theorem plainDefaultFin_det (ℓ : Nat) (Pt : Type) [BitCodec Pt] (hbase dst room oF : Nat)
    (hroom : 2 ≤ room) (hw : 16 ≤ w) (hblk : BlockAt p oF (plainDefaultFin w ℓ dst oF)) :
    ∃ g, DetB (spec := spec) w M p oF 15
      (fun c => c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧
        hbase ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + plainDefaultExtra ℓ))
      g
      (fun c c' => PlainDefaultPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase
        (c.data.regs regFp) (c.data.regs regHp) dst c.data.mem c.queries c')
      (plainDefaultExtra ℓ) := by
  have hW := wordsFor_eight_le (w := w) (ℓ := ℓ) hw
  refine det_param _ (fun c => (c.queries, c.data.regs regFp, c.data.regs regHp, c.data.mem))
    (fun ⟨q0, fp, hp, m0⟩ c =>
      c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧
      (fp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ hp ∧ Fits w (hp + plainDefaultExtra ℓ)))
    _ (fun c hP => ⟨rfl, rfl, rfl, rfl, hP⟩) fun ⟨q0, fp, hp, m0⟩ => ?_
  by_cases hValid : fp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ hp ∧ Fits w (hp + plainDefaultExtra ℓ)
  · obtain ⟨hdr, hb0, hbh, hfit⟩ := hValid
    have hfit' := hfit; unfold plainDefaultExtra at hfit'
    have hSetDet := plainDefaultSetup_det (spec := spec) (M := M) ℓ oF hblk.left q0 fp hp m0 hw hfit
    obtain ⟨gL, hLoopDet⟩ := zeroLoop_det (spec := spec) (M := M) (oF + 8) hblk.right.left fp hp
      (8 * ℓ) (wordsFor w (8 * ℓ)) m0 q0 (fits_mono hfit' (by omega))
    have hClsDet := plainDefaultClose_det (spec := spec) (M := M) ℓ Pt dst (oF + 8 + 4)
      hblk.right.right hbase q0 fp hp m0 hw hfit (by omega) hbh
    have hA2 := det_seq (det_seq hSetDet hLoopDet fun _ _ _ hq => hq) hClsDet fun _ _ _ hq => hq.2
    refine ⟨_, hA2.mono' (fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩)
      (fun _ _ ⟨hq0, hfp, hhp, hm, _⟩ hq _ => by rw [hq0, hfp, hhp, hm]; exact hq.2)
      (by unfold plainDefaultExtra; omega)⟩
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) oF 15 _ id
      (fun _ _ => False)).mono' (fun _ hc => hValid hc.2.2.2.2) (fun _ _ _ h => h.elim) le_rfl⟩

end DetDefault

private theorem wideSum_plainDefaultFin {N w ℓ dst oF : Nat} (hN : 15 ≤ N) (hw : 0 < w)
    (hd : dst ≤ N) (ho : oF + 15 ≤ N) :
    wideSum N (plainDefaultFin w ℓ dst oF) ≤ 88 + 2 * (ℓ / 32 + 2) := by
  have hWl := wordsFor_le_self (w := w) (L := 8 * ℓ) hw
  have := wide_three_le ℓ (v1 := 8 * ℓ) (v2 := wordsFor w (8 * ℓ) + 1) (v3 := 0)
    (by omega) (by omega) (by omega)
  widesum_auto

end PlainDefault

/-! ## 4. `bytesToPlain` (compile-time guarded 77 / 4 instruction finisher) -/

section BytesToPlain

@[expose] def btpExtra (ℓ : Nat) (bs : List (BitVec 8)) : Nat :=
  if bs.length = ℓ then 44 * ℓ + 50 else 20

@[expose] def btpLen (w ℓ : Nat) : Nat := if 9 * ℓ + 1 < 2 ^ w then 77 else 4

@[expose] def btpNoneFin (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u1 dst, .bin .add u1 regFp u1, .const u2 0, .store u1 u2]

@[expose] def btpCheckCode (ℓ dst : Nat) : List (RAMInstr numRegs) :=
  [.const xB 1, .const u1 dst, .bin .add u1 regFp u1, .bin .add xA u1 xB,
   .load xA xA, .load u2 xA, .const u3 (9 * ℓ + 1), .const u4 0]

@[expose] def btpValidSetup (w ℓ : Nat) : List (RAMInstr numRegs) :=
  [.bin .add xA xA xB, .copy xF regHp, .bin .add u3 xF xB, .store xF u3,
   .const xE (8 * ℓ), .store u3 xE, .bin .add xD u3 xB, .store xD u4,
   .const u2 (wordsFor w (8 * ℓ) + 2), .bin .add regHp regHp u2,
   .const xW w, .const u2 (w - 1), .bin .shiftLeft xMask xB u2, .bin .sub xMask xMask xB,
   .bin .add xMask xMask xMask, .bin .add xMask xMask xB, .const xB 511, .const xS 0, .const xP 0]

@[expose] def btpValidArm (w ℓ dst oF : Nat) : List (RAMInstr numRegs) :=
  btpValidSetup w ℓ ++ (deconvLoop (oF + 30) ++ closeCode dst)

@[expose] def btpSomeFin (w ℓ dst oF : Nat) : List (RAMInstr numRegs) :=
  btpCheckCode ℓ dst ++
    (.branch (.eq u2 u3) (oF + 11) :: .store u1 u4 :: .jump (oF + 77) :: btpValidArm w ℓ dst oF)

@[expose] def btpFin (w ℓ dst oF : Nat) : List (RAMInstr numRegs) :=
  if 9 * ℓ + 1 < 2 ^ w then btpSomeFin w ℓ dst oF else btpNoneFin dst

@[simp] theorem btpNoneFin_length (dst : Nat) : (btpNoneFin dst).length = 4 := rfl
@[simp] theorem btpCheckCode_length (ℓ dst : Nat) : (btpCheckCode ℓ dst).length = 8 := rfl
@[simp] theorem btpValidSetup_length (w ℓ : Nat) : (btpValidSetup w ℓ).length = 19 := rfl
@[simp] theorem btpValidArm_length (w ℓ dst oF : Nat) : (btpValidArm w ℓ dst oF).length = 66 := rfl
@[simp] theorem btpSomeFin_length (w ℓ dst oF : Nat) : (btpSomeFin w ℓ dst oF).length = 77 := rfl
@[simp] theorem btpFin_length (w ℓ dst oF : Nat) : (btpFin w ℓ dst oF).length = btpLen w ℓ := by
  unfold btpFin btpLen; split <;> rfl

@[expose] def btpM1 (m0 : Nat → Nat) (hp ℓ : Nat) : Nat → Nat :=
  Function.update (Function.update (Function.update m0 hp (hp + 1)) (hp + 1) (8 * ℓ)) (hp + 2) 0

@[expose] def btpRs (w ℓ fp hp x : Nat) (i : Fin numRegs) : Nat :=
  if i = regHp then hp + (wordsFor w (8 * ℓ) + 2) else if i = regFp then fp
  else if i = xW then w else if i = xMask then 2 ^ w - 1 else if i = xD then hp + 2
  else if i = xA then x + 1 else if i = xE then 8 * ℓ else if i = xB then 511
  else if i = xF then hp else 0

section DetBtp

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

@[expose] def BtpCheckPost (ℓ fp hp dst x : Nat) (m0 : Nat → Nat) (q0 : Nat)
    (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧
  c.data.regs xB = 1 ∧ c.data.regs u1 = fp + dst ∧ c.data.regs xA = x ∧
  c.data.regs u2 = m0 x ∧ c.data.regs u3 = 9 * ℓ + 1 ∧ c.data.regs u4 = 0

private def BtpPost {ℓ : Nat} {Pt : Type} (w : Nat)
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (hb fp hp dst : Nat) (bs : List (BitVec 8)) (m0 : Nat → Nat) (q0 : Nat)
    (c' : RAMCfg numRegs) : Prop :=
  c'.queries = q0 ∧ c'.data.regs regFp = fp ∧
  hp ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ hp + btpExtra ℓ bs ∧
  (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
  Repr (S := atomicSig ℓ Pt) w enc hb (c'.data.regs regHp) c'.data.mem (.opt (.base .plain))
    ((atomicPureOps ℓ Pt).eval .bytesToPlain bs) (c'.data.mem (fp + dst))

set_option linter.unusedSimpArgs false in
theorem btpCheck_det (ℓ dst oF : Nat) (hb : BlockAt p oF (btpCheckCode ℓ dst))
    (q0 fp hp x extra : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w) (hℓ : Fits w (9 * ℓ + 1))
    (hfit : Fits w (hp + extra)) (hdst : fp + dst + 2 ≤ hp) :
    DetB (spec := spec) w M p oF 8
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = x)
      (execs (btpCheckCode ℓ dst)) (fun _ c' => BtpCheckPost ℓ fp hp dst x m0 q0 c') 8 := by
  have hfd1 : fp + dst + 1 = fp + (dst + 1) := by omega
  exact det_straight_both (btpCheckCode ℓ dst) oF hb fun c ⟨hq, hfp, hhp, hm, hx0⟩ => by
    exec_simp [btpCheckCode, BtpCheckPost, hq, hfp, hhp, hm, hfd1, hx0]; det_fits

set_option linter.unusedSimpArgs false in
theorem btpSetup_det (ℓ : Nat) (bs : List (BitVec 8)) (oS : Nat)
    (hb : BlockAt p oS (btpValidSetup w ℓ)) (q0 fp hp dst x : Nat) (m0 : Nat → Nat)
    (hw : 16 ≤ w) (hfit : Fits w (hp + (44 * ℓ + 50))) (hx : x + 1 ≤ hp) :
    DetB (spec := spec) w M p oS 19 (BtpCheckPost ℓ fp hp dst x m0 q0)
      (execs (btpValidSetup w ℓ))
      (fun _ c' => DeconvInv w (x + 1) (hp + 2) ℓ ℓ bs (btpM1 m0 hp ℓ) (btpRs w ℓ fp hp x) q0 ℓ c')
      19 := by
  have hwf : Fits w w := Nat.lt_two_pow_self
  have hWl := wordsFor_le_self (w := w) (L := 8 * ℓ) (by omega)
  have hsh : 1 <<< (w - 1) = 2 ^ (w - 1) := Nat.one_shiftLeft _
  have hpw : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hmask := mask_eq (w := w) (by omega)
  exact det_straight_both (btpValidSetup w ℓ) oS hb fun c ⟨hq, hfp, hhp, hm, hxB, _, hxA, _, _, hu4⟩ => by
    refine ⟨?_, ?_⟩
    · exec_simp [btpValidSetup, hhp, hxB, hxA, hu4]
      exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega), fits_mono hfit (by omega),
        fits_mono hfit (by omega), fits_mono hfit (by omega), fits_mono hfit (by omega), hwf,
        fits_mono hwf (by omega), by rw [hsh]; exact hpw, by rw [hsh]; unfold Fits; omega,
        by rw [hsh]; unfold Fits; omega, by rw [hmask]; unfold Fits; omega,
        fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by norm_num),
        fits_two_pow_le hw (by norm_num)⟩
    · exec_simp [DeconvInv, btpValidSetup, hq, hfp, hhp, hm, hxB, hxA, hu4, Nat.sub_self,
        Nat.zero_min, Nat.mul_zero, hmask, le_refl]
      refine ⟨?_, fun y _ => by simp [btpM1, show hp + 1 + 1 = hp + 2 by omega, Function.update_apply],
        fun t ht => absurd ht (Nat.not_lt_zero _), by simp⟩
      rintro ⟨k, hk⟩ hi h1 h2; simp only at hi
      interval_cases k <;> simp_all [btpRs, regHp, regFp, Fin.ext_iff]

set_option linter.unusedSimpArgs false in
private theorem btpClose_det (ℓ : Nat) (Pt : Type) [BitCodec Pt] (bs : List (BitVec 8))
    (hbs : bs.length = ℓ) (dst oC : Nat) (hb : BlockAt p oC (closeCode dst))
    (hbase q0 fp hp x : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w)
    (hfit : Fits w (hp + (44 * ℓ + 50))) (hdst : fp + dst + 2 ≤ hbase) (hbh : hbase ≤ hp) :
    DetB (spec := spec) w M p oC 3
      (DeconvInv w (x + 1) (hp + 2) ℓ ℓ bs (btpM1 m0 hp ℓ) (btpRs w ℓ fp hp x) q0 0)
      (execs (closeCode dst))
      (fun _ c' => BtpPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst bs
        m0 q0 c') 3 := by
  have hw0 : 0 < w := by omega
  have hWl := wordsFor_le_self (w := w) (L := 8 * ℓ) hw0
  exact det_straight_both (closeCode dst) oC hb fun c ⟨_, hq, _, _, _, _, _, _, _, _, hregs, hlow, hsb, _⟩ => by
    have hfp : c.data.regs regFp = fp := by
      rw [hregs regFp (by decide) (by decide) (by decide)]; simp [btpRs, regFp, regHp]
    have hhp : c.data.regs regHp = hp + (wordsFor w (8 * ℓ) + 2) := by
      rw [hregs regHp (by decide) (by decide) (by decide)]; simp [btpRs, regFp, regHp]
    have hxF : c.data.regs xF = hp := by
      rw [hregs xF (by decide) (by decide) (by decide)]; simp [btpRs, regFp, regHp]
    refine ⟨by exec_simp [closeCode, hfp]; det_fits, ?_⟩
    have hm' : (execs (closeCode dst) c).data.mem = Function.update c.data.mem (fp + dst) hp := by
      exec_simp [closeCode, hfp, hxF]
    have hhp' : (execs (closeCode dst) c).data.regs regHp = hp + (wordsFor w (8 * ℓ) + 2) := by
      simp only [regHp] at hhp ⊢; exec_simp [closeCode, hhp]
    have hfp' : (execs (closeCode dst) c).data.regs regFp = fp := by
      simp only [regFp] at hfp ⊢; exec_simp [closeCode, hfp]
    refine ⟨by rw [execs_queries, hq], hfp', by rw [hhp']; omega,
      by rw [hhp']; simp [btpExtra, hbs]; omega, fun a ha hne => by
        rw [hm', Function.update_of_ne hne, hlow a (by omega)]
        simp [btpM1, Function.update_apply, show a ≠ hp + 2 by omega, show a ≠ hp + 1 by omega, show a ≠ hp by omega],
      ?_⟩
    have hev : (atomicPureOps ℓ Pt).eval .bytesToPlain bs = some ⟨bs, hbs⟩ := by
      simp [atomicPureOps, AtomicPureOp.eval, hbs]
    have hm_hp : Function.update c.data.mem (fp + dst) hp hp = hp + 1 := by
      rw [Function.update_of_ne (by omega), hlow hp (by omega)]; simp [btpM1, Function.update_apply]
    rw [hev]; simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr]
    rw [hhp', hm', Function.update_self, hm_hp, encode_plain_eq_deframe ℓ Pt ⟨bs, hbs⟩]
    refine ⟨by omega, hbh, by omega, by omega, by rw [deframe_length]; exact fits_mono hfit (by omega),
      by rw [Function.update_of_ne (by omega), hlow (hp + 1) (by omega), deframe_length]; simp [btpM1, Function.update_apply],
      by omega, by rw [deframe_length]; show (hp + 1) + 1 + wordsFor w (8 * ℓ) ≤ _; omega, ?_⟩
    rw [unpackWords_eq_iff_sb hw0]; intro i hi; rw [deframe_length] at hi
    have hsbm : sb w (Function.update c.data.mem (fp + dst) hp) (hp + 1 + 1) i = sb w c.data.mem (hp + 2) i := by
      unfold sb; rw [show hp + 1 + 1 + i / w = hp + 2 + i / w by omega,
        Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (show fp + dst < hp + 2 by omega) (Nat.le_add_right _ _)))]
    rw [hsbm, hsb i (by omega)]; simp only [deframe, List.getElem_ofFn]; rfl

set_option linter.unusedSimpArgs false in
private theorem btpInvalid_det (ℓ : Nat) (Pt : Type) [BitCodec Pt] (bs : List (BitVec 8))
    (hne : bs.length ≠ ℓ) (oE : Nat) (hb : BlockAt p oE [.store u1 u4])
    (hbase q0 fp hp dst x : Nat) (m0 : Nat → Nat) :
    DetB (spec := spec) w M p oE 1 (BtpCheckPost ℓ fp hp dst x m0 q0) (execs [.store u1 u4])
      (fun _ c' => BtpPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst bs m0 q0 c') 1 :=
  det_straight_both [.store u1 u4] oE hb fun c ⟨hq, hfp, hhp, hm, _, hu1, _, _, _, hu4⟩ => by
    exec_simp [BtpPost, hq, hfp, hhp, hm, hu1, hu4, le_refl]
    refine ⟨by simp [btpExtra, hne], fun _ _ ha => by simp [ha], ?_⟩
    rw [show AtomicPureOp.eval ℓ Pt .bytesToPlain bs = none by simp [AtomicPureOp.eval, hne]]; rfl

set_option linter.unusedSimpArgs false in
private theorem btpNoneFin_det (ℓ : Nat) (Pt : Type) [BitCodec Pt] (bs : List (BitVec 8))
    (hℓ_ge : ¬ 9 * ℓ + 1 < 2 ^ w) (hbase dst room oF : Nat) (hroom : 2 ≤ room) (hw : 16 ≤ w)
    (hblk : BlockAt p oF (btpNoneFin dst)) :
    ∃ g, DetB (spec := spec) w M p oF 4
      (fun c => (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧
          hbase ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + btpExtra ℓ bs)) ∧
        Fits w (BitCodec.encode bs).length) g
      (fun c c' => BtpPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase
        (c.data.regs regFp) (c.data.regs regHp) dst bs c.data.mem c.queries c') (btpExtra ℓ bs) := by
  have hl : (BitCodec.encode bs).length = 9 * bs.length + 1 := by rw [encode_bytes_dB, frameF_length]
  exact ⟨_, (det_straight_both (btpNoneFin dst) oF hblk fun c ⟨⟨hdr, _, hbh, hfit⟩, hfbs⟩ => by
    rw [hl] at hfbs; have hne : bs.length ≠ ℓ := by unfold Fits at hfbs; omega
    clear hfbs
    exec_simp [btpNoneFin, BtpPost, le_refl]
    refine ⟨by det_fits, by simp [btpExtra, hne], fun _ _ ha => by simp [ha], ?_⟩
    rw [show AtomicPureOp.eval ℓ Pt .bytesToPlain bs = none by simp [AtomicPureOp.eval, hne]]; rfl
  ).mono' (fun _ h => h) (fun _ _ _ h => h) (by simp [btpNoneFin, btpExtra]; split <;> omega)⟩

private theorem btpSomeFin_det (ℓ : Nat) (Pt : Type) [BitCodec Pt] (bs : List (BitVec 8))
    (hℓ : 9 * ℓ + 1 < 2 ^ w) (hbase dst room oF : Nat) (hroom : 2 ≤ room) (hw : 16 ≤ w)
    (hblk : BlockAt p oF (btpSomeFin w ℓ dst oF)) :
    ∃ g, DetB (spec := spec) w M p oF 77
      (fun c => (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧
          hbase ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + btpExtra ℓ bs)) ∧
        BlobAt w c.data.mem hbase (c.data.regs regHp)
          (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode bs)) g
      (fun c c' => BtpPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase
        (c.data.regs regFp) (c.data.regs regHp) dst bs c.data.mem c.queries c') (btpExtra ℓ bs) := by
  have h' : BlockAt p oF (btpCheckCode ℓ dst ++
      ([RAMInstr.branch (.eq u2 u3) (oF + 11)] ++ ([RAMInstr.store u1 u4] ++
        ([RAMInstr.jump (oF + 77)] ++ btpValidArm w ℓ dst oF)))) := hblk
  have hBr : p[oF + 8]? = some (.branch (.eq u2 u3) (oF + 8 + 1 + 2)) := h'.right.left.singleton
  have hJmp : p[oF + 8 + 1 + 1]? = some (.jump (oF + 8 + (1 + 2 + 66))) := h'.right.right.right.left.singleton
  have hArm : BlockAt p (oF + 11) (btpValidSetup w ℓ ++ (deconvLoop (oF + 30) ++ closeCode dst)) :=
    h'.right.right.right.right
  have hw0 : 0 < w := by omega
  refine det_param _
    (fun c => (c.queries, c.data.regs regFp, c.data.regs regHp,
      c.data.mem (c.data.regs regFp + (dst + 1)), c.data.mem))
    (fun ⟨q0, fp, hp, x, m0⟩ c =>
      c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧
      m0 (fp + (dst + 1)) = x ∧
      (fp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ hp ∧ Fits w (hp + btpExtra ℓ bs)) ∧
      BlobAt w m0 hbase hp x (BitCodec.encode bs))
    _ (fun c ⟨hP, hB⟩ => ⟨rfl, rfl, rfl, rfl, rfl, hP, hB⟩) fun ⟨q0, fp, hp, x, m0⟩ => ?_
  by_cases hValid : (fp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ hp ∧
      Fits w (hp + btpExtra ℓ bs)) ∧ BlobAt w m0 hbase hp x (BitCodec.encode bs)
  · obtain ⟨⟨hdr, hb0, hbh, hfit⟩, hmx, hbx, hxp, hunp⟩ := hValid
    have hl : (BitCodec.encode bs).length = 9 * bs.length + 1 := by rw [encode_bytes_dB, frameF_length]
    have hChkDet := btpCheck_det (spec := spec) (M := M) ℓ dst oF h'.left q0 fp hp x (btpExtra ℓ bs) m0 hw hℓ hfit (by omega)
    by_cases hbs : bs.length = ℓ
    · have hm_eq : m0 x = 9 * ℓ + 1 := by rw [hmx, hl, hbs]
      have hfit' : Fits w (hp + (44 * ℓ + 50)) := by simpa [btpExtra, hbs] using hfit
      have hl' : (BitCodec.encode bs).length = 9 * ℓ + 1 := by rw [hl, hbs]
      have hxp' : x + 1 + wordsFor w (9 * ℓ + 1) ≤ hp := by rwa [hl'] at hxp
      have hsrcW : ∀ t, t < 9 * ℓ + 1 → x + 1 + t / w < hp := fun t ht => by have := div_lt_wordsFor hw0 ht; omega
      have hbits : ∀ t (ht : t < 9 * ℓ + 1), sb w (btpM1 m0 hp ℓ) (x + 1) t =
          (frameF ℓ (dB bs))[t]'(by rw [frameF_length]; exact ht) := fun t ht => by
        have hsrc := (unpackWords_eq_iff_sb hw0 m0 (x + 1) (BitCodec.encode bs)).mp hunp t (by rw [hl']; exact ht)
        have e : (BitCodec.encode bs)[t]'(by rw [hl']; exact ht) =
            (frameF ℓ (dB bs))[t]'(by rw [frameF_length]; exact ht) := by simp only [encode_bytes_dB, hbs]
        rw [← e, ← hsrc]; unfold sb; have := hsrcW t ht
        simp [btpM1, show x + 1 + t / w ≠ hp + 2 by omega, show x + 1 + t / w ≠ hp + 1 by omega, show x + 1 + t / w ≠ hp by omega]
      have hSetDet := btpSetup_det (spec := spec) (M := M) ℓ bs (oF + 11) hArm.left q0 fp hp dst x m0 hw hfit' (by omega)
      obtain ⟨gL, hLoopDet⟩ := deconvLoop_det (spec := spec) (w := w) (M := M) (p := p) (oF + 30)
        hArm.right.left (x + 1) (hp + 2) ℓ ℓ bs (btpM1 m0 hp ℓ) (btpRs w ℓ fp hp x) q0 hw
        (fits_mono hfit' (by omega))
        (fits_mono hfit' (by have := div_lt_wordsFor hw0 (show 9 * ℓ < 9 * ℓ + 1 by omega); omega))
        (fits_mono hfit' (by omega))
        (fits_mono hfit' (by have := Nat.div_le_self (8 * ℓ) w; omega))
        (fun t ht => by have := hsrcW t ht; omega)
        (fun i hi => by rw [hbits _ (by omega), frameF_getElem]; simp [show 9 * i ≠ 9 * ℓ by omega])
        (by rw [hbits _ (by omega), frameF_getElem]; simp)
        (fun i t hi ht => by
          rw [hbits _ (by omega), frameF_getElem]
          simp only [show 9 * i + 1 + t ≠ 9 * ℓ by omega, ite_false, show (9 * i + 1 + t) % 9 = t + 1 by omega,
            show (9 * i + 1 + t) / 9 = i by omega, show t + 1 ≠ 0 by omega]; congr 1) hbs
      have hClsDet := btpClose_det (spec := spec) (M := M) ℓ Pt bs hbs dst (oF + 30 + 44) hArm.right.right
        hbase q0 fp hp x m0 hw hfit' (by omega) hbh
      have hA2 := det_seq (det_seq hSetDet hLoopDet fun _ _ _ hq => hq) hClsDet fun _ _ _ hq => hq.2
      have hIte := det_ite_true (spec := spec) (w := w) (M := M) (p := p) (o := oF + 8) (le := 1) (lt := 66)
        (.eq u2 u3) (Pre := BtpCheckPost ℓ fp hp dst x m0 q0) hBr hJmp hA2
        (fun _ _ hc => by simp [condHolds, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hm_eq])
        (fun _ _ hc => by simpa [BtpCheckPost, goto] using hc)
      exact ⟨_, (det_seq hChkDet hIte fun _ _ _ hq => hq).mono'
        (fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩)
        (fun _ _ ⟨hq0, hfp, hhp, hm, _⟩ hq _ => by rw [hq0, hfp, hhp, hm]; exact hq.2.2)
        (by simp only [btpExtra, hbs, ↓reduceIte]; omega)⟩
    · have hm_ne : m0 x ≠ 9 * ℓ + 1 := by rw [hmx, hl]; omega
      have hInvDet := btpInvalid_det (spec := spec) (w := w) (M := M) ℓ Pt bs hbs (oF + 8 + 1)
        h'.right.right.left hbase q0 fp hp dst x m0
      have hIte := det_ite_false (spec := spec) (w := w) (M := M) (p := p) (o := oF + 8) (le := 1) (lt := 66)
        (.eq u2 u3) (Pre := BtpCheckPost ℓ fp hp dst x m0 q0) hBr hJmp hInvDet
        (fun _ _ hc => by simp only [condHolds, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, decide_eq_false_iff_not]; exact hm_ne)
        (fun _ _ hc => by simpa [BtpCheckPost, goto] using hc)
      exact ⟨_, (det_seq hChkDet hIte fun _ _ _ hq => hq).mono'
        (fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩)
        (fun _ _ ⟨hq0, hfp, hhp, hm, _⟩ hq _ => by rw [hq0, hfp, hhp, hm]; simpa [BtpPost, goto] using hq.2)
        (by simp only [btpExtra, hbs, ↓reduceIte]; omega)⟩
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) oF 77 _ id
      (fun _ _ => False)).mono' (fun _ ⟨_, _, _, _, _, hP, hB⟩ => hValid ⟨hP, hB⟩) (fun _ _ _ h => h.elim) le_rfl⟩

private theorem btpFin_det (ℓ : Nat) (Pt : Type) [BitCodec Pt] (bs : List (BitVec 8))
    (hbase dst room oF : Nat) (hroom : 2 ≤ room) (hw : 16 ≤ w)
    (hblk : BlockAt p oF (btpFin w ℓ dst oF)) :
    ∃ g, DetB (spec := spec) w M p oF (btpLen w ℓ)
      (fun c => (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧
          hbase ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + btpExtra ℓ bs)) ∧
        Fits w (BitCodec.encode bs).length ∧
        BlobAt w c.data.mem hbase (c.data.regs regHp)
          (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode bs)) g
      (fun c c' => BtpPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase
        (c.data.regs regFp) (c.data.regs regHp) dst bs c.data.mem c.queries c') (btpExtra ℓ bs) := by
  by_cases hℓ : 9 * ℓ + 1 < 2 ^ w
  · simp only [btpFin, btpLen, hℓ, ↓reduceIte] at hblk ⊢
    obtain ⟨g, hg⟩ := btpSomeFin_det (spec := spec) (w := w) (M := M) (p := p) ℓ Pt bs hℓ hbase dst room oF hroom hw hblk
    exact ⟨g, hg.mono' (fun _ hc => ⟨hc.1, hc.2.2⟩) (fun _ _ _ h => h) le_rfl⟩
  · simp only [btpFin, btpLen, hℓ, ↓reduceIte] at hblk ⊢
    obtain ⟨g, hg⟩ := btpNoneFin_det (spec := spec) (w := w) (M := M) (p := p) ℓ Pt bs hℓ hbase dst room oF hroom hw hblk
    exact ⟨g, hg.mono' (fun _ hc => ⟨hc.1, hc.2.1⟩) (fun _ _ _ h => h) le_rfl⟩

end DetBtp

private theorem wideSum_btpFin {N w ℓ dst oF : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hw : 0 < w)
    (hd : dst ≤ N) (ho : oF + btpLen w ℓ ≤ N) :
    wideSum N (btpFin w ℓ dst oF) ≤ 88 + 2 * (ℓ / 32 + 2) := by
  by_cases hℓ : 9 * ℓ + 1 < 2 ^ w
  · simp only [btpFin, btpLen, hℓ, ↓reduceIte] at ho ⊢
    have hWl := wordsFor_le_self (w := w) (L := 8 * ℓ) hw
    have := wide_three_le ℓ (v1 := 9 * ℓ + 1) (v2 := 8 * ℓ) (v3 := wordsFor w (8 * ℓ) + 2)
      (by omega) (by omega) (by omega)
    widesum_auto
  · simp only [btpFin, hℓ, ↓reduceIte]; widesum_auto

end BytesToPlain

/-! ## 5. `GenOK`, `atomicPlainTbl`, and `TblBnd` -/

section Table

variable (ℓ : Nat) (Pt : Type)

@[expose] def codePlainDefault (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => plainDefaultFin w ℓ dst oF)

@[expose] def codeBtp (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => btpFin w ℓ dst oF)

private theorem gen_plainDefault [BitCodec Pt] {w B : Nat} {M : RAMMacros}
    {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 16 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.plainDefault))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOK w M (@sEnc (atomicSig ℓ Pt) _) B (codePlainDefault ℓ w ga la) (la + 15) (opReq ra)
      (fun ρ => Xa ρ + plainDefaultExtra ℓ)
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.plainDefault a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp only [codePlainDefault, codeUn, List.length_append, hlA, plainDefaultFin_length],
    fun ρ => tA ρ + plainDefaultExtra ℓ, fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codePlainDefault, codeUn] at hblk
  refine ExprOK.unaryDet (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.plainDefault a) a
    offs dst room oP la 15 tA (fun _ => plainDefaultExtra ℓ) (by omega)
    (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (fun _ h => h.1) fun ρ hb_base {ι} {spec} _ _ => ?_
  obtain ⟨g, hg⟩ := plainDefaultFin_det (spec := spec) (w := w) (M := M) (p := p)
    ℓ Pt hb_base dst room (oP + la) (by omega) hw (hlA offs (dst + 1) oP ▸ hblk.right)
  exact ⟨g, hg.mono' (fun _ ⟨⟨_, _, hb0, hw', hbh, hfit, _⟩, _, _⟩ => ⟨hw', hb0, hbh, hfit⟩)
    (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩) le_rfl⟩

private theorem gen_btp [BitCodec Pt] {w B : Nat} {M : RAMMacros}
    {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 16 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.bytesToPlain))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOK w M (@sEnc (atomicSig ℓ Pt) _) B (codeBtp ℓ w ga la) (la + btpLen w ℓ) (opReq ra)
      (fun ρ => Xa ρ + btpExtra ℓ (a.eval ρ))
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.bytesToPlain a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp only [codeBtp, codeUn, List.length_append, hlA, btpFin_length],
    fun ρ => tA ρ + btpExtra ℓ (a.eval ρ), fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codeBtp, codeUn] at hblk
  refine ExprOK.unaryDet (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.bytesToPlain a) a
    offs dst room oP la (btpLen w ℓ) tA (fun ρ => btpExtra ℓ (a.eval ρ)) (by omega)
    (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (fun _ h => h.1) fun ρ hb_base {ι} {spec} _ _ => ?_
  obtain ⟨g, hg⟩ := btpFin_det (spec := spec) (w := w) (M := M) (p := p)
    ℓ Pt (a.eval ρ) hb_base dst room (oP + la) (by omega) hw (hlA offs (dst + 1) oP ▸ hblk.right)
  exact ⟨g, hg.mono' (fun _ ⟨⟨_, _, hb0, hw', hbh, hfit, _⟩, _, hR⟩ => ⟨⟨hw', hb0, hbh, hfit⟩, hR.2.1, hR.2.2⟩)
    (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩) le_rfl⟩

@[expose] def plainDefaultOp (w : Nat) : InlineOp (atomicPureOps ℓ Pt) .plainDefault where
  code := codePlainDefault ℓ w; len := (· + 15); req := opReq; x _ := plainDefaultExtra ℓ

@[expose] def plainToBytesOp (w : Nat) : InlineOp (atomicPureOps ℓ Pt) .plainToBytes where
  code := codeConv w ℓ; len := (· + 71); req := opReq; x _ := convExtra ℓ

@[expose] def fitPlainOp (w : Nat) : InlineOp (atomicPureOps ℓ Pt) .fitPlain where
  code := codeDeconv w ℓ; len := (· + 71); req := opReq; x _ := convExtra ℓ

@[expose] def bytesToPlainOp (w : Nat) : InlineOp (atomicPureOps ℓ Pt) .bytesToPlain where
  code := codeBtp ℓ w; len := (· + btpLen w ℓ); req := opReq; x bs := btpExtra ℓ bs

@[expose] def atomicPlainTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .plainDefault => some (plainDefaultOp ℓ Pt w)
  | .plainToBytes => some (plainToBytesOp ℓ Pt w)
  | .fitPlain => some (fitPlainOp ℓ Pt w)
  | .bytesToPlain => some (bytesToPlainOp ℓ Pt w)
  | _ => none

theorem atomicPlainTbl_OK [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) :
    (atomicPlainTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B := by
  intro o io h
  cases o <;> simp only [atomicPlainTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · exact fun _ _ a ga la ra Xa hA => gen_plainDefault ℓ Pt hw a ga la ra Xa hA
  · exact fun _ _ a ga la ra Xa hA => gen_conv hw _ (plainToBytesSpec ℓ Pt) a ga la ra Xa hA
  · exact fun _ _ a ga la ra Xa hA => gen_btp ℓ Pt hw a ga la ra Xa hA
  · exact deconvOp_OK w B hw (fitPlainSpec ℓ Pt)

theorem atomicPlainTbl_covers_plainDefault (w : Nat) :
    (atomicPlainTbl ℓ Pt w).Covers AtomicPureOp.plainDefault := by simp [InlineTbl.Covers, atomicPlainTbl]

theorem atomicPlainTbl_covers_plainToBytes (w : Nat) :
    (atomicPlainTbl ℓ Pt w).Covers AtomicPureOp.plainToBytes := by simp [InlineTbl.Covers, atomicPlainTbl]

theorem atomicPlainTbl_covers_fitPlain (w : Nat) :
    (atomicPlainTbl ℓ Pt w).Covers AtomicPureOp.fitPlain := by simp [InlineTbl.Covers, atomicPlainTbl]

theorem atomicPlainTbl_covers_bytesToPlain (w : Nat) :
    (atomicPlainTbl ℓ Pt w).Covers AtomicPureOp.bytesToPlain := by simp [InlineTbl.Covers, atomicPlainTbl]

theorem atomicPlainTbl_bnd77 (w : Nat) (hw : 0 < w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ o v, (atomicPlainTbl ℓ Pt w o).isSome = true → (atomicPureOps ℓ Pt).ioW o v ≤ s o v) :
    TblBnd (atomicPlainTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 77 N
      (fun o => 88 + 2 * (atomicPureOps ℓ Pt).cost o) where
  x_le o io h v := by
    have hs' := hs o v (by rw [h]; rfl)
    cases o <;> simp only [atomicPlainTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
    · show plainDefaultExtra ℓ ≤ 1377 * (ℓ / 32 + 2) + 1377 * s .plainDefault v; unfold plainDefaultExtra; omega
    · have hio : ℓ / 32 ≤ (atomicPureOps ℓ Pt).ioW .plainToBytes v := by
        show ℓ / 32 ≤ (ℓ / 32 + 1) + _; omega
      show convExtra ℓ ≤ 1377 * (ℓ / 32 + 2) + 1377 * s .plainToBytes v; unfold convExtra; omega
    · by_cases hv : v.length = ℓ
      · have hio : ℓ / 32 ≤ (atomicPureOps ℓ Pt).ioW .bytesToPlain v := by
          show ℓ / 32 ≤ ((v.length + 31) / 32 + 1) + _; omega
        show btpExtra ℓ v ≤ 1377 * (ℓ / 32 + 2) + 1377 * s .bytesToPlain v
        simp only [btpExtra, hv, ↓reduceIte]; omega
      · show btpExtra ℓ v ≤ 1377 * (ℓ / 32 + 2) + 1377 * s .bytesToPlain v
        simp only [btpExtra, hv, ↓reduceIte]; omega
    · have hio : ℓ / 32 ≤ (atomicPureOps ℓ Pt).ioW .fitPlain v := by
        show ℓ / 32 ≤ _ + (ℓ / 32 + 1); omega
      show convExtra ℓ ≤ 1377 * (ℓ / 32 + 2) + 1377 * s .fitPlain v; unfold convExtra; omega
  req_le o io h ra := by
    cases o <;> simp only [atomicPlainTbl, reduceCtorEq, Option.some.injEq] at h <;>
      (subst h; show max 2 (ra + 1) ≤ ra + 7; omega)
  len_le o io h la := by
    cases o <;> simp only [atomicPlainTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
    · show la + 15 ≤ la + 77; omega
    · show la + 71 ≤ la + 77; omega
    · show la + btpLen w ℓ ≤ la + 77; unfold btpLen; split <;> omega
    · show la + 71 ≤ la + 77; omega
  genW o io h ga la ra La hA := by
    cases o <;> simp only [atomicPlainTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
    · exact genW_mono_L (genW_un (rf := 2) hA (fun _ _ _ hd ho => ⟨plainDefaultFin_length .., wideSum_plainDefaultFin hN hw (by omega) ho⟩) le_rfl) (by show La + (88 + 2 * (ℓ / 32 + 2)) ≤ (88 + 2 * (ℓ / 32 + 2)) + La; omega)
    · exact genW_mono_L (genW_un (rf := 2) hA (fun _ _ _ hd ho => ⟨convFin_length .., wideSum_convFin_plain hN hwN hw (by omega) ho⟩) le_rfl) (by show La + (88 + 2 * (ℓ / 32 + 2)) ≤ (88 + 2 * (ℓ / 32 + 2)) + La; omega)
    · exact genW_mono_L (genW_un (rf := 2) hA (fun _ _ _ hd ho => ⟨btpFin_length .., wideSum_btpFin hN hwN hw (by omega) ho⟩) le_rfl) (by show La + (88 + 2 * (ℓ / 32 + 2)) ≤ (88 + 2 * (ℓ / 32 + 2)) + La; omega)
    · exact genW_mono_L (genW_un (rf := 2) hA (fun _ _ _ hd ho => ⟨deconvFin_length .., wideSum_deconvFin_plain hN hwN hw (by omega) ho⟩) le_rfl) (by show La + (88 + 2 * (ℓ / 32 + 2)) ≤ (88 + 2 * (ℓ / 32 + 2)) + La; omega)

theorem atomicPlainTbl_bnd (w : Nat) (hw : 0 < w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ o v, (atomicPlainTbl ℓ Pt w o).isSome = true → (atomicPureOps ℓ Pt).ioW o v ≤ s o v) :
    TblBnd (atomicPlainTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 87 N
      (fun o => 88 + 2 * (atomicPureOps ℓ Pt).cost o) :=
  (atomicPlainTbl_bnd77 ℓ Pt w hw hN hwN s hs).mono (fun _ _ => le_rfl) le_rfl (by omega) (fun _ => le_rfl)

end Table

end Computational.Proofs.WordRAM.Compile.InlinePlainOps
