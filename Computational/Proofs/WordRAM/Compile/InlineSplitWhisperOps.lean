/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineBytesOps  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-!
# Inline whisper-wire header strip (`splitWhisperWire`, lane L1e)

Untrusted. Inline (macro-free) entry for `splitWhisperWire` (`B 32 → .opt (B 32)`, `cost = 2`), `16 ≤ w`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits wordsFor unpackWords)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps bits)
open _root_.CryptoVerification.E2E (wireWhisper)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil execs_queries exec_queries)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW genW_un)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_seq det_vac det_ite_true det_ite_false)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc det_param)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (shift_mask_full shift_mask_full_lt shift_one_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb unpackWords_eq_iff_sb testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3 u4 u5 copyLoop fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length wordsFor_le_self)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl_cons enc8_length wordsFor_eq SegSt seg_loop)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len enc_gD_fl enc_gD_last sb_blob_fl gD_app_r blob_facts)
open Computational.Proofs.WordRAM.Compile.InlineBytesOps (bx bx_le_io)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline (det_straight_both singleTbl_OK singleTbl_bnd)

/-! ## 1. Arithmetic & `splitWhisperWire` characterization -/

private theorem nat_xor_eq_zero_iff (a b : Nat) : (a ^^^ b) = 0 ↔ a = b :=
  ⟨fun h => Nat.eq_of_testBit_eq fun i => by
      have hi := congrArg (·.testBit i) h; rw [Nat.testBit_xor, Nat.zero_testBit] at hi
      revert hi; cases a.testBit i <;> cases b.testBit i <;> decide,
   fun h => h ▸ Nat.xor_self a⟩

private theorem and_511_lt (a : Nat) : a &&& 511 < 512 := lt_of_le_of_lt Nat.and_le_right (by norm_num)
private theorem xor_5_lt (a : Nat) : (a &&& 511) ^^^ 5 < 512 := Nat.xor_lt_two_pow (n := 9) (and_511_lt a) (by norm_num)

private theorem word0_and_511 {w : Nat} (hw : 16 ≤ w) (m0 : Nat → Nat) (a : Nat)
    (t : BitVec 8) (rest : List (BitVec 8))
    (hunp : unpackWords w m0 a (BitCodec.encode (t :: rest)).length = BitCodec.encode (t :: rest)) :
    m0 a &&& 511 = 1 + 2 * t.toNat := by
  have hw0 : 0 < w := by omega
  have hlen : 9 ≤ (BitCodec.encode (t :: rest)).length := by
    change 9 ≤ (true :: (BitCodec.encode t ++ BitCodec.encode rest)).length
    rw [List.length_cons, List.length_append, encode_bv_length]; omega
  have hsb := (unpackWords_eq_iff_sb hw0 m0 a (BitCodec.encode (t :: rest))).mp hunp
  apply Nat.eq_of_testBit_eq; intro i
  rw [show (511 : Nat) = 2 ^ 9 - 1 from rfl, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hi9 : i < 9
  · simp only [hi9, decide_true, Bool.and_true]
    have hbit := hsb i (by omega)
    unfold sb at hbit; rw [Nat.div_eq_of_lt (by omega : i < w), Nat.mod_eq_of_lt (by omega : i < w), Nat.add_zero] at hbit
    rw [hbit]
    cases i with
    | zero => simp only [Nat.testBit_zero]; change true = decide ((1 + 2 * t.toNat) % 2 = 1); symm; simp
    | succ k =>
      rw [Nat.testBit_succ, show (1 + 2 * t.toNat) / 2 = t.toNat by omega]
      have hk8 : k < 8 := by omega
      change (BitCodec.encode t ++ BitCodec.encode rest)[k]'(by rw [List.length_append, encode_bv_length]; omega) = t.toNat.testBit k
      rw [List.getElem_append_left (by rw [encode_bv_length]; exact hk8)]
      change (List.ofFn fun (j : Fin 8) => t.getLsbD j.val)[k]'(by simpa using hk8) = _; rw [List.getElem_ofFn]; rfl
  · simp only [hi9, decide_false, Bool.and_false]
    have ht : t.toNat < 256 := t.isLt; have hpow : 2 ^ 9 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (Nat.testBit_lt_two_pow (by omega)).symm

/-- The non-zero badness flag `(10 - L) + ((w0 &&& 511) ^^^ 5)` vanishes iff `bs = wireWhisper :: body`. -/
theorem whisper_flag_zero_iff {w : Nat} (hw : 16 ≤ w) (m0 : Nat → Nat) (a : Nat)
    (bs : List (BitVec 8)) (hunp : unpackWords w m0 a (BitCodec.encode bs).length = BitCodec.encode bs) :
    (10 - (BitCodec.encode bs).length) + ((m0 a &&& 511) ^^^ 5) = 0 ↔ ∃ body, bs = wireWhisper :: body := by
  have hlen := enc_len bs
  constructor
  · intro hz
    have h2' : m0 a &&& 511 = 5 := (nat_xor_eq_zero_iff _ _).mp (by omega)
    cases bs with
    | nil => simp at hlen; omega
    | cons t body =>
      have hw0 := word0_and_511 hw m0 a t body hunp; rw [hw0] at h2'
      exact ⟨body, congrArg (· :: body) (BitVec.eq_of_toNat_eq (by change t.toNat = 2; omega))⟩
  · rintro ⟨body, rfl⟩
    have hw0 := word0_and_511 hw m0 a wireWhisper body hunp
    have hww : wireWhisper.toNat = 2 := rfl; rw [hw0, hww]
    have hxor : (1 + 2 * 2) ^^^ 5 = 0 := by decide
    simp at hlen; omega

private theorem splitWhisperWire_eval_invalid (ℓ : Nat) (Pt : Type) (bs : List (BitVec 8))
    (h : ¬ ∃ body, bs = wireWhisper :: body) : AtomicPureOp.eval ℓ Pt .splitWhisperWire bs = none := by
  cases bs with
  | nil => rfl
  | cons t body =>
    by_cases ht : t = wireWhisper
    · exact (h ⟨body, congrArg (· :: body) ht⟩).elim
    · change (if t == wireWhisper then some body else none) = none; simp [ht]

/-! ## 2. Code & deterministic blocks -/

@[expose] def whisperCheckCode (dst : Nat) : List (RAMInstr numRegs) :=
  [.const xB 1, .const u1 dst, .bin .add u1 regFp u1, .bin .add xA u1 xB, .load xA xA,
   .load u2 xA, .bin .add xA xA xB, .load u4 xA, .const xB 511, .bin .and u4 u4 xB,
   .const u5 5, .bin .xor u4 u4 u5, .const u3 10, .bin .sub u3 u3 u2, .bin .add u3 u3 u4, .const u4 0]

@[expose] def whisperValidSetup (w : Nat) : List (RAMInstr numRegs) :=
  [.const u5 1, .copy xF regHp, .bin .add regHp regHp u5, .store xF regHp, .bin .sub xE u2 u5,
   .const xS 9, .bin .sub u3 u2 xS, .store regHp u3, .bin .add xD regHp u5, .const xP 0,
   .store xD xP, .const xW w, .bin .sub xMask xW u5, .bin .shiftLeft u2 u5 xMask,
   .bin .sub xMask u2 u5, .bin .add xMask u2 xMask]

@[expose] def whisperFinOpt (dst : Nat) : List (RAMInstr numRegs) :=
  [.load u1 regHp, .const u2 1, .bin .sub u1 u1 u2, .bin .div u1 u1 xW, .const u3 dst,
   .bin .add u3 regFp u3, .store u3 xF, .bin .add regHp regHp u1, .bin .add regHp regHp u2,
   .bin .add regHp regHp u2]

@[expose] def whisperValidArm (w dst oF : Nat) : List (RAMInstr numRegs) :=
  whisperValidSetup w ++ (copyLoop (oF + 35) ++ whisperFinOpt dst)

@[expose] def splitWhisperFin (w dst oF : Nat) : List (RAMInstr numRegs) :=
  whisperCheckCode dst ++
    (.branch (.eq u3 u4) (oF + 19) :: .store u1 u4 :: .jump (oF + 83) :: whisperValidArm w dst oF)

@[simp] theorem whisperFinOpt_length (dst : Nat) : (whisperFinOpt dst).length = 10 := rfl
@[simp] theorem whisperCheckCode_length (dst : Nat) : (whisperCheckCode dst).length = 16 := rfl
@[simp] theorem whisperValidSetup_length (w : Nat) : (whisperValidSetup w).length = 16 := rfl
@[simp] theorem whisperValidArm_length (w dst oF : Nat) : (whisperValidArm w dst oF).length = 64 := rfl
@[simp] theorem splitWhisperFin_length (w dst oF : Nat) : (splitWhisperFin w dst oF).length = 83 := rfl

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

@[expose] def WhisperCheckPost (fp hp dst x : Nat) (m0 : Nat → Nat) (q0 : Nat) (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧
  c.data.regs u1 = fp + dst ∧ c.data.regs u2 = m0 x ∧ c.data.regs xA = x + 1 ∧
  c.data.regs xB = 511 ∧ c.data.regs u4 = 0 ∧
  c.data.regs u3 = (10 - m0 x) + ((m0 (x + 1) &&& 511) ^^^ 5)

set_option linter.unusedSimpArgs false in
theorem whisperCheck_det (dst oF : Nat) (hb : BlockAt p oF (whisperCheckCode dst))
    (q0 fp hp x extra : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w) (hfit : Fits w (hp + extra))
    (hdst : fp + dst + 2 ≤ hp) (hx : x + 2 ≤ hp) :
    DetB (spec := spec) w M p oF 16
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = x)
      (execs (whisperCheckCode dst)) (fun _ c' => WhisperCheckPost fp hp dst x m0 q0 c') 16 := by
  have hfd1 : fp + dst + 1 = fp + (dst + 1) := by omega
  have hand := and_511_lt (m0 (x + 1)); have hxor := xor_5_lt (m0 (x + 1))
  exact det_straight_both (whisperCheckCode dst) oF hb fun c ⟨hq, hfp, hhp, hm, hx0⟩ =>
    ⟨by exec_simp [whisperCheckCode, hfp, hhp, hm, hfd1, hx0]; det_fits,
     by exec_simp [WhisperCheckPost, whisperCheckCode, hq, hfp, hhp, hm, hfd1, hx0]⟩

set_option linter.unusedSimpArgs false in
theorem whisperSetup_det (oS : Nat) (hb : BlockAt p oS (whisperValidSetup w))
    (q0 fp hp dst x Lx : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w)
    (hLx : m0 x = Lx) (hfLx : Fits w Lx) (hfh : Fits w (hp + 2)) :
    DetB (spec := spec) w M p oS 16 (WhisperCheckPost fp hp dst x m0 q0) (execs (whisperValidSetup w))
      (fun _ c' => SegSt w fp (hp + 1) (Lx - 9) (Function.update m0 hp (hp + 1)) q0 (fun _ => false) 0 c' ∧
        c'.data.regs xA = x + 1 ∧ c'.data.regs xS = 9 ∧ c'.data.regs xE = Lx - 1 ∧ c'.data.regs xF = hp) 16 := by
  have hw1 : 1 ≤ w := by omega
  have hwfit : Fits w w := Nat.lt_two_pow_self
  exact det_straight_both (whisperValidSetup w) oS hb fun c ⟨hq, hfp, hhp, hm, _, hu2, hxA, hxB, _, _⟩ => by
    rw [hLx] at hu2
    refine ⟨?_, ?_⟩
    · exec_simp [whisperValidSetup, hhp, hu2]
      exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfh (by omega), fits_mono hfLx (by omega),
        fits_two_pow_le hw (by norm_num), fits_mono hfLx (by omega), fits_mono hfh (by omega),
        fits_two_pow_le hw (by norm_num), hwfit, fits_mono hwfit (Nat.sub_le _ _),
        shift_one_lt (by omega), fits_mono (shift_one_lt (by omega)) (Nat.sub_le _ _), shift_mask_full_lt hw1⟩
    · exec_simp [SegSt, whisperValidSetup, hq, hfp, hhp, hm, hu2, hxA, hxB, shift_mask_full hw1]
      exact ⟨fun z hz => by rw [ite_eq_right (by omega), ite_eq_right (by omega)], by simp, fun _ hi => by omega, by simp⟩

set_option linter.unusedSimpArgs false in
theorem whisperFinOpt_det (o dst : Nat) (hb : BlockAt p o (whisperFinOpt dst)) (fp hp1 Lb f : Nat)
    (hw : 16 ≤ w) (hL : 1 ≤ Lb) (hfL : Fits w Lb) (hfd : Fits w (fp + dst))
    (hfh : Fits w (hp1 + (Lb - 1) / w + 1 + 1)) :
    DetB (spec := spec) w M p o 10
      (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp1 ∧ c.data.regs xW = w ∧
        c.data.regs xF = f ∧ c.data.mem hp1 = Lb)
      (execs (whisperFinOpt dst))
      (fun c c' => c'.queries = c.queries ∧ c'.data.regs regFp = fp ∧
        c'.data.regs regHp = hp1 + 1 + wordsFor w Lb ∧ c'.data.mem = Function.update c.data.mem (fp + dst) f) 10 := by
  have hw0 : 0 < w := by omega
  exact det_straight_both (whisperFinOpt dst) o hb fun c ⟨hF, hH, hW, hFf, hmL⟩ =>
    ⟨by exec_simp [whisperFinOpt, hH, hF, hW, hmL]
        exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfL (Nat.sub_le _ _),
          fits_mono hfL (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)), fits_mono hfd (by omega),
          hfd, fits_mono hfh (by omega), fits_mono hfh (by omega), hfh⟩,
     by exec_simp [whisperFinOpt, hH, hF, hW, hFf, hmL]; rw [wordsFor_eq hw0 hL]; omega⟩

private def SplitWhisperPost {ℓ : Nat} {Pt : Type} (w : Nat)
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (hb fp hp dst : Nat) (bs : List (BitVec 8)) (m0 : Nat → Nat) (q0 : Nat) (c' : RAMCfg numRegs) : Prop :=
  c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ hp ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ hp + bx bs.length ∧
  (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
  Repr (S := atomicSig ℓ Pt) w enc hb (c'.data.regs regHp) c'.data.mem (.opt (.base (.bytes 32)))
    ((atomicPureOps ℓ Pt).eval .splitWhisperWire bs) (c'.data.mem (fp + dst))

set_option linter.unusedSimpArgs false in
private theorem whisperInvalid_det (ℓ : Nat) (Pt : Type) [BitCodec Pt] (bs : List (BitVec 8))
    (hinv : ¬ ∃ body, bs = wireWhisper :: body) (oE : Nat) (hb : BlockAt p oE [.store u1 u4])
    (hbase q0 fp hp dst x : Nat) (m0 : Nat → Nat) :
    DetB (spec := spec) w M p oE 1 (WhisperCheckPost fp hp dst x m0 q0) (execs [.store u1 u4])
      (fun _ c' => SplitWhisperPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst bs m0 q0 c') 1 :=
  det_straight_both [.store u1 u4] oE hb fun c ⟨hq, hfp, hhp, hm, hu1, _, _, _, hu4, _⟩ => by
    exec_simp [SplitWhisperPost, hq, hfp, hhp, hm, hu1, hu4, le_refl]
    refine ⟨by omega, fun _ _ hne => by simp [hne], ?_⟩
    rw [splitWhisperWire_eval_invalid ℓ Pt bs hinv]; rfl

private theorem splitWhisperFin_det (ℓ : Nat) (Pt : Type) [BitCodec Pt] (bs : List (BitVec 8))
    (hbase dst room oF : Nat) (hroom : 2 ≤ room) (hw : 16 ≤ w)
    (hblk : BlockAt p oF (splitWhisperFin w dst oF)) :
    ∃ g, DetB (spec := spec) w M p oF 83
      (fun c => (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ c.data.regs regHp ∧
          Fits w (c.data.regs regHp + bx bs.length)) ∧
        BlobAt w c.data.mem hbase (c.data.regs regHp) (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode bs)) g
      (fun c c' => SplitWhisperPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase
        (c.data.regs regFp) (c.data.regs regHp) dst bs c.data.mem c.queries c') (bx bs.length) := by
  have h' : BlockAt p oF (whisperCheckCode dst ++ ([RAMInstr.branch (.eq u3 u4) (oF + 19)] ++
      ([RAMInstr.store u1 u4] ++ ([RAMInstr.jump (oF + 83)] ++ whisperValidArm w dst oF)))) := hblk
  have hBr : p[oF + 16]? = some (.branch (.eq u3 u4) (oF + 16 + 1 + 2)) := h'.right.left.singleton
  have hJmp : p[oF + 16 + 1 + 1]? = some (.jump (oF + 16 + (1 + 2 + 64))) := h'.right.right.right.left.singleton
  have hArm : BlockAt p (oF + 19) (whisperValidSetup w ++ (copyLoop (oF + 35) ++ whisperFinOpt dst)) := h'.right.right.right.right
  have hw0 : 0 < w := by omega
  refine det_param _ (fun c => (c.queries, c.data.regs regFp, c.data.regs regHp, c.data.mem (c.data.regs regFp + (dst + 1)), c.data.mem))
    (fun ⟨q0, fp, hp, x, m0⟩ c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧
      m0 (fp + (dst + 1)) = x ∧ (fp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ hp ∧ Fits w (hp + bx bs.length)) ∧
      BlobAt w m0 hbase hp x (BitCodec.encode bs))
    _ (fun _ ⟨hP, hB⟩ => ⟨rfl, rfl, rfl, rfl, rfl, hP, hB⟩) fun ⟨q0, fp, hp, x, m0⟩ => ?_
  by_cases hValid : (fp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ hp ∧ Fits w (hp + bx bs.length)) ∧
      BlobAt w m0 hbase hp x (BitCodec.encode bs)
  · obtain ⟨⟨hdr, hb0, hbh, hfit⟩, hBlob⟩ := hValid
    obtain ⟨hLx, hbx, hxh⟩ := blob_facts hw0 hBlob
    have hz_src := Nat.zero_le (9 * bs.length / w)
    have hChkDet := whisperCheck_det (spec := spec) (M := M) dst oF h'.left q0 fp hp x (bx bs.length) m0 hw hfit (by omega) (by omega)
    by_cases hOk : ∃ body, bs = wireWhisper :: body
    · obtain ⟨body, rfl⟩ := hOk
      have hflag0 : (10 - m0 x) + ((m0 (x + 1) &&& 511) ^^^ 5) = 0 := by
        rw [hBlob.1]; exact (whisper_flag_zero_iff hw m0 (x + 1) (wireWhisper :: body) hBlob.2.2.2).mpr ⟨body, rfl⟩
      have hfit' := hfit; unfold bx at hfit'
      have hlen_cons : (wireWhisper :: body).length = body.length + 1 := rfl
      rw [hlen_cons] at hLx hxh hfit'
      let Lb := 9 * body.length + 1
      have hd_src := Nat.div_le_self (9 * (body.length + 1)) w; have hd_dst := Nat.div_le_self (9 * body.length) w
      have hSetDet := whisperSetup_det (spec := spec) (M := M) (oF + 19) hArm.left q0 fp hp dst x
        (9 * (body.length + 1) + 1) m0 hw hLx (fits_mono hfit' (by omega)) (fits_mono hfit' (by omega))
      rw [show 9 * (body.length + 1) + 1 - 9 = Lb by omega, show 9 * (body.length + 1) + 1 - 1 = 9 + 9 * body.length by omega] at hSetDet
      have hsrc : ∀ i, i < 9 + 9 * body.length → x + 1 + i / w < hp := fun i hi => by
        have := Nat.div_le_div_right (c := w) (show i ≤ 9 * (body.length + 1) by omega); omega
      obtain ⟨gL, hLoopDet⟩ := seg_loop (spec := spec) (M := M) (oF + 35) hArm.right.left fp (hp + 1) Lb
        (Function.update m0 hp (hp + 1)) q0 (fun _ => false) 0 (x + 1) 9 body.length hp hw
        (fits_mono hfit' (by omega)) (fits_mono hfit' (by rw [show 9 + 9 * body.length = 9 * (body.length + 1) by omega]; omega))
        (fits_mono hfit' (by omega)) (fits_mono hfit' (by rw [Nat.zero_add]; omega)) (fun i hi => Nat.lt_succ_of_lt (hsrc i hi))
      have hFinDet := whisperFinOpt_det (spec := spec) (M := M) (oF + 35 + 38) dst hArm.right.right fp (hp + 1) Lb hp hw
        (by omega) (fits_mono hfit' (by omega)) (fits_mono hfit' (by omega))
        (fits_mono hfit' (by show (hp + 1) + (9 * body.length) / w + 1 + 1 ≤ _; omega))
      have hA2 := det_seq (det_seq hSetDet hLoopDet fun _ _ _ hq => hq) hFinDet fun _ _ _ ⟨_, ⟨_, hF', hH', hW', _, _, _, _, _, hhd, _, _⟩, hxF'⟩ => ⟨hF', hH', hW', hxF', hhd⟩
      have hArmPost : DetB (spec := spec) w M p (oF + 19) 64 (WhisperCheckPost fp hp dst x m0 q0)
          (fun c => execs (whisperFinOpt dst) (gL (execs (whisperValidSetup w) c)))
          (fun _ c' => SplitWhisperPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst (wireWhisper :: body) m0 q0 c')
          (16 + (body.length * 38 + 1) + 10) := by
        refine hA2.mono' (fun _ h => h) (fun c _ _ ⟨⟨_, ⟨hq1, _, _, _, _, _, _, _, hlow1, hhd1, hbits1, hinv1⟩, _⟩, hq2, hF2, hH2, hm2⟩ => ?_) le_rfl
        have hWl := wordsFor_le_self (w := w) (L := Lb) hw0; have hLb_enc : (BitCodec.encode body).length = Lb := enc_len body
        refine ⟨by rw [hq2, hq1], hF2, by rw [hH2]; omega,
          by rw [hH2]; show (hp + 1) + 1 + wordsFor w Lb ≤ hp + bx (wireWhisper :: body).length; rw [hlen_cons]; unfold bx; omega,
          fun a ha hne => by rw [hm2, Function.update_of_ne hne, hlow1 a (by omega), Function.update_of_ne (by omega)], ?_⟩
        have hm_hp : Function.update (gL (execs (whisperValidSetup w) c)).data.mem (fp + dst) hp hp = hp + 1 := by
          rw [Function.update_of_ne (by omega), hlow1 hp (by omega), Function.update_self]
        change Computational.Proofs.WordRAM.Compile.Interface.Repr (S := atomicSig ℓ Pt) _ _ _ _ _ (.opt (.base (.bytes 32))) (some body) _
        simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr]
        rw [hH2, hm2, Function.update_self, hm_hp]
        refine ⟨by omega, hbh, by omega, by omega, by change Fits w (BitCodec.encode body).length; rw [hLb_enc]; exact fits_mono hfit' (by omega),
          by change _ = (BitCodec.encode body).length; rw [Function.update_of_ne (by omega), hhd1, hLb_enc],
          by omega, by change _ + _ + wordsFor w (BitCodec.encode body).length ≤ _; rw [hLb_enc], ?_⟩
        change unpackWords w _ _ (BitCodec.encode body).length = BitCodec.encode body
        rw [unpackWords_eq_iff_sb hw0]; intro i hi; rw [hLb_enc] at hi
        have hsbm : sb w (Function.update (gL (execs (whisperValidSetup w) c)).data.mem (fp + dst) hp) ((hp + 1) + 1) i =
            sb w (gL (execs (whisperValidSetup w) c)).data.mem ((hp + 1) + 1) i := by
          unfold sb; rw [Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (show fp + dst < (hp + 1) + 1 by omega) (Nat.le_add_right _ _)))]
        have hgd : (BitCodec.encode body)[i]'(by rw [hLb_enc]; exact hi) = (BitCodec.encode body).getD i false := by
          simp [List.getD, List.getElem?_eq_getElem (by rw [hLb_enc]; exact hi)]
        rw [hsbm, hgd]
        by_cases hi9 : i < 9 * body.length
        · have hb1 := hbits1 i (by omega); beta_reduce at hb1; rw [hb1, ite_eq_right (Nat.not_lt_zero i), Nat.sub_zero]
          have hsbm1 : sb w (Function.update m0 hp (hp + 1)) (x + 1) (9 + i) = sb w m0 (x + 1) (9 + i) := by
            unfold sb; rw [Function.update_of_ne (Nat.ne_of_lt (hsrc (9 + i) (by omega)))]
          rw [hsbm1, sb_blob_fl hw0 hBlob (9 + i) (by rw [hlen_cons]; omega), fl_cons,
            gD_app_r (by rw [List.length_cons, enc8_length]; omega), List.length_cons, enc8_length,
            show 9 + i - (8 + 1) = i by omega, enc_gD_fl body hi9]
        · obtain rfl : i = 9 * body.length := by omega
          rw [enc_gD_last body]; unfold sb; rw [Nat.zero_add] at hinv1; exact testBit_false_of_lt_pow hinv1 le_rfl
      have hIte := det_ite_true (spec := spec) (w := w) (M := M) (p := p) (o := oF + 16) (le := 1) (lt := 64)
        (.eq u3 u4) (Pre := WhisperCheckPost fp hp dst x m0 q0) hBr hJmp hArmPost
        (fun _ _ hc => by simp [condHolds, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2, hflag0])
        (fun _ _ hc => by simpa [WhisperCheckPost, goto] using hc)
      exact ⟨_, (det_seq hChkDet hIte fun _ _ _ hq => hq).mono'
        (fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩)
        (fun _ _ ⟨hq0, hfp, hhp, hm, _⟩ hq _ => by rw [hq0, hfp, hhp, hm]; exact hq.2) (by rw [hlen_cons]; unfold bx; omega)⟩
    · have hflag_nz : (10 - m0 x) + ((m0 (x + 1) &&& 511) ^^^ 5) ≠ 0 := by
        rw [hBlob.1]; exact fun hz => hOk ((whisper_flag_zero_iff hw m0 (x + 1) bs hBlob.2.2.2).mp hz)
      have hInvDet := whisperInvalid_det (spec := spec) (w := w) (M := M) ℓ Pt bs hOk (oF + 16 + 1) h'.right.right.left hbase q0 fp hp dst x m0
      have hIte := det_ite_false (spec := spec) (w := w) (M := M) (p := p) (o := oF + 16) (le := 1) (lt := 64)
        (.eq u3 u4) (Pre := WhisperCheckPost fp hp dst x m0 q0) hBr hJmp hInvDet
        (fun _ _ hc => by simp only [condHolds, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2, decide_eq_false_iff_not]; exact hflag_nz)
        (fun _ _ hc => by simpa [WhisperCheckPost, goto] using hc)
      exact ⟨_, (det_seq hChkDet hIte fun _ _ _ hq => hq).mono'
        (fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩)
        (fun _ _ ⟨hq0, hfp, hhp, hm, _⟩ hq _ => by rw [hq0, hfp, hhp, hm]; simpa [SplitWhisperPost, goto] using hq.2) (by unfold bx; omega)⟩
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) oF 83 _ id (fun _ _ => False)).mono'
      (fun _ ⟨_, _, _, _, _, hP, hB⟩ => hValid ⟨hP, hB⟩) (fun _ _ _ h => h.elim) le_rfl⟩

end Det

/-! ## 3. Wide-field accounting, `GenOK`, and table -/

section Table

variable (ℓ : Nat) (Pt : Type)

private theorem wideSum_splitWhisperFin {N w dst oF : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (hd : dst ≤ N) (ho : oF + 83 ≤ N) : wideSum N (splitWhisperFin w dst oF) ≤ 22 := by widesum_auto

@[expose] def codeSplitWhisper (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => splitWhisperFin w dst oF)

private theorem gen_splitWhisper [BitCodec Pt] {w B : Nat} {M : RAMMacros}
    {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 16 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.splitWhisperWire))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOK w M (@sEnc (atomicSig ℓ Pt) _) B (codeSplitWhisper w ga la) (la + 83) (opReq ra)
      (fun ρ => Xa ρ + bx (a.eval ρ).length)
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.splitWhisperWire a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp only [codeSplitWhisper, codeUn, List.length_append, hlA, splitWhisperFin_length],
    fun ρ => tA ρ + bx (a.eval ρ).length, fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codeSplitWhisper, codeUn] at hblk
  refine ExprOK.unaryDet (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.splitWhisperWire a) a
    offs dst room oP la 83 tA (fun ρ => bx (a.eval ρ).length) (by omega)
    (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (fun _ h => h.1) fun ρ hb_base {ι} {spec} _ _ => ?_
  obtain ⟨g, hg⟩ := splitWhisperFin_det (spec := spec) (w := w) (M := M) (p := p)
    ℓ Pt (a.eval ρ) hb_base dst room (oP + la) (by omega) hw (hlA offs (dst + 1) oP ▸ hblk.right)
  exact ⟨g, hg.mono' (fun _ ⟨⟨_, _, hb0, hw', hbh, hfit, _⟩, _, hR⟩ => ⟨⟨hw', hb0, hbh, hfit⟩, hR.2.2⟩)
    (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩) le_rfl⟩

@[expose] def splitWhisperWireOp (w : Nat) : InlineOp (atomicPureOps ℓ Pt) .splitWhisperWire where
  code := codeSplitWhisper w; len := (· + 83); req := opReq; x v := bx v.length

@[expose] def atomicSplitWhisperTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .splitWhisperWire => some (splitWhisperWireOp ℓ Pt w)
  | _ => none

private theorem atomicSplitWhisperTbl_supp (w : Nat) :
    ∀ o io, atomicSplitWhisperTbl ℓ Pt w o = some io → ∃ h : o = .splitWhisperWire, h ▸ io = splitWhisperWireOp ℓ Pt w := by
  intro o io h; cases o <;> simp only [atomicSplitWhisperTbl, reduceCtorEq, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩

theorem atomicSplitWhisperTbl_OK [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) :
    (atomicSplitWhisperTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  singleTbl_OK (atomicSplitWhisperTbl_supp ℓ Pt w) fun _ _ a ga la ra Xa hA => gen_splitWhisper ℓ Pt hw a ga la ra Xa hA

theorem atomicSplitWhisperTbl_covers_splitWhisperWire (w : Nat) :
    (atomicSplitWhisperTbl ℓ Pt w).Covers AtomicPureOp.splitWhisperWire := by simp [InlineTbl.Covers, atomicSplitWhisperTbl]

theorem atomicSplitWhisperTbl_bnd22 (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ v, (atomicPureOps ℓ Pt).ioW .splitWhisperWire v ≤ s .splitWhisperWire v) :
    TblBnd (atomicSplitWhisperTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 83 N (fun _ => 22) :=
  singleTbl_bnd (atomicSplitWhisperTbl_supp ℓ Pt w)
    (fun v => bx_le_io (by show 1 ≤ 2; omega) (by show (v.length + 31) / 32 + 1 ≤ ((v.length + 31) / 32 + 1) + _; omega) (hs v))
    (fun ra => by show max 2 (ra + 1) ≤ ra + 7; omega) (fun _ => le_rfl)
    (fun _ _ _ _ hA => by rw [Nat.add_comm]; exact genW_un hA (fun _ _ _ hd ho => ⟨splitWhisperFin_length .., wideSum_splitWhisperFin hN hwN (by omega) ho⟩) le_rfl)

theorem atomicSplitWhisperTbl_bnd (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ v, (atomicPureOps ℓ Pt).ioW .splitWhisperWire v ≤ s .splitWhisperWire v) :
    TblBnd (atomicSplitWhisperTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 87 N (fun _ => 88) :=
  (atomicSplitWhisperTbl_bnd22 ℓ Pt w hN hwN s hs).mono (fun _ _ => le_rfl) le_rfl (by omega) (fun _ => by omega)

end Table

end Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps
