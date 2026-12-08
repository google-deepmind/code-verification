/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineBytesOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4  -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec
import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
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
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (BlockExitsTouched InstrTouchedBelow
  InstrsTouchedBelow execs_touchedBelow InlineOp.OKT InlineOp.OKT.of_OK InlineTbl.OKT genTouched_un)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (shift_mask_full shift_mask_full_lt shift_one_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb unpackWords_eq_iff_sb testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3 u4 u5 copyLoop fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length wordsFor_le_self)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl_cons enc8_length wordsFor_eq SegSt)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len enc_gD_fl enc_gD_last sb_blob_fl gD_app_r blob_facts)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (DetTB detTB_toDetB
  detTB_toBlockExitsTouched detTAt_intro detTAt_straight_end detTAt_step_detBT4
  detTAt_step_detBT4Ex detTAt_step_detBT4_end detTAt_rawIte_true detTAt_rawIte_false
  seg_loop_detBT4)
open Computational.Proofs.WordRAM.Compile.InlineBytesOps (bx bx_le_io)
open Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4 (DetBT4 maxFields)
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

theorem whisperCheck_detBT4 (dst oF : Nat) (hb : BlockAt p oF (whisperCheckCode dst))
    (q0 fp hp x extra B : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w) (hfit : Fits w (hp + extra))
    (hdst : fp + dst + 2 ≤ hp) (hx : x + 2 ≤ hp) (hB : hp ≤ B) :
    DetBT4 (spec := spec) w M p oF (whisperCheckCode dst) (maxFields (whisperCheckCode dst))
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = x)
      (execs (whisperCheckCode dst)) (fun _ c' => WhisperCheckPost fp hp dst x m0 q0 c')
      16 (fun _ => B) := by
  have hfd1 : fp + dst + 1 = fp + (dst + 1) := by omega
  have hand := and_511_lt (m0 (x + 1)); have hxor := xor_5_lt (m0 (x + 1))
  have h1 : Fits w 1 := fits_two_pow_le hw (by norm_num)
  have h0 : Fits w 0 := fits_two_pow_le hw (by norm_num)
  have h5 : Fits w 5 := fits_two_pow_le hw (by norm_num)
  have h10 : Fits w 10 := fits_two_pow_le hw (by norm_num)
  have h511 : Fits w 511 := fits_two_pow_le hw (by norm_num)
  ram_symexec using hb [whisperCheckCode] unfolding [WhisperCheckPost]
  all_goals try simp only [hfd1] at *
  all_goals simp only [*]
  all_goals first
    | rfl | omega
    | exact fits_mono hfit (by omega)
    | exact fits_two_pow_le hw (by omega)

theorem whisperCheck_det (dst oF : Nat) (hb : BlockAt p oF (whisperCheckCode dst))
    (q0 fp hp x extra : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w) (hfit : Fits w (hp + extra))
    (hdst : fp + dst + 2 ≤ hp) (hx : x + 2 ≤ hp) :
    DetB (spec := spec) w M p oF 16
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = x)
      (execs (whisperCheckCode dst)) (fun _ c' => WhisperCheckPost fp hp dst x m0 q0 c') 16 :=
  (whisperCheck_detBT4 dst oF hb q0 fp hp x extra hp m0 hw hfit hdst hx le_rfl).toDetB

set_option linter.unusedSimpArgs false in
theorem whisperSetup_detBT4 (oS : Nat) (hb : BlockAt p oS (whisperValidSetup w))
    (q0 fp hp dst x Lx B : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w)
    (hLx : m0 x = Lx) (hfLx : Fits w Lx) (hfh : Fits w (hp + 2)) (hB : hp + 2 < B) :
    DetBT4 (spec := spec) w M p oS (whisperValidSetup w) (maxFields (whisperValidSetup w))
      (WhisperCheckPost fp hp dst x m0 q0) (execs (whisperValidSetup w))
      (fun _ c' => SegSt w fp (hp + 1) (Lx - 9) (Function.update m0 hp (hp + 1)) q0 (fun _ => false) 0 c' ∧
        c'.data.regs xA = x + 1 ∧ c'.data.regs xS = 9 ∧ c'.data.regs xE = Lx - 1 ∧ c'.data.regs xF = hp)
      16 (fun _ => B) := by
  have hw1 : 1 ≤ w := by omega
  have hwfit : Fits w w := Nat.lt_two_pow_self
  refine ⟨hb, ?_, by ram_smallp [whisperValidSetup], by ram_qfree [whisperValidSetup]⟩
  exact det_straight_both (whisperValidSetup w) oS hb fun c ⟨hq, hfp, hhp, hm, _, hu2, hxA, hxB, _, _⟩ => by
    rw [hLx] at hu2
    refine ⟨?_, ?_, execs_touchedBelow (by
      simp +decide only [whisperValidSetup, InstrsTouchedBelow, InstrTouchedBelow, exec,
        RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true, ite_false,
        hhp, true_and, and_true]; omega)⟩
    · exec_simp [whisperValidSetup, hhp, hu2]
      exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfh (by omega), fits_mono hfLx (by omega),
        fits_two_pow_le hw (by norm_num), fits_mono hfLx (by omega), fits_mono hfh (by omega),
        fits_two_pow_le hw (by norm_num), hwfit, fits_mono hwfit (Nat.sub_le _ _),
        shift_one_lt (by omega), fits_mono (shift_one_lt (by omega)) (Nat.sub_le _ _), shift_mask_full_lt hw1⟩
    · exec_simp [SegSt, whisperValidSetup, hq, hfp, hhp, hm, hu2, hxA, hxB, shift_mask_full hw1]
      exact ⟨fun z hz => by rw [ite_eq_right (by omega), ite_eq_right (by omega)], by simp, fun _ hi => by omega, by simp⟩

theorem whisperSetup_det (oS : Nat) (hb : BlockAt p oS (whisperValidSetup w))
    (q0 fp hp dst x Lx : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w)
    (hLx : m0 x = Lx) (hfLx : Fits w Lx) (hfh : Fits w (hp + 2)) :
    DetB (spec := spec) w M p oS 16 (WhisperCheckPost fp hp dst x m0 q0) (execs (whisperValidSetup w))
      (fun _ c' => SegSt w fp (hp + 1) (Lx - 9) (Function.update m0 hp (hp + 1)) q0 (fun _ => false) 0 c' ∧
        c'.data.regs xA = x + 1 ∧ c'.data.regs xS = 9 ∧ c'.data.regs xE = Lx - 1 ∧ c'.data.regs xF = hp) 16 :=
  (whisperSetup_detBT4 oS hb q0 fp hp dst x Lx (hp + 3) m0 hw hLx hfLx hfh (by omega)).toDetB

theorem whisperFinOpt_detBT4 (o dst : Nat) (hb : BlockAt p o (whisperFinOpt dst))
    (fp hp1 Lb f B : Nat) (hw : 16 ≤ w) (hL : 1 ≤ Lb) (hfL : Fits w Lb)
    (hfd : Fits w (fp + dst)) (hfh : Fits w (hp1 + (Lb - 1) / w + 1 + 1))
    (hB : hp1 < B) (hfdB : fp + dst < B) :
    DetBT4 (spec := spec) w M p o (whisperFinOpt dst) (maxFields (whisperFinOpt dst))
      (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp1 ∧ c.data.regs xW = w ∧
        c.data.regs xF = f ∧ c.data.mem hp1 = Lb)
      (execs (whisperFinOpt dst))
      (fun c c' => c'.queries = c.queries ∧ c'.data.regs regFp = fp ∧
        c'.data.regs regHp = hp1 + 1 + wordsFor w Lb ∧
        c'.data.mem = Function.update c.data.mem (fp + dst) f)
      10 (fun _ => B) := by
  have hw0 : 0 < w := by omega
  have h1 : Fits w 1 := fits_two_pow_le hw (by norm_num)
  have hdstF : Fits w dst := fits_mono hfd (by omega)
  have hwf : wordsFor w Lb = (Lb - 1) / w + 1 := wordsFor_eq hw0 hL
  ram_symexec using hb [whisperFinOpt]
  all_goals simp only [*]
  all_goals first
    | rfl
    | exact fits_mono hfh (by omega)
    | exact fits_mono hfL (Nat.sub_le _ _)
    | exact fits_mono hfL (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _))
    | omega

theorem whisperFinOpt_det (o dst : Nat) (hb : BlockAt p o (whisperFinOpt dst)) (fp hp1 Lb f : Nat)
    (hw : 16 ≤ w) (hL : 1 ≤ Lb) (hfL : Fits w Lb) (hfd : Fits w (fp + dst))
    (hfh : Fits w (hp1 + (Lb - 1) / w + 1 + 1)) :
    DetB (spec := spec) w M p o 10
      (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp1 ∧ c.data.regs xW = w ∧
        c.data.regs xF = f ∧ c.data.mem hp1 = Lb)
      (execs (whisperFinOpt dst))
      (fun c c' => c'.queries = c.queries ∧ c'.data.regs regFp = fp ∧
        c'.data.regs regHp = hp1 + 1 + wordsFor w Lb ∧ c'.data.mem = Function.update c.data.mem (fp + dst) f) 10 :=
  (whisperFinOpt_detBT4 o dst hb fp hp1 Lb f (max hp1 (fp + dst) + 1) hw hL hfL hfd hfh
    (by omega) (by omega)).toDetB

private def SplitWhisperPost {ℓ : Nat} {Pt : Type} (w : Nat)
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (hb fp hp dst : Nat) (bs : List (BitVec 8)) (m0 : Nat → Nat) (q0 : Nat) (c' : RAMCfg numRegs) : Prop :=
  c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ hp ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ hp + bx bs.length ∧
  (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
  Repr (S := atomicSig ℓ Pt) w enc hb (c'.data.regs regHp) c'.data.mem (.opt (.base (.bytes 32)))
    ((atomicPureOps ℓ Pt).eval .splitWhisperWire bs) (c'.data.mem (fp + dst))

private theorem splitWhisperFin_detTB (ℓ : Nat) (Pt : Type) [BitCodec Pt] (bs : List (BitVec 8))
    (hbase dst room oF : Nat) (hroom : 2 ≤ room) (hw : 16 ≤ w)
    (hblk : BlockAt p oF (splitWhisperFin w dst oF)) :
    DetTB (spec := spec) w M p oF 83
      (fun c => (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ c.data.regs regHp ∧
          Fits w (c.data.regs regHp + bx bs.length)) ∧
        BlobAt w c.data.mem hbase (c.data.regs regHp) (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode bs))
      (fun c c' => SplitWhisperPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase
        (c.data.regs regFp) (c.data.regs regHp) dst bs c.data.mem c.queries c')
      (bx bs.length) (fun c => c.data.regs regHp + bx bs.length) := by
  have h' : BlockAt p oF (whisperCheckCode dst ++ ([RAMInstr.branch (.eq u3 u4) (oF + 19)] ++
      ([RAMInstr.store u1 u4] ++ ([RAMInstr.jump (oF + 83)] ++ whisperValidArm w dst oF)))) := hblk
  have hBr : p[oF + 16]? = some (.branch (.eq u3 u4) (oF + 16 + 1 + 2)) := h'.right.left.singleton
  have hJmp : p[oF + 16 + 1 + 1]? = some (.jump (oF + 16 + (1 + 2 + 64))) := h'.right.right.right.left.singleton
  have hArm : BlockAt p (oF + 19) (whisperValidSetup w ++ (copyLoop (oF + 35) ++ whisperFinOpt dst)) := h'.right.right.right.right
  have hw0 : 0 < w := by omega
  refine detTAt_intro fun c0 ⟨⟨hdr, hb0, hbh, hfit⟩, hBlob⟩ => ?_
  set q0 := c0.queries; set fp := c0.data.regs regFp; set hp := c0.data.regs regHp
  set m0 := c0.data.mem; set x := m0 (fp + (dst + 1)); let Bnd := hp + bx bs.length
  obtain ⟨hLx, _, hxh⟩ := blob_facts hw0 hBlob
  have hz_src := Nat.zero_le (9 * bs.length / w)
  have hbx_pos : 0 < bx bs.length := by unfold bx; omega
  refine detTAt_step_detBT4
    (whisperCheck_detBT4 dst oF h'.left q0 fp hp x (bx bs.length) Bnd m0 hw hfit (by omega) (by omega) (by dsimp only [Bnd]; omega))
    ⟨rfl, rfl, rfl, rfl, rfl⟩ le_rfl (fun c1 hChk => ?_) rfl (by simp) (by unfold bx; omega)
  simp only [whisperCheckCode_length]
  by_cases hOk : ∃ body, bs = wireWhisper :: body
  · obtain ⟨body, rfl⟩ := hOk
    have hflag0 : (10 - m0 x) + ((m0 (x + 1) &&& 511) ^^^ 5) = 0 := by
      rw [hBlob.1]; exact (whisper_flag_zero_iff hw m0 (x + 1) (wireWhisper :: body) hBlob.2.2.2).mpr ⟨body, rfl⟩
    have hfit' := hfit; have hlen_cons : (wireWhisper :: body).length = body.length + 1 := rfl
    rw [hlen_cons] at hLx hxh hfit'; unfold bx at hfit'
    let Lb := 9 * body.length + 1
    have hd_src := Nat.div_le_self (9 * (body.length + 1)) w; have hd_dst := Nat.div_le_self (9 * body.length) w
    refine detTAt_rawIte_true hBr hJmp (by simp [condHolds, hChk.2.2.2.2.2.2.2.2.1, hChk.2.2.2.2.2.2.2.2.2, hflag0]) ?_
      (by simp) (by unfold bx; omega)
    have hSet := whisperSetup_detBT4 (spec := spec) (M := M) (oF + 19) hArm.left q0 fp hp dst x
      (9 * (body.length + 1) + 1) Bnd m0 hw hLx (fits_mono hfit' (by omega)) (fits_mono hfit' (by omega))
      (by dsimp only [Bnd]; rw [hlen_cons]; unfold bx; omega)
    rw [show 9 * (body.length + 1) + 1 - 9 = Lb by omega, show 9 * (body.length + 1) + 1 - 1 = 9 + 9 * body.length by omega] at hSet
    refine detTAt_step_detBT4 hSet (by simpa [WhisperCheckPost, goto] using hChk) le_rfl
      (fun c2 ⟨hSeg2, hxA2, hxS2, hxE2, hxF2⟩ => ?_) rfl (by simp) (by unfold bx; omega)
    have hsrc : ∀ i, i < 9 + 9 * body.length → x + 1 + i / w < hp := fun i hi => by
      have := Nat.div_le_div_right (c := w) (show i ≤ 9 * (body.length + 1) by omega); omega
    refine detTAt_step_detBT4Ex
      (seg_loop_detBT4 (oL := oF + 35) (Nbound := oF + 35 + 38) hArm.right.left fp (hp + 1) Lb Bnd
        (Function.update m0 hp (hp + 1)) q0 (fun _ => false) 0 (x + 1) 9 body.length hp hw
        (fits_mono hfit' (by omega)) (fits_mono hfit' (by rw [show 9 + 9 * body.length = 9 * (body.length + 1) by omega]; omega))
        (fits_mono hfit' (by omega)) (fits_mono hfit' (by rw [Nat.zero_add]; omega))
        (fun i hi => Nat.lt_succ_of_lt (hsrc i hi))
        (by rw [Nat.zero_add]; dsimp only [Bnd]; rw [hlen_cons]; unfold bx; omega) le_rfl)
      ⟨hSeg2, hxA2, hxS2, hxE2, hxF2⟩ le_rfl
      (fun c3 ⟨⟨hq1, hF', hH', hW', _, _, _, _, hlow1, hhd1, hbits1, hinv1⟩, hxF'⟩ => ?_)
      (by simp) (by simp) (by rw [hlen_cons]; unfold bx; omega)
    refine detTAt_step_detBT4_end
      (whisperFinOpt_detBT4 (spec := spec) (M := M) (oF + 35 + 38) dst hArm.right.right fp (hp + 1) Lb hp Bnd hw
        (by omega) (fits_mono hfit' (by omega)) (fits_mono hfit' (by omega))
        (fits_mono hfit' (by show (hp + 1) + (9 * body.length) / w + 1 + 1 ≤ _; omega))
        (by dsimp only [Bnd]; rw [hlen_cons]; unfold bx; omega)
        (by dsimp only [Bnd]; rw [hlen_cons]; unfold bx; omega))
      ⟨hF', hH', hW', hxF', hhd1⟩ le_rfl
      (fun c4 ⟨hq2, hF2, hH2, hm2⟩ => ?_) (by simp) (by simp) (by rw [hlen_cons]; unfold bx; omega)
    have hWl := wordsFor_le_self (w := w) (L := Lb) hw0; have hLb_enc : (BitCodec.encode body).length = Lb := enc_len body
    refine ⟨by rw [hq2, hq1], hF2, by rw [hH2]; omega,
      by rw [hH2]; show (hp + 1) + 1 + wordsFor w Lb ≤ hp + bx (wireWhisper :: body).length; rw [hlen_cons]; unfold bx; omega,
      fun a ha hne => by rw [hm2, Function.update_of_ne hne, hlow1 a (by omega), Function.update_of_ne (by omega)], ?_⟩
    have hm_hp : Function.update c3.data.mem (fp + dst) hp hp = hp + 1 := by
      rw [Function.update_of_ne (by omega), hlow1 hp (by omega), Function.update_self]
    change Computational.Proofs.WordRAM.Compile.Interface.Repr (S := atomicSig ℓ Pt) _ _ _ _ _ (.opt (.base (.bytes 32))) (some body) _
    simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr]
    rw [hH2, hm2, Function.update_self, hm_hp]
    refine ⟨by omega, hbh, by omega, by omega, by change Fits w (BitCodec.encode body).length; rw [hLb_enc]; exact fits_mono hfit' (by omega),
      by change _ = (BitCodec.encode body).length; rw [Function.update_of_ne (by omega), hhd1, hLb_enc],
      by omega, by change _ + _ + wordsFor w (BitCodec.encode body).length ≤ _; rw [hLb_enc], ?_⟩
    change unpackWords w _ _ (BitCodec.encode body).length = BitCodec.encode body
    rw [unpackWords_eq_iff_sb hw0]; intro i hi; rw [hLb_enc] at hi
    have hsbm : sb w (Function.update c3.data.mem (fp + dst) hp) ((hp + 1) + 1) i = sb w c3.data.mem ((hp + 1) + 1) i := by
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
  · have hflag_nz : (10 - m0 x) + ((m0 (x + 1) &&& 511) ^^^ 5) ≠ 0 := by
      rw [hBlob.1]; exact fun hz => hOk ((whisper_flag_zero_iff hw m0 (x + 1) bs hBlob.2.2.2).mp hz)
    refine detTAt_rawIte_false hBr hJmp
      (by simp only [condHolds, hChk.2.2.2.2.2.2.2.2.1, hChk.2.2.2.2.2.2.2.2.2, decide_eq_false_iff_not]; exact hflag_nz)
      ?_ (by simp) (by unfold bx; omega)
    obtain ⟨hq1, hfp1, hhp1, hm1, hu1, _, _, _, hu4, _⟩ := hChk
    refine detTAt_straight_end h'.right.right.left ⟨trivial, trivial⟩
      ⟨by simp only [InstrTouchedBelow, goto, hu1]; omega, trivial⟩
      ?_ rfl rfl (by unfold bx; omega)
    refine ⟨by simp [goto, execs_cons, execs_nil, exec, hq1],
      by simp [goto, execs_cons, execs_nil, exec, hfp1],
      by simp [goto, execs_cons, execs_nil, exec, hhp1],
      by simp [goto, execs_cons, execs_nil, exec, hhp1],
      fun a _ hne => by simp [goto, execs_cons, execs_nil, exec, hm1, hu1, hne], ?_⟩
    change Repr w (@sEnc (atomicSig ℓ Pt) _) hbase _ _ (.opt (.base (.bytes 32)))
      (AtomicPureOp.eval ℓ Pt .splitWhisperWire bs) _
    rw [splitWhisperWire_eval_invalid ℓ Pt bs hOk]
    simp only [goto, execs_cons, execs_nil, exec, hu1, hu4, Function.update_self]; rfl

private theorem splitWhisperFin_det (ℓ : Nat) (Pt : Type) [BitCodec Pt] (bs : List (BitVec 8))
    (hbase dst room oF : Nat) (hroom : 2 ≤ room) (hw : 16 ≤ w)
    (hblk : BlockAt p oF (splitWhisperFin w dst oF)) :
    ∃ g, DetB (spec := spec) w M p oF 83
      (fun c => (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ c.data.regs regHp ∧
          Fits w (c.data.regs regHp + bx bs.length)) ∧
        BlobAt w c.data.mem hbase (c.data.regs regHp) (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode bs)) g
      (fun c c' => SplitWhisperPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase
        (c.data.regs regFp) (c.data.regs regHp) dst bs c.data.mem c.queries c') (bx bs.length) :=
  detTB_toDetB (splitWhisperFin_detTB ℓ Pt bs hbase dst room oF hroom hw hblk)

theorem splitWhisperFin_exitsTouched (bs : List (BitVec 8))
    (hbase dst room oF : Nat) (hroom : 2 ≤ room) (hw : 16 ≤ w)
    (hblk : BlockAt p oF (splitWhisperFin w dst oF)) :
    BlockExitsTouched (spec := spec) w M p oF 83
      (fun c => (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ c.data.regs regHp ∧
          Fits w (c.data.regs regHp + bx bs.length)) ∧
        BlobAt w c.data.mem hbase (c.data.regs regHp) (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode bs))
      (fun c => c.data.regs regHp + bx bs.length) :=
  detTB_toBlockExitsTouched (splitWhisperFin_detTB 0 Unit bs hbase dst room oF hroom hw hblk)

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
  intro o io h; cases o with | splitWhisperWire => cases h; exact ⟨rfl, rfl⟩ | _ => cases h

theorem atomicSplitWhisperTbl_OK [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) :
    (atomicSplitWhisperTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  singleTbl_OK (atomicSplitWhisperTbl_supp ℓ Pt w) fun _ _ a ga la ra Xa hA => gen_splitWhisper ℓ Pt hw a ga la ra Xa hA

theorem splitWhisperWireOp_OKT [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (splitWhisperWireOp ℓ Pt w) := by
  refine InlineOp.OKT.of_OK (atomicSplitWhisperTbl_OK ℓ Pt w B hw .splitWhisperWire _ rfl) ?_
  intro M Γ a ga la ra Xa hA
  refine genTouched_un _ a (fun _ dst oF => splitWhisperFin w dst oF) 83
    (fun ρ => bx (a.eval ρ).length) hA le_rfl
    (fun _ => by simp only [Expr.cost, splitWhisperWireOp, Nat.mul_add]; omega) (fun _ h => h.1) ?_
  intro p offs dst room oP hroom hblk ρ hb ι spec _ _
  exact (splitWhisperFin_exitsTouched (a.eval ρ) hb dst room (oP + la) hroom hw hblk).mono
    (fun _ _ ⟨⟨_, _, hb0, hw', hbh, hfit, _⟩, _, hr⟩ => ⟨⟨hw', hb0, hbh, hfit⟩, hr.2.2⟩)
    (fun _ _ _ => le_rfl)

theorem atomicSplitWhisperTbl_OKT [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicSplitWhisperTbl ℓ Pt w) := by
  intro o io h; cases o with | splitWhisperWire => cases h; exact splitWhisperWireOp_OKT ℓ Pt w B hw | _ => cases h

theorem atomicSplitWhisperTbl_covers_splitWhisperWire (w : Nat) :
    (atomicSplitWhisperTbl ℓ Pt w).Covers AtomicPureOp.splitWhisperWire :=
  Option.some_ne_none _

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
