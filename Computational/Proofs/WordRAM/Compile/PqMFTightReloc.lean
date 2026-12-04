/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSize  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Link.TransducerLink1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Link.TransducerLink2  -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs

/-!
# Tight Linear Bank-Relocation & Linker Program-Size Bounds (`PqMFTightReloc`)

Untrusted, proofs only (`Computational/Proofs/WordRAM/Compile/`).
Sharp linear raw-program, `relocProg`, `Link1Params.prog`, and `linkProg1`/`linkProg2` size bounds
for `numRegs = 16` phase programs in terms of `(length, wideSum N₀, countQuery, countHalt, countMacro)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFTightReloc

open OracleSpec
open _root_.MainSecurity (BitCodec OracleRAMTransducer RAMInstr RAMProgram TwoStageRAMTransducer
  bitsToNat natFieldBits natToBits packBits ramInstrBits ramProgramBits wordsFor)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.DescBits (natFieldBits_mono natFieldBits_two_pow
  natToBits_length_le_iff)
open Computational.Proofs.WordRAM.Compile.CodeSize (fmax wideBits wideSum wideSum_cons)
open Computational.Proofs.MainSecurity.BitCodecProofs (bitsToNat_lt_two_pow)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (binTreeAux natFieldBits_le_of_lt_pow)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode clampBootHeader
  clampBootHeader_length clampCapCode concatPackToACode constBootHeader constBootHeader_length
  fA fR linkRegs natFieldBits_sysReg_le packBits_getElem packBits_length queryDispatchLen
  ramInstrBits_ge_six ramLoadAtBankCode regAPtr regALen regAOut regBank regBankSz regCur regOne
  regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero
  relocHaltCode relocInstr relocInstrLen relocInstr_length relocInstr_ramInstrBits_le relocOff
  relocProg relocProgAux relocProg_length relocProg_length_eq_relocOff
  relocQueryLen relocTarget streamAppendCode sysReg)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (FallbackSpec Link1Params
  boolLoadAtBankCode embA1 zeroWordsCode zeroWordsCode_length)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (Link2Params advDispBasePC
  advDispFuel advDispLeaves advHaltSitesAux advQuerySitesAux bitSliceAppendCode
  compileAdvBodyAux compileAdvUnit compileAdvUnit_length_le compileHaltStub compileHaltStubs
  compileQueryStub compileQueryStubsAux copyWordsCode copyWordsCode_length copyWordsLoop embA2
  linkProg1 linkProg1_segments linkProg2 linkProg2_segments mapCond packBoolBitCode
  segHAndFinPrep2 segHAndFinPrep2_length segHPre1 segHPre1_length segPostInit1 segPostPost2
  segPostPost2_length segPostPre1 segPostPre1_length segPostRes2 segPostRes2_length segPre2
  segPre2_length segPreInit1 segPreInit1_length segQPre1 segQPre1_length segQPre2 segQPre2_length
  shift1WordCode wordShiftRight1Code writeConstWordsCode)

/-! ## §1. Instruction-class counters (`countQuery`, `countHalt`, `countMacro`, `NoQHM`) -/

@[expose] def countQuery {r : ℕ} : RAMProgram r → ℕ
  | [] => 0 | .query _ _ _ _ :: tl => countQuery tl + 1 | _ :: tl => countQuery tl

@[expose] def countHalt {r : ℕ} : RAMProgram r → ℕ
  | [] => 0 | .halt _ _ :: tl => countHalt tl + 1 | _ :: tl => countHalt tl

@[expose] def countMacro {r : ℕ} : RAMProgram r → ℕ
  | [] => 0 | .macro _ _ _ _ _ :: tl => countMacro tl + 1 | _ :: tl => countMacro tl

@[expose] def isQHM {r : ℕ} : RAMInstr r → Bool
  | .query _ _ _ _ | .halt _ _ | .macro _ _ _ _ _ => true | _ => false

@[expose] def NoQHM {r : ℕ} (p : RAMProgram r) : Prop :=
  countQuery p = 0 ∧ countHalt p = 0 ∧ countMacro p = 0

@[simp] theorem countQuery_nil {r : ℕ} : countQuery ([] : RAMProgram r) = 0 := rfl
@[simp] theorem countHalt_nil {r : ℕ} : countHalt ([] : RAMProgram r) = 0 := rfl
@[simp] theorem countMacro_nil {r : ℕ} : countMacro ([] : RAMProgram r) = 0 := rfl

theorem countQuery_append {r : ℕ} (p q : RAMProgram r) :
    countQuery (p ++ q) = countQuery p + countQuery q := by
  induction p with | nil => simp | cons hd tl ih => cases hd <;> simp only [List.cons_append, countQuery, ih]; omega

theorem countHalt_append {r : ℕ} (p q : RAMProgram r) :
    countHalt (p ++ q) = countHalt p + countHalt q := by
  induction p with | nil => simp | cons hd tl ih => cases hd <;> simp only [List.cons_append, countHalt, ih]; omega

theorem countMacro_append {r : ℕ} (p q : RAMProgram r) :
    countMacro (p ++ q) = countMacro p + countMacro q := by
  induction p with | nil => simp | cons hd tl ih => cases hd <;> simp only [List.cons_append, countMacro, ih]; omega

theorem countQuery_cons_of_not {r : ℕ} {i : RAMInstr r} (hi : isQHM i = false) (p : RAMProgram r) :
    countQuery (i :: p) = countQuery p := by cases i <;> simp [isQHM, countQuery] at hi ⊢

theorem countHalt_cons_of_not {r : ℕ} {i : RAMInstr r} (hi : isQHM i = false) (p : RAMProgram r) :
    countHalt (i :: p) = countHalt p := by cases i <;> simp [isQHM, countHalt] at hi ⊢

theorem countMacro_cons_of_not {r : ℕ} {i : RAMInstr r} (hi : isQHM i = false) (p : RAMProgram r) :
    countMacro (i :: p) = countMacro p := by cases i <;> simp [isQHM, countMacro] at hi ⊢

theorem noQHM_nil {r : ℕ} : NoQHM ([] : RAMProgram r) := ⟨rfl, rfl, rfl⟩

theorem noQHM_cons {r : ℕ} {i : RAMInstr r} {p : RAMProgram r}
    (hi : isQHM i = false) (hp : NoQHM p) : NoQHM (i :: p) :=
  ⟨by rw [countQuery_cons_of_not hi, hp.1], by rw [countHalt_cons_of_not hi, hp.2.1],
   by rw [countMacro_cons_of_not hi, hp.2.2]⟩

theorem noQHM_append {r : ℕ} {p q : RAMProgram r} (hp : NoQHM p) (hq : NoQHM q) : NoQHM (p ++ q) :=
  ⟨by rw [countQuery_append, hp.1, hq.1], by rw [countHalt_append, hp.2.1, hq.2.1],
   by rw [countMacro_append, hp.2.2, hq.2.2]⟩

theorem noQHM_of_forall {r : ℕ} {p : RAMProgram r} (h : ∀ i ∈ p, isQHM i = false) : NoQHM p := by
  induction p with
  | nil => exact noQHM_nil
  | cons hd tl ih => exact noQHM_cons (h hd List.mem_cons_self) (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem noQHM_of_all {r : ℕ} {p : RAMProgram r} (h : p.all (fun i => !isQHM i) = true) : NoQHM p :=
  noQHM_of_forall fun i hi => by simpa using List.all_eq_true.1 h i hi

theorem noQHM_flatten {r : ℕ} {L : List (RAMProgram r)} (h : ∀ p ∈ L, NoQHM p) : NoQHM L.flatten := by
  induction L with
  | nil => exact noQHM_nil
  | cons hd tl ih => exact noQHM_append (h hd List.mem_cons_self) (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem countQuery_le_length {r : ℕ} (p : RAMProgram r) : countQuery p ≤ p.length := by
  induction p with | nil => simp | cons hd tl ih => cases hd <;> simp [countQuery] <;> omega

theorem countHalt_le_length {r : ℕ} (p : RAMProgram r) : countHalt p ≤ p.length := by
  induction p with | nil => simp | cons hd tl ih => cases hd <;> simp [countHalt] <;> omega

/-! ## §2. Sharp raw `RAMProgram 16` bit-size bound -/

theorem natFieldBits_fin16 (d : Fin numRegs) : natFieldBits d.val ≤ 10 ∧ d.val ≤ 15 := by
  have hd : d.val < 16 := by simpa [numRegs] using d.isLt
  have h : (natToBits d.val).length ≤ 4 := (natToBits_length_le_iff d.val 4).2 hd
  unfold natFieldBits; omega

theorem natFieldBits_fR_fin16 {r_A : ℕ} (d : Fin numRegs) :
    natFieldBits (fR (r_R := numRegs) (r_A := r_A) d).val ≤ 14 := by
  have hd : d.val < 16 := by simpa [numRegs] using d.isLt
  exact le_trans (natFieldBits_le_of_lt_pow (show (fR (r_R := numRegs) (r_A := r_A) d).val < 2 ^ 6 by simp [fR]; omega)) (by decide)

private theorem wideBits_bound {N : ℕ} {i : RAMInstr numRegs} {v : ℕ} (h : v ≤ fmax i) :
    natFieldBits v ≤ natFieldBits N + wideBits N i := by
  unfold wideBits; by_cases hf : fmax i ≤ N
  · simp only [hf, ↓reduceIte]; have := natFieldBits_mono (le_trans h hf); omega
  · simp only [hf, ↓reduceIte]; have := natFieldBits_mono h; omega

theorem ramInstrBits16_le_tight {N : ℕ} (_hN : 15 ≤ N) (i : RAMInstr numRegs) :
    ramInstrBits i ≤ max 44 (25 + natFieldBits N) + wideBits N i +
      (match i with | .macro _ _ _ _ _ => 19 | _ => 0) := by
  rcases i with ⟨d, v⟩ | ⟨d, s⟩ | ⟨op, d, a, b⟩ | ⟨d, a⟩ | ⟨a, s⟩ | t |
      ⟨⟨a, b⟩ | ⟨a, b⟩, t⟩ | ⟨d, s⟩ | ⟨p, l, o, n⟩ | ⟨m, p, l, o, n⟩ | ⟨p, l⟩
  · have := natFieldBits_fin16 d
    have := wideBits_bound (N := N) (i := .const d v) (v := v) (Nat.le_max_right _ _)
    dsimp only [ramInstrBits]; omega
  · have := natFieldBits_fin16 d; have := natFieldBits_fin16 s; dsimp only [ramInstrBits]; omega
  · have := natFieldBits_fin16 d; have := natFieldBits_fin16 a; have := natFieldBits_fin16 b; dsimp only [ramInstrBits]; omega
  · have := natFieldBits_fin16 d; have := natFieldBits_fin16 a; dsimp only [ramInstrBits]; omega
  · have := natFieldBits_fin16 a; have := natFieldBits_fin16 s; dsimp only [ramInstrBits]; omega
  · have := wideBits_bound (N := N) (i := .jump t) (v := t) le_rfl
    dsimp only [ramInstrBits]; omega
  · have := natFieldBits_fin16 a; have := natFieldBits_fin16 b
    have := wideBits_bound (N := N) (i := .branch (.eq a b) t) (v := t) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    dsimp only [ramInstrBits]; omega
  · have := natFieldBits_fin16 a; have := natFieldBits_fin16 b
    have := wideBits_bound (N := N) (i := .branch (.lt a b) t) (v := t) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    dsimp only [ramInstrBits]; omega
  · have := natFieldBits_fin16 d; have := natFieldBits_fin16 s; dsimp only [ramInstrBits]; omega
  · have := natFieldBits_fin16 p; have := natFieldBits_fin16 l; have := natFieldBits_fin16 o; have := natFieldBits_fin16 n
    dsimp only [ramInstrBits]; omega
  · have := natFieldBits_fin16 p; have := natFieldBits_fin16 l; have := natFieldBits_fin16 o; have := natFieldBits_fin16 n
    have := wideBits_bound (N := N) (i := .macro m p l o n) (v := m) (Nat.le_max_left _ _)
    dsimp only [ramInstrBits]; omega
  · have := natFieldBits_fin16 p; have := natFieldBits_fin16 l; dsimp only [ramInstrBits]; omega

theorem instrBitsSum16_le_tight {N : ℕ} (hN : 15 ≤ N) (p : RAMProgram numRegs) :
    (p.map ramInstrBits).sum ≤
      p.length * max 44 (25 + natFieldBits N) + wideSum N p + 19 * countMacro p := by
  induction p with
  | nil => simp [wideSum]
  | cons hd tl ih =>
      have hi := ramInstrBits16_le_tight hN hd
      simp only [List.map_cons, List.sum_cons, List.length_cons, wideSum_cons, Nat.succ_mul]
      cases hd <;> simp only [countMacro] at hi ⊢ <;> omega

theorem ramProgramBits16_le_tight {N : ℕ} (hN : 15 ≤ N) {p : RAMProgram numRegs} (hlen : p.length ≤ N) :
    ramProgramBits p ≤
      12 + natFieldBits N + p.length * max 44 (25 + natFieldBits N) + wideSum N p + 19 * countMacro p := by
  have hr : natFieldBits numRegs = 12 := by simpa [numRegs] using natFieldBits_two_pow 4
  have hl := natFieldBits_mono hlen; have hs := instrBitsSum16_le_tight hN p
  unfold ramProgramBits; omega

/-! ## §3. Sharp linear `relocProg` length & `ramInstrBits` bounds (`r_R = numRegs`) -/

theorem relocInstrLen_le_tight {r_R : ℕ} (mode : CapMode) (instr : RAMInstr r_R) :
    relocInstrLen mode instr ≤
      2 + (match instr with | .query _ _ _ _ => 32 | .halt _ _ => 3 | _ => 0) := by
  cases instr <;> cases mode <;> simp [relocInstrLen, relocQueryLen, queryDispatchLen]

theorem relocProg_length_le_tight {r_R r_A : ℕ} (w n_q : ℕ) (mode : CapMode)
    (p_R : RAMProgram r_R) (basePC exitPC abortPC : ℕ) :
    (relocProg (r_A := r_A) w n_q mode p_R basePC exitPC abortPC).length ≤
      2 * p_R.length + 32 * countQuery p_R + 3 * countHalt p_R := by
  rw [relocProg_length]
  induction p_R with
  | nil => simp
  | cons hd tl ih =>
      have hi := relocInstrLen_le_tight mode hd
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      cases hd <;> simp only [countQuery, countHalt] at hi ⊢ <;> omega

private theorem relocOff_le_sum_local {r_R : ℕ} (mode : CapMode) (p_R : RAMProgram r_R) (t : ℕ) :
    relocOff mode p_R t ≤ (p_R.map (relocInstrLen mode)).sum := by
  unfold relocOff
  have h := congrArg (fun xs => (xs.map (relocInstrLen mode)).sum) (List.take_append_drop t p_R)
  simp only [List.map_append, List.sum_append] at h; omega

theorem relocOff_le_tight {r_R : ℕ} (mode : CapMode) (p_R : RAMProgram r_R) (t : ℕ) :
    relocOff mode p_R t ≤ 2 * p_R.length + 32 * countQuery p_R + 3 * countHalt p_R :=
  le_trans (by rw [relocProg_length (r_A := 0) 0 0 mode p_R 0 0 0]; exact relocOff_le_sum_local mode p_R t)
    (relocProg_length_le_tight (r_A := 0) 0 0 mode p_R 0 0 0)

theorem relocInstr_ramInstrBits_le_tight {r_A : ℕ} (w n_q N₀ B_pc : ℕ) (mode : CapMode)
    (_hN₀ : 15 ≤ N₀)
    (p_R : RAMProgram numRegs) (basePC exitPC abortPC curPC : ℕ) (instr : RAMInstr numRegs)
    (hExitB : natFieldBits exitPC ≤ B_pc) (hAbB : natFieldBits abortPC ≤ B_pc)
    (hCurB : ∀ u ≤ 34, natFieldBits (curPC + u) ≤ B_pc)
    (hOffB : ∀ t < p_R.length, natFieldBits (basePC + relocOff mode p_R t) ≤ B_pc) :
    ((relocInstr (r_A := r_A) w n_q mode p_R basePC exitPC abortPC curPC instr).map
        ramInstrBits).sum ≤
      max (max 76 (18 + natFieldBits N₀)) (33 + B_pc) + wideBits N₀ instr +
      (match instr with
        | .query _ _ _ _ => 1500 + 2 * w + 15 * B_pc
        | .halt _ _ => 140 + 2 * B_pc
        | .macro _ _ _ _ _ => 60 + natFieldBits N₀
        | _ => 0) := by
  have hZ : natFieldBits (regZero (r_R := numRegs) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hB : natFieldBits (regBank (r_R := numRegs) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hOP : natFieldBits (regOutPtr (r_R := numRegs) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hOL : natFieldBits (regOutLen (r_R := numRegs) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hT1 : natFieldBits (regTmp1 (r_R := numRegs) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hTargB : ∀ t, natFieldBits (relocTarget mode p_R basePC abortPC t) ≤ B_pc := fun t => by
    unfold relocTarget; split_ifs with ht; exact hOffB t ht; exact hAbB
  cases instr with
  | const d v =>
      have := natFieldBits_fR_fin16 (r_A := r_A) d
      have := wideBits_bound (N := N₀) (i := .const d v) (v := v) (Nat.le_max_right _ _)
      simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; omega
  | copy d s | load d s | store d s | rand d s =>
      have := natFieldBits_fR_fin16 (r_A := r_A) d; have := natFieldBits_fR_fin16 (r_A := r_A) s
      simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; omega
  | bin _ d i1 i2 =>
      have := natFieldBits_fR_fin16 (r_A := r_A) d; have := natFieldBits_fR_fin16 (r_A := r_A) i1
      have := natFieldBits_fR_fin16 (r_A := r_A) i2
      simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; omega
  | jump t =>
      have := hTargB t
      simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; omega
  | branch cnd t =>
      have := hTargB t
      cases cnd with | eq i1 i2 | lt i1 i2 =>
        have := natFieldBits_fR_fin16 (r_A := r_A) i1; have := natFieldBits_fR_fin16 (r_A := r_A) i2
        simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; omega
  | «macro» m p1 p2 p3 p4 =>
      have := natFieldBits_fR_fin16 (r_A := r_A) p1; have := natFieldBits_fR_fin16 (r_A := r_A) p2
      have := natFieldBits_fR_fin16 (r_A := r_A) p3; have := natFieldBits_fR_fin16 (r_A := r_A) p4
      have := wideBits_bound (N := N₀) (i := .macro m p1 p2 p3 p4) (v := m) (Nat.le_max_left _ _)
      simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; omega
  | halt ptr len =>
      have := natFieldBits_fR_fin16 (r_A := r_A) ptr; have := natFieldBits_fR_fin16 (r_A := r_A) len
      have := hCurB 3 (by decide)
      simp only [relocInstr, relocHaltCode, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; omega
  | query ptr len outR outLen =>
      have hBase := (relocInstr_ramInstrBits_le (r_A := r_A) w n_q B_pc mode p_R basePC exitPC
        abortPC curPC (.query ptr len outR outLen) hExitB hAbB hCurB hOffB).1
      have := (natFieldBits_fin16 ptr).1; have := (natFieldBits_fin16 len).1
      have := (natFieldBits_fin16 outR).1; have := (natFieldBits_fin16 outLen).1
      have : ramInstrBits (.query ptr len outR outLen) ≤ 44 := by simp only [ramInstrBits]; omega
      dsimp only; omega

theorem relocProg_ramInstrBits_le_tight {r_A : ℕ} (w n_q N₀ B_pc : ℕ) (mode : CapMode)
    (hN₀ : 15 ≤ N₀)
    (p_R : RAMProgram numRegs) (basePC exitPC abortPC : ℕ)
    (hExitB : natFieldBits exitPC ≤ B_pc) (hAbB : natFieldBits abortPC ≤ B_pc)
    (hMaxB : ∀ t ≤ basePC + (relocProg (r_A := r_A) w n_q mode p_R basePC exitPC abortPC).length + 34,
      natFieldBits t ≤ B_pc) :
    ((relocProg (r_A := r_A) w n_q mode p_R basePC exitPC abortPC).map ramInstrBits).sum ≤
      max (max 76 (18 + natFieldBits N₀)) (33 + B_pc) * p_R.length + wideSum N₀ p_R +
      (1500 + 2 * w + 15 * B_pc) * countQuery p_R + (140 + 2 * B_pc) * countHalt p_R +
      (60 + natFieldBits N₀) * countMacro p_R := by
  have hOffB : ∀ t < p_R.length, natFieldBits (basePC + relocOff mode p_R t) ≤ B_pc := fun t _ =>
    hMaxB _ (by have := relocOff_le_sum_local mode p_R t; rw [relocProg_length]; omega)
  have hAux : ∀ (curPC : ℕ) (rem : RAMProgram numRegs),
      curPC + (rem.map (relocInstrLen mode)).sum ≤
        basePC + (relocProg (r_A := r_A) w n_q mode p_R basePC exitPC abortPC).length →
      ((relocProgAux (r_A := r_A) w n_q mode p_R basePC exitPC abortPC curPC rem).map ramInstrBits).sum ≤
        max (max 76 (18 + natFieldBits N₀)) (33 + B_pc) * rem.length + wideSum N₀ rem +
        (1500 + 2 * w + 15 * B_pc) * countQuery rem + (140 + 2 * B_pc) * countHalt rem +
        (60 + natFieldBits N₀) * countMacro rem := by
    intro curPC rem; induction rem generalizing curPC with
    | nil => intro _; simp [relocProgAux, wideSum]
    | cons hd tl ih =>
        intro hBound
        have hSegLen := relocInstr_length (r_A := r_A) w n_q mode p_R basePC exitPC abortPC curPC hd
        have hHead := relocInstr_ramInstrBits_le_tight (r_A := r_A) w n_q N₀ B_pc mode hN₀ p_R
          basePC exitPC abortPC curPC hd hExitB hAbB
          (fun u hu => hMaxB _ (by simp only [List.map_cons, List.sum_cons] at hBound; omega)) hOffB
        have hTail := ih (curPC + (relocInstr (r_A := r_A) w n_q mode p_R basePC exitPC abortPC curPC hd).length)
          (by rw [hSegLen]; simp only [List.map_cons, List.sum_cons] at hBound; omega)
        simp only [relocProgAux, List.map_append, List.sum_append, List.length_cons, wideSum_cons, Nat.mul_succ]
        cases hd <;> simp only [countQuery, countHalt, countMacro, Nat.mul_succ] at hHead ⊢ <;> omega
  exact hAux basePC p_R (by rw [relocProg_length])

/-! ## §4. Raw transducer statistics structures (`RawStats1`, `RawStats2`) -/

structure RawStats1 (N₀ L1 L2 L3 W Q H M : ℕ) (R : OracleRAMTransducer) : Prop where
  r_eq : R.r = numRegs
  len1_le : R.initP.length ≤ L1
  len2_le : R.handleP.length ≤ L2
  len3_le : R.finishP.length ≤ L3
  wide_le : wideSum N₀ R.initP + wideSum N₀ R.handleP + wideSum N₀ R.finishP ≤ W
  qrys_le : countQuery R.initP + countQuery R.handleP + countQuery R.finishP ≤ Q
  hlts_le : countHalt R.initP + countHalt R.handleP + countHalt R.finishP ≤ H
  macs_le : countMacro R.initP + countMacro R.handleP + countMacro R.finishP ≤ M

structure RawStats2 (N₀ L1 L2 L3 L4 L5 L6 W Q1 Q2 H1 H2 M : ℕ) (R : TwoStageRAMTransducer) : Prop where
  r_eq : R.r = numRegs
  len1_le : R.initP.length ≤ L1
  len2_le : R.handlePreP.length ≤ L2
  len3_le : R.chDoneP.length ≤ L3
  len4_le : R.resumeP.length ≤ L4
  len5_le : R.handlePostP.length ≤ L5
  len6_le : R.finishP.length ≤ L6
  wide_le : wideSum N₀ R.initP + wideSum N₀ R.handlePreP + wideSum N₀ R.chDoneP +
      wideSum N₀ R.resumeP + wideSum N₀ R.handlePostP + wideSum N₀ R.finishP ≤ W
  qrys1_le : countQuery R.initP + countQuery R.handlePreP + countQuery R.chDoneP ≤ Q1
  qrys2_le : countQuery R.resumeP + countQuery R.handlePostP + countQuery R.finishP ≤ Q2
  hlts1_le : countHalt R.initP + countHalt R.handlePreP + countHalt R.chDoneP ≤ H1
  hlts2_le : countHalt R.resumeP + countHalt R.handlePostP + countHalt R.finishP ≤ H2
  macs_le : countMacro R.initP + countMacro R.handlePreP + countMacro R.chDoneP +
      countMacro R.resumeP + countMacro R.handlePostP + countMacro R.finishP ≤ M

theorem RawStats1.descBits_le {N₀ L1 L2 L3 W Q H M : ℕ} {R : OracleRAMTransducer}
    (hN₀ : 15 ≤ N₀) (hL1 : L1 ≤ N₀) (hL2 : L2 ≤ N₀) (hL3 : L3 ≤ N₀)
    (hs : RawStats1 N₀ L1 L2 L3 W Q H M R) :
    R.descBits ≤
      3 * (12 + natFieldBits N₀) + (L1 + L2 + L3) * max 44 (25 + natFieldBits N₀) + W + 19 * M := by
  cases R with
  | mk r initP handleP finishP tInit tStep tStepK tFin =>
    obtain ⟨rfl, h1, h2, h3, hW, _, _, hM⟩ := hs
    dsimp only at h1 h2 h3 hW hM
    have b1 := ramProgramBits16_le_tight hN₀ (le_trans h1 hL1)
    have b2 := ramProgramBits16_le_tight hN₀ (le_trans h2 hL2)
    have b3 := ramProgramBits16_le_tight hN₀ (le_trans h3 hL3)
    have hmul := Nat.mul_le_mul_right (max 44 (25 + natFieldBits N₀))
      (show initP.length + handleP.length + finishP.length ≤ L1 + L2 + L3 by omega)
    dsimp only [OracleRAMTransducer.descBits]; simp only [Nat.add_mul] at hmul ⊢; omega

theorem RawStats2.descBits_le {N₀ L1 L2 L3 L4 L5 L6 W Q1 Q2 H1 H2 M : ℕ}
    {R : TwoStageRAMTransducer}
    (hN₀ : 15 ≤ N₀) (hL1 : L1 ≤ N₀) (hL2 : L2 ≤ N₀) (hL3 : L3 ≤ N₀)
    (hL4 : L4 ≤ N₀) (hL5 : L5 ≤ N₀) (hL6 : L6 ≤ N₀)
    (hs : RawStats2 N₀ L1 L2 L3 L4 L5 L6 W Q1 Q2 H1 H2 M R) :
    R.descBits ≤
      6 * (12 + natFieldBits N₀) +
        (L1 + L2 + L3 + L4 + L5 + L6) * max 44 (25 + natFieldBits N₀) + W + 19 * M := by
  cases R with
  | mk r initP handlePreP chDoneP resumeP handlePostP finishP
      tInit tPre tPreK tChDone tRes tPost tPostK tFin =>
    obtain ⟨rfl, h1, h2, h3, h4, h5, h6, hW, _, _, _, _, hM⟩ := hs
    dsimp only at h1 h2 h3 h4 h5 h6 hW hM
    have b1 := ramProgramBits16_le_tight hN₀ (le_trans h1 hL1)
    have b2 := ramProgramBits16_le_tight hN₀ (le_trans h2 hL2)
    have b3 := ramProgramBits16_le_tight hN₀ (le_trans h3 hL3)
    have b4 := ramProgramBits16_le_tight hN₀ (le_trans h4 hL4)
    have b5 := ramProgramBits16_le_tight hN₀ (le_trans h5 hL5)
    have b6 := ramProgramBits16_le_tight hN₀ (le_trans h6 hL6)
    have hmul := Nat.mul_le_mul_right (max 44 (25 + natFieldBits N₀))
      (show initP.length + handlePreP.length + chDoneP.length +
        resumeP.length + handlePostP.length + finishP.length ≤ L1 + L2 + L3 + L4 + L5 + L6 by omega)
    dsimp only [TwoStageRAMTransducer.descBits]; simp only [Nat.add_mul] at hmul ⊢; omega

/-! ## §5. Shared Bit-Bound Helpers for Link1 & Link2 Glue -/

section SharedGlueHelpers

private theorem natFieldBits_le_398_local {x : ℕ} (hx : x < 2 ^ 198) : natFieldBits x ≤ 398 :=
  le_trans (natFieldBits_le_of_lt_pow hx) (by decide)

private theorem natFieldBits_le_398_K {K x : ℕ} (hK : K ≤ 198) (hx : x < 2 ^ K) :
    natFieldBits x ≤ 398 := le_trans (natFieldBits_le_of_lt_pow hx) (by omega)

private theorem natFieldBits_pos_two_local (x : ℕ) : 2 ≤ natFieldBits x := by
  unfold natFieldBits; omega

private theorem natFieldBits_add_le_local {a b : ℕ} (ha : a < 2 ^ 47) :
    natFieldBits (a + b) ≤ 98 + natFieldBits b := by
  by_cases h : b < 2 ^ 47
  · have := natFieldBits_le_of_lt_pow (show a + b < 2 ^ 48 by omega); omega
  · have hmono := natFieldBits_mono (show a + b ≤ 2 * b by omega)
    have hlt : 2 * b < 2 ^ ((natToBits b).length + 1) := by
      have hb := (natToBits_length_le_iff b _).1 le_rfl; rw [Nat.pow_succ]; omega
    have hlen := (natToBits_length_le_iff (2 * b) _).2 hlt
    unfold natFieldBits at *; omega

private theorem p_length_mul_six_le_local {r : ℕ} (p : RAMProgram r) :
    6 * p.length ≤ (p.map ramInstrBits).sum := by
  induction p with
  | nil => simp
  | cons hd tl ih => have := ramInstrBits_ge_six hd; simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem advQuerySitesAux_len_le {r_A : ℕ} (k : ℕ) (xs : RAMProgram r_A) :
    (advQuerySitesAux k xs).length ≤ xs.length := by
  induction xs generalizing k with
  | nil => simp [advQuerySitesAux]
  | cons hd tl ih => have := ih (k + 1); cases hd <;> simp [advQuerySitesAux] <;> omega

private theorem advHaltSitesAux_len_le {r_A : ℕ} (k : ℕ) (xs : RAMProgram r_A) :
    (advHaltSitesAux k xs).length ≤ xs.length := by
  induction xs generalizing k with
  | nil => simp [advHaltSitesAux]
  | cons hd tl ih => have := ih (k + 1); cases hd <;> simp [advHaltSitesAux] <;> omega

private def InstrSysLtB {r : ℕ} (M : ℕ) : RAMInstr r → Bool
  | .const d v => decide (d.val < 32) && decide (v < M)
  | .copy d s | .load d s | .store d s | .rand d s | .halt d s => decide (d.val < 32) && decide (s.val < 32)
  | .bin _ d i j => decide (d.val < 32) && decide (i.val < 32) && decide (j.val < 32)
  | .jump t => decide (t < M)
  | .branch (.eq i j) t | .branch (.lt i j) t => decide (i.val < 32) && decide (j.val < 32) && decide (t < M)
  | _ => false

private theorem ramInstrBits_sum_le_of_sysAll {r M : ℕ} (hM : M ≤ 2 ^ 198) :
    ∀ (seg : RAMProgram r), seg.all (InstrSysLtB M) = true → (seg.map ramInstrBits).sum ≤ 450 * seg.length
  | [], _ => by simp
  | instr :: rest, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      have h2 := ramInstrBits_sum_le_of_sysAll hM rest h.2
      have reg12 : ∀ x : Fin r, x.val < 32 → natFieldBits x.val ≤ 12 := fun x hx =>
        le_trans (natFieldBits_le_of_lt_pow (k := 5) hx) (by decide)
      have h1 : ramInstrBits instr ≤ 450 := by
        cases instr with
        | const d v =>
            simp only [InstrSysLtB, Bool.and_eq_true, decide_eq_true_eq] at h
            have := reg12 d h.1.1; have := natFieldBits_le_398_local (lt_of_lt_of_le h.1.2 hM)
            simp only [ramInstrBits]; omega
        | copy d s | load d s | store d s | rand d s | halt d s =>
            simp only [InstrSysLtB, Bool.and_eq_true, decide_eq_true_eq] at h
            have := reg12 d h.1.1; have := reg12 s h.1.2; simp only [ramInstrBits]; omega
        | bin _ d i j =>
            simp only [InstrSysLtB, Bool.and_eq_true, decide_eq_true_eq] at h
            have := reg12 d h.1.1.1; have := reg12 i h.1.1.2; have := reg12 j h.1.2
            simp only [ramInstrBits]; omega
        | jump t =>
            simp only [InstrSysLtB, decide_eq_true_eq] at h
            have := natFieldBits_le_398_local (lt_of_lt_of_le h.1 hM); simp only [ramInstrBits]; omega
        | branch cnd t =>
            cases cnd with | eq i j | lt i j =>
              simp only [InstrSysLtB, Bool.and_eq_true, decide_eq_true_eq] at h
              have := reg12 i h.1.1.1; have := reg12 j h.1.1.2
              have := natFieldBits_le_398_local (lt_of_lt_of_le h.1.2 hM); simp only [ramInstrBits]; omega
        | query _ _ _ _ | «macro» _ _ _ _ _ => simp [InstrSysLtB] at h
      simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

private def InstrGlueLtB {r : ℕ} (M : ℕ) : RAMInstr r → Bool
  | .const _ v | .jump v => decide (v < M)
  | .copy _ _ | .load _ _ | .store _ _ | .rand _ _ | .halt _ _ | .bin _ _ _ _ => true
  | .branch (.eq _ _) t | .branch (.lt _ _) t => decide (t < M)
  | _ => false

private theorem ramInstrBits_sum_le_of_glueAll {r_R r_A M : ℕ} (hrR : r_R = numRegs) (hM : M ≤ 2 ^ 198) :
    ∀ (seg : RAMProgram (linkRegs r_R (r_A + 2))),
      seg.all (InstrGlueLtB M) = true → (seg.map ramInstrBits).sum ≤ (704 + 3 * natFieldBits r_A) * seg.length
  | [], _ => by simp
  | instr :: rest, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      have h2 := ramInstrBits_sum_le_of_glueAll hrR hM rest h.2
      have regB : ∀ x : Fin (linkRegs r_R (r_A + 2)), natFieldBits x.val ≤ 100 + natFieldBits r_A := fun x => by
        have hx : x.val < 24 + numRegs + r_A := by have := x.isLt; simp only [linkRegs, hrR] at this; omega
        have := natFieldBits_mono (show x.val ≤ (24 + numRegs) + r_A by omega)
        have := natFieldBits_add_le_local (a := 24 + numRegs) (b := r_A) (by decide); omega
      have h1 : ramInstrBits instr ≤ 704 + 3 * natFieldBits r_A := by
        cases instr with
        | const d v =>
            simp only [InstrGlueLtB, decide_eq_true_eq] at h
            have := regB d; have := natFieldBits_le_398_local (lt_of_lt_of_le h.1 hM); simp only [ramInstrBits]; omega
        | copy d s | load d s | store d s | rand d s | halt d s =>
            have := regB d; have := regB s; simp only [ramInstrBits]; omega
        | bin _ d i j =>
            have := regB d; have := regB i; have := regB j; simp only [ramInstrBits]; omega
        | jump t =>
            simp only [InstrGlueLtB, decide_eq_true_eq] at h
            have := natFieldBits_le_398_local (lt_of_lt_of_le h.1 hM); simp only [ramInstrBits]; omega
        | branch cnd t =>
            cases cnd with | eq i j | lt i j =>
              simp only [InstrGlueLtB, decide_eq_true_eq] at h
              have := natFieldBits_le_398_local (lt_of_lt_of_le h.1 hM)
              have := regB i; have := regB j; simp only [ramInstrBits]; omega
        | query _ _ _ _ | «macro» _ _ _ _ _ => simp [InstrGlueLtB] at h
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]; omega

private theorem writeConstWordsCode_glueLtB {r : ℕ} (regAddr regVal : Fin r) (M : ℕ) :
    ∀ (dstCur : ℕ) (ws : List ℕ), (∀ v ∈ ws, v < M) → dstCur + ws.length ≤ M →
      (writeConstWordsCode regAddr regVal dstCur ws).all (InstrGlueLtB M) = true
  | _, [], _, _ => rfl
  | dstCur, v :: rest, hV, hD => by
      simp only [List.length_cons] at hD
      have hRest := writeConstWordsCode_glueLtB regAddr regVal M (dstCur + 1) rest
        (fun u hu => hV u (List.mem_cons_of_mem _ hu)) (by omega)
      simp [writeConstWordsCode, InstrGlueLtB, show dstCur < M by omega, hV v List.mem_cons_self, hRest]

private theorem writeConstWordsCode_sysLtB {r : ℕ} (regAddr regVal : Fin r) (M : ℕ)
    (hA : regAddr.val < 32) (hV0 : regVal.val < 32) :
    ∀ (dstCur : ℕ) (ws : List ℕ), (∀ v ∈ ws, v < M) → dstCur + ws.length ≤ M →
      (writeConstWordsCode regAddr regVal dstCur ws).all (InstrSysLtB M) = true
  | _, [], _, _ => rfl
  | dstCur, v :: rest, hV, hD => by
      simp only [List.length_cons] at hD
      have hRest := writeConstWordsCode_sysLtB regAddr regVal M hA hV0 (dstCur + 1) rest
        (fun u hu => hV u (List.mem_cons_of_mem _ hu)) (by omega)
      simp [writeConstWordsCode, InstrSysLtB, hA, hV0, show dstCur < M by omega, hV v List.mem_cons_self, hRest]

private theorem packBits_words_lt_M {w M : ℕ} (hw : 2 ^ w ≤ M) (bs : List Bool) :
    ∀ v ∈ packBits w bs, v < M := by
  intro v hv; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv; rw [packBits_getElem bs i hi]
  have hlt : bitsToNat ((bs.drop (i * w)).take w) < 2 ^ w :=
    lt_of_lt_of_le (bitsToNat_lt_two_pow _) (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
  omega

end SharedGlueHelpers

local macro "sys_all" : tactic => `(tactic| (
  simp only [sysReg, List.all_append, List.all_cons, List.all_nil, Bool.and_eq_true,
    InstrSysLtB, decide_eq_true_eq]
  (repeat' apply And.intro)
  all_goals first | exact trivial | omega))

local macro "glue_all" : tactic => `(tactic| (
  simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_eq_true,
    InstrGlueLtB, decide_eq_true_eq]
  (repeat' apply And.intro)
  all_goals first | exact trivial | omega))

/-! ## §6. Tight Link1 (`Link1Params.prog`) `ramProgramBits` bound -/

section Link1Tight

theorem link1_ramProgramBits_le_tight {r_A : ℕ} (P : Link1Params numRegs r_A)
    {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (hFbSpec : FallbackSpec G P.w P.nAns_A P.stageBase P.dfltBase P.dfltWords
      P.fallbackLen P.fallbackSteps P.fallbackCode)
    (N₀ K_pc : ℕ) (hN₀ : 15 ≤ N₀) (hK47 : K_pc ≤ 47)
    (hw192 : P.w ≤ 192) (hFbLen : P.fallbackLen ≤ 2 ^ 16)
    (hABits : ramProgramBits P.p_A < 2 ^ 192)
    (hConsts : P.bankBase < 2 ^ 192 ∧ P.bankSize < 2 ^ 192 ∧ P.stageBase < 2 ^ 192 ∧
      P.dfltBase < 2 ^ 192 ∧ P.abortOutBase < 2 ^ 192 ∧ P.abortOutLen < 2 ^ 192 ∧
      P.abortWordVal < 2 ^ 192 ∧ P.initWords < 2 ^ 192)
    (hRelocBound :
      2 * (P.p_init.length + P.p_handle.length + P.p_fin.length) +
      32 * (countQuery P.p_init + countQuery P.p_handle + countQuery P.p_fin) +
      3 * (countHalt P.p_init + countHalt P.p_handle + countHalt P.p_fin) +
      P.fallbackLen + 200 < 2 ^ K_pc) :
    let B_pc := 2 * K_pc + 2
    let cInstr := max (max 76 (18 + natFieldBits N₀)) (33 + B_pc)
    ramProgramBits P.prog ≤
      cInstr * (P.p_init.length + P.p_handle.length + P.p_fin.length) +
      (wideSum N₀ P.p_init + wideSum N₀ P.p_handle + wideSum N₀ P.p_fin) +
      (1500 + 2 * P.w + 15 * B_pc) *
        (countQuery P.p_init + countQuery P.p_handle + countQuery P.p_fin) +
      (140 + 2 * B_pc) * (countHalt P.p_init + countHalt P.p_handle + countHalt P.p_fin) +
      (60 + natFieldBits N₀) * (countMacro P.p_init + countMacro P.p_handle + countMacro P.p_fin) +
      516 * ramProgramBits P.p_A + 70000 := by
  intro B_pc cInstr
  have hFb := hFbSpec.len_eq P.fallbackPC
  have hPow192_198 : (2 : ℕ) ^ 192 ≤ 2 ^ 198 := Nat.pow_le_pow_right (by decide) (by decide)
  have hPowW_192 : 2 ^ P.w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hPowK47 : 2 ^ K_pc ≤ 2 ^ 47 := Nat.pow_le_pow_right (by decide) hK47
  have hOff1 := relocOff_le_tight P.mode P.p_init P.p_init.length
  have hOff2 := relocOff_le_tight P.mode P.p_handle P.p_handle.length
  have hOff3 := relocOff_le_tight P.mode P.p_fin P.p_fin.length
  have hRelLen1 := relocProg_length_eq_relocOff (r_A := r_A + 1) P.w P.n_q P.mode P.p_init P.initBasePC P.initExitPC P.abortPC
  have hRelLen2 := relocProg_length_eq_relocOff (r_A := r_A + 1) P.w P.n_q P.mode P.p_handle P.handleBasePC P.handleExitPC P.abortPC
  have hRelLen3 := relocProg_length_eq_relocOff (r_A := r_A + 1) P.w P.n_q P.mode P.p_fin P.finBasePC P.finExitPC P.abortPC
  have hAdvBaseK : P.advBasePC + 34 < 2 ^ K_pc := by
    dsimp [Link1Params.advBasePC, Link1Params.finExitPC, Link1Params.finBasePC, Link1Params.hHandlerPC,
      Link1Params.packBasePC, Link1Params.fallbackPC, Link1Params.handleExitPC,
      Link1Params.handleBasePC, Link1Params.qHandlerPC, Link1Params.initExitPC, Link1Params.initBasePC]; omega
  have hAdvBase47 : P.advBasePC + 34 < 2 ^ 47 := lt_of_lt_of_le hAdvBaseK hPowK47
  have hPC_B : ∀ x < 2 ^ K_pc, natFieldBits x ≤ B_pc := fun _ hx => natFieldBits_le_of_lt_pow hx
  have hAbB := hPC_B P.abortPC (by dsimp [Link1Params.abortPC]; dsimp [Link1Params.advBasePC, Link1Params.finExitPC, Link1Params.finBasePC, Link1Params.hHandlerPC, Link1Params.packBasePC, Link1Params.fallbackPC, Link1Params.handleExitPC, Link1Params.handleBasePC, Link1Params.qHandlerPC, Link1Params.initExitPC, Link1Params.initBasePC] at hAdvBaseK; omega)
  have hRel1 := relocProg_ramInstrBits_le_tight (r_A := r_A + 1) P.w P.n_q N₀ B_pc P.mode hN₀
    P.p_init P.initBasePC P.initExitPC P.abortPC
    (hPC_B _ (by dsimp [Link1Params.advBasePC, Link1Params.finExitPC, Link1Params.finBasePC, Link1Params.hHandlerPC, Link1Params.packBasePC, Link1Params.fallbackPC, Link1Params.handleExitPC, Link1Params.handleBasePC, Link1Params.qHandlerPC] at hAdvBaseK; omega))
    hAbB (fun t ht => hPC_B t (by rw [hRelLen1] at ht; dsimp [Link1Params.advBasePC, Link1Params.finExitPC, Link1Params.finBasePC, Link1Params.hHandlerPC, Link1Params.packBasePC, Link1Params.fallbackPC, Link1Params.handleExitPC, Link1Params.handleBasePC, Link1Params.qHandlerPC, Link1Params.initExitPC, Link1Params.initBasePC] at hAdvBaseK ht; omega))
  have hRel2 := relocProg_ramInstrBits_le_tight (r_A := r_A + 1) P.w P.n_q N₀ B_pc P.mode hN₀
    P.p_handle P.handleBasePC P.handleExitPC P.abortPC
    (hPC_B _ (by dsimp [Link1Params.advBasePC, Link1Params.finExitPC, Link1Params.finBasePC, Link1Params.hHandlerPC, Link1Params.packBasePC, Link1Params.fallbackPC] at hAdvBaseK; omega))
    hAbB (fun t ht => hPC_B t (by rw [hRelLen2] at ht; dsimp [Link1Params.advBasePC, Link1Params.finExitPC, Link1Params.finBasePC, Link1Params.hHandlerPC, Link1Params.packBasePC, Link1Params.fallbackPC, Link1Params.handleExitPC, Link1Params.handleBasePC] at hAdvBaseK ht; omega))
  have hRel3 := relocProg_ramInstrBits_le_tight (r_A := r_A + 1) P.w P.n_q N₀ B_pc P.mode hN₀
    P.p_fin P.finBasePC P.finExitPC P.abortPC
    (hPC_B _ (by dsimp [Link1Params.advBasePC] at hAdvBaseK; omega))
    hAbB (fun t ht => hPC_B t (by rw [hRelLen3] at ht; dsimp [Link1Params.advBasePC, Link1Params.finExitPC] at hAdvBaseK ht; omega))
  have hALenLt : P.p_A.length < 2 ^ 192 := by have := p_length_mul_six_le_local P.p_A; unfold ramProgramBits at hABits; omega
  have hAdvLenLe : P.advSeg.length ≤ 15 * P.p_A.length + 2 := by
    have := compileAdvUnit_length_le (embA1 (r_R := numRegs)) regAPtr regALen regAOut regRetIdx
      regTmp1 regSrcB P.advBasePC P.qHandlerPC P.hHandlerPC P.abortPC P.p_A
    have := advQuerySitesAux_len_le 0 P.p_A; have := advHaltSitesAux_len_le 0 P.p_A
    dsimp only [Link1Params.advSeg]; omega
  have hProgEnd198 : P.advBasePC + P.advSeg.length < 2 ^ 198 := by omega
  have hEmbB : ∀ j : Fin r_A, natFieldBits (embA1 (r_R := numRegs) j).val ≤ 98 + natFieldBits j.val := fun j => by
    rw [show (embA1 (r_R := numRegs) j).val = (22 + numRegs) + j.val by simp [embA1, fA]]
    exact natFieldBits_add_le_local (by decide)
  have hAbPtrB : natFieldBits (Computational.Proofs.WordRAM.Link.TransducerLink1.regAbortPtr (r_R := numRegs) (r_A := r_A)).val ≤ 98 + natFieldBits r_A := by
    rw [show (Computational.Proofs.WordRAM.Link.TransducerLink1.regAbortPtr (r_R := numRegs) (r_A := r_A)).val = (22 + numRegs) + r_A by
      simp [Computational.Proofs.WordRAM.Link.TransducerLink1.regAbortPtr, fA]]
    exact natFieldBits_add_le_local (by decide)
  have hLinkRegsB : natFieldBits (linkRegs numRegs (r_A + 1)) ≤ 98 + natFieldBits r_A := by
    rw [show linkRegs numRegs (r_A + 1) = (23 + numRegs) + r_A by simp [linkRegs]; omega]
    exact natFieldBits_add_le_local (by decide)
  have hAdvBits : (P.advSeg.map ramInstrBits).sum ≤ 512 * ramProgramBits P.p_A :=
    Link1Params.compileAdvUnit_ramInstrBits_le_gen embA1 regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
      P.advBasePC P.qHandlerPC P.hHandlerPC P.abortPC 198 P.p_A le_rfl (by simp [sysReg])
      hEmbB (Nat.le_of_lt hProgEnd198)
      (by dsimp [Link1Params.advBasePC, Link1Params.finExitPC, Link1Params.finBasePC, Link1Params.hHandlerPC, Link1Params.packBasePC, Link1Params.fallbackPC, Link1Params.handleExitPC, Link1Params.handleBasePC] at hAdvBase47; omega)
      (by dsimp [Link1Params.advBasePC, Link1Params.finExitPC, Link1Params.finBasePC] at hAdvBase47; omega)
      (by dsimp [Link1Params.abortPC]; decide)
  have hBootBits : (P.bootAndAbortSeg.map ramInstrBits).sum ≤ 15000 + 3 * natFieldBits r_A := by
    have hBoot6 := ramInstrBits_sum_le_of_sysAll (M := 2 ^ 198) le_rfl
      (constBootHeader (r_R := numRegs) (r_A := r_A + 1) P.w (P.caps 0) (P.caps 1) (P.caps 2) (P.caps 3))
      (by unfold constBootHeader; sys_all)
    have hCopy9 := ramInstrBits_sum_le_of_sysAll (M := 2 ^ 198) le_rfl
      (copyWordsCode (r := linkRegs numRegs (r_A + 1)) regOne regTmp1 regTmp2 regTmp3 regCur 0 P.bankBase P.initWords 14)
      (by unfold copyWordsCode copyWordsLoop; sys_all)
    have hZero6 := ramInstrBits_sum_le_of_sysAll (M := 2 ^ 198) le_rfl
      (zeroWordsCode (r_R := numRegs) (r_A := r_A) 23 P.initWords) (by unfold zeroWordsCode; sys_all)
    have hMidSys := ramInstrBits_sum_le_of_sysAll (M := 2 ^ 198) le_rfl
      ([.const regW P.w, .const regBank P.bankBase, .const regBankSz P.bankSize, .const regStage P.stageBase,
        .const Computational.Proofs.WordRAM.Link.TransducerLink1.regAbortLen P.abortOutLen,
        .const regTmp1 P.abortWordVal, .jump 31] : RAMProgram (linkRegs numRegs (r_A + 1))) (by sys_all)
    have hAb1 : ramInstrBits (.const (Computational.Proofs.WordRAM.Link.TransducerLink1.regAbortPtr (r_R := numRegs) (r_A := r_A)) P.abortOutBase) ≤ 500 + natFieldBits r_A := by
      have := natFieldBits_le_398_local (show P.abortOutBase < 2 ^ 198 by omega); simp only [ramInstrBits]; omega
    have hAb2 : ramInstrBits (.store (Computational.Proofs.WordRAM.Link.TransducerLink1.regAbortPtr (r_R := numRegs) (r_A := r_A)) (regTmp1 (r_R := numRegs) (r_A := r_A + 1))) ≤ 120 + natFieldBits r_A := by
      have : natFieldBits (regTmp1 (r_R := numRegs) (r_A := r_A + 1)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
      simp only [ramInstrBits]; omega
    have hAb3 : ramInstrBits (.halt (Computational.Proofs.WordRAM.Link.TransducerLink1.regAbortPtr (r_R := numRegs) (r_A := r_A)) (Computational.Proofs.WordRAM.Link.TransducerLink1.regAbortLen (r_R := numRegs) (r_A := r_A))) ≤ 120 + natFieldBits r_A := by
      have : natFieldBits (Computational.Proofs.WordRAM.Link.TransducerLink1.regAbortLen (r_R := numRegs) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
      simp only [ramInstrBits]; omega
    simp only [constBootHeader_length, copyWordsCode_length, zeroWordsCode_length, List.length_cons, List.length_nil] at hBoot6 hCopy9 hZero6 hMidSys
    dsimp only [Link1Params.bootAndAbortSeg]
    simp only [List.map_append, List.sum_append, List.map, List.sum_cons, List.sum_nil] at hMidSys ⊢; omega
  have hQPreBits : (P.qPreSeg.map ramInstrBits).sum ≤ 21600 := by
    have h := ramInstrBits_sum_le_of_sysAll (M := 2 ^ 198) le_rfl P.qPreSeg (by
      have : P.loadQPC + 25 < 2 ^ 198 ∧ P.qHandlerPC + 23 ≤ P.loadQPC := by
        dsimp [Link1Params.loadQPC, Link1Params.advBasePC, Link1Params.finExitPC, Link1Params.finBasePC, Link1Params.hHandlerPC, Link1Params.packBasePC, Link1Params.fallbackPC, Link1Params.handleExitPC, Link1Params.handleBasePC] at hAdvBase47 ⊢; omega
      unfold Link1Params.qPreSeg ramLoadAtBankCode streamAppendCode; sys_all)
    have hL : P.qPreSeg.length = 48 := by unfold Link1Params.qPreSeg ramLoadAtBankCode streamAppendCode; rfl
    omega
  have hQPostBits : (P.qPostSeg.map ramInstrBits).sum ≤ 26146 := by
    have hDispLt : advDispBasePC P.advBasePC P.p_A < 2 ^ 198 := by
      have : advDispBasePC P.advBasePC P.p_A ≤ P.advBasePC + P.advSeg.length := by
        simp [Link1Params.advSeg, compileAdvUnit, advDispBasePC]; omega
      omega
    have hPack47 : P.packBasePC + 46 < 2 ^ 47 := by
      dsimp [Link1Params.advBasePC, Link1Params.finExitPC, Link1Params.finBasePC, Link1Params.hHandlerPC] at hAdvBase47; omega
    have hFb47 : P.fallbackPC + P.fallbackLen < 2 ^ 47 := by
      dsimp [Link1Params.advBasePC, Link1Params.finExitPC, Link1Params.finBasePC, Link1Params.hHandlerPC, Link1Params.packBasePC] at hAdvBase47; omega
    have pFb := hFbSpec.bits_le P.fallbackPC hw192 hConsts.2.2.2.1 (lt_trans hFb47 (Nat.pow_lt_pow_right (by decide) (by decide)))
    have pPre := ramInstrBits_sum_le_of_sysAll (M := 2 ^ 198) le_rfl
      ([.const regTmp1 (min P.nAns_A (2 ^ P.w - 1)), .branch (.lt regTmp1 regOutLen) P.fallbackPC, .jump P.packBasePC] : RAMProgram (linkRegs numRegs (r_A + 1))) (by sys_all)
    have pPost := ramInstrBits_sum_le_of_sysAll (M := 2 ^ 198) le_rfl
      (concatPackToACode (r_R := numRegs) (r_A := r_A + 1) P.packBasePC ++ [.jump (advDispBasePC P.advBasePC P.p_A)])
      (by unfold concatPackToACode streamAppendCode; sys_all)
    have hLp : (concatPackToACode (r_R := numRegs) (r_A := r_A + 1) P.packBasePC ++ [RAMInstr.jump (advDispBasePC P.advBasePC P.p_A)]).length = 46 := by
      unfold concatPackToACode streamAppendCode; rfl
    dsimp only [Link1Params.qPostSeg]
    simp only [List.map_append, List.sum_append, List.map, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at pPre pPost ⊢
    omega
  have hSmallSys := ramInstrBits_sum_le_of_sysAll (M := 2 ^ 198) le_rfl
    (boolLoadAtBankCode (r_R := numRegs) (r_A := r_A) ++ [RAMInstr.jump P.advBasePC, RAMInstr.halt regOutPtr regOutLen])
    (by unfold boolLoadAtBankCode; sys_all)
  have hLS : (boolLoadAtBankCode (r_R := numRegs) (r_A := r_A) ++ [RAMInstr.jump P.advBasePC, RAMInstr.halt regOutPtr regOutLen]).length = 7 := rfl
  have hLenB : natFieldBits P.prog.length ≤ 398 := by rw [P.prog_length_eq hFb]; exact natFieldBits_le_398_local hProgEnd198
  have hrALe : natFieldBits r_A ≤ ramProgramBits P.p_A := by unfold ramProgramBits; omega
  have hSumEq : (P.prog.map ramInstrBits).sum =
      (P.bootAndAbortSeg.map ramInstrBits).sum +
      ((relocProg (r_A := r_A + 1) P.w P.n_q P.mode P.p_init P.initBasePC P.initExitPC P.abortPC).map ramInstrBits).sum +
      (P.qPreSeg.map ramInstrBits).sum +
      ((relocProg (r_A := r_A + 1) P.w P.n_q P.mode P.p_handle P.handleBasePC P.handleExitPC P.abortPC).map ramInstrBits).sum +
      (P.qPostSeg.map ramInstrBits).sum +
      ((relocProg (r_A := r_A + 1) P.w P.n_q P.mode P.p_fin P.finBasePC P.finExitPC P.abortPC).map ramInstrBits).sum +
      ((boolLoadAtBankCode (r_R := numRegs) (r_A := r_A) ++ [RAMInstr.jump P.advBasePC, RAMInstr.halt regOutPtr regOutLen]).map ramInstrBits).sum +
      (P.advSeg.map ramInstrBits).sum := by
    dsimp only [Link1Params.prog]; simp only [List.map_append, List.sum_append, List.map, List.sum_cons, List.sum_nil]; omega
  change natFieldBits (linkRegs numRegs (r_A + 1)) + natFieldBits P.prog.length + (P.prog.map ramInstrBits).sum ≤ _
  rw [hSumEq]; dsimp only [cInstr]; simp only [Nat.mul_add]; omega

end Link1Tight

/-! ## §7. Tight Link2 (`linkProg1`, `linkProg2`) `ramProgramBits` bound -/

section Link2Tight

private theorem linkProg12_glue_bits_le_local (P : Link2Params) (R : TwoStageRAMTransducer)
    (hRr : R.r = numRegs) {r_A : ℕ} (p_A : RAMProgram r_A)
    (M : ℕ) (hM : M ≤ 2 ^ 198) (hM100 : 100 ≤ M) (hwM : 2 ^ P.w ≤ M) (hwLtM : P.w < M)
    (hBS2 : 2 ≤ P.bankSize) (hMemM : P.memTop < M) (hNIOM : P.nIO < M) (hNAnsM : P.nAns + 1 < M)
    (hQF1M : P.qFuel₁ < M) (hQF2M : P.qFuel₂ < M)
    (hDef : P.dChBits.length ≤ 64 ∧ P.dOutBits.length ≤ 64 ∧ P.dAnsBits.length ≤ 64)
    (hwCh : P.wCh ≤ 2) (hwOut : P.wOut ≤ 2) (hwAns1 : P.wAns1 ≤ 2) (hwAns2 : P.wAns2 ≤ 2)
    (hAdv1M : P.advBasePC₁ R < M) (hAdv2M : P.advBasePC₂ R < M)
    (hDisp1M : advDispBasePC (P.advBasePC₁ R) p_A < M) (hDisp2M : advDispBasePC (P.advBasePC₂ R) p_A < M)
    (hOrd1 : P.qHandlerPC₁ R < P.advBasePC₁ R ∧ P.hHandlerPC₁ R < P.advBasePC₁ R ∧ P.abortPC₁ R < P.advBasePC₁ R)
    (hOrd2 : P.qHandlerPC₂ R < P.advBasePC₂ R ∧ P.hHandlerPC₂ R < P.advBasePC₂ R ∧ P.abortPC₂ R < P.advBasePC₂ R) :
    ((constBootHeader P.w (P.caps₁ 0) (P.caps₁ 1) (P.caps₁ 2) (P.caps₁ 3) : RAMProgram (linkRegs R.r (r_A + 2))).map ramInstrBits).sum +
      ((segPreInit1 P R r_A).map ramInstrBits).sum + ((segPostInit1 P R r_A).map ramInstrBits).sum +
      ((segQPre1 P R r_A).map ramInstrBits).sum + ((segPostPre1 P R p_A).map ramInstrBits).sum +
      ((segHPre1 P R r_A).map ramInstrBits).sum +
      (([ (.const regPaused 0 : RAMInstr (linkRegs R.r (r_A + 2))), .halt regOutPtr regOutLen ]).map ramInstrBits).sum +
      (([ (.halt Computational.Proofs.WordRAM.Link.TransducerLink2.regAbortPtr Computational.Proofs.WordRAM.Link.TransducerLink2.regAbortLen : RAMInstr (linkRegs R.r (r_A + 2))) ]).map ramInstrBits).sum +
      ((clampBootHeader P.w (P.caps₂ 0) (P.caps₂ 1) (P.caps₂ 2) (P.caps₂ 3) : RAMProgram (linkRegs R.r (r_A + 2))).map ramInstrBits).sum +
      ((segPre2 P R r_A).map ramInstrBits).sum + ((segPostRes2 P R p_A).map ramInstrBits).sum +
      ((segQPre2 P R r_A).map ramInstrBits).sum + ((segPostPost2 P R p_A).map ramInstrBits).sum +
      ((segHAndFinPrep2 P R r_A).map ramInstrBits).sum +
      (([ (.halt regOutPtr regOutLen : RAMInstr (linkRegs R.r (r_A + 2))) ]).map ramInstrBits).sum +
      (([ (.halt Computational.Proofs.WordRAM.Link.TransducerLink2.regAbortPtr Computational.Proofs.WordRAM.Link.TransducerLink2.regAbortLen : RAMInstr (linkRegs R.r (r_A + 2))) ]).map ramInstrBits).sum ≤
      300000 + 300 * natFieldBits r_A := by
  have hMaskLt : 2 ^ P.w - 1 < M := by have := Nat.two_pow_pos P.w; omega
  have hMemSub : P.abortOutBase + 2 < M ∧ P.saveBase + P.saveWords + 2 < M ∧
      P.x2SaveBase + P.saveWords < M ∧ P.bSaveBase + 2 < M ∧ P.qSaveBase + P.saveWords < M ∧
      P.ioOutBase + P.bankSize < M ∧ P.bankBase + P.bankSize < M ∧ P.saveWords < M ∧ 2 ≤ P.saveWords := by
    simp only [Link2Params.memTop, Link2Params.abortOutBase, Link2Params.saveBase,
      Link2Params.x2SaveBase, Link2Params.bSaveBase, Link2Params.qSaveBase,
      Link2Params.ioOutBase, Link2Params.bankBase, Link2Params.saveWords] at hMemM ⊢
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hOrdAll : P.finPrepPC₂ R < P.advBasePC₂ R ∧ P.resRelocPC₂ ≤ P.advBasePC₂ R ∧ 71 + 3 * P.wOut = P.resRelocPC₂ ∧
      P.qHandlerPC₁ R + 62 = P.preRelocPC₁ R ∧ P.preRelocPC₁ R ≤ P.chDoneRelocPC₁ R ∧ P.chDoneRelocPC₁ R < P.advBasePC₁ R ∧
      P.postPrePC₁ R + (105 + 3 * P.wAns1) = P.hHandlerPC₁ R ∧ P.postResPC₂ R + (53 + 3 * P.wAns2) = P.qHandlerPC₂ R ∧
      P.qHandlerPC₂ R + 56 = P.postRelocPC₂ R ∧ P.postRelocPC₂ R ≤ P.finPrepPC₂ R ∧
      P.postPostPC₂ R + (54 + 3 * P.wAns2) = P.hHandlerPC₂ R ∧ P.finPrepPC₂ R + 52 = P.finRelocPC₂ R ∧ P.finRelocPC₂ R ≤ P.advBasePC₂ R := by
    simp [Link2Params.advBasePC₁, Link2Params.abortPC₁, Link2Params.chDoneExitPC₁, Link2Params.chDoneRelocPC₁,
      Link2Params.hHandlerPC₁, Link2Params.postPrePC₁, Link2Params.preRelocPC₁,
      Link2Params.advBasePC₂, Link2Params.abortPC₂, Link2Params.finExitPC₂, Link2Params.finRelocPC₂,
      Link2Params.finPrepPC₂, Link2Params.hHandlerPC₂, Link2Params.postPostPC₂, Link2Params.postRelocPC₂,
      Link2Params.qHandlerPC₂, Link2Params.postResPC₂, Link2Params.resRelocPC₂]; omega
  have hGP1 := ramInstrBits_sum_le_of_glueAll hRr hM (segPreInit1 P R r_A) (by
    unfold segPreInit1; simp only [List.all_append, Bool.and_eq_true]
    refine ⟨⟨⟨writeConstWordsCode_glueLtB _ _ M _ _ (packBits_words_lt_M hwM _) (by change P.abortOutBase + P.wCh ≤ M; omega),
      by glue_all⟩, by unfold copyWordsCode copyWordsLoop; glue_all⟩,
      by unfold Computational.Proofs.WordRAM.Link.TransducerLink2.zeroWordsCode; glue_all⟩)
  have hGPre2 := ramInstrBits_sum_le_of_glueAll hRr hM (segPre2 P R r_A) (by
    unfold segPre2; simp only [List.all_append, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨writeConstWordsCode_glueLtB _ _ M _ _ (packBits_words_lt_M hwM _) (by change P.abortOutBase + P.wOut ≤ M; omega),
      ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
      ((try unfold copyWordsCode copyWordsLoop); (try unfold ramLoadAtBankCode); (try unfold streamAppendCode); glue_all))
  have hGAb := ramInstrBits_sum_le_of_glueAll hRr hM
    [(.halt Computational.Proofs.WordRAM.Link.TransducerLink2.regAbortPtr Computational.Proofs.WordRAM.Link.TransducerLink2.regAbortLen : RAMInstr (linkRegs R.r (r_A + 2)))]
    (by simp [InstrGlueLtB])
  have hGB1 := ramInstrBits_sum_le_of_sysAll hM
    (constBootHeader P.w (P.caps₁ 0) (P.caps₁ 1) (P.caps₁ 2) (P.caps₁ 3) : RAMProgram (linkRegs R.r (r_A + 2)))
    (by unfold constBootHeader; simp only [sysReg, List.all_cons, List.all_nil, Bool.and_eq_true, InstrSysLtB, decide_eq_true_eq]
        (repeat' apply And.intro); all_goals first | exact trivial | exact min_lt_iff.2 (Or.inr hMaskLt) | omega)
  have hGPostI1 := ramInstrBits_sum_le_of_sysAll hM (segPostInit1 P R r_A) (by unfold segPostInit1; sys_all)
  have hGQ1 := ramInstrBits_sum_le_of_sysAll hM (segQPre1 P R r_A) (by
    unfold segQPre1; simp only [List.all_append, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨by sys_all, writeConstWordsCode_sysLtB _ _ M (by simp [sysReg]) (by simp [sysReg]) _ _
      (by intro v hv; simp at hv; subst hv; split_ifs <;> omega) (by simp; omega)⟩,
      writeConstWordsCode_sysLtB _ _ M (by simp [sysReg]) (by simp [sysReg]) _ _
        (by intro v hv; simp at hv; rcases hv with rfl | rfl <;> (try split_ifs) <;> omega) (by simp; omega)⟩,
      by sys_all⟩, by unfold streamAppendCode; sys_all⟩, by unfold ramLoadAtBankCode streamAppendCode; sys_all⟩)
  have hGPostPre1 := ramInstrBits_sum_le_of_sysAll hM (segPostPre1 P R p_A) (by
    unfold segPostPre1; dsimp only; simp only [List.all_append, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by sys_all, by unfold wordShiftRight1Code shift1WordCode; sys_all⟩, by sys_all⟩,
      by unfold copyWordsCode copyWordsLoop; sys_all⟩, by sys_all⟩,
      writeConstWordsCode_sysLtB _ _ M (by simp [sysReg]) (by simp [sysReg]) _ _ (packBits_words_lt_M hwM _) (by change P.ioOutBase + P.wAns1 ≤ M; omega)⟩,
      by sys_all⟩, by unfold streamAppendCode; sys_all⟩, by sys_all⟩, by unfold bitSliceAppendCode; sys_all⟩,
      by simp [InstrSysLtB, hDisp1M]⟩)
  have hGH1 := ramInstrBits_sum_le_of_sysAll hM (segHPre1 P R r_A) (by unfold segHPre1 packBoolBitCode; sys_all)
  have hGCDEx := ramInstrBits_sum_le_of_sysAll hM [(.const regPaused 0 : RAMInstr (linkRegs R.r (r_A + 2))), .halt regOutPtr regOutLen] (by sys_all)
  have hGB2 := ramInstrBits_sum_le_of_sysAll hM
    (clampBootHeader P.w (P.caps₂ 0) (P.caps₂ 1) (P.caps₂ 2) (P.caps₂ 3) : RAMProgram (linkRegs R.r (r_A + 2)))
    (by unfold clampBootHeader clampCapCode; simp only [sysReg, List.all_append, List.all_cons, List.all_nil, Bool.and_eq_true, InstrSysLtB, decide_eq_true_eq]
        (repeat' apply And.intro); all_goals first | exact trivial | exact min_lt_iff.2 (Or.inr hMaskLt) | omega)
  have hGPostRes2 := ramInstrBits_sum_le_of_sysAll hM (segPostRes2 P R p_A) (by
    unfold segPostRes2; dsimp only; simp only [List.all_append, Bool.and_eq_true]
    refine ⟨⟨⟨⟨by sys_all, writeConstWordsCode_sysLtB _ _ M (by simp [sysReg]) (by simp [sysReg]) _ _
      (packBits_words_lt_M hwM _) (by change P.ioOutBase + P.wAns2 ≤ M; omega)⟩, by sys_all⟩,
      by unfold concatPackToACode streamAppendCode; sys_all⟩, by sys_all⟩)
  have hGQ2 := ramInstrBits_sum_le_of_sysAll hM (segQPre2 P R r_A) (by
    unfold segQPre2; simp only [List.all_append, Bool.and_eq_true]
    refine ⟨⟨⟨⟨by sys_all, writeConstWordsCode_sysLtB _ _ M (by simp [sysReg]) (by simp [sysReg]) _ _
      (by intro v hv; simp at hv; subst hv; split_ifs <;> omega) (by simp; omega)⟩, by sys_all⟩,
      by unfold streamAppendCode; sys_all⟩, by unfold ramLoadAtBankCode streamAppendCode; sys_all⟩)
  have hGPostPost2 := ramInstrBits_sum_le_of_sysAll hM (segPostPost2 P R p_A) (by
    unfold segPostPost2; dsimp only; simp only [List.all_append, Bool.and_eq_true]
    refine ⟨⟨⟨⟨by sys_all, writeConstWordsCode_sysLtB _ _ M (by simp [sysReg]) (by simp [sysReg]) _ _
      (packBits_words_lt_M hwM _) (by change P.ioOutBase + P.wAns2 ≤ M; omega)⟩, by sys_all⟩,
      by unfold concatPackToACode streamAppendCode; sys_all⟩, by sys_all⟩)
  have hGHFin2 := ramInstrBits_sum_le_of_sysAll hM (segHAndFinPrep2 P R r_A) (by
    unfold segHAndFinPrep2 packBoolBitCode streamAppendCode; dsimp only; sys_all)
  have hGFinEx := ramInstrBits_sum_le_of_sysAll hM [(.halt regOutPtr regOutLen : RAMInstr (linkRegs R.r (r_A + 2)))] (by simp [sysReg, InstrSysLtB])
  have hPostI1Len : (segPostInit1 P R r_A).length = 2 := rfl; rw [hPostI1Len] at hGPostI1
  simp only [constBootHeader_length, segQPre1_length, segPostPre1_length, segHPre1_length,
    clampBootHeader_length, segPostRes2_length, segQPre2_length, segPostPost2_length,
    segHAndFinPrep2_length, List.length_cons, List.length_nil] at hGAb hGB1 hGQ1 hGPostPre1 hGH1 hGCDEx hGB2 hGPostRes2 hGQ2 hGPostPost2 hGHFin2 hGFinEx
  have hGP1' : ((segPreInit1 P R r_A).map ramInstrBits).sum ≤ 704 * 30 + 3 * 30 * natFieldBits r_A := by
    have h1 := le_trans hGP1 (Nat.mul_le_mul_left _ (show (segPreInit1 P R r_A).length ≤ 30 by rw [segPreInit1_length]; omega))
    rw [Nat.add_mul] at h1; omega
  have hGPre2' : ((segPre2 P R r_A).map ramInstrBits).sum ≤ 704 * 63 + 3 * 63 * natFieldBits r_A := by
    have h1 := le_trans hGPre2 (Nat.mul_le_mul_left _ (show (segPre2 P R r_A).length ≤ 63 by rw [segPre2_length]; omega))
    rw [Nat.add_mul] at h1; omega
  omega

private theorem ramInstrBits_binTreeAux_le_local {r : ℕ}
    (regRet regTmp regVal : Fin r) (K : ℕ) (hK : K ≤ 198)
    (hSys : regRet.val < 32 ∧ regTmp.val < 32 ∧ regVal.val < 32) :
    ∀ (fuel idxBase basePC : ℕ) (leaves : List (Fin r × ℕ)),
      leaves ≠ [] → idxBase + leaves.length ≤ 2 ^ K →
      basePC + (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).length ≤ 2 ^ K →
      (∀ l ∈ leaves, l.2 < 2 ^ K) →
      ((binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).map ramInstrBits).sum + 841 ≤
        leaves.length * 1265 + (leaves.map (fun l => natFieldBits l.1.val)).sum
  | _, _, _, [], hne, _, _, _ => absurd rfl hne
  | _, _, _, [(outR, retPC)], _, _, _, hLeaves => by
      have hRet : natFieldBits retPC ≤ 398 := natFieldBits_le_398_K hK (hLeaves (outR, retPC) (by simp))
      have hVal : natFieldBits regVal.val ≤ 12 := by simpa using natFieldBits_le_of_lt_pow (k := 5) hSys.2.2
      simp only [binTreeAux, List.map, List.sum_cons, List.sum_nil, ramInstrBits, List.length_singleton, Nat.one_mul]; omega
  | 0, _, _, l₁ :: l₂ :: rest, _, _, _, _ => by
      have : natFieldBits regTmp.val ≤ 12 := by simpa using natFieldBits_le_of_lt_pow (k := 5) hSys.2.1
      have : natFieldBits 0 ≤ 2 := by simpa using natFieldBits_le_of_lt_pow (k := 0) Nat.one_pos
      have : 2 ≤ (l₁ :: l₂ :: rest).length := by simp
      simp only [binTreeAux, List.map, List.sum_cons, List.sum_nil, ramInstrBits]; omega
  | fuel + 1, idxBase, basePC, l₁ :: l₂ :: rest, _, hIdx, hPC, hLeaves => by
      let leaves := l₁ :: l₂ :: rest; let m := leaves.length / 2
      have hm_pos : 1 ≤ m := by simp [m, leaves]; omega
      have hm_lt : m < leaves.length := by simp [m, leaves]; omega
      have hneR : leaves.drop m ≠ [] := fun h => by have := congrArg List.length h; simp [List.length_drop] at this; omega
      have hneL : leaves.take m ≠ [] := fun h => by
        have := congrArg List.length h; rw [List.length_take_of_le (Nat.le_of_lt hm_lt)] at this; simp at this; omega
      let codeR := binTreeAux regRet regTmp regVal fuel (idxBase + m) (basePC + 2) (leaves.drop m)
      let leftPC := basePC + 2 + codeR.length
      let codeL := binTreeAux regRet regTmp regVal fuel idxBase leftPC (leaves.take m)
      have hLenTot : (binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC (l₁ :: l₂ :: rest)).length =
          2 + codeR.length + codeL.length := by simp [leaves, m, codeR, leftPC, codeL, binTreeAux]; omega
      rw [hLenTot] at hPC; change idxBase + leaves.length ≤ 2 ^ K at hIdx
      have ihR := ramInstrBits_binTreeAux_le_local regRet regTmp regVal K hK hSys fuel (idxBase + m) (basePC + 2)
        (leaves.drop m) hneR (by rw [List.length_drop]; omega) (by change basePC + 2 + codeR.length ≤ 2 ^ K; omega)
        (fun l hl => hLeaves l (List.mem_of_mem_drop hl))
      have ihL := ramInstrBits_binTreeAux_le_local regRet regTmp regVal K hK hSys fuel idxBase leftPC
        (leaves.take m) hneL (by rw [List.length_take_of_le (Nat.le_of_lt hm_lt)]; omega)
        (by change leftPC + codeL.length ≤ 2 ^ K; dsimp only [leftPC]; omega)
        (fun l hl => hLeaves l (List.mem_of_mem_take hl))
      rw [List.length_drop] at ihR; rw [List.length_take_of_le (Nat.le_of_lt hm_lt)] at ihL
      have hSumSplit : ((leaves.take m).map (fun l => natFieldBits l.1.val)).sum +
          ((leaves.drop m).map (fun l => natFieldBits l.1.val)).sum = (leaves.map (fun l => natFieldBits l.1.val)).sum := by
        rw [← List.sum_append, ← List.map_append, List.take_append_drop]
      have : natFieldBits regRet.val ≤ 12 := by simpa using natFieldBits_le_of_lt_pow (k := 5) hSys.1
      have : natFieldBits regTmp.val ≤ 12 := by simpa using natFieldBits_le_of_lt_pow (k := 5) hSys.2.1
      have := natFieldBits_le_398_K hK (show idxBase + m < 2 ^ K by omega)
      have hposL : 1 ≤ codeL.length := by
        dsimp only [codeL]; rcases htk : leaves.take m with _ | ⟨⟨_, _⟩, tl⟩
        · exact False.elim (hneL htk)
        · cases tl with | nil => simp [binTreeAux] | cons _ _ => cases fuel <;> simp [binTreeAux]
      have := natFieldBits_le_398_K hK (show leftPC < 2 ^ K by dsimp [leftPC] at hPC ⊢; omega)
      have hUnf : ((binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC (l₁ :: l₂ :: rest)).map ramInstrBits).sum =
          (4 + natFieldBits regTmp.val + natFieldBits (idxBase + m)) +
          (4 + 1 + natFieldBits regRet.val + natFieldBits regTmp.val + natFieldBits leftPC) +
          (codeR.map ramInstrBits).sum + (codeL.map ramInstrBits).sum := by
        simp [leaves, m, codeR, leftPC, codeL, binTreeAux, ramInstrBits]; omega
      rw [hUnf]; dsimp only [codeR, codeL]
      change _ ≤ leaves.length * 1265 + (leaves.map (fun l => natFieldBits l.1.val)).sum; omega

private theorem compileQueryStubsAux_bits_le_local {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (regAPtr regALen regAOut regRetIdx : Fin r) (qHandlerPC K : ℕ) (hK : K ≤ 198)
    (hSys : regAPtr.val < 32 ∧ regALen.val < 32 ∧ regAOut.val < 32 ∧ regRetIdx.val < 32)
    (hEmb : ∀ j : Fin r_A, natFieldBits (embA j).val ≤ 98 + natFieldBits j.val) (hQH : qHandlerPC < 2 ^ K) :
    ∀ (k₀ : ℕ) (sites : List (ℕ × Fin r_A × Fin r_A × Fin r_A × Fin r_A)),
      k₀ + sites.length ≤ 2 ^ K →
      ((compileQueryStubsAux embA regAPtr regALen regAOut regRetIdx qHandlerPC k₀ sites).map ramInstrBits).sum ≤
        (sites.map (fun s => 1158 + natFieldBits s.2.1.val + natFieldBits s.2.2.1.val + natFieldBits s.2.2.2.1.val)).sum
  | _, [], _ => by simp [compileQueryStubsAux]
  | k₀, (_, ptr, len, outR, _) :: rest, hKB => by
      have ih := compileQueryStubsAux_bits_le_local embA regAPtr regALen regAOut regRetIdx qHandlerPC K hK hSys hEmb hQH (k₀ + 1) rest (by simp at hKB; omega)
      have : natFieldBits regAPtr.val ≤ 12 := by simpa using natFieldBits_le_of_lt_pow (k := 5) hSys.1
      have : natFieldBits regALen.val ≤ 12 := by simpa using natFieldBits_le_of_lt_pow (k := 5) hSys.2.1
      have : natFieldBits regAOut.val ≤ 12 := by simpa using natFieldBits_le_of_lt_pow (k := 5) hSys.2.2.1
      have : natFieldBits regRetIdx.val ≤ 12 := by simpa using natFieldBits_le_of_lt_pow (k := 5) hSys.2.2.2
      have := hEmb ptr; have := hEmb len; have := hEmb outR
      have := natFieldBits_le_398_K hK (show k₀ < 2 ^ K by simp at hKB; omega)
      have := natFieldBits_le_398_K hK hQH
      simp only [compileQueryStubsAux, compileQueryStub, List.map_append, List.sum_append, List.map, List.sum_cons, List.sum_nil, ramInstrBits]; omega

private theorem compileHaltStubs_bits_le_local {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (regAPtr regALen : Fin r) (hHandlerPC K : ℕ) (hK : K ≤ 198)
    (hSys : regAPtr.val < 32 ∧ regALen.val < 32)
    (hEmb : ∀ j : Fin r_A, natFieldBits (embA j).val ≤ 98 + natFieldBits j.val) (hHH : hHandlerPC < 2 ^ K) :
    ∀ (sites : List (ℕ × Fin r_A × Fin r_A)),
      ((compileHaltStubs embA regAPtr regALen hHandlerPC sites).map ramInstrBits).sum ≤
        (sites.map (fun s => 630 + natFieldBits s.2.1.val + natFieldBits s.2.2.val)).sum
  | [] => by simp [compileHaltStubs]
  | (_, ptr, len) :: rest => by
      have ih := compileHaltStubs_bits_le_local embA regAPtr regALen hHandlerPC K hK hSys hEmb hHH rest
      have : natFieldBits regAPtr.val ≤ 12 := by simpa using natFieldBits_le_of_lt_pow (k := 5) hSys.1
      have : natFieldBits regALen.val ≤ 12 := by simpa using natFieldBits_le_of_lt_pow (k := 5) hSys.2
      have := hEmb ptr; have := hEmb len; have := natFieldBits_le_398_K hK hHH
      simp only [compileHaltStubs, compileHaltStub, List.map_append, List.sum_append, List.map, List.sum_cons, List.sum_nil, ramInstrBits]; omega

private theorem compileAdvBodyAux_bits_le_local {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (advBasePC qStubsBase hStubsBase faultPC L_A K : ℕ) (hK : K ≤ 198)
    (hEmb : ∀ j : Fin r_A, natFieldBits (embA j).val ≤ 98 + natFieldBits j.val)
    (hAdvEnd : advBasePC + L_A ≤ 2 ^ K) (hFault : faultPC < 2 ^ K) :
    ∀ (pc qOrd hOrd : ℕ) (xs : List (RAMInstr r_A)),
      qStubsBase + 5 * (qOrd + (advQuerySitesAux pc xs).length) ≤ 2 ^ K →
      hStubsBase + 3 * (hOrd + (advHaltSitesAux pc xs).length) ≤ 2 ^ K →
      ((compileAdvBodyAux embA advBasePC qStubsBase hStubsBase faultPC L_A qOrd hOrd xs).map ramInstrBits).sum +
        ((advQuerySitesAux pc xs).map (fun s => 2521 + natFieldBits s.2.1.val + natFieldBits s.2.2.1.val + natFieldBits s.2.2.2.1.val + natFieldBits s.2.2.2.2.val)).sum +
        ((advHaltSitesAux pc xs).map (fun s => 630 + natFieldBits s.2.1.val + natFieldBits s.2.2.val)).sum ≤
      512 * (xs.map ramInstrBits).sum + 402
  | _, _, _, [], _, _ => by
      have := natFieldBits_le_398_K hK hFault
      simp only [compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, List.map, List.sum_cons, List.sum_nil, ramInstrBits]; omega
  | pc, qOrd, hOrd, instr :: rest, hQB, hHB => by
      let qOrd' := match instr with | .query _ _ _ _ => qOrd + 1 | _ => qOrd
      let hOrd' := match instr with | .halt _ _ => hOrd + 1 | _ => hOrd
      have ih := compileAdvBodyAux_bits_le_local embA advBasePC qStubsBase hStubsBase faultPC L_A K hK hEmb hAdvEnd hFault
        (pc + 1) qOrd' hOrd' rest
        (by cases instr <;> (simp only [qOrd', advQuerySitesAux, List.length_cons] at hQB ⊢; omega))
        (by cases instr <;> (simp only [hOrd', advHaltSitesAux, List.length_cons] at hHB ⊢; omega))
      have hSafeT : ∀ t, natFieldBits (if t < L_A then advBasePC + t else faultPC) ≤ 398 := fun t => by
        split_ifs with ht; exact natFieldBits_le_398_K hK (by omega); exact natFieldBits_le_398_K hK hFault
      have hFlt := natFieldBits_le_398_K hK hFault
      cases instr with
      | const d v =>
          have := hEmb d; have := natFieldBits_pos_two_local d.val; have := natFieldBits_pos_two_local v
          dsimp only [qOrd', hOrd', compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, List.map, List.sum_cons, ramInstrBits] at ih ⊢; omega
      | copy d s | load d s | store d s | rand d s =>
          have := hEmb d; have := hEmb s; have := natFieldBits_pos_two_local d.val; have := natFieldBits_pos_two_local s.val
          dsimp only [qOrd', hOrd', compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, List.map, List.sum_cons, ramInstrBits] at ih ⊢; omega
      | bin _ d j₁ j₂ =>
          have := hEmb d; have := hEmb j₁; have := hEmb j₂
          have := natFieldBits_pos_two_local d.val; have := natFieldBits_pos_two_local j₁.val; have := natFieldBits_pos_two_local j₂.val
          dsimp only [qOrd', hOrd', compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, List.map, List.sum_cons, ramInstrBits] at ih ⊢; omega
      | jump t =>
          have := hSafeT t; have := natFieldBits_pos_two_local t
          dsimp only [qOrd', hOrd', compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, List.map, List.sum_cons, ramInstrBits] at ih ⊢; omega
      | branch cnd t =>
          have := hSafeT t; have := natFieldBits_pos_two_local t
          cases cnd with | eq j₁ j₂ | lt j₁ j₂ =>
            have := hEmb j₁; have := hEmb j₂; have := natFieldBits_pos_two_local j₁.val; have := natFieldBits_pos_two_local j₂.val
            dsimp only [qOrd', hOrd', compileAdvBodyAux, mapCond, advQuerySitesAux, advHaltSitesAux, List.map, List.sum_cons, ramInstrBits] at ih ⊢; omega
      | «macro» m p l o n =>
          have := natFieldBits_pos_two_local m; have := natFieldBits_pos_two_local p.val
          have := natFieldBits_pos_two_local l.val; have := natFieldBits_pos_two_local o.val; have := natFieldBits_pos_two_local n.val
          dsimp only [qOrd', hOrd', compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, List.map, List.sum_cons, ramInstrBits] at ih ⊢; omega
      | query p l o n =>
          have := natFieldBits_le_398_K hK (show qStubsBase + 5 * qOrd < 2 ^ K by simp only [advQuerySitesAux, List.length_cons] at hQB; omega)
          have := natFieldBits_pos_two_local p.val; have := natFieldBits_pos_two_local l.val
          have := natFieldBits_pos_two_local o.val; have := natFieldBits_pos_two_local n.val
          dsimp only [qOrd', hOrd', compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, List.map, List.sum_cons, ramInstrBits] at ih ⊢; omega
      | halt p l =>
          have := natFieldBits_le_398_K hK (show hStubsBase + 3 * hOrd < 2 ^ K by simp only [advHaltSitesAux, List.length_cons] at hHB; omega)
          have := natFieldBits_pos_two_local p.val; have := natFieldBits_pos_two_local l.val
          dsimp only [qOrd', hOrd', compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, List.map, List.sum_cons, ramInstrBits] at ih ⊢; omega

private theorem compileAdvUnit_instrSum_le_local {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (regAPtr regALen regAOut regRetIdx regTmp regVal : Fin r)
    (advBasePC qHandlerPC hHandlerPC faultPC K : ℕ) (p_A : RAMProgram r_A) (hK : K ≤ 198)
    (hSys : regAPtr.val < 32 ∧ regALen.val < 32 ∧ regAOut.val < 32 ∧ regRetIdx.val < 32 ∧ regTmp.val < 32 ∧ regVal.val < 32)
    (hEmb : ∀ j : Fin r_A, natFieldBits (embA j).val ≤ 98 + natFieldBits j.val)
    (hEnd : advBasePC + (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp regVal advBasePC qHandlerPC hHandlerPC faultPC p_A).length ≤ 2 ^ K)
    (hQH : qHandlerPC < 2 ^ K) (hHH : hHandlerPC < 2 ^ K) (hFault : faultPC < 2 ^ K) :
    ((compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp regVal advBasePC qHandlerPC hHandlerPC faultPC p_A).map ramInstrBits).sum ≤
      512 * (p_A.map ramInstrBits).sum + 456 := by
  let qSites := advQuerySitesAux 0 p_A; let hSites := advHaltSitesAux 0 p_A
  let qStubsBase := advBasePC + p_A.length + 1; let hStubsBase := qStubsBase + 5 * qSites.length
  let dispBase := hStubsBase + 3 * hSites.length; let leaves := advDispLeaves embA advBasePC qSites
  have hLenTot : (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp regVal advBasePC qHandlerPC hHandlerPC faultPC p_A).length =
      (p_A.length + 1) + 5 * qSites.length + 3 * hSites.length +
      (binTreeAux regRetIdx regTmp regVal (advDispFuel qSites.length) 0 dispBase leaves).length := by
    simp [compileAdvUnit, qSites, hSites, qStubsBase, hStubsBase, dispBase, leaves]; omega
  rw [hLenTot] at hEnd
  have hBody := compileAdvBodyAux_bits_le_local embA advBasePC qStubsBase hStubsBase faultPC p_A.length K hK hEmb
    (by omega) hFault 0 0 0 p_A
    (by change qStubsBase + 5 * (0 + qSites.length) ≤ 2 ^ K; dsimp only [qStubsBase]; omega)
    (by change hStubsBase + 3 * (0 + hSites.length) ≤ 2 ^ K; dsimp only [hStubsBase, qStubsBase]; omega)
  have hQStubs := compileQueryStubsAux_bits_le_local embA regAPtr regALen regAOut regRetIdx qHandlerPC K hK
    ⟨hSys.1, hSys.2.1, hSys.2.2.1, hSys.2.2.2.1⟩ hEmb hQH 0 qSites (by omega)
  have hHStubs := compileHaltStubs_bits_le_local embA regAPtr regALen hHandlerPC K hK ⟨hSys.1, hSys.2.1⟩ hEmb hHH hSites
  have hTreeQ : ((binTreeAux regRetIdx regTmp regVal (advDispFuel qSites.length) 0 dispBase leaves).map ramInstrBits).sum +
      ((compileQueryStubsAux embA regAPtr regALen regAOut regRetIdx qHandlerPC 0 qSites).map ramInstrBits).sum ≤
      (qSites.map (fun s => 2521 + natFieldBits s.2.1.val + natFieldBits s.2.2.1.val + natFieldBits s.2.2.2.1.val + natFieldBits s.2.2.2.2.val)).sum + 54 := by
    by_cases hne : leaves = []
    · have hq0 : qSites = [] := by cases hq : qSites with | nil => rfl | cons _ _ => simp [leaves, advDispLeaves, hq] at hne
      have : natFieldBits regTmp.val ≤ 12 := by simpa using natFieldBits_le_of_lt_pow (k := 5) hSys.2.2.2.2.1
      have : natFieldBits 0 ≤ 2 := by simpa using natFieldBits_le_of_lt_pow (k := 0) Nat.one_pos
      rw [hne, hq0]; simp only [binTreeAux, compileQueryStubsAux, List.map, List.sum_cons, List.sum_nil, ramInstrBits]; omega
    · have hPcLt : ∀ pc (xs : List (RAMInstr r_A)) s, s ∈ advQuerySitesAux pc xs → s.1 < pc + xs.length := by
        intro pc xs; induction xs generalizing pc with
        | nil => intro _ hs; simp [advQuerySitesAux] at hs
        | cons hd tl ih =>
            intro s hs; cases hd with
            | query _ _ _ _ =>
                simp only [advQuerySitesAux, List.mem_cons] at hs
                rcases hs with rfl | hs; simp; have := ih (pc + 1) s hs; simp; omega
            | _ => simp only [advQuerySitesAux] at hs; have := ih (pc + 1) s hs; simp; omega
      have hComb : ∀ sites : List (ℕ × Fin r_A × Fin r_A × Fin r_A × Fin r_A),
          sites.length * 1265 + ((advDispLeaves embA advBasePC sites).map (fun l => natFieldBits l.1.val)).sum +
            (sites.map (fun s => 1158 + natFieldBits s.2.1.val + natFieldBits s.2.2.1.val + natFieldBits s.2.2.2.1.val)).sum ≤
          (sites.map (fun s => 2521 + natFieldBits s.2.1.val + natFieldBits s.2.2.1.val + natFieldBits s.2.2.2.1.val + natFieldBits s.2.2.2.2.val)).sum := by
        intro sites; induction sites with
        | nil => simp [advDispLeaves]
        | cons s rest ih =>
            rcases s with ⟨_, p, l, o, outLen⟩; have hO := hEmb outLen
            unfold advDispLeaves at ih ⊢; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
            have hStep : 1265 + natFieldBits (embA outLen).val + (1158 + natFieldBits p.val + natFieldBits l.val + natFieldBits o.val) ≤
                2521 + natFieldBits p.val + natFieldBits l.val + natFieldBits o.val + natFieldBits outLen.val := by omega
            have hRearr : (rest.length * 1265 + 1265) + (natFieldBits (embA outLen).val + ((rest.map (fun s => (embA s.2.2.2.2, advBasePC + s.1 + 1))).map (fun l => natFieldBits l.1.val)).sum) +
                ((1158 + natFieldBits p.val + natFieldBits l.val + natFieldBits o.val) + (rest.map (fun s => 1158 + natFieldBits s.2.1.val + natFieldBits s.2.2.1.val + natFieldBits s.2.2.2.1.val)).sum) =
              (1265 + natFieldBits (embA outLen).val + (1158 + natFieldBits p.val + natFieldBits l.val + natFieldBits o.val)) +
              (rest.length * 1265 + ((rest.map (fun s => (embA s.2.2.2.2, advBasePC + s.1 + 1))).map (fun l => natFieldBits l.1.val)).sum +
                (rest.map (fun s => 1158 + natFieldBits s.2.1.val + natFieldBits s.2.2.1.val + natFieldBits s.2.2.2.1.val)).sum) := by ac_rfl
            rw [hRearr]; exact Nat.add_le_add hStep ih
      have hLeavesLen : leaves.length = qSites.length := by simp [leaves, advDispLeaves]
      have hB := ramInstrBits_binTreeAux_le_local regRetIdx regTmp regVal K hK ⟨hSys.2.2.2.1, hSys.2.2.2.2.1, hSys.2.2.2.2.2⟩
        (advDispFuel qSites.length) 0 dispBase leaves hne (by rw [hLeavesLen]; omega) (by dsimp [dispBase, hStubsBase, qStubsBase] at hEnd ⊢; omega)
        (fun l hl => by
          simp only [leaves, advDispLeaves, List.mem_map] at hl; obtain ⟨⟨pc, p1, p2, p3, p4⟩, hs, rfl⟩ := hl
          have := hPcLt 0 p_A _ hs; dsimp only at this ⊢; omega)
      rw [hLeavesLen] at hB; have := hComb qSites; dsimp only [leaves, qSites] at hQStubs this hB ⊢; omega
  dsimp only [compileAdvUnit]; simp only [List.map_append, List.sum_append]
  dsimp only [qSites, hSites, qStubsBase, hStubsBase, dispBase, leaves] at hBody hHStubs hTreeQ ⊢; omega

theorem linkProg12_ramProgramBits_le_tight (P : Link2Params) (R : TwoStageRAMTransducer)
    {r_A : ℕ} (p_A : RAMProgram r_A)
    (N₀ K_pc1 K_pc2 : ℕ) (hN₀ : 15 ≤ N₀) (hK1 : K_pc1 ≤ 47) (hK2 : K_pc2 ≤ 47)
    (hRr : R.r = numRegs) (hw64 : 64 ≤ P.w) (hw192 : P.w ≤ 192) (hBS2 : 2 ≤ P.bankSize)
    (hMem : P.memTop < 2 ^ 192) (hNIO : P.nIO < 2 ^ 192) (hNAns : P.nAns + 1 < 2 ^ 192)
    (hQF1 : P.qFuel₁ < 2 ^ 192) (hQF2 : P.qFuel₂ < 2 ^ 192)
    (hDef : P.dChBits.length ≤ 64 ∧ P.dOutBits.length ≤ 64 ∧ P.dAnsBits.length ≤ 64)
    (hABits : ramProgramBits p_A < 2 ^ 192)
    (hStage1Bound :
      2 * (R.initP.length + R.handlePreP.length + R.chDoneP.length) +
      32 * (countQuery R.initP + countQuery R.handlePreP + countQuery R.chDoneP) +
      3 * (countHalt R.initP + countHalt R.handlePreP + countHalt R.chDoneP) + 400 < 2 ^ K_pc1)
    (hStage2Bound :
      2 * (R.resumeP.length + R.handlePostP.length + R.finishP.length) +
      32 * (countQuery R.resumeP + countQuery R.handlePostP + countQuery R.finishP) +
      3 * (countHalt R.resumeP + countHalt R.handlePostP + countHalt R.finishP) + 400 < 2 ^ K_pc2) :
    let B1 := 2 * K_pc1 + 2
    let B2 := 2 * K_pc2 + 2
    let c1 := max (max 76 (18 + natFieldBits N₀)) (33 + B1)
    let c2 := max (max 76 (18 + natFieldBits N₀)) (33 + B2)
    ramProgramBits (linkProg1 P R p_A) + ramProgramBits (linkProg2 P R p_A) +
      P.dChBits.length + P.dOutBits.length ≤
      1024 * ramProgramBits p_A +
      c1 * (R.initP.length + R.handlePreP.length + R.chDoneP.length) +
      c2 * (R.resumeP.length + R.handlePostP.length + R.finishP.length) +
      (wideSum N₀ R.initP + wideSum N₀ R.handlePreP + wideSum N₀ R.chDoneP +
        wideSum N₀ R.resumeP + wideSum N₀ R.handlePostP + wideSum N₀ R.finishP) +
      (1500 + 2 * P.w + 15 * B1) * (countQuery R.initP + countQuery R.handlePreP + countQuery R.chDoneP) +
      (1500 + 2 * P.w + 15 * B2) * (countQuery R.resumeP + countQuery R.handlePostP + countQuery R.finishP) +
      (140 + 2 * B1) * (countHalt R.initP + countHalt R.handlePreP + countHalt R.chDoneP) +
      (140 + 2 * B2) * (countHalt R.resumeP + countHalt R.handlePostP + countHalt R.finishP) +
      (60 + natFieldBits N₀) *
        (countMacro R.initP + countMacro R.handlePreP + countMacro R.chDoneP +
          countMacro R.resumeP + countMacro R.handlePostP + countMacro R.finishP) + 2 ^ 20 := by
  intro B1 B2 c1 c2
  cases R with
  | mk r initP handlePreP chDoneP resumeP handlePostP finishP tInit tPre tPreK tChDone tRes tPost tPostK tFin =>
    dsimp only at hRr hStage1Bound hStage2Bound ⊢; subst hRr
    let R : TwoStageRAMTransducer := ⟨numRegs, initP, handlePreP, chDoneP, resumeP, handlePostP,
      finishP, tInit, tPre, tPreK, tChDone, tRes, tPost, tPostK, tFin⟩
    let M : ℕ := 2 ^ 198
    have hPow192_M : (2 : ℕ) ^ 192 ≤ M := Nat.pow_le_pow_right (by decide) (by decide)
    have hw1 : 1 ≤ P.w := by omega
    have hwFor2 : ∀ k ≤ 65, wordsFor P.w k ≤ 2 := fun k hk => by
      unfold wordsFor; split_ifs with hw0; omega; exact Nat.div_le_of_le_mul (by omega)
    have hwCh : P.wCh ≤ 2 := by unfold Link2Params.wCh; rw [packBits_length hw1]; exact hwFor2 _ (by omega)
    have hwOut : P.wOut ≤ 2 := by unfold Link2Params.wOut; rw [packBits_length hw1]; exact hwFor2 _ (by omega)
    have hwAns1 : P.wAns1 ≤ 2 := by unfold Link2Params.wAns1; rw [packBits_length hw1]; simp only [List.length_cons]; exact hwFor2 _ (by omega)
    have hwAns2 : P.wAns2 ≤ 2 := by unfold Link2Params.wAns2; rw [packBits_length hw1]; exact hwFor2 _ (by omega)
    have hALenLt : p_A.length < 2 ^ 192 := by have := p_length_mul_six_le_local p_A; unfold ramProgramBits at hABits; omega
    have hRelLenEq : ∀ mode (q : RAMProgram numRegs) bp ep ap,
        (relocProg (r_A := r_A + 2) P.w (2 ^ P.w - 1) mode q bp ep ap).length = Link2Params.relocLen mode q :=
      fun _ _ _ _ _ => by rw [relocProg_length]; rfl
    have hRelL : ∀ mode (q : RAMProgram numRegs),
        Link2Params.relocLen mode q ≤ 2 * q.length + 32 * countQuery q + 3 * countHalt q := fun mode q => by
      rw [← hRelLenEq mode q 0 0 0]; exact relocProg_length_le_tight (r_A := r_A + 2) P.w (2 ^ P.w - 1) mode q 0 0 0
    have := hRelL P.mode₁ initP; have := hRelL P.mode₁ handlePreP; have := hRelL P.mode₁ chDoneP
    have := hRelL P.mode₂ resumeP; have := hRelL P.mode₂ handlePostP; have := hRelL P.mode₂ finishP
    have hAdv1_K : P.advBasePC₁ R + 34 < 2 ^ K_pc1 := by
      simp only [Link2Params.advBasePC₁, Link2Params.abortPC₁, Link2Params.chDoneExitPC₁, Link2Params.chDoneRelocPC₁,
        Link2Params.hHandlerPC₁, Link2Params.postPrePC₁, Link2Params.preRelocPC₁, Link2Params.qHandlerPC₁,
        Link2Params.postInitPC₁, Link2Params.initRelocPC₁, R]; omega
    have hAdv2_K : P.advBasePC₂ R + 34 < 2 ^ K_pc2 := by
      simp only [Link2Params.advBasePC₂, Link2Params.abortPC₂, Link2Params.finExitPC₂, Link2Params.finRelocPC₂,
        Link2Params.finPrepPC₂, Link2Params.hHandlerPC₂, Link2Params.postPostPC₂, Link2Params.postRelocPC₂,
        Link2Params.qHandlerPC₂, Link2Params.postResPC₂, Link2Params.resRelocPC₂, R]; omega
    have hAdv1_47 : P.advBasePC₁ R < 2 ^ 47 := lt_of_lt_of_le (show P.advBasePC₁ R < 2 ^ K_pc1 by omega) (Nat.pow_le_pow_right (by decide) hK1)
    have hAdv2_47 : P.advBasePC₂ R < 2 ^ 47 := lt_of_lt_of_le (show P.advBasePC₂ R < 2 ^ K_pc2 by omega) (Nat.pow_le_pow_right (by decide) hK2)
    have hAdv1M : P.advBasePC₁ R < M := lt_trans hAdv1_47 (by decide)
    have hAdv2M : P.advBasePC₂ R < M := lt_trans hAdv2_47 (by decide)
    have hCA1_len := compileAdvUnit_length_le (embA2 (r_R := numRegs)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB (P.advBasePC₁ R) (P.qHandlerPC₁ R) (P.hHandlerPC₁ R) (P.abortPC₁ R) p_A
    have hCA2_len := compileAdvUnit_length_le (embA2 (r_R := numRegs)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB (P.advBasePC₂ R) (P.qHandlerPC₂ R) (P.hHandlerPC₂ R) (P.abortPC₂ R) p_A
    have hQS := advQuerySitesAux_len_le 0 p_A; have hHS := advHaltSitesAux_len_le 0 p_A
    have hEnd1 : P.advBasePC₁ R + (compileAdvUnit (embA2 (r_R := numRegs)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB (P.advBasePC₁ R) (P.qHandlerPC₁ R) (P.hHandlerPC₁ R) (P.abortPC₁ R) p_A).length < M := by dsimp only [M] at hAdv1M ⊢; omega
    have hEnd2 : P.advBasePC₂ R + (compileAdvUnit (embA2 (r_R := numRegs)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB (P.advBasePC₂ R) (P.qHandlerPC₂ R) (P.hHandlerPC₂ R) (P.abortPC₂ R) p_A).length < M := by dsimp only [M] at hAdv2M ⊢; omega
    have hDisp1M : advDispBasePC (P.advBasePC₁ R) p_A < M := by unfold advDispBasePC; dsimp only [M] at hAdv1M ⊢; omega
    have hDisp2M : advDispBasePC (P.advBasePC₂ R) p_A < M := by unfold advDispBasePC; dsimp only [M] at hAdv2M ⊢; omega
    have hEmbB : ∀ j : Fin r_A, natFieldBits (embA2 (r_R := numRegs) j).val ≤ 98 + natFieldBits j.val := fun j => by
      rw [show (embA2 (r_R := numRegs) j).val = (22 + numRegs) + j.val by simp [embA2, fA]]
      exact natFieldBits_add_le_local (by decide)
    have hOrd1 : P.qHandlerPC₁ R < P.advBasePC₁ R ∧ P.hHandlerPC₁ R < P.advBasePC₁ R ∧ P.abortPC₁ R < P.advBasePC₁ R := by
      simp only [Link2Params.advBasePC₁, Link2Params.abortPC₁, Link2Params.chDoneExitPC₁, Link2Params.chDoneRelocPC₁,
        Link2Params.hHandlerPC₁, Link2Params.postPrePC₁, Link2Params.preRelocPC₁]; omega
    have hOrd2 : P.qHandlerPC₂ R < P.advBasePC₂ R ∧ P.hHandlerPC₂ R < P.advBasePC₂ R ∧ P.abortPC₂ R < P.advBasePC₂ R := by
      simp only [Link2Params.advBasePC₂, Link2Params.abortPC₂, Link2Params.finExitPC₂, Link2Params.finRelocPC₂,
        Link2Params.finPrepPC₂, Link2Params.hHandlerPC₂, Link2Params.postPostPC₂, Link2Params.postRelocPC₂]; omega
    have hCA1 := compileAdvUnit_instrSum_le_local (embA2 (r_R := numRegs)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
      (P.advBasePC₁ R) (P.qHandlerPC₁ R) (P.hHandlerPC₁ R) (P.abortPC₁ R) 198 p_A le_rfl (by simp [sysReg]) hEmbB
      (Nat.le_of_lt hEnd1) (lt_trans hOrd1.1 hAdv1M) (lt_trans hOrd1.2.1 hAdv1M) (lt_trans hOrd1.2.2 hAdv1M)
    have hCA2 := compileAdvUnit_instrSum_le_local (embA2 (r_R := numRegs)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
      (P.advBasePC₂ R) (P.qHandlerPC₂ R) (P.hHandlerPC₂ R) (P.abortPC₂ R) 198 p_A le_rfl (by simp [sysReg]) hEmbB
      (Nat.le_of_lt hEnd2) (lt_trans hOrd2.1 hAdv2M) (lt_trans hOrd2.2.1 hAdv2M) (lt_trans hOrd2.2.2 hAdv2M)
    have hFB1 : ∀ t < 2 ^ K_pc1, natFieldBits t ≤ B1 := fun _ ht => natFieldBits_le_of_lt_pow ht
    have hFB2 : ∀ t < 2 ^ K_pc2, natFieldBits t ≤ B2 := fun _ ht => natFieldBits_le_of_lt_pow ht
    have hRel1 := relocProg_ramInstrBits_le_tight (r_A := r_A + 2) P.w (2 ^ P.w - 1) N₀ B1 P.mode₁ hN₀ initP P.initRelocPC₁ (P.postInitPC₁ R) (P.abortPC₁ R)
      (hFB1 _ (by simp only [Link2Params.advBasePC₁, Link2Params.abortPC₁, Link2Params.chDoneExitPC₁, Link2Params.chDoneRelocPC₁, Link2Params.hHandlerPC₁, Link2Params.postPrePC₁, Link2Params.preRelocPC₁, Link2Params.qHandlerPC₁] at hAdv1_K ⊢; omega))
      (hFB1 _ (by omega)) (fun t ht => hFB1 t (by rw [hRelLenEq] at ht; simp only [Link2Params.advBasePC₁, Link2Params.abortPC₁, Link2Params.chDoneExitPC₁, Link2Params.chDoneRelocPC₁, Link2Params.hHandlerPC₁, Link2Params.postPrePC₁, Link2Params.preRelocPC₁, Link2Params.qHandlerPC₁, Link2Params.postInitPC₁, Link2Params.initRelocPC₁, R] at hAdv1_K ht; omega))
    have hRel2 := relocProg_ramInstrBits_le_tight (r_A := r_A + 2) P.w (2 ^ P.w - 1) N₀ B1 P.mode₁ hN₀ handlePreP (P.preRelocPC₁ R) (P.postPrePC₁ R) (P.abortPC₁ R)
      (hFB1 _ (by simp only [Link2Params.advBasePC₁, Link2Params.abortPC₁, Link2Params.chDoneExitPC₁, Link2Params.chDoneRelocPC₁, Link2Params.hHandlerPC₁] at hAdv1_K ⊢; omega))
      (hFB1 _ (by omega)) (fun t ht => hFB1 t (by rw [hRelLenEq] at ht; simp only [Link2Params.advBasePC₁, Link2Params.abortPC₁, Link2Params.chDoneExitPC₁, Link2Params.chDoneRelocPC₁, Link2Params.hHandlerPC₁, Link2Params.postPrePC₁, Link2Params.preRelocPC₁, R] at hAdv1_K ht; omega))
    have hRel3 := relocProg_ramInstrBits_le_tight (r_A := r_A + 2) P.w (2 ^ P.w - 1) N₀ B1 P.mode₁ hN₀ chDoneP (P.chDoneRelocPC₁ R) (P.chDoneExitPC₁ R) (P.abortPC₁ R)
      (hFB1 _ (by simp only [Link2Params.advBasePC₁, Link2Params.abortPC₁] at hAdv1_K ⊢; omega))
      (hFB1 _ (by omega)) (fun t ht => hFB1 t (by rw [hRelLenEq] at ht; simp only [Link2Params.advBasePC₁, Link2Params.abortPC₁, Link2Params.chDoneExitPC₁, Link2Params.chDoneRelocPC₁, R] at hAdv1_K ht; omega))
    have hRel4 := relocProg_ramInstrBits_le_tight (r_A := r_A + 2) P.w (2 ^ P.w - 1) N₀ B2 P.mode₂ hN₀ resumeP P.resRelocPC₂ (P.postResPC₂ R) (P.abortPC₂ R)
      (hFB2 _ (by simp only [Link2Params.advBasePC₂, Link2Params.abortPC₂, Link2Params.finExitPC₂, Link2Params.finRelocPC₂, Link2Params.finPrepPC₂, Link2Params.hHandlerPC₂, Link2Params.postPostPC₂, Link2Params.postRelocPC₂, Link2Params.qHandlerPC₂] at hAdv2_K ⊢; omega))
      (hFB2 _ (by omega)) (fun t ht => hFB2 t (by rw [hRelLenEq] at ht; simp only [Link2Params.advBasePC₂, Link2Params.abortPC₂, Link2Params.finExitPC₂, Link2Params.finRelocPC₂, Link2Params.finPrepPC₂, Link2Params.hHandlerPC₂, Link2Params.postPostPC₂, Link2Params.postRelocPC₂, Link2Params.qHandlerPC₂, Link2Params.postResPC₂, Link2Params.resRelocPC₂, R] at hAdv2_K ht; omega))
    have hRel5 := relocProg_ramInstrBits_le_tight (r_A := r_A + 2) P.w (2 ^ P.w - 1) N₀ B2 P.mode₂ hN₀ handlePostP (P.postRelocPC₂ R) (P.postPostPC₂ R) (P.abortPC₂ R)
      (hFB2 _ (by simp only [Link2Params.advBasePC₂, Link2Params.abortPC₂, Link2Params.finExitPC₂, Link2Params.finRelocPC₂, Link2Params.finPrepPC₂, Link2Params.hHandlerPC₂] at hAdv2_K ⊢; omega))
      (hFB2 _ (by omega)) (fun t ht => hFB2 t (by rw [hRelLenEq] at ht; simp only [Link2Params.advBasePC₂, Link2Params.abortPC₂, Link2Params.finExitPC₂, Link2Params.finRelocPC₂, Link2Params.finPrepPC₂, Link2Params.hHandlerPC₂, Link2Params.postPostPC₂, Link2Params.postRelocPC₂, R] at hAdv2_K ht; omega))
    have hRel6 := relocProg_ramInstrBits_le_tight (r_A := r_A + 2) P.w (2 ^ P.w - 1) N₀ B2 P.mode₂ hN₀ finishP (P.finRelocPC₂ R) (P.finExitPC₂ R) (P.abortPC₂ R)
      (hFB2 _ (by simp only [Link2Params.advBasePC₂, Link2Params.abortPC₂] at hAdv2_K ⊢; omega))
      (hFB2 _ (by omega)) (fun t ht => hFB2 t (by rw [hRelLenEq] at ht; simp only [Link2Params.advBasePC₂, Link2Params.abortPC₂, Link2Params.finExitPC₂, Link2Params.finRelocPC₂, R] at hAdv2_K ht; omega))
    have hGlue := linkProg12_glue_bits_le_local P R rfl p_A M le_rfl (by decide)
      (le_trans (Nat.pow_le_pow_right (by decide) hw192) hPow192_M) (lt_of_le_of_lt hw192 (by decide)) hBS2
      (lt_of_lt_of_le hMem hPow192_M) (lt_of_lt_of_le hNIO hPow192_M) (lt_of_lt_of_le hNAns hPow192_M)
      (lt_of_lt_of_le hQF1 hPow192_M) (lt_of_lt_of_le hQF2 hPow192_M) hDef hwCh hwOut hwAns1 hwAns2
      hAdv1M hAdv2M hDisp1M hDisp2M hOrd1 hOrd2
    have hLinkRegsB : natFieldBits (linkRegs numRegs (r_A + 2)) ≤ 98 + natFieldBits r_A := by
      rw [show linkRegs numRegs (r_A + 2) = (24 + numRegs) + r_A by simp [linkRegs]; omega]
      exact natFieldBits_add_le_local (by decide)
    have hFB_len1 : natFieldBits (linkProg1 P R p_A).length ≤ 398 := by
      rw [(linkProg1_segments P R p_A).2.2.2.2.2.2.2.2.2.2.2.2]; exact natFieldBits_le_398_local hEnd1
    have hFB_len2 : natFieldBits (linkProg2 P R p_A).length ≤ 398 := by
      rw [(linkProg2_segments P R p_A).2.2.2.2.2.2.2.2.2.2.2.2]; exact natFieldBits_le_398_local hEnd2
    have hPB1 : ramProgramBits (linkProg1 P R p_A) = natFieldBits (linkRegs numRegs (r_A + 2)) +
        natFieldBits (linkProg1 P R p_A).length + ((linkProg1 P R p_A).map ramInstrBits).sum := rfl
    have hPB2 : ramProgramBits (linkProg2 P R p_A) = natFieldBits (linkRegs numRegs (r_A + 2)) +
        natFieldBits (linkProg2 P R p_A).length + ((linkProg2 P R p_A).map ramInstrBits).sum := rfl
    have hPB_A : ramProgramBits p_A = natFieldBits r_A + natFieldBits p_A.length + (p_A.map ramInstrBits).sum := rfl
    change ramProgramBits (linkProg1 P R p_A) + ramProgramBits (linkProg2 P R p_A) + P.dChBits.length + P.dOutBits.length ≤ _
    rw [hPB1, hPB2]
    generalize (linkProg1 P R p_A).length = L1 at hFB_len1 ⊢
    generalize (linkProg2 P R p_A).length = L2 at hFB_len2 ⊢
    simp only [linkProg1, linkProg2, List.map_append, List.sum_append]
    rw [show R.initP = initP from rfl, show R.handlePreP = handlePreP from rfl, show R.chDoneP = chDoneP from rfl,
      show R.resumeP = resumeP from rfl, show R.handlePostP = handlePostP from rfl, show R.finishP = finishP from rfl]
    dsimp only [c1, c2]; simp only [Nat.mul_add]; omega

end Link2Tight

end Computational.Proofs.WordRAM.Compile.PqMFTightReloc
