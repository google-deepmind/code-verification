/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac

/-!
# Macro-free framed-unary `Nat` decoding (`FinVal`, lane L1b)

Untrusted. `.op o a` for an op whose operand is a blob holding the framed `Nat` codec
`(l.flatMap fun b => [true, b]) ++ [false, false]` and whose result is the number `bitsToNat l`
(`FinValSpec`; e.g. `finVal n : Fin n → Nat`) compiles to 59 relocatable word-RAM instructions
(`finValFin`): no macro call, no heap allocation.

The finisher reads the blob header `L = 2 |l| + 2`, sets `j := 2 |l| - 1`, and for
`k = |l|, …, 1` reads stream bit `j = 2k - 1` (`= l[k - 1]`) from word `p + 1 + j / w` as
`(X &&& (1 <<< r)) >>> r` (`r = j % w`; the mask keeps every intermediate below `2 ^ w` even for
oversized memory words), folds `acc := 2 acc + bit`, and steps `j := j - 2`, so
`acc = bitsToNat (l.drop k)` (`FvInv`). A bit costs 10 instructions; the loop is unrolled three
times (`fvTri`, 32 steps per 3 bits) with a one-bit tail loop (`fvTail`) for the `|l| mod 3`
remainder, so `finValExtra m = 17 + 32 ⌊m/3⌋ + 12 (m mod 3) ≤ 10.67 m + 41`: the per-bit slope stays
below the `1377 · 2 / 256 ≈ 10.76` per bit that `1377 · ioW` grants (`ioW = 2 (bits k / 256 + 1)`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.FinVal

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords natToBits bitsToNat)
open _root_.ReductionDsl (Sig Ty Env Ops Expr)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt ValFitsW
  exprFitsW)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries exec_queries)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP wideSum_of_smallP FinW
  GenW genW_un)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_loop det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (det_param)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (unpackWords_getElem
  unpackWords_length_eq le_wordsFor_mul shift_one_lt)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore (blkSplit loopParts
  detParamWit detSeqEx)

/-! ## 1. Framed codec arithmetic -/

section Arith

/-- The framed unary codec of a bit list. -/
@[expose] def encN (l : List Bool) : List Bool := (l.flatMap fun b => [true, b]) ++ [false, false]

theorem encN_length (l : List Bool) : (encN l).length = 2 * l.length + 2 := by
  induction l with
  | nil => simp [encN]
  | cons b l ih => simp only [encN, List.flatMap_cons, List.length_append] at ih ⊢; simp at ih ⊢; omega

theorem encN_getElem?_odd (l : List Bool) (i : Nat) (hi : i < l.length) :
    (encN l)[2 * i + 1]? = some l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons b l ih =>
    cases i with
    | zero => simp [encN]
    | succ i =>
      have h := ih i (by simp at hi; omega)
      simp only [encN, List.flatMap_cons, List.append_assoc] at h ⊢
      rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 1 + 1 by ring]
      simpa using h

theorem bitsToNat_drop_le (l : List Bool) (j : Nat) : bitsToNat (l.drop j) ≤ bitsToNat l := by
  induction l generalizing j with
  | nil => simp
  | cons b l ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.drop_succ_cons, bitsToNat]
      have := ih j
      omega

theorem bitsToNat_drop_step (l : List Bool) (k : Nat) (hk : k < l.length) :
    bitsToNat (l.drop k) = (if l[k] then 1 else 0) + 2 * bitsToNat (l.drop (k + 1)) := by
  rw [List.drop_eq_getElem_cons hk, bitsToNat]

theorem and_shift_bit (X r : Nat) :
    (X &&& (1 <<< r)) >>> r = if X.testBit r then 1 else 0 := by
  rw [Nat.one_shiftLeft]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hi : i = 0
  · subst hi; split <;> simp_all
  · have : r ≠ r + i := by omega
    simp only [this, decide_false, Bool.and_false]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    split <;> simp [Nat.testBit_succ]

theorem and_shift_le (X r : Nat) : X &&& (1 <<< r) ≤ 1 <<< r := Nat.and_le_right

theorem div_lt_wordsFor {w L idx : Nat} (hw : 0 < w) (h : idx < L) : idx / w < wordsFor w L :=
  (Nat.div_lt_iff_lt_mul hw).mpr (lt_of_lt_of_le h (le_wordsFor_mul hw))

/-- Stream bit `2 k + 1` of a framed blob is `l[k]`. -/
theorem blob_bit {w : Nat} (hw : 0 < w) (mem : Nat → Nat) (a : Nat) (l : List Bool)
    (hunp : unpackWords w mem a (2 * l.length + 2) = encN l) (k : Nat) (hk : k < l.length) :
    (mem (a + (2 * k + 1) / w)).testBit ((2 * k + 1) % w) = l[k] := by
  have h := unpackWords_getElem hw mem a (2 * l.length + 2) (2 * k + 1) (by omega)
  have h2 := encN_getElem?_odd l k hk
  rw [← hunp, List.getElem?_eq_getElem (by rw [unpackWords_length_eq hw]; omega), h] at h2
  exact Option.some.inj h2

end Arith

/-! ## 2. Instructions -/

section Template

abbrev rOne  : Fin numRegs := ⟨2, by decide⟩
abbrev rZero : Fin numRegs := ⟨3, by decide⟩
abbrev rTwo  : Fin numRegs := ⟨4, by decide⟩
abbrev rW    : Fin numRegs := ⟨5, by decide⟩
abbrev rDst  : Fin numRegs := ⟨6, by decide⟩
abbrev rP    : Fin numRegs := ⟨7, by decide⟩
abbrev rJ    : Fin numRegs := ⟨8, by decide⟩
abbrev rQ    : Fin numRegs := ⟨9, by decide⟩
abbrev rR    : Fin numRegs := ⟨10, by decide⟩
abbrev rT    : Fin numRegs := ⟨11, by decide⟩
abbrev rAcc  : Fin numRegs := ⟨12, by decide⟩
abbrev rFive : Fin numRegs := ⟨13, by decide⟩

/-- Prologue (14 instructions): constants `1, 0, 2, 5, w`, `rDst := fp + dst`, blob pointer
`p := mem[fp + dst + 1]`, `rJ := mem[p] - 3` (`= 2 |l| - 1`), `rP := p + 1`, `rAcc := 0`. -/
@[expose] def fvOpen (w dst : Nat) : List (RAMInstr numRegs) :=
  [.const rOne 1,
   .const rZero 0,
   .const rTwo 2,
   .const rFive 5,
   .const rW w,
   .const rDst dst,
   .bin .add rDst regFp rDst,
   .bin .add rP rDst rOne,
   .load rP rP,
   .load rJ rP,
   .bin .add rP rP rOne,
   .bin .sub rJ rJ rOne,
   .bin .sub rJ rJ rTwo,
   .copy rAcc rZero]

/-- One payload bit (10 instructions): with `j = 2 k - 1`, `bit := (mem[rP + j / w] &&&
(1 <<< j % w)) >>> (j % w)` (`= l[k-1]`), `acc := 2 acc + bit`, `j := j - 2`. -/
@[expose] def fvBit : List (RAMInstr numRegs) :=
  [.bin .div rQ rJ rW,
   .bin .mod rR rJ rW,
   .bin .add rQ rP rQ,
   .load rQ rQ,
   .bin .shiftLeft rT rOne rR,
   .bin .and rQ rQ rT,
   .bin .shiftRight rQ rQ rR,
   .bin .add rAcc rAcc rAcc,
   .bin .add rAcc rAcc rQ,
   .bin .sub rJ rJ rTwo]

/-- Three-bit unrolled loop (32 instructions): runs while `j ≥ 5` (at least three bits left). -/
@[expose] def fvTri (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.lt rJ rFive) (oL + 32) :: (fvBit ++ (fvBit ++ fvBit)) ++ [.jump oL]

/-- One-bit tail loop (12 instructions): runs while `j ≠ 0`. -/
@[expose] def fvTail (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq rJ rZero) (oL + 12) :: fvBit ++ [.jump oL]

/-- Complete relocatable finisher (59 instructions). -/
@[expose] def finValFin (w dst oF : Nat) : List (RAMInstr numRegs) :=
  fvOpen w dst ++ (fvTri (oF + 14) ++ (fvTail (oF + 46) ++ [.store rDst rAcc]))

@[simp] theorem finValFin_length (w dst oF : Nat) : (finValFin w dst oF).length = 59 := rfl

/-- Finisher time on an `m`-bit payload: `14 + (32 ⌊m/3⌋ + 1) + (12 (m mod 3) + 1) + 1`
(`≤ 10.67 m + 41`). -/
@[expose] def finValExtra (m : Nat) : Nat := 17 + 32 * (m / 3) + 12 * (m % 3)

/-- Loop invariant with `k` payload bits remaining (queries pinned to `q0`). -/
@[expose] def FvInv (w fp hp dst p : Nat) (l : List Bool) (m0 : Nat → Nat) (q0 k : Nat)
    (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧
  k ≤ l.length ∧
  c.data.mem = m0 ∧
  c.data.regs regFp = fp ∧
  c.data.regs regHp = hp ∧
  c.data.regs rOne = 1 ∧
  c.data.regs rZero = 0 ∧
  c.data.regs rTwo = 2 ∧
  c.data.regs rFive = 5 ∧
  c.data.regs rW = w ∧
  c.data.regs rDst = fp + dst ∧
  c.data.regs rP = p + 1 ∧
  c.data.regs rJ = 2 * k - 1 ∧
  c.data.regs rAcc = bitsToNat (l.drop k)

theorem fvInv_goto {w fp hp dst p : Nat} {l : List Bool} {m0 : Nat → Nat} {q0 k : Nat}
    {c : RAMCfg numRegs} (pc' : Nat) (h : FvInv w fp hp dst p l m0 q0 k c) :
    FvInv w fp hp dst p l m0 q0 k (goto c pc') := by
  simpa [FvInv, goto] using h

section LoopAndFinisher

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-- One bit step: `FvInv (k + 1) → FvInv k` in 10 steps. -/
theorem fvBit_det (o : Nat) (hb : BlockAt p o fvBit)
    (fp hp dst pb : Nat) (l : List Bool) (m0 : Nat → Nat) (q0 k : Nat)
    (hw2 : 2 ≤ w) (hfitHp : Fits w hp) (hfitN : Fits w (bitsToNat l))
    (hfitL : Fits w (2 * l.length + 2)) (hpb : pb + 1 + wordsFor w (2 * l.length + 2) ≤ hp)
    (hunp : unpackWords w m0 (pb + 1) (2 * l.length + 2) = encN l) :
    DetB (spec := spec) w M p o 10 (FvInv w fp hp dst pb l m0 q0 (k + 1)) (execs fvBit)
      (fun _ c' => FvInv w fp hp dst pb l m0 q0 k c') 10 := by
  have hw0 : 0 < w := by omega
  exact (det_straight (spec := spec) (w := w) (M := M) (p := p) fvBit o hb).mono'
    (fun c ⟨hq, hk, hm, hfp, hhp, hone, hz, htwo, hfive, hw', hdst, hrp, hrj, hacc⟩ => by
      have hkl : k < l.length := by omega
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at hrj
      have hqw := div_lt_wordsFor hw0 (show 2 * k + 1 < 2 * l.length + 2 by omega)
      have hwfit : Fits w w := Nat.lt_two_pow_self
      have hrw : (2 * k + 1) % w < w := Nat.mod_lt _ hw0
      have hsh : Fits w (1 <<< ((2 * k + 1) % w)) := shift_one_lt hrw
      have hstep := bitsToNat_drop_step l k hkl; have hle := bitsToNat_drop_le l k
      det_simp [fvBit, hm, hone, htwo, hw', hrp, hrj, hacc]
      rw [and_shift_bit, blob_bit hw0 m0 (pb + 1) l hunp k hkl]
      refine ⟨fits_mono hfitL (le_trans (Nat.div_le_self _ _) (by omega)),
        fits_mono hwfit hrw.le, fits_mono hfitHp (by omega), hsh, fits_mono hsh (and_shift_le _ _),
        fits_mono hfitL (by split <;> omega),
        fits_mono hfitN (by by_cases hb : l[k] <;> simp [hb] at hstep <;> omega),
        fits_mono hfitN (by by_cases hb : l[k] <;> simp [hb] at hstep ⊢ <;> omega),
        fits_mono hfitL (by omega)⟩)
    (fun c _ ⟨hq, hk, hm, hfp, hhp, hone, hz, htwo, hfive, hw', hdst, hrp, hrj, hacc⟩ _ => by
      have hkl : k < l.length := by omega
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at hrj
      refine ⟨by rw [execs_queries, hq], by omega, by det_simp [fvBit, hm], by det_simp [fvBit, hfp],
        by det_simp [fvBit, hhp], by det_simp [fvBit, hone], by det_simp [fvBit, hz],
        by det_simp [fvBit, htwo], by det_simp [fvBit, hfive], by det_simp [fvBit, hw'],
        by det_simp [fvBit, hdst], by det_simp [fvBit, hrp], by det_simp [fvBit, htwo, hrj]; omega, ?_⟩
      det_simp [fvBit, hm, hone, hw', hrp, hrj, hacc]
      rw [and_shift_bit, blob_bit hw0 m0 (pb + 1) l hunp k hkl, bitsToNat_drop_step l k hkl]; split <;> omega) le_rfl

/-- The three-bit loop: from `3 K + r` bits left (`r < 3`) down to `r`. -/
theorem fvTri_det (oL : Nat) (hb : BlockAt p oL (fvTri oL))
    (fp hp dst pb : Nat) (l : List Bool) (m0 : Nat → Nat) (q0 rem : Nat) (hrem : rem < 3)
    (hw2 : 2 ≤ w) (hfitHp : Fits w hp) (hfitN : Fits w (bitsToNat l))
    (hfitL : Fits w (2 * l.length + 2)) (hpb : pb + 1 + wordsFor w (2 * l.length + 2) ≤ hp)
    (hunp : unpackWords w m0 (pb + 1) (2 * l.length + 2) = encN l) (K : Nat) :
    ∃ g, DetB (spec := spec) w M p oL 32 (FvInv w fp hp dst pb l m0 q0 (3 * K + rem)) g
      (fun _ c' => FvInv w fp hp dst pb l m0 q0 rem c') (K * 32 + 1) := by
  obtain ⟨hbr, hbody, hj⟩ := loopParts 30
    (show BlockAt p oL (.branch (.lt rJ rFive) (oL + 30 + 2) :: ((fvBit ++ (fvBit ++ fvBit)) ++ [.jump oL])) from hb)
    (by simp [fvBit])
  obtain ⟨hb1, r1⟩ := blkSplit (oB := oL + 11) hbody (by simp [fvBit])
  obtain ⟨hb2, hb3⟩ := blkSplit (oB := oL + 21) r1 (by simp [fvBit])
  have B := fun o hbo k => fvBit_det (spec := spec) (w := w) (M := M) (p := p) o hbo fp hp dst pb l m0 q0 k hw2 hfitHp hfitN hfitL hpb hunp
  refine ⟨_, (det_loop (spec := spec) (w := w) (M := M) (p := p) (lb := 30) (tB := 30) (.lt rJ rFive)
    (fun n => FvInv w fp hp dst pb l m0 q0 (3 * n + rem))
    (gB := fun c => execs fvBit (execs fvBit (execs fvBit c))) hbr hj (fun _ _ pc' hI => fvInv_goto pc' hI)
    (fun _ _ ⟨_, _, _, _, _, _, _, _, h5, _, _, _, hJ, _⟩ => by simp only [condHolds, hJ, h5, decide_eq_true_eq]; omega)
    (fun _ _ _ ⟨_, _, _, _, _, _, _, _, h5, _, _, _, hJ, _⟩ => by simp only [condHolds, hJ, h5, decide_eq_false_iff_not]; omega)
    (fun n => by
      have h12 := det_seq (B (oL + 1) hb1 (3 * n + rem + 2)) (B (oL + 11) hb2 (3 * n + rem + 1)) (fun _ _ _ h => h)
      have h123 := det_seq h12 (B (oL + 21) hb3 (3 * n + rem)) (fun _ _ _ h => h.2)
      exact h123.mono' (fun _ hc => by rwa [show 3 * (n + 1) + rem = 3 * n + rem + 2 + 1 by omega] at hc) (fun _ _ _ h => h.2) le_rfl) K).mono'
    (fun _ h => h) (fun _ _ _ h => by simpa using h) (by omega)⟩

/-- The one-bit tail loop: from `K` bits left down to `0`. -/
theorem fvTail_det (oL : Nat) (hb : BlockAt p oL (fvTail oL))
    (fp hp dst pb : Nat) (l : List Bool) (m0 : Nat → Nat) (q0 : Nat)
    (hw2 : 2 ≤ w) (hfitHp : Fits w hp) (hfitN : Fits w (bitsToNat l))
    (hfitL : Fits w (2 * l.length + 2)) (hpb : pb + 1 + wordsFor w (2 * l.length + 2) ≤ hp)
    (hunp : unpackWords w m0 (pb + 1) (2 * l.length + 2) = encN l) (K : Nat) :
    ∃ g, DetB (spec := spec) w M p oL 12 (FvInv w fp hp dst pb l m0 q0 K) g
      (fun _ c' => FvInv w fp hp dst pb l m0 q0 0 c') (K * 12 + 1) := by
  obtain ⟨hbr, hbody, hj⟩ := loopParts 10
    (show BlockAt p oL (.branch (.eq rJ rZero) (oL + 10 + 2) :: (fvBit ++ [.jump oL])) from hb)
    (by simp [fvBit])
  exact ⟨_, det_loop (spec := spec) (w := w) (M := M) (p := p) (.eq rJ rZero)
    (FvInv w fp hp dst pb l m0 q0) (gB := execs fvBit) hbr hj (fun _ _ pc' hI => fvInv_goto pc' hI)
    (fun _ _ ⟨_, _, _, _, _, _, hz, _, _, _, _, _, hJ, _⟩ => by simp only [condHolds, hJ, hz, decide_eq_true_eq])
    (fun _ _ _ ⟨_, _, _, _, _, _, hz, _, _, _, _, _, hJ, _⟩ => by simp only [condHolds, hJ, hz, decide_eq_false_iff_not]; omega)
    (fun n => fvBit_det (oL + 1) hbody fp hp dst pb l m0 q0 n hw2 hfitHp hfitN hfitL hpb hunp) K⟩

/-- **Deterministic finisher correctness for `finValFin`:** from a framed blob `encN l` at slot
`dst + 1`, writes `bitsToNat l` to slot `dst` within `finValExtra |l|` steps without touching
`regFp`, `regHp`, or any other memory cell. -/
theorem finValFin_det (l : List Bool) (hb_base dst room oF : Nat) (hroom : 2 ≤ room)
    (hw5 : 5 ≤ w) (hblk : BlockAt p oF (finValFin w dst oF)) :
    ∃ g, DetB (spec := spec) w M p oF 59
      (fun c =>
        (c.data.regs regFp + dst + room ≤ hb_base ∧ 0 < hb_base ∧
          hb_base ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + finValExtra l.length)) ∧
        Fits w (bitsToNat l) ∧ Fits w (2 * l.length + 2) ∧
        BlobAt w c.data.mem hb_base (c.data.regs regHp)
          (c.data.mem (c.data.regs regFp + (dst + 1))) (encN l))
      g
      (fun c c' => c'.queries = c.queries ∧ c'.data.regs regFp = c.data.regs regFp ∧
        c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.mem = Function.update c.data.mem (c.data.regs regFp + dst) (bitsToNat l))
      (finValExtra l.length) := by
  obtain ⟨hOpen, r1⟩ := blkSplit (oB := oF + 14) (show BlockAt p oF (fvOpen w dst ++ (fvTri (oF + 14) ++ (fvTail (oF + 46) ++ [.store rDst rAcc]))) from hblk) (by simp [fvOpen])
  obtain ⟨hTri, r2⟩ := blkSplit (oB := oF + 46) r1 (by simp [fvTri, fvBit])
  obtain ⟨hTail, hSt⟩ := blkSplit (oB := oF + 58) r2 (by simp [fvTail, fvBit])
  have hw2 : 2 ≤ w := by omega
  have hL := encN_length l
  let Pre (c : RAMCfg numRegs) :=
    (c.data.regs regFp + dst + room ≤ hb_base ∧ 0 < hb_base ∧
      hb_base ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + finValExtra l.length)) ∧
    Fits w (bitsToNat l) ∧ Fits w (2 * l.length + 2) ∧
    BlobAt w c.data.mem hb_base (c.data.regs regHp) (c.data.mem (c.data.regs regFp + (dst + 1))) (encN l)
  let param (c : RAMCfg numRegs) := (c.queries, c.data.regs regFp, c.data.regs regHp, c.data.mem (c.data.regs regFp + (dst + 1)), c.data.mem)
  refine det_param _ param (fun v c => Pre c ∧ param c = v) _ (fun _ h => ⟨h, rfl⟩) fun ⟨q0, fp, hp, pb, m0⟩ => ?_
  by_cases hwit : ∃ cw, Pre cw ∧ param cw = (q0, fp, hp, pb, m0)
  swap
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) oF 59 _ id (fun _ _ => False)).mono'
      (fun c hc => hwit ⟨c, hc⟩) (fun _ _ _ h => h.elim) le_rfl⟩
  obtain ⟨cw, ⟨⟨hdst, hb0, hbh, hfit⟩, hfitN, hfitL, hmL, _, hpb, hunp⟩, hpeq⟩ := hwit
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : cw.queries = q0 ∧ cw.data.regs regFp = fp ∧ cw.data.regs regHp = hp ∧
      cw.data.mem (cw.data.regs regFp + (dst + 1)) = pb ∧ cw.data.mem = m0 := by
    simpa only [param, Prod.mk.injEq] using hpeq
  set pb := cw.data.mem (cw.data.regs regFp + (dst + 1))
  rw [hL] at hmL hpb hunp
  have hfitHp : Fits w (cw.data.regs regHp) := fits_mono hfit (by omega)
  have hdm : 3 * (l.length / 3) + l.length % 3 = l.length := Nat.div_add_mod _ _
  have hwfit : Fits w w := Nat.lt_two_pow_self
  have hfd1 : cw.data.regs regFp + dst + 1 = cw.data.regs regFp + (dst + 1) := by omega
  have hOpen2 : DetB (spec := spec) w M p oF 14
      (fun c => c.queries = cw.queries ∧ c.data.regs regFp = cw.data.regs regFp ∧
        c.data.regs regHp = cw.data.regs regHp ∧ c.data.mem = cw.data.mem ∧ c.data.mem (cw.data.regs regFp + (dst + 1)) = pb)
      (execs (fvOpen w dst))
      (fun _ c' => FvInv w (cw.data.regs regFp) (cw.data.regs regHp) dst pb l cw.data.mem cw.queries (3 * (l.length / 3) + l.length % 3) c') 14 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) (fvOpen w dst) oF hOpen).mono'
      (fun c ⟨_, hfp, _, hm, hpb'⟩ => by
        det_simp [fvOpen, hfp, hm, hfd1, hpb', hmL]
        and_intros <;> first | exact fits_mono hwfit (by omega) | exact Nat.two_pow_pos w | exact fits_mono hfitHp (by omega) | exact fits_mono hfitL (by omega))
      (fun c _ ⟨hq, hfp, hhp, hm, hpb'⟩ _ => by
        rw [hdm]
        refine ⟨by rw [execs_queries, hq], le_rfl, by det_simp [fvOpen, hm], by det_simp [fvOpen, hfp],
          by det_simp [fvOpen, hhp], by det_simp [fvOpen], by det_simp [fvOpen], by det_simp [fvOpen],
          by det_simp [fvOpen], by det_simp [fvOpen], by det_simp [fvOpen, hfp],
          by det_simp [fvOpen, hfp, hm, hfd1, hpb'], by det_simp [fvOpen, hfp, hm, hfd1, hpb', hmL]; omega,
          by det_simp [fvOpen]; rw [List.drop_length]; rfl⟩) le_rfl
  have hTriDet := fvTri_det (spec := spec) (M := M) (oF + 14) hTri (cw.data.regs regFp) (cw.data.regs regHp) dst pb l cw.data.mem cw.queries
    (l.length % 3) (Nat.mod_lt _ (by decide)) hw2 hfitHp hfitN hfitL hpb hunp (l.length / 3)
  have hTailDet := fvTail_det (spec := spec) (M := M) (oF + 46) hTail (cw.data.regs regFp) (cw.data.regs regHp) dst pb l cw.data.mem cw.queries
    hw2 hfitHp hfitN hfitL hpb hunp (l.length % 3)
  have hSt2 : DetB (spec := spec) w M p (oF + 58) 1 (FvInv w (cw.data.regs regFp) (cw.data.regs regHp) dst pb l cw.data.mem cw.queries 0)
      (execs [.store rDst rAcc])
      (fun _ c' => c'.queries = cw.queries ∧ c'.data.regs regFp = cw.data.regs regFp ∧
        c'.data.regs regHp = cw.data.regs regHp ∧ c'.data.mem = Function.update cw.data.mem (cw.data.regs regFp + dst) (bitsToNat l)) 1 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) [.store rDst rAcc] (oF + 58) hSt).mono'
      (fun _ _ => by simp [SafeAll, Safe])
      (fun _ _ ⟨hq, _, hm, hfp, hhp, _, _, _, _, _, hdst', _, _, hacc⟩ _ =>
        ⟨by simp [hq], by simp [exec, hfp], by simp [exec, hhp], by simp [exec, hm, hdst', hacc]⟩) le_rfl
  obtain ⟨g, hg⟩ := detSeqEx (l := 59) (t := finValExtra l.length) ⟨_, hOpen2⟩
    (detSeqEx hTriDet (detSeqEx hTailDet ⟨_, hSt2⟩ (by omega) rfl le_rfl) (by omega) rfl le_rfl)
    (by omega) rfl (by unfold finValExtra; omega)
  exact ⟨g, hg.mono' (fun c ⟨_, hpe⟩ => by
      obtain ⟨h1, h2, h3, h4, h5⟩ : c.queries = cw.queries ∧ c.data.regs regFp = cw.data.regs regFp ∧
          c.data.regs regHp = cw.data.regs regHp ∧ c.data.mem (c.data.regs regFp + (dst + 1)) = pb ∧ c.data.mem = cw.data.mem := by
        simpa only [param, Prod.mk.injEq] using hpe
      exact ⟨h1, h2, h3, h5, by rw [h5]⟩)
    (fun c _ ⟨_, hpe⟩ ⟨hq1, hfp1, hhp1, hm1⟩ _ => by
      obtain ⟨h1, h2, h3, _, h5⟩ : c.queries = cw.queries ∧ c.data.regs regFp = cw.data.regs regFp ∧
          c.data.regs regHp = cw.data.regs regHp ∧ c.data.mem (c.data.regs regFp + (dst + 1)) = pb ∧ c.data.mem = cw.data.mem := by
        simpa only [param, Prod.mk.injEq] using hpe
      exact ⟨hq1.trans h1.symm, hfp1.trans h2.symm, hhp1.trans h3.symm, by rw [hm1, h5, h2]⟩) le_rfl⟩

end LoopAndFinisher

/-! ## 3. `GenOK` / `GenW` for `codeFinVal` -/

/-- Code of `.op o a` for a `FinValSpec` op: child into `dst + 1`, then `finValFin`. -/
@[expose] def codeFinVal (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => finValFin w dst oF)

/-- Cast `ta.denote → S.den b` along `ta = .base b`. -/
@[expose] def castDomBase {S : Sig} {ta : Ty S} {b : S.Base} (h : ta = .base b)
    (v : ta.denote) : S.den b := by
  cases h; exact v

/-- Build `ta.denote` from `x : S.den b` along `ta = .base b`. -/
@[expose] def uncastDomBase {S : Sig} {ta : Ty S} {b : S.Base} (h : ta = .base b)
    (x : S.den b) : ta.denote := by
  cases h; exact x

/-- Cast `tc.denote → Nat` along `tc = .nat`. -/
@[expose] def castCodNat {S : Sig} {tc : Ty S} (h : tc = .nat) (v : tc.denote) : Nat := by
  cases h; exact v

/-- Specification witness that `o` decodes a framed-unary `Nat` blob: its operand sort `b` is
encoded as `encN (bits x)` and the result is `bitsToNat (bits x)`. -/
structure FinValSpec {S : Sig} (enc : (b : S.Base) → S.den b → List Bool)
    {O : Ops S} (o : O.Op) where
  b : S.Base
  hdom : O.dom o = .base b
  hcod : O.cod o = .nat
  bits : S.den b → List Bool
  enc_eq : ∀ x, enc b x = encN (bits x)
  eval_eq : ∀ x, castCodNat hcod (O.eval o (uncastDomBase hdom x)) = bitsToNat (bits x)

/-- Extra time of a `FinValSpec` op on operand `v`. -/
@[expose] def FinValSpec.extra {S : Sig} {enc : (b : S.Base) → S.den b → List Bool} {O : Ops S}
    {o : O.Op} (sp : FinValSpec enc o) (v : (O.dom o).denote) : Nat :=
  finValExtra (sp.bits (castDomBase sp.hdom v)).length

private theorem uncast_cast_base {S : Sig} {ta : Ty S} {b : S.Base} (h : ta = .base b)
    (v : ta.denote) : uncastDomBase h (castDomBase h v) = v := by
  cases h; rfl

private theorem repr_cast_base {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp : Nat} {mem : Nat → Nat} {ta : Ty S} {b : S.Base} (h : ta = .base b)
    (v : ta.denote) (x : Nat) :
    Repr w enc hb hp mem ta v x ↔ Repr w enc hb hp mem (.base b) (castDomBase h v) x := by
  cases h; rfl

private theorem valFits_cast_nat {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {tc : Ty S} (h : tc = .nat) (v : tc.denote) :
    ValFitsW w enc tc v → Fits w (castCodNat h v) := by
  cases h; exact id

private theorem finPost_cast_nat {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb dst k : Nat} {tc : Ty S} (h : tc = .nat) (v : tc.denote) (n : Nat)
    (hv : castCodNat h v = n) (c c' : RAMCfg numRegs) :
    FinPost w enc .nat hb dst k n c c' → FinPost w enc tc hb dst k v c c' := by
  cases h
  change v = n at hv
  subst hv
  exact id

/-- **`GenOK` for `codeFinVal`** (every `B`; needs `5 ≤ w`). -/
theorem gen_finVal {S : Sig} {O : Ops S} {w B : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {Γ : List (Ty S)} (hw5 : 5 ≤ w)
    (o : O.Op) (sp : FinValSpec enc o) (a : Expr O Γ (O.dom o))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M enc B ga la ra Xa a) :
    GenOK w M enc B (codeFinVal w ga la) (la + 59) (opReq ra)
      (fun ρ => Xa ρ + sp.extra (a.eval ρ)) (Expr.op o a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by
      simp only [codeFinVal, codeUn, List.length_append, hlA, finValFin_length],
    fun ρ => tA ρ + sp.extra (a.eval ρ),
    fun ρ => by
      have hA' := hbA ρ
      simp only [Expr.cost, Nat.mul_add]
      omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom
  simp only [codeFinVal, codeUn] at hblk
  have hblkA : BlockAt p oP (ga offs (dst + 1) oP) := hblk.left
  have hlenA : (ga offs (dst + 1) oP).length = la := hlA offs (dst + 1) oP
  have hblkF : BlockAt p (oP + la) (finValFin w dst (oP + la)) := hlenA ▸ hblk.right
  have hAok := okA p offs (dst + 1) (room - 1) oP (by omega) hblkA
  refine ExprOK.unaryDet (Expr.op o a) a offs dst room oP la 59
    tA (fun ρ => sp.extra (a.eval ρ))
    (by omega) hAok (fun _ h => h.1) (fun ρ hb_base {ι} {spec} _ _ => ?_)
  let x : S.den sp.b := castDomBase sp.hdom (a.eval ρ)
  obtain ⟨g, hg⟩ := finValFin_det (spec := spec) (w := w) (M := M) (p := p)
    (sp.bits x) hb_base dst room (oP + la) (by omega) hw5 hblkF
  have hev : uncastDomBase sp.hdom x = a.eval ρ := uncast_cast_base sp.hdom (a.eval ρ)
  have hval : castCodNat sp.hcod (O.eval o (a.eval ρ)) = bitsToNat (sp.bits x) := by
    rw [← hev]; exact sp.eval_eq x
  have hNof : exprFitsW w enc (Expr.op o a) ρ → Fits w (bitsToNat (sp.bits x)) := by
    intro hE
    simp only [exprFitsW] at hE
    exact hval ▸ valFits_cast_nat sp.hcod _ hE.2.1
  refine ⟨g, hg.mono' (fun c ⟨hFP, hE, hR⟩ => ?_)
    (fun c _ ⟨_, hE, _⟩ ⟨hq, hfp, hhp, hm⟩ => ⟨hq, ?_⟩) le_rfl⟩
  · obtain ⟨_, _, hb0, hw, hbh, hfit, _⟩ := hFP
    obtain ⟨_, hLen, hBlob⟩ := (repr_cast_base sp.hdom (a.eval ρ) _).mp hR
    change Fits w (enc sp.b x).length at hLen
    change BlobAt w c.data.mem hb_base (c.data.regs regHp)
      (c.data.mem (c.data.regs regFp + (dst + 1))) (enc sp.b x) at hBlob
    rw [sp.enc_eq, encN_length] at hLen
    rw [sp.enc_eq] at hBlob
    exact ⟨⟨hw, hb0, hbh, hfit⟩, hNof hE, hLen, hBlob⟩
  · refine finPost_cast_nat sp.hcod ((Expr.op o a).eval ρ) _ hval c (g c) ?_
    refine ⟨hfp, hhp.ge, by omega, fun a' _ hne => by rw [hm, Function.update_of_ne hne], ?_⟩
    show _ = _ ∧ _
    rw [hm, Function.update_self]
    exact ⟨rfl, hNof hE⟩

/-- `SmallP N (finValFin w dst oF)` whenever `2 ≤ N`, `w ≤ N`, `dst ≤ N`, `oF + 59 ≤ N`. -/
theorem sp_finValFin {N w dst oF : Nat} (h5 : 5 ≤ N) (hw : w ≤ N) (hd : dst ≤ N)
    (ho : oF + 59 ≤ N) : SmallP N (finValFin w dst oF) := by
  simp only [finValFin, fvOpen, fvTri, fvTail, fvBit, List.cons_append, List.nil_append, SmallP,
    SmallF, true_and, and_true]
  omega

/-- `FinW N` for `finValFin` (**zero** wide-field bits). -/
theorem finW_finVal {N w : Nat} (hN : 15 ≤ N) (hw : w ≤ N) :
    FinW N (fun _ dst oF => finValFin w dst oF) 59 2 0 := by
  intro _ dst oF hd ho
  exact ⟨finValFin_length w dst oF,
    (wideSum_of_smallP hN (sp_finValFin (by omega) hw (by omega) ho)).le⟩

/-- `GenW N` for `codeFinVal` (**zero** wide-field bits added to child `La`). -/
theorem genW_finVal {N w : Nat} (hN : 15 ≤ N) (hw : w ≤ N)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeFinVal w ga la) (la + 59) (opReq ra) La :=
  genW_un hA (finW_finVal hN hw) (by omega)

end Template

end Computational.Proofs.WordRAM.Compile.Templates.FinVal
