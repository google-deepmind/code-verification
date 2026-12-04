/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroExt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.Ser -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.DslBitCodecProofs

/-!
# Length-First In-RAM Blob Equality over `ExtCode` (`BlobEqW`)

Untrusted. Adapts `Templates/BlobEq` (length-first in-RAM blob equality and its byte-length
bounds) onto the macro pipeline (`MacroExtDet`, `MacroExt`, `MacroWord.{Nav,Ser}`), plus an
`ExtCode`-level override `withBlobEqE` (analogous to the `OpCode`-level `withBlobEq`).

`.op o a` for a byte/blob equality operation (`O.dom o = .prod (.base b₁) (.base b₂)`,
`O.cod o = .bool`, `O.eval o (x, y) = decide (enc b₁ x = enc b₂ y)`) compiles to 48 relocatable
word-RAM instructions: no macro call, no heap allocation, no serialisation of either operand.

* length mismatch: `14` steps;
* same length `L`: `35 + 13 * (L / w)` steps;
* hence `blobEqExtra w L₁ L₂ ≤ 35 + 13 * (min L₁ L₂ / w)`, and for byte lists
  (`9 * n + 1`-bit encodings) `≤ 139 * (min n₁ n₂ / w + 1)`, independent of the longer operand.

`withBlobEqE E spec?` overrides the designated ops of any `ExtCode` and preserves `ExtOK`
(`extOK_withBlobEqE`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.BlobEqW

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr
  RAMBinOp RAMCond Fits wordsFor unpackWords wordBits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr SigCodec AtomicPureOp atomicSig atomicPureOps)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_uint8 lawfulBitCodec_list)
open Computational.Proofs.WordRAM.DslBitCodecProofs (lawfulBitCodec_bytes)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots Repr BlobAt
  exprFitsW)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre ExprOK)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll safeAll_append
  execs_append execs_cons execs_nil execs_queries)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK ExtCode ExtOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append
  wideSum_of_smallP FinW GenW genW_un)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq
  det_ite_true det_ite_false det_loop det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc det_param)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)

/-! ## 1. Bit-masking arithmetic and `unpackWords` equality equivalence -/

section Bitwise

theorem shift_mask_full {w : Nat} (hw : 1 ≤ w) :
    (1 <<< (w - 1)) + ((1 <<< (w - 1)) - 1) = 2 ^ w - 1 := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  have h1 : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
  have h2 : 2 ^ w = 2 ^ (w - 1) * 2 := by
    conv_lhs => rw [show w = (w - 1) + 1 by omega, Nat.pow_succ]
  omega

theorem shift_mask_full_lt {w : Nat} (hw : 1 ≤ w) :
    (1 <<< (w - 1)) + ((1 <<< (w - 1)) - 1) < 2 ^ w := by
  rw [shift_mask_full hw]
  have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  omega

theorem shift_one_lt {w r : Nat} (hr : r < w) : 1 <<< r < 2 ^ w := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.pow_lt_pow_right (by omega) hr

theorem and_two_pow_sub_one (u k : Nat) : u &&& (2 ^ k - 1) = u % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]

theorem and_two_pow_sub_one_lt {u k w : Nat} (hkw : k ≤ w) : u &&& (2 ^ k - 1) < 2 ^ w := by
  rw [and_two_pow_sub_one]
  exact lt_of_lt_of_le (Nat.mod_lt u (Nat.two_pow_pos k)) (Nat.pow_le_pow_right (by omega) hkw)

theorem eqBit_eval (u v : Nat) : 1 - ((u ^^^ v) / (u ^^^ v)) = if u = v then 1 else 0 := by
  by_cases h : u = v
  · subst h; simp
  · have hne : u ^^^ v ≠ 0 := by
      intro hx
      apply h
      apply Nat.eq_of_testBit_eq
      intro i
      have hi := congrArg (fun n => n.testBit i) hx
      rw [Nat.testBit_xor, Nat.zero_testBit] at hi
      revert hi; cases u.testBit i <;> cases v.testBit i <;> decide
    simp [h, Nat.div_self (Nat.pos_of_ne_zero hne)]

theorem ite_one_zero_and (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then 1 else 0) &&& (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem mod_two_pow_eq_iff_testBit (u v k : Nat) :
    u % 2 ^ k = v % 2 ^ k ↔ ∀ bit < k, u.testBit bit = v.testBit bit := by
  constructor
  · intro h bit hbit
    have hi := congrArg (fun n => n.testBit bit) h
    simpa [Nat.testBit_mod_two_pow, hbit] using hi
  · intro h
    apply Nat.eq_of_testBit_eq
    intro bit
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hbit : bit < k
    · simp [hbit, h bit hbit]
    · simp [hbit]

theorem flatMap_range_wordBits_length (w K : Nat) (f : Nat → Nat) :
    ((List.range K).flatMap (fun i => wordBits w (f i))).length = K * w := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
        Computational.Proofs.WordRAM.DslWordCodecProofs.wordBits_length]
      ring

theorem flatMap_range_wordBits_getElem {w K : Nat} (hw : 0 < w) (f : Nat → Nat)
    (idx : Nat) (hidx : idx < K * w) :
    ((List.range K).flatMap (fun i => wordBits w (f i)))[idx]'(by
      rw [flatMap_range_wordBits_length]; exact hidx) =
      (f (idx / w)).testBit (idx % w) := by
  induction K with
  | zero => simp at hidx
  | succ K ih =>
      have hsplit : (List.range (K + 1)).flatMap (fun i => wordBits w (f i)) =
          (List.range K).flatMap (fun i => wordBits w (f i)) ++ wordBits w (f K) := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hget : ((List.range (K + 1)).flatMap (fun i => wordBits w (f i)))[idx]'(by
          rw [flatMap_range_wordBits_length]; exact hidx) =
          ((List.range K).flatMap (fun i => wordBits w (f i)) ++ wordBits w (f K))[idx]'(by
            rw [List.length_append, flatMap_range_wordBits_length,
              Computational.Proofs.WordRAM.DslWordCodecProofs.wordBits_length]
            have : (K + 1) * w = K * w + w := by ring
            omega) := by
        congr 1
      rw [hget]
      by_cases hlt : idx < K * w
      · rw [List.getElem_append_left (by rw [flatMap_range_wordBits_length]; exact hlt)]
        exact ih hlt
      · have hge : K * w ≤ idx := Nat.le_of_not_lt hlt
        have hd_lt : idx - K * w < w := by
          have : (K + 1) * w = K * w + w := by ring
          omega
        have hwb (u j : Nat) (hj : j < (wordBits w u).length) :
            (wordBits w u)[j] = u.testBit j := by
          simp [wordBits]
        rw [List.getElem_append_right (by rw [flatMap_range_wordBits_length]; exact hge),
          hwb, flatMap_range_wordBits_length]
        have heq : idx = (idx - K * w) + w * K := by
          have : w * K = K * w := Nat.mul_comm w K
          omega
        have hdiv : idx / w = K := by
          rw [heq, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hd_lt, Nat.zero_add]
        have hmod : idx % w = idx - K * w := by
          conv_lhs => rw [heq]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd_lt]
        rw [hdiv, hmod]

theorem le_wordsFor_mul {w L : Nat} (hw : 0 < w) : L ≤ wordsFor w L * w := by
  unfold wordsFor
  split
  · omega
  · have hdm := Nat.div_add_mod (L + w - 1) w
    have hrm := Nat.mod_lt (L + w - 1) hw
    have : ((L + w - 1) / w) * w = w * ((L + w - 1) / w) := Nat.mul_comm _ _
    omega

theorem div_le_wordsFor {w L : Nat} (hw : 0 < w) : L / w ≤ wordsFor w L := by
  unfold wordsFor
  split
  · simp_all
  · exact Nat.div_le_div_right (by omega)

theorem unpackWords_length_eq {w : Nat} (hw : 0 < w) (mem : Nat → Nat) (a L : Nat) :
    (unpackWords w mem a L).length = L := by
  unfold unpackWords
  rw [List.length_take_of_le]
  rw [flatMap_range_wordBits_length]
  exact le_wordsFor_mul hw

theorem unpackWords_getElem {w : Nat} (hw : 0 < w) (mem : Nat → Nat) (a L idx : Nat)
    (hidx : idx < L) :
    (unpackWords w mem a L)[idx]'(by rw [unpackWords_length_eq hw]; exact hidx) =
      (mem (a + idx / w)).testBit (idx % w) := by
  simp only [unpackWords, List.getElem_take]
  exact flatMap_range_wordBits_getElem hw (fun i => mem (a + i)) idx
    (lt_of_lt_of_le hidx (le_wordsFor_mul hw))

/-- **Exact word/bit characterization of `unpackWords` equality:** two `L`-bit regions starting at
`a` and `b` unpack to the same bit-list iff their `L / w` full words agree `mod 2 ^ w` and their
remainder word at `L / w` agrees `mod 2 ^ (L % w)`. -/
theorem unpackWords_eq_iff {w : Nat} (hw : 0 < w) (mem : Nat → Nat) (a b L : Nat) :
    unpackWords w mem a L = unpackWords w mem b L ↔
      (∀ j < L / w, mem (a + j) % 2 ^ w = mem (b + j) % 2 ^ w) ∧
        mem (a + L / w) % 2 ^ (L % w) = mem (b + L / w) % 2 ^ (L % w) := by
  constructor
  · intro heq
    have hbit : ∀ idx (hidx : idx < L),
        (mem (a + idx / w)).testBit (idx % w) = (mem (b + idx / w)).testBit (idx % w) := by
      intro idx hidx
      rw [← unpackWords_getElem hw mem a L idx hidx, ← unpackWords_getElem hw mem b L idx hidx]
      simp [heq]
    refine ⟨fun j hj => (mod_two_pow_eq_iff_testBit _ _ w).mpr fun bit hbw => ?_,
      (mod_two_pow_eq_iff_testBit _ _ (L % w)).mpr fun bit hbr => ?_⟩
    · have hidx : bit + w * j < L := by
        have h1 : w * (j + 1) ≤ w * (L / w) := Nat.mul_le_mul_left w hj
        have h2 : w * (L / w) ≤ L := Nat.mul_div_le L w
        have h3 : w * (j + 1) = w * j + w := by ring
        omega
      have h := hbit (bit + w * j) hidx
      rw [Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hbw, Nat.zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbw] at h
      exact h
    · have hidx : bit + w * (L / w) < L := by
        have hdm := Nat.div_add_mod L w
        omega
      have h := hbit (bit + w * (L / w)) hidx
      rw [Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt (lt_trans hbr (Nat.mod_lt L hw)),
        Nat.zero_add, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (lt_trans hbr (Nat.mod_lt L hw))] at h
      exact h
  · rintro ⟨hfull, hrem⟩
    refine List.ext_getElem (by rw [unpackWords_length_eq hw, unpackWords_length_eq hw]) ?_
    intro idx h1 h2
    have hidx : idx < L := by rwa [unpackWords_length_eq hw] at h1
    rw [unpackWords_getElem hw mem a L idx hidx, unpackWords_getElem hw mem b L idx hidx]
    have hbw : idx % w < w := Nat.mod_lt idx hw
    have hdm_idx := Nat.div_add_mod idx w
    have hdm_L := Nat.div_add_mod L w
    by_cases hlt : idx / w < L / w
    · exact (mod_two_pow_eq_iff_testBit _ _ w).mp (hfull (idx / w) hlt) (idx % w) hbw
    · have heq_q : idx / w = L / w := by
        by_contra hne
        have hgt : L / w + 1 ≤ idx / w := by omega
        have hmul : w * (L / w + 1) ≤ w * (idx / w) := Nat.mul_le_mul_left w hgt
        have h3 : w * (L / w + 1) = w * (L / w) + w := by ring
        have hrm : L % w < w := Nat.mod_lt L hw
        omega
      have hlt_r : idx % w < L % w := by
        rw [heq_q] at hdm_idx
        omega
      rw [heq_q]
      exact (mod_two_pow_eq_iff_testBit _ _ (L % w)).mp hrem (idx % w) hlt_r

end Bitwise

/-! ## 2. `blobEqFin` instructions, deterministic spec, and `GenOK` / `GenW` -/

section Template

abbrev rOne  : Fin numRegs := ⟨2, by decide⟩
abbrev rZero : Fin numRegs := ⟨3, by decide⟩
abbrev rW    : Fin numRegs := ⟨4, by decide⟩
abbrev rDst  : Fin numRegs := ⟨5, by decide⟩
abbrev rPa   : Fin numRegs := ⟨6, by decide⟩
abbrev rPb   : Fin numRegs := ⟨7, by decide⟩
abbrev rLa   : Fin numRegs := ⟨8, by decide⟩
abbrev rLb   : Fin numRegs := ⟨9, by decide⟩
abbrev rMask : Fin numRegs := ⟨10, by decide⟩
abbrev rUa   : Fin numRegs := ⟨11, by decide⟩
abbrev rUb   : Fin numRegs := ⟨12, by decide⟩
abbrev rRes  : Fin numRegs := ⟨13, by decide⟩

/-- Prologue (11 instructions): load `1, 0, fp + dst`, dereference pair `(pa, pb)` from slot
`dst + 1`, and load blob bit-lengths `L_a = mem[pa]` and `L_b = mem[pb]`. -/
@[expose] def eqOpen (dst : Nat) : List (RAMInstr numRegs) :=
  [.const rOne 1,
   .const rZero 0,
   .const rDst dst,
   .bin .add rDst regFp rDst,
   .bin .add rPa rDst rOne,
   .load rPa rPa,
   .bin .add rPb rPa rOne,
   .load rPa rPa,
   .load rPb rPb,
   .load rLa rPa,
   .load rLb rPb]

/-- Mismatch-length arm (1 instruction): store `0` (`false`) to `mem[fp + dst]`. -/
@[expose] def eqElse : List (RAMInstr numRegs) :=
  [.store rDst rZero]

/-- Same-length setup (10 instructions): initialize `rRes := 1`, `rW := w`, advance `rPa, rPb` past
the length words, construct `rMask := 2 ^ w - 1` without `w`-bit overflow, and split `L` into
`rLb := L % w` and `rLa := L / w`. -/
@[expose] def sameSetup (w : Nat) : List (RAMInstr numRegs) :=
  [.copy rRes rOne,
   .const rW w,
   .bin .add rPa rPa rOne,
   .bin .add rPb rPb rOne,
   .bin .sub rMask rW rOne,
   .bin .shiftLeft rUa rOne rMask,
   .bin .sub rMask rUa rOne,
   .bin .add rMask rUa rMask,
   .bin .mod rLb rLa rW,
   .bin .div rLa rLa rW]

/-- Loop body (11 straight-line instructions): compare `mem[rPa] &&& (2 ^ w - 1)` against
`mem[rPb] &&& (2 ^ w - 1)` branchlessly, fold into `rRes`, and step `rPa++, rPb++, rLa--`. -/
@[expose] def wordBody : List (RAMInstr numRegs) :=
  [.load rUa rPa,
   .load rUb rPb,
   .bin .and rUa rUa rMask,
   .bin .and rUb rUb rMask,
   .bin .xor rUa rUa rUb,
   .bin .div rUa rUa rUa,
   .bin .sub rUa rOne rUa,
   .bin .and rRes rRes rUa,
   .bin .add rPa rPa rOne,
   .bin .add rPb rPb rOne,
   .bin .sub rLa rLa rOne]

/-- Counted full-word comparison loop (13 instructions, layout of `Det.det_loop`). -/
@[expose] def wordLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq rLa rZero) (oL + 13) :: wordBody ++ [.jump oL]

/-- Remainder-word check and result store (11 straight-line instructions): mask the `(L / w)`-th
words by `2 ^ (L % w) - 1` (`0` when `L % w = 0`, an identity step) and store `rRes` to
`mem[fp + dst]`. -/
@[expose] def remStore : List (RAMInstr numRegs) :=
  [.bin .shiftLeft rMask rOne rLb,
   .bin .sub rMask rMask rOne,
   .load rUa rPa,
   .load rUb rPb,
   .bin .and rUa rUa rMask,
   .bin .and rUb rUb rMask,
   .bin .xor rUa rUa rUb,
   .bin .div rUa rUa rUa,
   .bin .sub rUa rOne rUa,
   .bin .and rRes rRes rUa,
   .store rDst rRes]

/-- Same-length arm (34 instructions). -/
@[expose] def eqThen (w oT : Nat) : List (RAMInstr numRegs) :=
  sameSetup w ++ wordLoop (oT + 10) ++ remStore

/-- Complete relocatable finisher for in-RAM blob equality (48 instructions). -/
@[expose] def blobEqFin (w dst oF : Nat) : List (RAMInstr numRegs) :=
  eqOpen dst ++
    [.branch (.eq rLa rLb) (oF + 14)] ++
    eqElse ++
    [.jump (oF + 48)] ++
    eqThen w (oF + 14)

/-- Exact code length of `blobEqFin` (`48` instructions). -/
abbrev blobEqFinLen : Nat := 48

@[simp] theorem blobEqFin_length (w dst oF : Nat) : (blobEqFin w dst oF).length = 48 := rfl

/-- Code generator for `.op o a` using `blobEqFin`. -/
@[expose] def codeBlobEq (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => blobEqFin w dst oF)

/-- Exact runtime of `blobEqFin` on blob bit-lengths `(L₁, L₂)`: `14` steps when `L₁ ≠ L₂`
(immediate length short-circuit), and `35 + 13 * (L₁ / w)` steps when `L₁ = L₂`. -/
@[expose] def blobEqExtra (w L₁ L₂ : Nat) : Nat :=
  if L₁ = L₂ then 35 + 13 * (L₁ / w) else 14

/-- **Length-first min bound (bit level):** `blobEqExtra w L₁ L₂ ≤ 35 + 13 * (min L₁ L₂ / w)`
for all `w, L₁, L₂ : Nat`. -/
theorem blobEqExtra_le_min (w L₁ L₂ : Nat) :
    blobEqExtra w L₁ L₂ ≤ 35 + 13 * (min L₁ L₂ / w) := by
  unfold blobEqExtra
  split
  · rename_i h; subst h; simp
  · omega

theorem blobEqExtra_of_ne {w L₁ L₂ : Nat} (h : L₁ ≠ L₂) : blobEqExtra w L₁ L₂ = 14 := by
  simp [blobEqExtra, h]

/-- **`wordsFor` min-length bound (`cEq = 13, cEq0 = 35`):**
`blobEqExtra w L₁ L₂ ≤ 13 * min (wordsFor w L₁) (wordsFor w L₂) + 35` for every `0 < w`. -/
theorem blobEqExtra_le_min_wordsFor {w : Nat} (hw : 0 < w) (L₁ L₂ : Nat) :
    blobEqExtra w L₁ L₂ ≤ 13 * min (wordsFor w L₁) (wordsFor w L₂) + 35 := by
  have h1 := blobEqExtra_le_min w L₁ L₂
  have hL1 : min L₁ L₂ / w ≤ wordsFor w L₁ :=
    (Nat.div_le_div_right (Nat.min_le_left L₁ L₂)).trans (div_le_wordsFor hw)
  have hL2 : min L₁ L₂ / w ≤ wordsFor w L₂ :=
    (Nat.div_le_div_right (Nat.min_le_right L₁ L₂)).trans (div_le_wordsFor hw)
  have hm : min L₁ L₂ / w ≤ min (wordsFor w L₁) (wordsFor w L₂) := le_min hL1 hL2
  omega

/-- Boolean accumulator of the first `n` full `w`-bit words at `pa + 1` and `pb + 1`. -/
@[expose] def fullWordsEq (w : Nat) (m0 : Nat → Nat) (pa pb n : Nat) : Bool :=
  (List.range n).all fun j => decide (m0 (pa + 1 + j) % 2 ^ w = m0 (pb + 1 + j) % 2 ^ w)

theorem fullWordsEq_zero (w : Nat) (m0 : Nat → Nat) (pa pb : Nat) :
    fullWordsEq w m0 pa pb 0 = true := rfl

theorem fullWordsEq_succ (w : Nat) (m0 : Nat → Nat) (pa pb n : Nat) :
    fullWordsEq w m0 pa pb (n + 1) =
      (fullWordsEq w m0 pa pb n &&
        decide (m0 (pa + 1 + n) % 2 ^ w = m0 (pb + 1 + n) % 2 ^ w)) := by
  simp [fullWordsEq, List.range_succ]

theorem fullWordsEq_iff (w : Nat) (m0 : Nat → Nat) (pa pb n : Nat) :
    fullWordsEq w m0 pa pb n = true ↔
      ∀ j < n, m0 (pa + 1 + j) % 2 ^ w = m0 (pb + 1 + j) % 2 ^ w := by
  simp [fullWordsEq, List.all_eq_true]

/-- Loop invariant for `wordLoop` with `k` full-word iterations remaining out of `q = L / w`. -/
@[expose] def WordInv (w fp hp dst pa pb L : Nat) (m0 : Nat → Nat) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  let q := L / w
  k ≤ q ∧
  c.data.mem = m0 ∧
  c.data.regs regFp = fp ∧
  c.data.regs regHp = hp ∧
  c.data.regs rOne = 1 ∧
  c.data.regs rZero = 0 ∧
  c.data.regs rDst = fp + dst ∧
  c.data.regs rMask = 2 ^ w - 1 ∧
  c.data.regs rLb = L % w ∧
  c.data.regs rLa = k ∧
  c.data.regs rPa = pa + 1 + (q - k) ∧
  c.data.regs rPb = pb + 1 + (q - k) ∧
  c.data.regs rRes = (if fullWordsEq w m0 pa pb (q - k) then 1 else 0)

section LoopAndFinisher

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

set_option linter.unusedSimpArgs false in
theorem wordLoop_det (oL : Nat) (hb : BlockAt p oL (wordLoop oL))
    (fp hp dst pa pb L : Nat) (m0 : Nat → Nat)
    (hw1 : 1 ≤ w) (hfitHp : Fits w hp)
    (hpa : pa + 1 + wordsFor w L ≤ hp) (hpb : pb + 1 + wordsFor w L ≤ hp) :
    ∃ g, DetB (spec := spec) w M p oL 13 (WordInv w fp hp dst pa pb L m0 (L / w)) g
      (fun c c' => c'.queries = c.queries ∧ WordInv w fp hp dst pa pb L m0 0 c')
      ((L / w) * 13 + 1) := by
  have hbr : p[oL]? = some (.branch (.eq rLa rZero) (oL + 11 + 2)) :=
    (hb.left (b₁ := [_]) (b₂ := wordBody ++ [.jump oL])).singleton
  have hj : p[oL + 1 + 11]? = some (.jump oL) := by
    have := hb.get (i := 1 + wordBody.length) (by simp [wordLoop, wordBody])
    rw [← Nat.add_assoc] at this; simpa [wordLoop, wordBody] using this
  have hbody : BlockAt p (oL + 1) wordBody := by
    have h' : BlockAt p oL ([RAMInstr.branch (.eq rLa rZero) (oL + 13)] ++
        (wordBody ++ [.jump oL])) := by simpa [wordLoop] using hb
    exact h'.right.left
  let InvQ (c0_q : Nat) (k : Nat) (c : RAMCfg numRegs) : Prop :=
    c.queries = c0_q ∧ WordInv w fp hp dst pa pb L m0 k c
  refine det_param (WordInv w fp hp dst pa pb L m0 (L / w)) (fun c => c.queries)
    (fun q0 c => InvQ q0 (L / w) c)
    (fun c c' => c'.queries = c.queries ∧ WordInv w fp hp dst pa pb L m0 0 c')
    (fun c hc => ⟨rfl, hc⟩) (fun q0 => ?_)
  refine ⟨_, (det_loop (spec := spec) (w := w) (M := M) (p := p) (.eq rLa rZero) (InvQ q0)
    (gB := execs wordBody) hbr hj ?_ ?_ ?_ ?_ (L / w)).mono'
    (fun _ h => h) (fun c _ _ ⟨hq', hI0⟩ hcq0 => ⟨hq'.trans hcq0.symm, hI0⟩) le_rfl⟩
  · intro k c pc' ⟨hq, hI⟩
    exact ⟨hq, by simpa [WordInv, goto] using hI⟩
  · intro c _ ⟨_, hI⟩
    obtain ⟨-, -, -, -, -, hz, -, -, -, hla, -⟩ := hI
    simp [condHolds, hla, hz]
  · intro k c _ ⟨_, hI⟩
    obtain ⟨-, -, -, -, -, hz, -, -, -, hla, -⟩ := hI
    simp [condHolds, hla, hz]
  · intro k
    have hs := det_straight (spec := spec) (w := w) (M := M) (p := p) wordBody (oL + 1) hbody
    refine hs.mono' (fun c ⟨_, hI⟩ => ?_) (fun c _ ⟨hq, hI⟩ _ => ?_) le_rfl
    · obtain ⟨hk, hm, hfp, hhp, hone, hz, hdst, hmask, hlb, hla, hrpa, hrpb, hres⟩ := hI
      have hq_le : L / w ≤ wordsFor w L := div_le_wordsFor hw1
      have hj1 : L / w - (k + 1) + 1 ≤ wordsFor w L := by omega
      have h1lt : Fits w 1 := lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
        (Nat.pow_le_pow_right (by omega) hw1)
      have h0lt : Fits w 0 := Nat.two_pow_pos w
      have hua_lt : (m0 (pa + 1 + (L / w - (k + 1))) &&& (2 ^ w - 1)) < 2 ^ w :=
        and_two_pow_sub_one_lt le_rfl
      have hub_lt : (m0 (pb + 1 + (L / w - (k + 1))) &&& (2 ^ w - 1)) < 2 ^ w :=
        and_two_pow_sub_one_lt le_rfl
      have hxor_lt : Fits w ((m0 (pa + 1 + (L / w - (k + 1))) &&& (2 ^ w - 1)) ^^^
          (m0 (pb + 1 + (L / w - (k + 1))) &&& (2 ^ w - 1))) :=
        Nat.xor_lt_two_pow hua_lt hub_lt
      let xval := (m0 (pa + 1 + (L / w - (k + 1))) &&& (2 ^ w - 1)) ^^^
        (m0 (pb + 1 + (L / w - (k + 1))) &&& (2 ^ w - 1))
      have hdiv_lt : Fits w (xval / xval) := by
        by_cases hx0 : xval = 0
        · simp [hx0]; exact h0lt
        · rw [Nat.div_self (Nat.pos_of_ne_zero hx0)]; exact h1lt
      have hsub_lt : Fits w (1 - xval / xval) :=
        fits_mono h1lt (Nat.sub_le _ _)
      have hand_res : Fits w ((if fullWordsEq w m0 pa pb (L / w - (k + 1)) then 1 else 0) &&&
          (1 - xval / xval)) := by
        rw [eqBit_eval, ite_one_zero_and]
        split <;> [exact h1lt; exact h0lt]
      have hpa_fit : Fits w (pa + 1 + (L / w - (k + 1)) + 1) :=
        fits_mono hfitHp (by omega)
      have hpb_fit : Fits w (pb + 1 + (L / w - (k + 1)) + 1) :=
        fits_mono hfitHp (by omega)
      have hk_fit : Fits w k := fits_mono hfitHp (by omega)
      simp +decide only [wordBody, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
        set_regs, set_mem, Function.update_apply, hm, hone, hz, hmask, hla, hrpa, hrpb, hres,
        ite_true, ite_false, true_and, and_true]
      refine ⟨hua_lt, hub_lt, hxor_lt, hdiv_lt, hsub_lt, hand_res, hpa_fit, hpb_fit, ?_⟩
      simpa using hk_fit
    · obtain ⟨hk, hm, hfp, hhp, hone, hz, hdst, hmask, hlb, hla, hrpa, hrpb, hres⟩ := hI
      have hstep : L / w - k = (L / w - (k + 1)) + 1 := by omega
      refine ⟨by simpa [execs_queries] using hq, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_⟩
      · simp +decide only [wordBody, execs_cons, execs_nil, exec, set_mem, hm]
      · simp +decide only [wordBody, execs_cons, execs_nil, exec, set_regs, Function.update_apply,
          ite_true, ite_false, hfp]
      · simp +decide only [wordBody, execs_cons, execs_nil, exec, set_regs, Function.update_apply,
          ite_true, ite_false, hhp]
      · simp +decide only [wordBody, execs_cons, execs_nil, exec, set_regs, Function.update_apply,
          ite_true, ite_false, hone]
      · simp +decide only [wordBody, execs_cons, execs_nil, exec, set_regs, Function.update_apply,
          ite_true, ite_false, hz]
      · simp +decide only [wordBody, execs_cons, execs_nil, exec, set_regs, Function.update_apply,
          ite_true, ite_false, hdst]
      · simp +decide only [wordBody, execs_cons, execs_nil, exec, set_regs, Function.update_apply,
          ite_true, ite_false, hmask]
      · simp +decide only [wordBody, execs_cons, execs_nil, exec, set_regs, Function.update_apply,
          ite_true, ite_false, hlb]
      · simp +decide only [wordBody, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
          Function.update_apply, ite_true, ite_false, hla, hone]
        omega
      · simp +decide only [wordBody, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
          Function.update_apply, ite_true, ite_false, hrpa, hone]
        omega
      · simp +decide only [wordBody, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
          Function.update_apply, ite_true, ite_false, hrpb, hone]
        omega
      · simp +decide only [wordBody, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
          Function.update_apply, ite_true, ite_false, hm, hrpa, hrpb, hmask, hone, hres]
        rw [and_two_pow_sub_one, and_two_pow_sub_one, eqBit_eval, ite_one_zero_and, hstep,
          fullWordsEq_succ]
        simp only [Bool.and_eq_true, decide_eq_true_eq]

set_option linter.unusedSimpArgs false in
/-- **Deterministic finisher correctness for `blobEqFin`:** from `FramePre` and a pair of blobs at
slot `dst + 1`, writes `if bs₁ = bs₂ then 1 else 0` to slot `dst` within `blobEqExtra w |bs₁| |bs₂|`
steps without touching `regFp`, `regHp`, or any other memory cell. -/
theorem blobEqFin_det {S : Sig} {enc : (b : S.Base) → S.den b → List Bool} {b₁ b₂ : S.Base}
    (hb₁ : S.den b₁) (hb₂ : S.den b₂) (hb_base dst room oF : Nat)
    (hroom : 2 ≤ room) (hblk : BlockAt p oF (blobEqFin w dst oF)) :
    let L₁ := (enc b₁ hb₁).length
    let L₂ := (enc b₂ hb₂).length
    let tF := blobEqExtra w L₁ L₂
    ∃ g, DetB (spec := spec) w M p oF 48
      (fun c =>
        (c.data.regs regFp + dst + room ≤ hb_base ∧ 0 < hb_base ∧
          hb_base ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + tF)) ∧
        Repr w enc hb_base (c.data.regs regHp) c.data.mem (.prod (.base b₁) (.base b₂))
          (hb₁, hb₂) (c.data.mem (c.data.regs regFp + (dst + 1))))
      g
      (fun c c' => c'.queries = c.queries ∧
        FinPost w enc .bool hb_base dst tF (decide (enc b₁ hb₁ = enc b₂ hb₂)) c c')
      tF := by
  intro L₁ L₂ tF
  -- Slice `BlockAt` across `blobEqFin`
  have hOpen : BlockAt p oF (eqOpen dst) := by
    have h' : BlockAt p oF (eqOpen dst ++ ([RAMInstr.branch (.eq rLa rLb) (oF + 14)] ++
        eqElse ++ [.jump (oF + 48)] ++ eqThen w (oF + 14))) := by
      simpa [blobEqFin, List.append_assoc] using hblk
    exact h'.left
  have hIte : BlockAt p (oF + 11) ([RAMInstr.branch (.eq rLa rLb) (oF + 14)] ++
      (eqElse ++ ([.jump (oF + 48)] ++ eqThen w (oF + 14)))) := by
    have h' : BlockAt p oF (eqOpen dst ++ ([RAMInstr.branch (.eq rLa rLb) (oF + 14)] ++
        (eqElse ++ ([.jump (oF + 48)] ++ eqThen w (oF + 14))))) := by
      simpa [blobEqFin, List.append_assoc] using hblk
    exact h'.right
  have hbr : p[(oF + 11)]? = some (.branch (.eq rLa rLb) ((oF + 11) + 1 + 2)) :=
    hIte.left.singleton
  have hj : p[(oF + 11) + 1 + 1]? = some (.jump ((oF + 11) + (1 + 2 + 34))) :=
    hIte.right.right.left.singleton
  have hElse : BlockAt p ((oF + 11) + 1) eqElse := hIte.right.left
  have hThen : BlockAt p ((oF + 11) + 1 + 2) (eqThen w (oF + 14)) := hIte.right.right.right
  have hSetup : BlockAt p (oF + 14) (sameSetup w) := by
    have h' : BlockAt p (oF + 14) (sameSetup w ++ (wordLoop (oF + 24) ++ remStore)) := by
      simpa [eqThen, List.append_assoc] using hThen
    exact h'.left
  have hLoop : BlockAt p (oF + 24) (wordLoop (oF + 24)) := by
    have h' : BlockAt p (oF + 14) (sameSetup w ++ (wordLoop (oF + 24) ++ remStore)) := by
      simpa [eqThen, List.append_assoc] using hThen
    exact h'.right.left
  have hRem : BlockAt p (oF + 37) remStore := by
    have h' : BlockAt p (oF + 14) (sameSetup w ++ (wordLoop (oF + 24) ++ remStore)) := by
      simpa [eqThen, List.append_assoc] using hThen
    exact h'.right.right
  -- Parameterize over `(fp, hp, pa, pb, m0)` at entry so inner blocks have fixed parameters
  refine det_param _
    (fun c => (c.data.regs regFp, c.data.regs regHp,
      c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1))),
      c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1),
      c.data.mem))
    (fun ⟨fp, hp, pa, pb, m0⟩ c =>
      c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧
      pa = m0 (m0 (fp + (dst + 1))) ∧ pb = m0 (m0 (fp + (dst + 1)) + 1) ∧
      (fp + dst + room ≤ hb_base ∧ 0 < hb_base ∧ hb_base ≤ hp ∧ Fits w (hp + tF)) ∧
      Repr w enc hb_base hp m0 (.prod (.base b₁) (.base b₂)) (hb₁, hb₂) (m0 (fp + (dst + 1))))
    (fun c c' => c'.queries = c.queries ∧
      FinPost w enc .bool hb_base dst tF (decide (enc b₁ hb₁ = enc b₂ hb₂)) c c')
    (fun c ⟨hP, hR⟩ => ⟨rfl, rfl, rfl, rfl, rfl, hP, hR⟩)
    (fun ⟨fp, hp, pa, pb, m0⟩ => ?_)
  have hfpd1 : fp + dst + 1 = fp + (dst + 1) := by omega
  have hOpenDet := det_straight (spec := spec) (w := w) (M := M) (p := p) (eqOpen dst) oF hOpen
  by_cases hLenEq : L₁ = L₂
  · -- CASE 1: `L₁ = L₂` (takes `eqThen`)
    have htF : tF = 35 + 13 * (L₁ / w) := by simp [tF, blobEqExtra, hLenEq]
    by_cases hValid : 1 ≤ w ∧ Fits w hp ∧ Fits w L₁ ∧
        pa + 1 + wordsFor w L₁ ≤ hp ∧ pb + 1 + wordsFor w L₁ ≤ hp
    · obtain ⟨hw1, hfitHp, hfitL, hpa_hp, hpb_hp⟩ := hValid
      obtain ⟨gLoop, hLoopDet⟩ := wordLoop_det (spec := spec) (w := w) (M := M) (p := p)
        (oF + 24) hLoop fp hp dst pa pb L₁ m0 hw1 hfitHp hpa_hp hpb_hp
      have hSetupDet := det_straight (spec := spec) (w := w) (M := M) (p := p)
        (sameSetup w) (oF + 14) hSetup
      have hRemDet := det_straight (spec := spec) (w := w) (M := M) (p := p)
        remStore (oF + 37) hRem
      let PreMid (c : RAMCfg numRegs) : Prop :=
        c.data.mem = m0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.regs rOne = 1 ∧ c.data.regs rZero = 0 ∧ c.data.regs rDst = fp + dst ∧
        c.data.regs rPa = pa ∧ c.data.regs rPb = pb ∧
        c.data.regs rLa = L₁ ∧ c.data.regs rLb = L₂
      have h1lt : Fits w 1 := lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
        (Nat.pow_le_pow_right (by omega) hw1)
      have h0lt : Fits w 0 := Nat.two_pow_pos w
      have hw_fit : Fits w w := Nat.lt_two_pow_self
      have hSetup2 : DetB (spec := spec) w M p (oF + 14) 10 PreMid (execs (sameSetup w))
          (fun c c' => c'.queries = c.queries ∧ WordInv w fp hp dst pa pb L₁ m0 (L₁ / w) c') 10 := by
        refine hSetupDet.mono' (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
        · obtain ⟨hm, hfp, hhp, hone, hz, hdst, hrpa, hrpb, hla, hlb⟩ := hc
          have hpa1 : Fits w (pa + 1) := fits_mono hfitHp (by omega)
          have hpb1 : Fits w (pb + 1) := fits_mono hfitHp (by omega)
          have hwsub : Fits w (w - 1) := fits_mono hw_fit (Nat.sub_le _ _)
          have hsh : Fits w (1 <<< (w - 1)) := shift_one_lt (by omega)
          have hshsub : Fits w ((1 <<< (w - 1)) - 1) := fits_mono hsh (Nat.sub_le _ _)
          have hmask_fit : Fits w ((1 <<< (w - 1)) + ((1 <<< (w - 1)) - 1)) :=
            shift_mask_full_lt hw1
          have hmod_fit : Fits w (L₁ % w) := fits_mono hw_fit (Nat.le_of_lt (Nat.mod_lt L₁ hw1))
          have hdiv_fit : Fits w (L₁ / w) := fits_mono hfitL (Nat.div_le_self _ _)
          simp +decide only [sameSetup, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
            set_regs, set_mem, Function.update_apply, ite_true, ite_false, hone, hrpa, hrpb, hla,
            true_and, and_true]
          exact ⟨hw_fit, hpa1, hpb1, hwsub, hsh, hshsub, hmask_fit, hmod_fit, hdiv_fit⟩
        · obtain ⟨hm, hfp, hhp, hone, hz, hdst, hrpa, hrpb, hla, hlb⟩ := hc
          refine ⟨by simp [execs_queries], le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp +decide only [sameSetup, execs_cons, execs_nil, exec, set_mem, hm]
          · simp +decide only [sameSetup, execs_cons, execs_nil, exec, set_regs,
              Function.update_apply, ite_true, ite_false, hfp]
          · simp +decide only [sameSetup, execs_cons, execs_nil, exec, set_regs,
              Function.update_apply, ite_true, ite_false, hhp]
          · simp +decide only [sameSetup, execs_cons, execs_nil, exec, set_regs,
              Function.update_apply, ite_true, ite_false, hone]
          · simp +decide only [sameSetup, execs_cons, execs_nil, exec, set_regs,
              Function.update_apply, ite_true, ite_false, hz]
          · simp +decide only [sameSetup, execs_cons, execs_nil, exec, set_regs,
              Function.update_apply, ite_true, ite_false, hdst]
          · simp +decide only [sameSetup, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
              Function.update_apply, ite_true, ite_false, hone]
            exact shift_mask_full hw1
          · simp +decide only [sameSetup, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
              Function.update_apply, ite_true, ite_false, hla]
          · simp +decide only [sameSetup, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
              Function.update_apply, ite_true, ite_false, hla]
          · simp +decide only [sameSetup, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
              Function.update_apply, ite_true, ite_false, hrpa, hone]
            omega
          · simp +decide only [sameSetup, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
              Function.update_apply, ite_true, ite_false, hrpb, hone]
            omega
          · simp +decide only [sameSetup, execs_cons, execs_nil, exec, set_regs,
              Function.update_apply, ite_true, ite_false, hone, Nat.sub_self, fullWordsEq_zero]
      have hRem2 : DetB (spec := spec) w M p (oF + 37) 11
          (WordInv w fp hp dst pa pb L₁ m0 0) (execs remStore)
          (fun c c' => c'.queries = c.queries ∧ c'.data.regs regFp = fp ∧
            c'.data.regs regHp = hp ∧
            c'.data.mem = Function.update m0 (fp + dst)
              (if (∀ j < L₁ / w, m0 (pa + 1 + j) % 2 ^ w = m0 (pb + 1 + j) % 2 ^ w) ∧
                  m0 (pa + 1 + L₁ / w) % 2 ^ (L₁ % w) = m0 (pb + 1 + L₁ / w) % 2 ^ (L₁ % w)
                then 1 else 0)) 11 := by
        refine hRemDet.mono' (fun c hI => ?_) (fun c _ hI _ => ?_) le_rfl
        · obtain ⟨_, hm, hfp, hhp, hone, hz, hdst, hmask, hlb, hla, hrpa, hrpb, hres⟩ := hI
          have hr_lt : L₁ % w < w := Nat.mod_lt L₁ hw1
          have hsh : Fits w (1 <<< (L₁ % w)) := shift_one_lt hr_lt
          have hshsub : Fits w ((1 <<< (L₁ % w)) - 1) := fits_mono hsh (Nat.sub_le _ _)
          have hsh_eq : 1 <<< (L₁ % w) = 2 ^ (L₁ % w) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
          have hua : Fits w (m0 (pa + 1 + (L₁ / w - 0)) &&& ((1 <<< (L₁ % w)) - 1)) := by
            rw [hsh_eq]; exact and_two_pow_sub_one_lt (Nat.le_of_lt hr_lt)
          have hub : Fits w (m0 (pb + 1 + (L₁ / w - 0)) &&& ((1 <<< (L₁ % w)) - 1)) := by
            rw [hsh_eq]; exact and_two_pow_sub_one_lt (Nat.le_of_lt hr_lt)
          let xval := (m0 (pa + 1 + (L₁ / w - 0)) &&& ((1 <<< (L₁ % w)) - 1)) ^^^
            (m0 (pb + 1 + (L₁ / w - 0)) &&& ((1 <<< (L₁ % w)) - 1))
          have hxor : Fits w xval := Nat.xor_lt_two_pow hua hub
          have hdiv : Fits w (xval / xval) := by
            by_cases hx0 : xval = 0
            · simp [hx0]; exact h0lt
            · rw [Nat.div_self (Nat.pos_of_ne_zero hx0)]; exact h1lt
          have hsub : Fits w (1 - xval / xval) := fits_mono h1lt (Nat.sub_le _ _)
          have hand : Fits w ((if fullWordsEq w m0 pa pb (L₁ / w - 0) then 1 else 0) &&&
              (1 - xval / xval)) := by
            rw [eqBit_eval, ite_one_zero_and]
            split <;> [exact h1lt; exact h0lt]
          simp +decide only [remStore, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
            set_regs, set_mem, Function.update_apply, ite_true, ite_false, hm, hone, hlb, hrpa,
            hrpb, hres, true_and, and_true]
          exact ⟨hsh, hshsub, hua, hub, hxor, hdiv, hsub, hand⟩
        · obtain ⟨_, hm, hfp, hhp, hone, hz, hdst, hmask, hlb, hla, hrpa, hrpb, hres⟩ := hI
          have hsh_eq : 1 <<< (L₁ % w) = 2 ^ (L₁ % w) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
          refine ⟨by simp [execs_queries],
            by simp +decide only [remStore, execs_cons, execs_nil, exec, set_regs,
              Function.update_apply, ite_true, ite_false, hfp],
            by simp +decide only [remStore, execs_cons, execs_nil, exec, set_regs,
              Function.update_apply, ite_true, ite_false, hhp], ?_⟩
          simp +decide only [remStore, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
            set_mem, Function.update_apply, ite_true, ite_false, hm, hone, hdst, hlb, hrpa, hrpb,
            hres, Nat.sub_zero, hsh_eq, and_two_pow_sub_one, eqBit_eval, ite_one_zero_and]
          simp only [fullWordsEq_iff]
      have hSL := det_seq hSetup2 hLoopDet (fun _ _ _ hq => hq.2)
      have hThenDet := det_seq hSL hRem2 (fun _ _ _ hq => hq.2.2)
      have hIteDet := det_ite_true (spec := spec) (w := w) (M := M) (p := p)
        (o := oF + 11) (le := 1) (lt := 34) (Pre := PreMid) (.eq rLa rLb) hbr hj hThenDet
        (fun c _ hc => by simp [condHolds, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2, hLenEq])
        (fun c _ hc => by simpa [PreMid, goto] using hc)
      have hOpen2 : DetB (spec := spec) w M p oF 11
          (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧
            pa = m0 (m0 (fp + (dst + 1))) ∧ pb = m0 (m0 (fp + (dst + 1)) + 1) ∧
            (fp + dst + room ≤ hb_base ∧ 0 < hb_base ∧ hb_base ≤ hp ∧ Fits w (hp + tF)) ∧
            Repr w enc hb_base hp m0 (.prod (.base b₁) (.base b₂)) (hb₁, hb₂)
              (m0 (fp + (dst + 1))))
          (execs (eqOpen dst))
          (fun c c' => c'.queries = c.queries ∧ PreMid c') 11 := by
        refine hOpenDet.mono' (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
        · obtain ⟨hfp, hhp, hm, rfl, rfl, ⟨hdst_hb, _, hhb_hp, _⟩,
            ⟨_, _, hp_pair, ⟨_, _, hbA⟩, ⟨_, _, hbB⟩⟩⟩ := hc
          have hdst_fit : Fits w dst := fits_mono hfitHp (by omega)
          have hfpdst_fit : Fits w (fp + dst) := fits_mono hfitHp (by omega)
          have hfpdst1_fit : Fits w (fp + dst + 1) := fits_mono hfitHp (by omega)
          have hp1_fit : Fits w (m0 (fp + (dst + 1)) + 1) := fits_mono hfitHp (by omega)
          simp +decide only [eqOpen, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
            set_regs, set_mem, Function.update_apply, ite_true, ite_false, hfp, hm, hfpd1,
            true_and, and_true]
          exact ⟨h1lt, h0lt, hdst_fit, hfpdst_fit, hfpdst1_fit, hp1_fit⟩
        · obtain ⟨hfp, hhp, hm, hpa_eq, hpb_eq, _,
            ⟨_, _, _, ⟨_, _, hLa, _, _, _⟩, ⟨_, _, hLb, _, _, _⟩⟩⟩ := hc
          refine ⟨by simp [execs_queries],
            by simp +decide only [eqOpen, execs_cons, execs_nil, exec, set_mem, hm],
            by simp +decide only [eqOpen, execs_cons, execs_nil, exec, set_regs,
              Function.update_apply, ite_true, ite_false, hfp],
            by simp +decide only [eqOpen, execs_cons, execs_nil, exec, set_regs,
              Function.update_apply, ite_true, ite_false, hhp],
            by simp +decide only [eqOpen, execs_cons, execs_nil, exec, set_regs,
              Function.update_apply, ite_true, ite_false],
            by simp +decide only [eqOpen, execs_cons, execs_nil, exec, set_regs,
              Function.update_apply, ite_true, ite_false],
            by simp +decide only [eqOpen, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
              Function.update_apply, ite_true, ite_false, hfp],
            ?_, ?_, ?_, ?_⟩
          · simp +decide only [eqOpen, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
              set_mem, Function.update_apply, ite_true, ite_false, hm, hfp, hfpd1, hpa_eq]
          · simp +decide only [eqOpen, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
              set_mem, Function.update_apply, ite_true, ite_false, hm, hfp, hfpd1, hpb_eq]
          · simp +decide only [eqOpen, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
              set_mem, Function.update_apply, ite_true, ite_false, hm, hfp, hfpd1, hLa]
            rfl
          · simp +decide only [eqOpen, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
              set_mem, Function.update_apply, ite_true, ite_false, hm, hfp, hfpd1, hLb]
            rfl
      have hFull := det_seq hOpen2 hIteDet (fun _ _ _ hq => hq.2)
      refine ⟨_, hFull.mono' (fun _ h => h) (fun c _ hc hq _ => ?_) (by omega)⟩
      obtain ⟨hfp, hhp, hm, rfl, rfl, ⟨hdst_hb, _, hhb_hp, _⟩,
        ⟨_, _, _, ⟨_, _, _, _, _, hunpA⟩, ⟨_, _, _, _, _, hunpB⟩⟩⟩ := hc
      obtain ⟨⟨hq1, _⟩, ⟨⟨hq2, _⟩, hq3, _⟩, hq4, hfp', hhp', hm'⟩ := hq
      refine ⟨hq4.trans (hq3.trans (hq2.trans hq1)), ?_⟩
      refine ⟨by rw [hfp', hfp], by rw [hhp', hhp], by rw [hhp', hhp]; omega, ?_, ?_⟩
      · intro addr _ hne
        rw [hm', hm]
        rw [hfp] at hne
        exact Function.update_of_ne hne _ m0
      · dsimp only [Interface.Repr]
        rw [hm', hfp, Function.update_self]
        congr 1
        have hunpA' : unpackWords w m0 (m0 (m0 (fp + (dst + 1))) + 1) L₁ = enc b₁ hb₁ := hunpA
        have hunpB' : unpackWords w m0 (m0 (m0 (fp + (dst + 1)) + 1) + 1) L₂ = enc b₂ hb₂ := hunpB
        have hunp_eq : (enc b₁ hb₁ = enc b₂ hb₂) ↔
            unpackWords w m0 (m0 (m0 (fp + (dst + 1))) + 1) L₁ =
              unpackWords w m0 (m0 (m0 (fp + (dst + 1)) + 1) + 1) L₁ := by
          conv_lhs => rw [← hunpA', ← hunpB', ← hLenEq]
        simp only [hunp_eq, unpackWords_eq_iff hw1, decide_eq_true_eq]
    · -- Contradiction: `Pre` implies `hValid`!
      refine ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) oF 48 tF id
        (fun _ _ => False)).mono'
        (fun c hc => hValid ?_) (fun _ _ _ h => h.elim) le_rfl⟩
      obtain ⟨_, _, _, rfl, rfl, ⟨hdst_hb, _, hhb_hp, hfit_tF⟩,
        ⟨_, _, _, ⟨_, hfitL, _, _, hpa_hp, _⟩, ⟨_, _, _, _, hpb_hp, _⟩⟩⟩ := hc
      have hfitHp : Fits w hp := fits_mono hfit_tF (by omega)
      have h2hp : 2 ≤ hp := by omega
      have hw1 : 1 ≤ w := by
        rcases w with _ | w'
        · unfold Fits at hfitHp; omega
        · omega
      have hpb_hp' : m0 (m0 (fp + (dst + 1)) + 1) + 1 + wordsFor w L₂ ≤ hp := hpb_hp
      exact ⟨hw1, hfitHp, hfitL, hpa_hp, by rwa [← hLenEq] at hpb_hp'⟩
  · -- CASE 2: `L₁ ≠ L₂` (short-circuits via `eqElse` in 14 steps!)
    have htF : tF = 14 := by simp [tF, blobEqExtra, hLenEq]
    let PreMid2 (c : RAMCfg numRegs) : Prop :=
      c.data.mem = m0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
      c.data.regs rZero = 0 ∧ c.data.regs rDst = fp + dst ∧
      c.data.regs rLa = L₁ ∧ c.data.regs rLb = L₂
    have hElseDet : DetB (spec := spec) w M p (oF + 12) 1 PreMid2 (execs eqElse)
        (fun c c' => c'.queries = c.queries ∧ c'.data.regs regFp = fp ∧
          c'.data.regs regHp = hp ∧ c'.data.mem = Function.update m0 (fp + dst) 0) 1 :=
      (det_straight (spec := spec) (w := w) (M := M) (p := p)
        eqElse (oF + 12) hElse).mono'
        (fun _ _ => by simp [eqElse, SafeAll, Safe])
        (fun c _ hc _ => by
          obtain ⟨hm, hfp, hhp, hz, hdst, _, _⟩ := hc
          exact ⟨by simp [execs_queries],
            by simp [eqElse, exec, hfp],
            by simp [eqElse, exec, hhp],
            by simp [eqElse, exec, hm, hdst, hz]⟩)
        le_rfl
    have hIteDet := det_ite_false (spec := spec) (w := w) (M := M) (p := p)
      (o := oF + 11) (le := 1) (lt := 34) (Pre := PreMid2) (.eq rLa rLb) hbr hj hElseDet
      (fun c _ hc => by simp [condHolds, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2, hLenEq])
      (fun c _ hc => by simpa [PreMid2, goto] using hc)
    have hOpen2 : DetB (spec := spec) w M p oF 11
        (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧
          pa = m0 (m0 (fp + (dst + 1))) ∧ pb = m0 (m0 (fp + (dst + 1)) + 1) ∧
          (fp + dst + room ≤ hb_base ∧ 0 < hb_base ∧ hb_base ≤ hp ∧ Fits w (hp + tF)) ∧
          Repr w enc hb_base hp m0 (.prod (.base b₁) (.base b₂)) (hb₁, hb₂)
            (m0 (fp + (dst + 1))))
        (execs (eqOpen dst))
        (fun c c' => c'.queries = c.queries ∧ PreMid2 c') 11 := by
      refine hOpenDet.mono' (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
      · obtain ⟨hfp, hhp, hm, rfl, rfl, ⟨hdst_hb, _, hhb_hp, hfit_tF⟩,
          ⟨_, _, hp_pair, _, _⟩⟩ := hc
        have hfitHp : Fits w hp := fits_mono hfit_tF (by omega)
        have hw1 : 1 ≤ w := by
          rcases w with _ | w'
          · unfold Fits at hfitHp; omega
          · omega
        have h1lt : Fits w 1 := lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
          (Nat.pow_le_pow_right (by omega) hw1)
        have h0lt : Fits w 0 := Nat.two_pow_pos w
        have hdst_fit : Fits w dst := fits_mono hfitHp (by omega)
        have hfpdst_fit : Fits w (fp + dst) := fits_mono hfitHp (by omega)
        have hfpdst1_fit : Fits w (fp + dst + 1) := fits_mono hfitHp (by omega)
        have hp1_fit : Fits w (m0 (fp + (dst + 1)) + 1) := fits_mono hfitHp (by omega)
        simp +decide only [eqOpen, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
          set_regs, set_mem, Function.update_apply, ite_true, ite_false, hfp, hm, hfpd1,
          true_and, and_true]
        exact ⟨h1lt, h0lt, hdst_fit, hfpdst_fit, hfpdst1_fit, hp1_fit⟩
      · obtain ⟨hfp, hhp, hm, _, _, _,
          ⟨_, _, _, ⟨_, _, hLa, _, _, _⟩, ⟨_, _, hLb, _, _, _⟩⟩⟩ := hc
        refine ⟨by simp [execs_queries],
          by simp +decide only [eqOpen, execs_cons, execs_nil, exec, set_mem, hm],
          by simp +decide only [eqOpen, execs_cons, execs_nil, exec, set_regs,
            Function.update_apply, ite_true, ite_false, hfp],
          by simp +decide only [eqOpen, execs_cons, execs_nil, exec, set_regs,
            Function.update_apply, ite_true, ite_false, hhp],
          by simp +decide only [eqOpen, execs_cons, execs_nil, exec, set_regs,
            Function.update_apply, ite_true, ite_false],
          by simp +decide only [eqOpen, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
            Function.update_apply, ite_true, ite_false, hfp],
          ?_, ?_⟩
        · simp +decide only [eqOpen, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
            set_mem, Function.update_apply, ite_true, ite_false, hm, hfp, hfpd1, hLa]
          rfl
        · simp +decide only [eqOpen, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
            set_mem, Function.update_apply, ite_true, ite_false, hm, hfp, hfpd1, hLb]
          rfl
    have hFull := det_seq hOpen2 hIteDet (fun _ _ _ hq => hq.2)
    refine ⟨_, hFull.mono' (fun _ h => h) (fun c _ hc hq _ => ?_) (by omega)⟩
    obtain ⟨hfp, hhp, hm, _, _, _, _⟩ := hc
    obtain ⟨⟨hq1, _⟩, hq2, hfp', hhp', hm'⟩ := hq
    have hneq_enc : enc b₁ hb₁ ≠ enc b₂ hb₂ := fun he => hLenEq (congrArg List.length he)
    refine ⟨hq2.trans hq1, ?_⟩
    refine ⟨hfp'.trans hfp.symm, ?_, ?_, ?_, ?_⟩
    · change c.data.regs regHp ≤ (execs eqElse (goto (execs (eqOpen dst) c) (oF + 11 + 1))).data.regs regHp
      rw [hhp', hhp]
    · change (execs eqElse (goto (execs (eqOpen dst) c) (oF + 11 + 1))).data.regs regHp ≤ c.data.regs regHp + tF
      rw [hhp', hhp]; omega
    · intro addr _ hne
      change (execs eqElse (goto (execs (eqOpen dst) c) (oF + 11 + 1))).data.mem addr = c.data.mem addr
      rw [hm', hm]
      rw [hfp] at hne
      exact Function.update_of_ne hne 0 m0
    · change Interface.Repr w enc hb_base
        ((execs eqElse (goto (execs (eqOpen dst) c) (oF + 11 + 1))).data.regs regHp)
        (execs eqElse (goto (execs (eqOpen dst) c) (oF + 11 + 1))).data.mem
        Ty.bool (decide (enc b₁ hb₁ = enc b₂ hb₂))
        ((execs eqElse (goto (execs (eqOpen dst) c) (oF + 11 + 1))).data.mem (c.data.regs regFp + dst))
      dsimp only [Interface.Repr]
      rw [hm', hfp, Function.update_self]
      simp [hneq_enc]

end LoopAndFinisher

/-- Cast `ta.denote → S.den b₁ × S.den b₂` along `ta = .prod (.base b₁) (.base b₂)`. -/
@[expose] def castDomProd {S : Sig} {ta : Ty S} {b₁ b₂ : S.Base}
    (h : ta = .prod (.base b₁) (.base b₂)) (v : ta.denote) : S.den b₁ × S.den b₂ := by
  cases h; exact v

/-- Build `ta.denote` from `(x, y)` along `ta = .prod (.base b₁) (.base b₂)`. -/
@[expose] def uncastDomProd {S : Sig} {ta : Ty S} {b₁ b₂ : S.Base}
    (h : ta = .prod (.base b₁) (.base b₂)) (xy : S.den b₁ × S.den b₂) : ta.denote := by
  cases h; exact xy

/-- Cast `tc.denote → Bool` along `tc = .bool`. -/
@[expose] def castCodBool {S : Sig} {tc : Ty S} (h : tc = .bool) (v : tc.denote) : Bool := by
  cases h; exact v

/-- Specification witness that an operation `o : O.Op` tests equality of two `enc`-encoded blobs. -/
structure BlobEqSpec {S : Sig} (enc : (b : S.Base) → S.den b → List Bool)
    {O : Ops S} (o : O.Op) where
  b₁ : S.Base
  b₂ : S.Base
  hdom : O.dom o = .prod (.base b₁) (.base b₂)
  hcod : O.cod o = .bool
  eval_eq : ∀ (x : S.den b₁) (y : S.den b₂),
    castCodBool hcod (O.eval o (uncastDomProd hdom (x, y))) = decide (enc b₁ x = enc b₂ y)

/-- Extra time `opX` for a `BlobEqSpec`-backed operation on operand `v`. -/
@[expose] def BlobEqSpec.extra {S : Sig} {enc : (b : S.Base) → S.den b → List Bool} {O : Ops S}
    {o : O.Op} (sp : BlobEqSpec enc o) (w : Nat) (v : (O.dom o).denote) : Nat :=
  let xy := castDomProd sp.hdom v
  blobEqExtra w (enc sp.b₁ xy.1).length (enc sp.b₂ xy.2).length

private theorem uncast_cast_dom {S : Sig} {ta : Ty S} {b₁ b₂ : S.Base}
    (h : ta = .prod (.base b₁) (.base b₂)) (v : ta.denote) :
    uncastDomProd h (castDomProd h v) = v := by
  cases h; rfl

private theorem repr_cast_dom {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp : Nat} {mem : Nat → Nat} {ta : Ty S} {b₁ b₂ : S.Base}
    (h : ta = .prod (.base b₁) (.base b₂)) (v : ta.denote) (x : Nat) :
    Repr w enc hb hp mem ta v x ↔
      Repr w enc hb hp mem (.prod (.base b₁) (.base b₂)) (castDomProd h v) x := by
  cases h; rfl

private theorem finPost_cast_cod {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb dst k : Nat} {tc : Ty S} (h : tc = .bool) (v : tc.denote) (b : Bool)
    (hv : castCodBool h v = b) (c c' : RAMCfg numRegs) :
    FinPost w enc .bool hb dst k b c c' → FinPost w enc tc hb dst k v c c' := by
  cases h
  change v = b at hv
  subst hv
  exact id

/-- **`GenOK` for `codeBlobEq`:** holds for **every** word width `w` and **every** multiplier `B`
(`0 ≤ B`, since `BlobEqSpec.extra` covers the full 14 / `35 + 13 * (L / w)` finisher time). -/
theorem gen_blobEq {S : Sig} {O : Ops S} {w B : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {Γ : List (Ty S)}
    (o : O.Op) (sp : BlobEqSpec enc o) (a : Expr O Γ (O.dom o))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M enc B ga la ra Xa a) :
    GenOK w M enc B (codeBlobEq w ga la) (la + 48) (opReq ra)
      (fun ρ => Xa ρ + sp.extra w (a.eval ρ)) (Expr.op o a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by
      simp only [codeBlobEq, codeUn, List.length_append, hlA, blobEqFin_length],
    fun ρ => tA ρ + sp.extra w (a.eval ρ),
    fun ρ => by
      have hA' := hbA ρ
      simp only [Expr.cost, Nat.mul_add]
      omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom
  simp only [codeBlobEq, codeUn] at hblk
  have hblkA : BlockAt p oP (ga offs (dst + 1) oP) := hblk.left
  have hlenA : (ga offs (dst + 1) oP).length = la := hlA offs (dst + 1) oP
  have hblkF : BlockAt p (oP + la) (blobEqFin w dst (oP + la)) := hlenA ▸ hblk.right
  have hAok := okA p offs (dst + 1) (room - 1) oP (by omega) hblkA
  refine ExprOK.unaryDet (Expr.op o a) a offs dst room oP la 48
    tA (fun ρ => sp.extra w (a.eval ρ))
    (by omega) hAok (fun _ h => h.1) (fun ρ hb_base {ι} {spec} _ _ => ?_)
  let xy : S.den sp.b₁ × S.den sp.b₂ := castDomProd sp.hdom (a.eval ρ)
  have hdet := blobEqFin_det (spec := spec) (w := w) (M := M) (p := p) (enc := enc)
    xy.1 xy.2 hb_base dst room (oP + la) (by omega) hblkF
  obtain ⟨g, hg⟩ := hdet
  refine ⟨g, hg.mono' (fun c ⟨hFP, _, hR⟩ => ?_) (fun c _ _ ⟨hq, hfin⟩ => ⟨hq, ?_⟩) le_rfl⟩
  · obtain ⟨_, _, hb0, hw, hbh, hfit, _⟩ := hFP
    exact ⟨⟨hw, hb0, hbh, hfit⟩, (repr_cast_dom sp.hdom (a.eval ρ) _).mp hR⟩
  · refine finPost_cast_cod sp.hcod ((Expr.op o a).eval ρ) (decide (enc sp.b₁ xy.1 = enc sp.b₂ xy.2))
      ?_ c (g c) hfin
    have hev : uncastDomProd sp.hdom xy = a.eval ρ := uncast_cast_dom sp.hdom (a.eval ρ)
    simpa [Expr.eval, hev] using sp.eval_eq xy.1 xy.2

/-- `SmallP N (blobEqFin w dst oF)` whenever `1 ≤ N`, `w ≤ N`, `dst ≤ N`, and `oF + 48 ≤ N`. -/
theorem sp_blobEqFin {N w dst oF : Nat} (h1 : 1 ≤ N) (hw : w ≤ N) (hd : dst ≤ N)
    (ho : oF + 48 ≤ N) : SmallP N (blobEqFin w dst oF) := by
  simp only [blobEqFin, eqOpen, eqElse, eqThen, sameSetup, wordLoop, wordBody, remStore,
    List.cons_append, List.nil_append, SmallP, SmallF, true_and, and_true]
  omega

/-- `FinW N` for `blobEqFin` (**zero** wide-field bits!). -/
theorem finW_blobEq {N w : Nat} (hN : 15 ≤ N) (hw : w ≤ N) :
    FinW N (fun _ dst oF => blobEqFin w dst oF) 48 2 0 := by
  intro _ dst oF hd ho
  exact ⟨blobEqFin_length w dst oF,
    (wideSum_of_smallP hN (sp_blobEqFin (by omega) hw (by omega) ho)).le⟩

/-- `GenW N` for `codeBlobEq` (**zero** wide-field bits added to child `La`). -/
theorem genW_blobEq {N w : Nat} (hN : 15 ≤ N) (hw : w ≤ N)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeBlobEq w ga la) (la + 48) (opReq ra) La :=
  genW_un hA (finW_blobEq hN hw) (by omega)

end Template

/-! ## 3. Byte-length bounds -/

section BytesEq

theorem encode_listUInt8_length (x : List UInt8) :
    (BitCodec.encode x).length = 9 * x.length + 1 := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    change (true :: (BitCodec.encode a ++ BitCodec.encode xs)).length = _
    simp only [List.length_cons, List.length_append, ih]
    have : (BitCodec.encode a).length = 8 := by
      simp [BitCodec.encode]
    omega

theorem encode_listBitVec8_length (x : List (BitVec 8)) :
    (BitCodec.encode x).length = 9 * x.length + 1 := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
      change (true :: (BitCodec.encode a ++ BitCodec.encode xs)).length = _
      simp only [List.length_cons, List.length_append, ih]
      have : (BitCodec.encode a).length = 8 := by simp [BitCodec.encode]
      omega

theorem encode_eq_iff_of_lawful {α : Type} [BitCodec α] (hL : LawfulBitCodec α) (x y : α) :
    BitCodec.encode x = BitCodec.encode y ↔ x = y := by
  constructor
  · intro he
    have h1 := hL x []
    have h2 := hL y []
    rw [List.append_nil] at h1 h2
    rw [he, h2] at h1
    exact Prod.mk.inj (Option.some.inj h1) |>.1.symm
  · rintro rfl; rfl

theorem beq_eq_decide_encode {α : Type} [BEq α] [LawfulBEq α] [BitCodec α]
    (hL : LawfulBitCodec α) (x y : α) :
    (x == y) = decide (BitCodec.encode x = BitCodec.encode y) := by
  by_cases h : x = y
  · subst h; simp
  · have hne : BitCodec.encode x ≠ BitCodec.encode y :=
      fun he => h ((encode_eq_iff_of_lawful hL x y).mp he)
    simp [h, hne]

/-- Key scaling bound: `(9 * m + 1) / w ≤ 9 * (m / w) + 8` unconditionally for all `w, m : Nat`. -/
theorem nine_mul_add_one_div_le (w m : Nat) : (9 * m + 1) / w ≤ 9 * (m / w) + 8 := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  · refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hw).mpr ?_)
    have hdm := Nat.div_add_mod m w
    have hrm := Nat.mod_lt m hw
    have hmul : (9 * (m / w) + 8).succ * w = 9 * (w * (m / w)) + 9 * w := by
      change (9 * (m / w) + 8 + 1) * w = _
      ring
    rw [hmul]
    omega

/-- **Core min-length byte-slice extra-time bound (`c = 139`):** for any two `9 * n + 1`-bit
byte-list encodings (`List UInt8` or `List (BitVec 8)`), `blobEqExtra` is at most
`139 * (min n₁ n₂ / w + 1)` for every `w : Nat`. -/
theorem blobEqExtra_nine_len_le (w n₁ n₂ : Nat) :
    blobEqExtra w (9 * n₁ + 1) (9 * n₂ + 1) ≤ 139 * (min n₁ n₂ / w + 1) := by
  have h1 := blobEqExtra_le_min w (9 * n₁ + 1) (9 * n₂ + 1)
  have hmin : min (9 * n₁ + 1) (9 * n₂ + 1) = 9 * min n₁ n₂ + 1 := by
    by_cases h : n₁ ≤ n₂
    · rw [Nat.min_eq_left h, Nat.min_eq_left (by omega)]
    · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
  rw [hmin] at h1
  have h2 := nine_mul_add_one_div_le w (min n₁ n₂)
  omega

/-- **`List UInt8` (`pbytesEq`) extra-time bound:** `≤ 139 * (min a.length b.length / w + 1)`. -/
theorem blobEqExtra_pbytes_le (w : Nat) (a b : List UInt8) :
    blobEqExtra w (BitCodec.encode a).length (BitCodec.encode b).length ≤
      139 * (min a.length b.length / w + 1) := by
  rw [encode_listUInt8_length, encode_listUInt8_length]
  exact blobEqExtra_nine_len_le w a.length b.length

/-- **`List (BitVec 8)` (`bytesEq`) extra-time bound:** `≤ 139 * (min a.length b.length / w + 1)`. -/
theorem blobEqExtra_bytes_le (w : Nat) (a b : List (BitVec 8)) :
    blobEqExtra w (BitCodec.encode a).length (BitCodec.encode b).length ≤
      139 * (min a.length b.length / w + 1) := by
  rw [encode_listBitVec8_length, encode_listBitVec8_length]
  exact blobEqExtra_nine_len_le w a.length b.length

/-- Length-mismatch O(1) short-circuit (`14` steps) on `List UInt8`. -/
theorem blobEqExtra_pbytes_of_len_ne (w : Nat) {a b : List UInt8} (h : a.length ≠ b.length) :
    blobEqExtra w (BitCodec.encode a).length (BitCodec.encode b).length = 14 := by
  rw [encode_listUInt8_length, encode_listUInt8_length]
  exact blobEqExtra_of_ne (by omega)

/-- Length-mismatch O(1) short-circuit (`14` steps) on `List (BitVec 8)`. -/
theorem blobEqExtra_bytes_of_len_ne (w : Nat) {a b : List (BitVec 8)} (h : a.length ≠ b.length) :
    blobEqExtra w (BitCodec.encode a).length (BitCodec.encode b).length = 14 := by
  rw [encode_listBitVec8_length, encode_listBitVec8_length]
  exact blobEqExtra_of_ne (by omega)

end BytesEq

/-! ## 4. `ExtCode`-level override `withBlobEqE` and `ExtOK` transfer -/

section ExtOverride

variable {S : Sig} {O : Ops S}

/-- Override the designated blob-equality ops of `E : ExtCode O` with the length-first in-RAM
`codeBlobEq` generator; every other op and every bounded-loop field is `E`'s. -/
@[expose] def withBlobEqE (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (E : ExtCode O)
    (spec? : (o : O.Op) → Option (BlobEqSpec enc o)) : ExtCode O :=
  { E with
    op := fun o ga la => match spec? o with
      | some _ => codeBlobEq w ga la
      | none => E.op o ga la
    opLen := fun o la => match spec? o with
      | some _ => la + 48
      | none => E.opLen o la
    opReq := fun o ra => match spec? o with
      | some _ => opReq ra
      | none => E.opReq o ra
    opX := fun o v => match spec? o with
      | some sp => sp.extra w v
      | none => E.opX o v }

@[simp] theorem withBlobEqE_opX_some (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (E : ExtCode O) (spec? : (o : O.Op) → Option (BlobEqSpec enc o)) {o : O.Op}
    {sp : BlobEqSpec enc o} (h : spec? o = some sp) (v : (O.dom o).denote) :
    (withBlobEqE w enc E spec?).opX o v = sp.extra w v := by
  simp [withBlobEqE, h]

@[simp] theorem withBlobEqE_opX_none (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (E : ExtCode O) (spec? : (o : O.Op) → Option (BlobEqSpec enc o)) {o : O.Op}
    (h : spec? o = none) (v : (O.dom o).denote) :
    (withBlobEqE w enc E spec?).opX o v = E.opX o v := by
  simp [withBlobEqE, h]

/-- **`ExtOK` is preserved by `withBlobEqE`** (any `w`, `M`, `B`). -/
theorem extOK_withBlobEqE {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    (E : ExtCode O) (spec? : (o : O.Op) → Option (BlobEqSpec enc o)) (hE : ExtOK w M enc B E) :
    ExtOK w M enc B (withBlobEqE w enc E spec?) where
  findB_ok := hE.findB_ok
  anyB_ok := hE.anyB_ok
  mapB_ok := hE.mapB_ok
  foldrB_ok := hE.foldrB_ok
  op_ok o a ga la ra Xa hA := by
    dsimp only [withBlobEqE]
    cases h : spec? o with
    | some sp => exact gen_blobEq o sp a ga la ra Xa hA
    | none => exact hE.op_ok o a ga la ra Xa hA

end ExtOverride

/-! ## 5. `atomicPureOps` blob-equality table -/

/-- `BlobEqSpec` table for `AtomicPureOp` (`pbytesEq m n` and `bytesEq m n` on `atomicSig ℓ Pt`). -/
@[expose] def atomicPureBlobEq? (ℓ : Nat) (Pt : Type) [BitCodec Pt] :
    (o : AtomicPureOp) → Option (BlobEqSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) o)
  | .pbytesEq m n => some
      { b₁ := .pbytes m
        b₂ := .pbytes n
        hdom := rfl
        hcod := rfl
        eval_eq := fun x y =>
          beq_eq_decide_encode (lawfulBitCodec_list lawfulBitCodec_uint8) x y }
  | .bytesEq m n => some
      { b₁ := .bytes m
        b₂ := .bytes n
        hdom := rfl
        hcod := rfl
        eval_eq := fun x y => beq_eq_decide_encode lawfulBitCodec_bytes x y }
  | _ => none


end Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
