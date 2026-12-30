/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.BitCodec
public import Computational.Specifications.MainSecurity.OracleWordRAM
public import Computational.Proofs.WordRAMVM.ISA -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.Stmt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Syntax -- proof-setup: allow-public-import

/-!
# Generic Functional Wire Codec Semantics, Bit-Buffer Bridge, and Pure Step-Safety Kernel (`FunVM.WireCodec`)

Provides:
* Pure functional semantics of `WireSchema` (`wfVal`, `encode`, `decode`, `decodeW`), exact
  bit-for-bit agreement with every canonical `MainSecurity.BitCodec` instance, prefix round-trip
  (`decode_encode`, `decodeW_encode`), word-width equivalence (`decodeW_eq_iff`), bit-length bounds,
  and VM loop-model equivalences (`decNatLoop`, `scanBytesLen`, `decode_fixedBytes_eq_ofFn`).
* Little-endian `w`-bit word-buffer algebra (`memBit`, `BufFits`, `BufZeroTail`, `BufSliceEq`,
  `memBit_write_bit`) bridging `WordRAMVM` memory to `MainSecurity.packBits` / `unpackWords`.
* Pure step-safety kernel (`PureInstrSafe`, `StmtFitsW`, `pureStep`, `PureStepsSafe`, `SafeOracle`,
  `ExecAt`, `SafePureTriple`, `SafePureFnSpec`, `PresOutside2`, and direct-style `exec_*`
  combinators) projecting cleanly to fuel-free `VMRunSafe`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.WireCodec

open OracleComp OracleSpec
open MainSecurity
  (BitCodec LawfulBitCodec Fits RAMBinOp natToBits bitsToNat wordsFor packBitsAux packBits
    wordBits unpackWords writeWords)
open Computational.Proofs.WordRAMVM.ISA
  (VMInstr VMFunc VMProg VMState VMResult fetchInstr vmCallEnter vmStep vmRun vmRun_succ
    instrFitsW)
open Computational.Proofs.WordRAMVM.Stmt
  (Stmt stmtCodeLen compileStmt compileFunc CodeAt CodeAt_compileFunc_body CodeAt_compileFunc_ret
    CodeAt_seq_left CodeAt_seq_right CodeAt_iteEq_branch CodeAt_iteEq_jmp CodeAt_iteLt_branch
    CodeAt_iteLt_jmp CodeAt_whileLt_branch CodeAt_whileLt_exitJmp CodeAt_whileLt_backJmp
    CodeAt_whileNeq_branch CodeAt_whileNeq_backJmp)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FVal WireSchema)

/-! ## 1. Bit-Arithmetic, Loop-Model, and Primitive `BitCodec` Lemmas -/

theorem natToBits_length_le_of_lt_pow {n k : Nat} (h : n < 2 ^ k) : (natToBits n).length ≤ k := by
  induction k generalizing n with
  | zero =>
      have h0 : n = 0 := by omega
      subst h0; simp [natToBits]
  | succ k ih =>
      cases n with
      | zero => simp [natToBits]
      | succ m =>
          have hdiv : (m + 1) / 2 < 2 ^ k := by
            have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
            omega
          simpa [natToBits] using Nat.succ_le_succ (ih hdiv)

theorem bitsToNat_lt_pow (bs : List Bool) : bitsToNat bs < 2 ^ bs.length := by
  induction bs with | nil => simp [bitsToNat] | cons b bs ih => simp only [bitsToNat, List.length_cons, Nat.pow_succ]; cases b <;> simp <;> omega

theorem testBit_bitsToNat (bs : List Bool) (i : Nat) : (bitsToNat bs).testBit i = bs.getD i false := by
  induction bs generalizing i with
  | nil => simp [bitsToNat]
  | cons b bs ih => cases i with
      | zero => simp only [bitsToNat, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, Nat.testBit_zero]; cases b <;> simp
      | succ i =>
          have hdiv : ((if b then 1 else 0) + 2 * bitsToNat bs) / 2 = bitsToNat bs := by cases b <;> simp; omega
          rw [bitsToNat, Nat.testBit_succ, hdiv, ih]; simp [List.getD_eq_getElem?_getD]

theorem bitsToNat_natToBits (n : Nat) : bitsToNat (natToBits n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih => cases n with
      | zero => simp [natToBits, bitsToNat]
      | succ m => unfold natToBits bitsToNat; rw [ih ((m + 1) / 2) (by omega)]; by_cases hmod : (m + 1) % 2 = 1 <;> (simp [hmod]; omega)

theorem bitsToNat_ofFn_testBit {n k : Nat} (h : n < 2 ^ k) :
    bitsToNat (List.ofFn fun i : Fin k => n.testBit i.val) = n := by
  apply Nat.eq_of_testBit_eq; intro i; rw [testBit_bitsToNat]
  by_cases hi : i < k
  · simp [List.getD_eq_getElem?_getD, hi]
  · have hnone : (List.ofFn fun j : Fin k => n.testBit j.val)[i]? = none := List.getElem?_eq_none (by rw [List.length_ofFn]; omega)
    rw [List.getD_eq_getElem?_getD, hnone, Option.getD_none]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))).symm

theorem shiftLeft_bit_lt_two_pow {w v k : Nat} (hv : v ≤ 1) (hk : k < w) : (v <<< k) < 2 ^ w := by
  rw [Nat.shiftLeft_eq]; have := Nat.mul_le_mul_right (2 ^ k) hv; have := Nat.pow_lt_pow_right (by omega : 1 < 2) hk; omega

theorem or_lt_two_pow {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) : (a ||| b) < 2 ^ w := by
  apply Nat.lt_pow_two_of_testBit; intro i hi
  rw [Nat.testBit_or, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hi)),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hi))]; rfl

theorem testBit_shiftLeft_bit (v k i : Nat) (hv : v ≤ 1) :
    (v <<< k).testBit i = (decide (i = k) && decide (v = 1)) := by
  rw [Nat.testBit_shiftLeft]; by_cases hik : k ≤ i
  · simp only [hik, decide_true, Bool.true_and]; by_cases heq : i = k
    · subst heq; rw [Nat.sub_self]; rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> simp
    · have hlt : v < 2 ^ (i - k) := Nat.lt_of_le_of_lt hv (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [heq, Nat.testBit_lt_two_pow hlt]
  · have hne : ¬ (i = k) := by omega
    simp [hik, hne]

theorem bitsToNat_or_shift {bs : List Bool} {i : Nat} (hi : i < bs.length) :
    bitsToNat (bs.take i) ||| ((if bs[i] then 1 else 0) <<< i) = bitsToNat (bs.take (i + 1)) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_or, testBit_bitsToNat, testBit_bitsToNat, testBit_shiftLeft_bit _ _ _ (by split_ifs <;> omega)]
  by_cases hlt : j < i
  · have hne : ¬ (j = i) := by omega
    simp [hne, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt, List.getElem?_take_of_lt (by omega : j < i + 1)]
  · by_cases heq : j = i
    · subst heq; have hNone : (bs.take j)[j]? = none := List.getElem?_eq_none (by simp)
      simp only [List.getD_eq_getElem?_getD, hNone, Option.getD_none, Bool.false_or, decide_true, Bool.true_and,
        List.getElem?_take_of_lt (by omega : j < j + 1), List.getElem?_eq_getElem hi, Option.getD_some]; cases bs[j] <;> rfl
    · have h1 : (bs.take i).length ≤ j := by simp; omega
      have h2 : (bs.take (i + 1)).length ≤ j := by simp; omega
      simp [heq, List.getD_eq_getElem?_getD, List.getElem?_eq_none h1, List.getElem?_eq_none h2]

private theorem testBit_add_two_pow {acc k : Nat} (hAcc : acc < 2 ^ k) (i : Nat) :
    (acc + 2 ^ k).testBit i = (acc.testBit i || decide (i = k)) := by
  induction k generalizing acc i with
  | zero =>
      simp only [Nat.pow_zero] at hAcc
      have h0 : acc = 0 := by omega
      subst h0; cases i with | zero => rfl | succ i => simp [Nat.testBit_succ]
  | succ k ih =>
      have h2p : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      cases i with
      | zero =>
          have hne : ¬ (0 = k + 1) := by omega
          simp only [Nat.testBit_zero, hne, decide_false, Bool.or_false]
          rw [show (acc + 2 ^ (k + 1)) % 2 = acc % 2 by rw [h2p]; omega]
      | succ i => rw [Nat.testBit_succ, Nat.testBit_succ, show (acc + 2 ^ (k + 1)) / 2 = acc / 2 + 2 ^ k by rw [h2p]; omega, ih (by omega) i]; simp

theorem or_shiftLeft_bit_eq_add {acc k b : Nat} (hAcc : acc < 2 ^ k) (hb : b ≤ 1) :
    acc ||| (b <<< k) = acc + b * 2 ^ k := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · simp
  · apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or, testBit_shiftLeft_bit 1 k i (by omega), Nat.one_mul, testBit_add_two_pow hAcc i]; simp

theorem bitCodec_encode_uint8_eq (b : UInt8) : BitCodec.encode b = List.ofFn (fun i : Fin 8 => b.toNat.testBit i.val) := rfl
theorem bitCodec_encode_uint32_eq (x : UInt32) : BitCodec.encode x = List.ofFn (fun i : Fin 32 => x.toNat.testBit i.val) := rfl

/-- Pure accumulator loop matching the compiled `rtDecNat` VM loop step-for-step. -/
@[expose] def decNatLoop (w acc k : Nat) : List Bool → Option (Nat × List Bool)
  | true :: b :: tail => if k < w then decNatLoop w (acc ||| ((if b then 1 else 0) <<< k)) (k + 1) tail else if b then none else decNatLoop w acc k tail
  | false :: false :: tail => some (acc, tail)
  | _ => none

theorem decNatLoop_eq (w acc k : Nat) (hk : k ≤ w) (hAcc : acc < 2 ^ k) (bs : List Bool) :
    decNatLoop w acc k bs =
      match MainSecurity.instBitCodecNat.decodeFramedBits bs with
      | none => none | some (bits, rest) => let n := acc + 2 ^ k * bitsToNat bits; if n < 2 ^ w then some (n, rest) else none := by
  have hAux : ∀ (fuel : Nat) (bs : List Bool) (acc k : Nat), bs.length ≤ fuel → k ≤ w → acc < 2 ^ k →
      decNatLoop w acc k bs = match MainSecurity.instBitCodecNat.decodeFramedBits bs with
        | none => none | some (bits, rest) => if acc + 2 ^ k * bitsToNat bits < 2 ^ w then some (acc + 2 ^ k * bitsToNat bits, rest) else none := by
    intro fuel; induction fuel with
    | zero => intro bs _ _ hlen _ _; cases bs with | nil => rfl | cons _ _ => simp at hlen
    | succ f ih => intro bs acc k hlen hk hAcc; match bs with
        | [] | [true] | [false] | false :: true :: _ => rfl
        | false :: false :: tail =>
            have hlt : acc < 2 ^ w := Nat.lt_of_lt_of_le hAcc (Nat.pow_le_pow_right (by omega) hk)
            simp [decNatLoop, MainSecurity.instBitCodecNat.decodeFramedBits, bitsToNat, hlt]
        | true :: b :: tail =>
            have hT : tail.length ≤ f := by simp at hlen; omega
            simp only [decNatLoop, MainSecurity.instBitCodecNat.decodeFramedBits]; by_cases hkw : k < w
            · rw [ite_eq_left_iff.mpr (fun h => absurd hkw h)]
              have hb : (if b then 1 else 0) ≤ 1 := by cases b <;> simp
              have hOr := or_shiftLeft_bit_eq_add hAcc hb
              have h2p : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
              have hAcc' : acc ||| ((if b then 1 else 0) <<< k) < 2 ^ (k + 1) := by rw [hOr, h2p]; cases b <;> (simp; omega)
              rw [ih tail _ (k + 1) hT (by omega) hAcc']; cases MainSecurity.instBitCodecNat.decodeFramedBits tail with
              | none => rfl
              | some p =>
                  dsimp only [Option.map_some]
                  have hEq : (acc ||| ((if b then 1 else 0) <<< k)) + 2 ^ (k + 1) * bitsToNat p.1 = acc + 2 ^ k * bitsToNat (b :: p.1) := by
                    rw [hOr, bitsToNat, h2p]; cases b
                    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero, Nat.zero_add]; rw [Nat.mul_comm 2 (2 ^ k), Nat.mul_assoc]
                    · simp only [↓reduceIte, Nat.one_mul]; rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm 2 (2 ^ k), Nat.mul_assoc, Nat.add_assoc]
                  rw [hEq]
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hkw)]
              have hkeq : k = w := by omega
              subst hkeq
              cases b with
              | true =>
                  simp only [↓reduceIte]; cases MainSecurity.instBitCodecNat.decodeFramedBits tail with | none => rfl | some p =>
                    simp only [Option.map_some, bitsToNat, ↓reduceIte]
                    have hge : ¬ (acc + 2 ^ k * (1 + 2 * bitsToNat p.1) < 2 ^ k) := by
                      have := Nat.two_pow_pos k
                      have : 2 ^ k * (1 + 2 * bitsToNat p.1) = 2 ^ k + 2 ^ k * (2 * bitsToNat p.1) := by rw [Nat.mul_add, Nat.mul_one]
                      omega
                    simp [hge]
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]; rw [ih tail acc k hT (Nat.le_refl _) hAcc]
                  cases MainSecurity.instBitCodecNat.decodeFramedBits tail with | none => rfl | some p =>
                    simp only [Option.map_some, bitsToNat, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; have := Nat.two_pow_pos k
                    cases hbn : bitsToNat p.1 with | zero => simp [hAcc] | succ m =>
                      have h1 : ¬ (acc + 2 ^ k * (m + 1) < 2 ^ k) := by
                        have : 2 ^ k * (m + 1) = 2 ^ k * m + 2 ^ k := Nat.mul_succ _ _
                        omega
                      have h2 : ¬ (acc + 2 ^ k * (2 * (m + 1)) < 2 ^ k) := by
                        have hm : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
                        have : 2 ^ k * (2 * (m + 1)) = 2 ^ k * (2 * m + 1) + 2 ^ k := by rw [hm, Nat.mul_succ]
                        omega
                      simp [h1, h2]
  exact hAux bs.length bs acc k (Nat.le_refl _) hk hAcc

/-- `decNatLoop w 0 0 bs` matches `BitCodec.decode (α := Nat) bs` restricted to `Fits w`. -/
theorem decNatLoop_eq_decodeNatW (w : Nat) (bs : List Bool) :
    decNatLoop w 0 0 bs =
      match BitCodec.decode (α := Nat) bs with
      | none => none | some (n, rest) => if n < 2 ^ w then some (n, rest) else none := by
  rw [decNatLoop_eq w 0 0 (Nat.zero_le w) (by simp) bs]
  change (match MainSecurity.instBitCodecNat.decodeFramedBits bs with | none => none | some (bits, rest) => if 0 + 2 ^ 0 * bitsToNat bits < 2 ^ w then some (0 + 2 ^ 0 * bitsToNat bits, rest) else none) =
    match (MainSecurity.instBitCodecNat.decodeFramedBits bs).map (fun p => (bitsToNat p.1, p.2)) with
    | none => none | some (n, rest) => if n < 2 ^ w then some (n, rest) else none
  cases MainSecurity.instBitCodecNat.decodeFramedBits bs <;> simp

theorem bitCodec_decode_nat_encode (n : Nat) (rest : List Bool) :
    BitCodec.decode (α := Nat) (BitCodec.encode n ++ rest) = some (n, rest) := by
  have hAux : ∀ bits : List Bool, MainSecurity.instBitCodecNat.decodeFramedBits
      ((bits.flatMap fun b => [true, b]) ++ [false, false] ++ rest) = some (bits, rest) := by
    intro bits; induction bits with
    | nil => rfl
    | cons b bs ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append, MainSecurity.instBitCodecNat.decodeFramedBits, ih]; rfl
  change Option.map (fun p => (bitsToNat p.1, p.2))
    (MainSecurity.instBitCodecNat.decodeFramedBits (((natToBits n).flatMap fun b => [true, b]) ++ [false, false] ++ rest)) = some (n, rest)
  rw [hAux (natToBits n), Option.map_some, bitsToNat_natToBits]

theorem bitCodec_decode_nat_len_lt {bs rest : List Bool} {n : Nat}
    (h : BitCodec.decode (α := Nat) bs = some (n, rest)) : rest.length + 2 ≤ bs.length := by
  have hAux : ∀ (k : Nat) (bs bits rest : List Bool), bs.length ≤ k →
      MainSecurity.instBitCodecNat.decodeFramedBits bs = some (bits, rest) → rest.length + 2 ≤ bs.length := by
    intro k; induction k with
    | zero => intro bs _ _ hk hF; cases bs with | nil => cases hF | cons _ _ => simp at hk
    | succ k ih =>
        intro bs bits rest hk hF; match bs with
        | true :: b :: tail =>
            simp only [MainSecurity.instBitCodecNat.decodeFramedBits, Option.map_eq_some_iff] at hF
            rcases hF with ⟨⟨a, r⟩, hT, heq⟩; dsimp only at heq; injection heq with _ hr; subst hr
            have := ih tail a r (by simp at hk; omega) hT; simp; omega
        | false :: false :: tail =>
            simp only [MainSecurity.instBitCodecNat.decodeFramedBits, Option.some.injEq, Prod.mk.injEq] at hF
            rcases hF with ⟨_, rfl⟩; simp
        | [] | [true] | [false] | false :: true :: _ => simp [MainSecurity.instBitCodecNat.decodeFramedBits] at hF
  change Option.map (fun p => (bitsToNat p.1, p.2)) (MainSecurity.instBitCodecNat.decodeFramedBits bs) = some (n, rest) at h
  rw [Option.map_eq_some_iff] at h; rcases h with ⟨⟨bits, r⟩, hF, heq⟩
  dsimp only at heq; injection heq with _ hr; subst hr; exact hAux bs.length bs bits r (Nat.le_refl _) hF

theorem bitCodec_decode_uint8_eq (bs : List Bool) :
    BitCodec.decode (α := UInt8) bs = if bs.length < 8 then none else some (UInt8.ofNat (bitsToNat (bs.take 8)), bs.drop 8) := by
  change Option.map (fun p => (UInt8.ofBitVec p.1, p.2)) (if bs.length < 8 then none else some (BitVec.ofNat 8 (bitsToNat (bs.take 8)), bs.drop 8)) = _
  split_ifs <;> rfl

theorem bitCodec_decode_uint32_eq (bs : List Bool) :
    BitCodec.decode (α := UInt32) bs = if bs.length < 32 then none else some (UInt32.ofNat (bitsToNat (bs.take 32)), bs.drop 32) := by
  change Option.map (fun p => (UInt32.ofBitVec p.1, p.2)) (if bs.length < 32 then none else some (BitVec.ofNat 32 (bitsToNat (bs.take 32)), bs.drop 32)) = _
  split_ifs <;> rfl

private theorem take_append_exact {α : Type} {l1 l2 : List α} {k : Nat} (h : l1.length = k) : (l1 ++ l2).take k = l1 := by subst h; simp
private theorem drop_append_exact {α : Type} {l1 l2 : List α} {k : Nat} (h : l1.length = k) : (l1 ++ l2).drop k = l2 := by subst h; simp

theorem bitCodec_decode_uint8_encode (b : UInt8) (rest : List Bool) :
    BitCodec.decode (α := UInt8) (BitCodec.encode b ++ rest) = some (b, rest) := by
  have hLen : (BitCodec.encode b).length = 8 := by simp [bitCodec_encode_uint8_eq]
  rw [bitCodec_decode_uint8_eq, ite_eq_right_iff.mpr (fun h => absurd h (by simp [hLen])),
    take_append_exact hLen, drop_append_exact hLen, bitCodec_encode_uint8_eq, bitsToNat_ofFn_testBit b.toNat_lt]; simp

theorem bitCodec_decode_uint32_encode (x : UInt32) (rest : List Bool) :
    BitCodec.decode (α := UInt32) (BitCodec.encode x ++ rest) = some (x, rest) := by
  have hLen : (BitCodec.encode x).length = 32 := by simp [bitCodec_encode_uint32_eq]
  rw [bitCodec_decode_uint32_eq, ite_eq_right_iff.mpr (fun h => absurd h (by simp [hLen])),
    take_append_exact hLen, drop_append_exact hLen, bitCodec_encode_uint32_eq, bitsToNat_ofFn_testBit x.toNat_lt]; simp

/-- Pure Pass-1 scanner matching `rtDecBytes` length counting. -/
@[expose] def scanBytesLen : Nat → List Bool → Option (Nat × List Bool)
  | 0, _ | _ + 1, [] => none
  | _ + 1, false :: tail => some (0, tail)
  | fuel + 1, true :: tail =>
      if tail.length < 8 then none else (scanBytesLen fuel (tail.drop 8)).map fun (n, rest) => (n + 1, rest)

theorem decodeList_uint8_eq_scanBytesLen (fuel : Nat) (bs : List Bool) :
    MainSecurity.instBitCodecList.decodeList (α := UInt8) fuel bs =
      (scanBytesLen fuel bs).map fun (len, rest) =>
        (List.ofFn (fun i : Fin len => UInt8.ofNat (bitsToNat ((bs.drop (9 * i.val + 1)).take 8))), rest) := by
  induction fuel generalizing bs with
  | zero => rfl
  | succ f ih =>
      match bs with
      | [] | false :: _ => rfl
      | true :: tail =>
          simp only [MainSecurity.instBitCodecList.decodeList, scanBytesLen, bitCodec_decode_uint8_eq]
          split_ifs with hlt
          · rfl
          · dsimp only [bind, Option.bind]; rw [ih (tail.drop 8)]
            cases scanBytesLen f (tail.drop 8) with
            | none => rfl
            | some p =>
                simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
                refine ⟨?_, trivial⟩
                apply List.ext_getElem
                · simp
                · intro i hi1 hi2
                  cases i with
                  | zero => simp
                  | succ i =>
                      simp only [List.getElem_cons_succ, List.getElem_ofFn, List.drop_drop, List.drop_succ_cons]
                      have hIdx : 8 + (9 * i + 1) = 9 * (i + 1) := by omega
                      rw [hIdx]

theorem scanBytesLen_props {fuel : Nat} {bs rest : List Bool} {len : Nat}
    (h : scanBytesLen fuel bs = some (len, rest)) :
    bs.length = 9 * len + 1 + rest.length ∧ (∀ i < len, bs[9 * i]? = some true) ∧ bs[9 * len]? = some false := by
  induction fuel generalizing bs len with
  | zero => simp [scanBytesLen] at h
  | succ f ih =>
      match bs with
      | [] => simp [scanBytesLen] at h
      | false :: tail =>
          simp only [scanBytesLen, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
          exact ⟨by simp; omega, fun _ hi => by omega, rfl⟩
      | true :: tail =>
          simp only [scanBytesLen] at h; split_ifs at h with hlt
          rw [Option.map_eq_some_iff] at h; rcases h with ⟨⟨n, r⟩, hn, heq⟩
          dsimp only at heq; injection heq with hlen hr; subst hlen; subst hr
          obtain ⟨hL, hT, hF⟩ := ih hn
          refine ⟨by simp only [List.length_drop] at hL; simp only [List.length_cons]; omega, ?_, ?_⟩
          · intro i hi; cases i with
            | zero => rfl
            | succ i =>
                have := hT i (by omega); rw [List.getElem?_drop] at this
                have hIdx : 9 * (i + 1) = (8 + 9 * i) + 1 := by omega
                rw [hIdx, List.getElem?_cons_succ]; exact this
          · rw [List.getElem?_drop] at hF
            have hIdx : 9 * (n + 1) = (8 + 9 * n) + 1 := by omega
            rw [hIdx, List.getElem?_cons_succ]; exact hF

theorem bitCodec_encode_bytes_length (xs : List UInt8) : (BitCodec.encode xs).length = 9 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
      change (true :: (BitCodec.encode b ++ BitCodec.encode bs)).length = _
      have hb : (BitCodec.encode b).length = 8 := by simp [bitCodec_encode_uint8_eq]
      simp only [List.length_cons, List.length_append, hb, ih]; omega

theorem bitCodec_encode_fixedBytes_length {len : Nat} (v : List.Vector UInt8 len) :
    (BitCodec.encode v).length = 8 * len := by
  change (v.toList.flatMap BitCodec.encode).length = 8 * len
  have hAll : ∀ l : List UInt8, (l.flatMap BitCodec.encode).length = 8 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons b bs ih =>
        have hb : (BitCodec.encode b).length = 8 := by simp [bitCodec_encode_uint8_eq]
        simp only [List.flatMap_cons, List.length_append, hb, ih, List.length_cons]; omega
  rw [hAll v.toList]; exact congrArg (8 * ·) v.2

theorem bitCodec_decode_bytes_encode (xs : List UInt8) (rest : List Bool) :
    BitCodec.decode (α := List UInt8) (BitCodec.encode xs ++ rest) = some (xs, rest) := by
  have hAux : ∀ (l : List UInt8) (fuel : Nat), (BitCodec.encode l ++ rest).length ≤ fuel →
      MainSecurity.instBitCodecList.decodeList (α := UInt8) fuel (BitCodec.encode l ++ rest) = some (l, rest) := by
    intro l; induction l with
    | nil => intro fuel hf; cases fuel with | zero => simp [BitCodec.encode, MainSecurity.instBitCodecList.encodeList] at hf | succ _ => rfl
    | cons b bs ih =>
        intro fuel hf; cases fuel with
        | zero => simp [BitCodec.encode, MainSecurity.instBitCodecList.encodeList] at hf
        | succ f =>
            change (do let (x, r1) ← BitCodec.decode (α := UInt8) (BitCodec.encode b ++ (BitCodec.encode bs ++ rest))
                       let (ys, r2) ← MainSecurity.instBitCodecList.decodeList (α := UInt8) f r1; some (x :: ys, r2)) = some (b :: bs, rest)
            rw [bitCodec_decode_uint8_encode]; dsimp only [bind, Option.bind]
            have hf' : (BitCodec.encode bs ++ rest).length ≤ f := by
              have hb : (BitCodec.encode b).length = 8 := by simp [bitCodec_encode_uint8_eq]
              change (true :: (BitCodec.encode b ++ BitCodec.encode bs) ++ rest).length ≤ f + 1 at hf
              simp only [List.cons_append, List.length_cons, List.length_append, hb] at hf ⊢; omega
            rw [ih f hf']
  exact hAux xs _ (Nat.le_refl _)

theorem bitCodec_decode_bytes_len {bs rest : List Bool} {xs : List UInt8}
    (h : BitCodec.decode (α := List UInt8) bs = some (xs, rest)) : bs.length = 9 * xs.length + 1 + rest.length := by
  change MainSecurity.instBitCodecList.decodeList (α := UInt8) bs.length bs = some (xs, rest) at h
  rw [decodeList_uint8_eq_scanBytesLen, Option.map_eq_some_iff] at h
  rcases h with ⟨⟨len, r⟩, hs, heq⟩; dsimp only at heq; injection heq with hxs hr; subst hxs; subst hr
  simpa using (scanBytesLen_props hs).1

theorem decode_fixedBytes_eq_ofFn (len : Nat) (bs : List Bool) :
    BitCodec.decode (α := List.Vector UInt8 len) bs =
      if bs.length < 8 * len then none
      else some (⟨List.ofFn (fun i : Fin len => UInt8.ofNat (bitsToNat ((bs.drop (8 * i.val)).take 8))), by simp⟩,
        bs.drop (8 * len)) := by
  induction len generalizing bs with
  | zero => simp [BitCodec.decode, MainSecurity.instBitCodecVector.decodeVector]; rfl
  | succ k ih =>
      change (do let (x, r1) ← BitCodec.decode (α := UInt8) bs
                 let (xs, r2) ← BitCodec.decode (α := List.Vector UInt8 k) r1; some (x ::ᵥ xs, r2)) = _
      rw [bitCodec_decode_uint8_eq]
      by_cases h8 : bs.length < 8
      · simp [h8, (by omega : bs.length < 8 * (k + 1))]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h h8)]; dsimp only [bind, Option.bind]; rw [ih (bs.drop 8)]
        by_cases hlt : bs.length < 8 * (k + 1)
        · have hsub : (bs.drop 8).length < 8 * k := by simp; omega
          simp only [hlt, hsub, ↓reduceIte]
        · have hsub : ¬ (bs.drop 8).length < 8 * k := by simp; omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hlt), ite_eq_right_iff.mpr (fun h => absurd h hsub)]
          dsimp only [bind, Option.bind]
          simp only [List.drop_drop]
          apply congrArg some
          refine Prod.ext (Subtype.ext ?_) (by rw [show 8 + 8 * k = 8 * (k + 1) by omega])
          change UInt8.ofNat (bitsToNat (bs.take 8)) ::
            List.ofFn (fun i : Fin k => UInt8.ofNat (bitsToNat ((bs.drop (8 + 8 * i.val)).take 8))) =
            List.ofFn (fun i : Fin (k + 1) => UInt8.ofNat (bitsToNat ((bs.drop (8 * i.val)).take 8)))
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2; cases i with
            | zero => simp
            | succ i =>
                simp only [List.getElem_cons_succ, List.getElem_ofFn]
                rw [show 8 + 8 * i = 8 * (i + 1) by omega]

theorem bitCodec_decode_fixedBytes_encode {len : Nat} (v : List.Vector UInt8 len) (rest : List Bool) :
    BitCodec.decode (α := List.Vector UInt8 len) (BitCodec.encode v ++ rest) = some (v, rest) := by
  induction len with
  | zero => rcases v with ⟨l, hl⟩; cases l with | nil => rfl | cons _ _ => simp at hl
  | succ k ih =>
      rcases v with ⟨l, hl⟩; cases l with
      | nil => simp at hl
      | cons b bs =>
          let v' : List.Vector UInt8 k := ⟨bs, by simp at hl; exact hl⟩
          change (do let (x, r1) ← BitCodec.decode (α := UInt8) (BitCodec.encode b ++ (BitCodec.encode v' ++ rest))
                     let (xs, r2) ← BitCodec.decode (α := List.Vector UInt8 k) r1; some (x ::ᵥ xs, r2)) = some (⟨b :: bs, hl⟩, rest)
          rw [bitCodec_decode_uint8_encode]; dsimp only [bind, Option.bind]; rw [ih v']; rfl

theorem bitCodec_decode_fixedBytes_len {len : Nat} {bs rest : List Bool} {v : List.Vector UInt8 len}
    (h : BitCodec.decode (α := List.Vector UInt8 len) bs = some (v, rest)) : bs.length = 8 * len + rest.length := by
  rw [decode_fixedBytes_eq_ofFn] at h; split_ifs at h with hlt
  simp only [Option.some.injEq] at h; rcases h with ⟨_, rfl⟩; simp; omega

/-! ## 2. Pure Functional `WireSchema` Typing, Encoding, and Decoding -/

mutual
@[expose] def wfVal : WireSchema → FVal → Prop
  | .unit, .unit => True | .bool, .bool _ => True | .nat, .nat _ => True | .bytes, .bytes _ => True
  | .fin bound, .nat n => n < bound | .uint8, .nat n => n < 256 | .uint32, .nat n => n < 2 ^ 32
  | .fixedBytes len, .bytes bs => bs.length = len
  | .opt _, .tagged 0 .unit => True | .opt inner, .tagged 1 v => wfVal inner v
  | .sum a _, .tagged 0 va => wfVal a va | .sum _ b, .tagged 1 vb => wfVal b vb
  | .pair a b, .tuple [va, vb] => wfVal a va ∧ wfVal b vb
  | .list elem, .list xs => wfValList elem xs
  | .natTagged branches, .tagged t v => wfValBranch branches t v
  | _, _ => False
@[expose] def wfValList (elem : WireSchema) : List FVal → Prop
  | [] => True | x :: xs => wfVal elem x ∧ wfValList elem xs
@[expose] def wfValBranch : List WireSchema → Nat → FVal → Prop
  | [], _, _ => False | s :: _, 0, v => wfVal s v | _ :: ss, t + 1, v => wfValBranch ss t v
end

theorem wfValList_iff (elem : WireSchema) (xs : List FVal) : wfValList elem xs ↔ ∀ x ∈ xs, wfVal elem x := by
  induction xs with | nil => simp [wfValList] | cons x xs ih => simp only [wfValList, List.mem_cons, forall_eq_or_imp, ih]

theorem wfValBranch_iff (branches : List WireSchema) (t : Nat) (v : FVal) :
    wfValBranch branches t v ↔ ∃ s, branches[t]? = some s ∧ wfVal s v := by
  induction branches generalizing t with | nil => simp [wfValBranch] | cons _ _ ih => cases t <;> simp [wfValBranch, ih]

@[expose] def encodeListAux (enc : FVal → Option (List Bool)) : List FVal → Option (List Bool)
  | [] => some [false]
  | x :: xs => match enc x with | none => none | some bx => (encodeListAux enc xs).map (true :: bx ++ ·)

mutual
@[expose] def encode : WireSchema → FVal → Option (List Bool)
  | .unit, .unit => some [] | .bool, .bool b => some [b] | .nat, .nat n => some (BitCodec.encode n)
  | .fin bound, .nat n => if n < bound then some (BitCodec.encode n) else none
  | .uint8, .nat n => if n < 256 then some (BitCodec.encode (UInt8.ofNat n)) else none
  | .uint32, .nat n => if n < 2 ^ 32 then some (BitCodec.encode (UInt32.ofNat n)) else none
  | .bytes, .bytes bs => some (BitCodec.encode bs)
  | .fixedBytes len, .bytes bs => if bs.length = len then some (bs.flatMap BitCodec.encode) else none
  | .opt _, .tagged 0 .unit => some [false] | .opt inner, .tagged 1 v => (encode inner v).map (true :: ·)
  | .sum a _, .tagged 0 va => (encode a va).map (false :: ·) | .sum _ b, .tagged 1 vb => (encode b vb).map (true :: ·)
  | .pair a b, .tuple [va, vb] => match encode a va with | none => none | some ba => (encode b vb).map (ba ++ ·)
  | .list elem, .list xs => encodeListAux (encode elem) xs
  | .natTagged branches, .tagged t v => (encodeBranch branches t v).map (BitCodec.encode t ++ ·)
  | _, _ => none
@[expose] def encodeBranch : List WireSchema → Nat → FVal → Option (List Bool)
  | [], _, _ => none | s :: _, 0, v => encode s v | _ :: ss, t + 1, v => encodeBranch ss t v
end

theorem encodeBranch_eq (branches : List WireSchema) (t : Nat) (v : FVal) :
    encodeBranch branches t v = match branches[t]? with | none => none | some s => encode s v := by
  induction branches generalizing t with | nil => rfl | cons _ _ ih => cases t with | zero => rfl | succ t => exact ih t

@[expose] def decodeListAux (dec : List Bool → Option (FVal × List Bool)) : Nat → List Bool → Option (List FVal × List Bool)
  | 0, _ | _ + 1, [] => none
  | _ + 1, false :: rest => some ([], rest)
  | fuel + 1, true :: rest =>
      match dec rest with | none => none | some (x, r1) => (decodeListAux dec fuel r1).map fun (xs, r2) => (x :: xs, r2)

mutual
@[expose] def decodeCore (fitW : Option Nat) : WireSchema → List Bool → Option (FVal × List Bool)
  | .unit, bs => some (.unit, bs)
  | .bool, b :: rest => some (.bool b, rest) | .bool, [] => none
  | .nat, bs => match BitCodec.decode (α := Nat) bs with
      | none => none | some (n, rest) => match fitW with | none => some (.nat n, rest) | some w => if n < 2 ^ w then some (.nat n, rest) else none
  | .fin bound, bs => match BitCodec.decode (α := Nat) bs with | none => none | some (n, rest) => if n < bound then some (.nat n, rest) else none
  | .uint8, bs => if bs.length < 8 then none else some (.nat (bitsToNat (bs.take 8)), bs.drop 8)
  | .uint32, bs => if bs.length < 32 then none else some (.nat (bitsToNat (bs.take 32)), bs.drop 32)
  | .bytes, bs => (BitCodec.decode (α := List UInt8) bs).map fun (xs, r) => (.bytes xs, r)
  | .fixedBytes len, bs => (BitCodec.decode (α := List.Vector UInt8 len) bs).map fun (v, r) => (.bytes v.toList, r)
  | .opt _, false :: rest => some (.tagged 0 .unit, rest) | .opt inner, true :: rest => (decodeCore fitW inner rest).map fun (v, r) => (.tagged 1 v, r) | .opt _, [] => none
  | .sum a _, false :: rest => (decodeCore fitW a rest).map fun (v, r) => (.tagged 0 v, r) | .sum _ b, true :: rest => (decodeCore fitW b rest).map fun (v, r) => (.tagged 1 v, r) | .sum _ _, [] => none
  | .pair a b, bs => match decodeCore fitW a bs with | none => none | some (va, r1) => (decodeCore fitW b r1).map fun (vb, r2) => (.tuple [va, vb], r2)
  | .list elem, bs => (decodeListAux (decodeCore fitW elem) bs.length bs).map fun (xs, r) => (.list xs, r)
  | .natTagged branches, bs => match BitCodec.decode (α := Nat) bs with | none => none | some (t, r1) => (decodeCoreBranch fitW branches t r1).map fun (v, r2) => (.tagged t v, r2)
@[expose] def decodeCoreBranch (fitW : Option Nat) : List WireSchema → Nat → List Bool → Option (FVal × List Bool)
  | [], _, _ => none | s :: _, 0, bs => decodeCore fitW s bs | _ :: ss, t + 1, bs => decodeCoreBranch fitW ss t bs
end

@[expose] def decode (s : WireSchema) (bs : List Bool) : Option (FVal × List Bool) := decodeCore none s bs
@[expose] def decodeW (w : Nat) (s : WireSchema) (bs : List Bool) : Option (FVal × List Bool) := decodeCore (some w) s bs

theorem decodeCoreBranch_eq (fitW : Option Nat) (branches : List WireSchema) (t : Nat) (bs : List Bool) :
    decodeCoreBranch fitW branches t bs = match branches[t]? with | none => none | some s => decodeCore fitW s bs := by
  induction branches generalizing t with | nil => rfl | cons _ _ ih => cases t with | zero => rfl | succ t => exact ih t

/-! ## 3. Well-Formedness, Prefix Consumption, Round-Trip, and Word-Fit Laws -/

theorem wfVal_iff_isSome_encode (s : WireSchema) (v : FVal) : wfVal s v ↔ (encode s v).isSome := by
  refine WireSchema.rec (motive_1 := fun s => ∀ v, wfVal s v ↔ (encode s v).isSome)
    (motive_2 := fun brs => ∀ t v, wfValBranch brs t v ↔ (encodeBranch brs t v).isSome) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ s v
  · intro v; cases v <;> simp [wfVal, encode]
  · intro v; cases v <;> simp [wfVal, encode]
  · intro v; cases v <;> simp [wfVal, encode]
  · intro _ v; cases v <;> simp [wfVal, encode]
  · intro v; cases v <;> simp [wfVal, encode]
  · intro v; cases v <;> simp [wfVal, encode]
  · intro v; cases v <;> simp [wfVal, encode]
  · intro _ v; cases v <;> simp [wfVal, encode]
  · intro _ ih v; cases v with
    | tagged t p =>
        match t, p with
        | 0, .unit => simp [wfVal, encode]
        | 1, p => simp [wfVal, encode, ih]
        | 0, .bool _ | 0, .nat _ | 0, .bytes _ | 0, .tuple _ | 0, .tagged _ _ | 0, .list _ | _ + 2, _ => simp [wfVal, encode]
    | _ => simp [wfVal, encode]
  · intro _ _ iha ihb v; cases v with
    | tagged t _ => match t with | 0 => simp [wfVal, encode, iha] | 1 => simp [wfVal, encode, ihb] | _ + 2 => simp [wfVal, encode]
    | _ => simp [wfVal, encode]
  · intro a b iha ihb v; cases v with
    | tuple vs => match vs with
        | [va, vb] => simp only [wfVal, encode, iha, ihb]; cases encode a va <;> cases encode b vb <;> simp
        | [] | [_] | _ :: _ :: _ :: _ => simp [wfVal, encode]
    | _ => simp [wfVal, encode]
  · intro elem ih v; cases v with
    | list xs => simp only [wfVal, encode]; induction xs with
        | nil => simp [wfValList, encodeListAux]
        | cons x xs ihxs => simp only [wfValList, encodeListAux, ih, ihxs]; cases encode elem x <;> cases encodeListAux (encode elem) xs <;> simp
    | _ => simp [wfVal, encode]
  · intro brs ih v; cases v with | tagged t p => simp only [wfVal, encode, ih]; cases encodeBranch brs t p <;> simp | _ => simp [wfVal, encode]
  · intro _ _; simp [wfValBranch, encodeBranch]
  · intro _ _ ihs ihss t v; cases t with | zero => simpa [wfValBranch, encodeBranch] using ihs v | succ t => simpa [wfValBranch, encodeBranch] using ihss t v

theorem decodeListAux_len_le {dec : List Bool → Option (FVal × List Bool)}
    (hDec : ∀ bs v rest, dec bs = some (v, rest) → rest.length ≤ bs.length)
    {fuel : Nat} {bs rest : List Bool} {xs : List FVal}
    (h : decodeListAux dec fuel bs = some (xs, rest)) : rest.length + 1 ≤ bs.length := by
  induction fuel generalizing bs xs with
  | zero => simp [decodeListAux] at h
  | succ f ih => match bs with
      | [] => simp [decodeListAux] at h
      | false :: _ => simp only [decodeListAux, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; simp
      | true :: tail =>
          simp only [decodeListAux] at h; cases hd : dec tail with
          | none => rw [hd] at h; cases h
          | some p => rw [hd] at h; dsimp only at h; rw [Option.map_eq_some_iff] at h
                      rcases h with ⟨q, hq, heq⟩; injection heq with _ hr; subst hr
                      have := hDec tail p.1 p.2 hd; have := ih hq; simp; omega

theorem decodeListAux_fuel_irrel {dec : List Bool → Option (FVal × List Bool)}
    (hDec : ∀ bs v rest, dec bs = some (v, rest) → rest.length ≤ bs.length)
    {f1 f2 : Nat} {bs : List Bool} (h1 : bs.length ≤ f1) (h2 : bs.length ≤ f2) :
    decodeListAux dec f1 bs = decodeListAux dec f2 bs := by
  have hAux : ∀ (k : Nat) (bs : List Bool) (f1 f2 : Nat), bs.length ≤ k → bs.length ≤ f1 → bs.length ≤ f2 →
      decodeListAux dec f1 bs = decodeListAux dec f2 bs := by
    intro k; induction k with
    | zero => intro bs f1 f2 hk _ _; cases bs with | nil => cases f1 <;> cases f2 <;> rfl | cons _ _ => simp at hk
    | succ k ih => intro bs f1 f2 hk h1 h2; match bs with
        | [] => cases f1 <;> cases f2 <;> rfl
        | false :: _ => cases f1 with | zero => simp at h1 | succ _ => cases f2 with | zero => simp at h2 | succ _ => rfl
        | true :: tail => cases f1 with | zero => simp at h1 | succ f1 => cases f2 with | zero => simp at h2 | succ f2 =>
            simp only [decodeListAux]; cases hd : dec tail with
            | none => rfl
            | some p => dsimp only; have := hDec tail p.1 p.2 hd; rw [ih p.2 f1 f2 (by simp at hk; omega) (by simp at h1; omega) (by simp at h2; omega)]
  exact hAux bs.length bs f1 f2 (Nat.le_refl _) h1 h2

private theorem decodeCore_props (fitW : Option Nat) (s : WireSchema) (bs rest : List Bool) (v : FVal) :
    decodeCore fitW s bs = some (v, rest) → rest.length ≤ bs.length ∧ wfVal s v := by
  refine WireSchema.rec
    (motive_1 := fun s => ∀ bs rest v, decodeCore fitW s bs = some (v, rest) → rest.length ≤ bs.length ∧ wfVal s v)
    (motive_2 := fun brs => ∀ t bs rest v, decodeCoreBranch fitW brs t bs = some (v, rest) → rest.length ≤ bs.length ∧ wfValBranch brs t v)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ s bs rest v
  · intro _ _ _ h; simp only [decodeCore, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨Nat.le_refl _, by simp [wfVal]⟩
  · intro bs _ _ h; cases bs with | nil => cases h | cons _ _ => simp only [decodeCore, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨by simp, by simp [wfVal]⟩
  · intro bs _ _ h; simp only [decodeCore] at h; cases hd : BitCodec.decode (α := Nat) bs with
    | none => rw [hd] at h; cases h
    | some p => rw [hd] at h; dsimp only at h; have := bitCodec_decode_nat_len_lt hd; cases fitW with
        | none => dsimp only at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨by omega, by simp [wfVal]⟩
        | some _ => dsimp only at h; split_ifs at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨by omega, by simp [wfVal]⟩
  · intro _ bs _ _ h; simp only [decodeCore] at h; cases hd : BitCodec.decode (α := Nat) bs with
    | none => rw [hd] at h; cases h
    | some p => rw [hd] at h; dsimp only at h; split_ifs at h with hlt
                simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; have := bitCodec_decode_nat_len_lt hd; exact ⟨by omega, by simp [wfVal, hlt]⟩
  · intro bs _ _ h; simp only [decodeCore] at h; split_ifs at h with hlt; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    have hlen : (bs.take 8).length = 8 := by simp; omega
    have hlt8 := bitsToNat_lt_pow (bs.take 8); rw [hlen] at hlt8; exact ⟨by simp, by simp [wfVal]; exact hlt8⟩
  · intro bs _ _ h; simp only [decodeCore] at h; split_ifs at h with hlt; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    have hlen : (bs.take 32).length = 32 := by simp; omega
    have hlt32 := bitsToNat_lt_pow (bs.take 32); rw [hlen] at hlt32; exact ⟨by simp, by simp [wfVal]; exact hlt32⟩
  · intro _ _ _ h; simp only [decodeCore, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨_, _⟩, hd, heq⟩; dsimp only at heq; injection heq with hv hr; subst hv; subst hr
    have := bitCodec_decode_bytes_len hd; exact ⟨by omega, by simp [wfVal]⟩
  · intro _ _ _ _ h; simp only [decodeCore, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨_, _⟩, hd, heq⟩; dsimp only at heq; injection heq with hv hr; subst hv; subst hr
    have := bitCodec_decode_fixedBytes_len hd; exact ⟨by omega, by simp [wfVal]⟩
  · intro _ ih bs _ _ h; cases bs with | nil => cases h | cons b tail => cases b with
      | false => simp only [decodeCore, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨by simp, by simp [wfVal]⟩
      | true => simp only [decodeCore, Option.map_eq_some_iff] at h; rcases h with ⟨⟨x, r⟩, hd, heq⟩
                dsimp only at heq; injection heq with hv hr; subst hv; subst hr; obtain ⟨hl, hw⟩ := ih tail r x hd; exact ⟨by simp; omega, by simp [wfVal, hw]⟩
  · intro _ _ iha ihb bs _ _ h; cases bs with | nil => cases h | cons flag tail => cases flag with
      | false => simp only [decodeCore, Option.map_eq_some_iff] at h; rcases h with ⟨⟨x, r⟩, hd, heq⟩
                 dsimp only at heq; injection heq with hv hr; subst hv; subst hr; obtain ⟨hl, hw⟩ := iha tail r x hd; exact ⟨by simp; omega, by simp [wfVal, hw]⟩
      | true => simp only [decodeCore, Option.map_eq_some_iff] at h; rcases h with ⟨⟨x, r⟩, hd, heq⟩
                dsimp only at heq; injection heq with hv hr; subst hv; subst hr; obtain ⟨hl, hw⟩ := ihb tail r x hd; exact ⟨by simp; omega, by simp [wfVal, hw]⟩
  · intro a b iha ihb bs _ _ h; simp only [decodeCore] at h; cases ha : decodeCore fitW a bs with
    | none => rw [ha] at h; cases h
    | some pa => rw [ha] at h; dsimp only at h; rw [Option.map_eq_some_iff] at h
                 rcases h with ⟨⟨vb, r2⟩, hb, heq⟩; dsimp only at heq; injection heq with hv hr; subst hv; subst hr
                 obtain ⟨hl1, hw1⟩ := iha bs pa.2 pa.1 ha; obtain ⟨hl2, hw2⟩ := ihb pa.2 r2 vb hb; exact ⟨Nat.le_trans hl2 hl1, by simp [wfVal, hw1, hw2]⟩
  · intro elem ih bs _ _ h; simp only [decodeCore, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨xs, r⟩, hd, heq⟩; dsimp only at heq; injection heq with hv hr; subst hv; subst hr; refine ⟨?_, ?_⟩
    · have := decodeListAux_len_le (fun l x r' h' => (ih l r' x h').1) hd; omega
    · simp only [wfVal]
      have hAux : ∀ (fuel : Nat) (l r : List Bool) (xs : List FVal), decodeListAux (decodeCore fitW elem) fuel l = some (xs, r) → wfValList elem xs := by
        intro fuel; induction fuel with | zero => intro _ _ _ hf; simp [decodeListAux] at hf | succ f ihf =>
          intro l r xs hf; match l with
          | [] => simp [decodeListAux] at hf
          | false :: _ => simp only [decodeListAux, Option.some.injEq, Prod.mk.injEq] at hf; rcases hf with ⟨rfl, _⟩; simp [wfValList]
          | true :: tail => simp only [decodeListAux] at hf; cases h1 : decodeCore fitW elem tail with
              | none => rw [h1] at hf; cases hf
              | some q1 => rw [h1] at hf; dsimp only at hf; rw [Option.map_eq_some_iff] at hf
                           rcases hf with ⟨⟨ys, r2⟩, h2, heq2⟩; dsimp only at heq2; injection heq2 with hxs _; subst hxs
                           simp only [wfValList]; exact ⟨(ih tail q1.2 q1.1 h1).2, ihf q1.2 r2 ys h2⟩
      exact hAux bs.length bs r xs hd
  · intro brs ih bs _ _ h; simp only [decodeCore] at h; cases ht : BitCodec.decode (α := Nat) bs with
    | none => rw [ht] at h; cases h
    | some pt => rw [ht] at h; dsimp only at h; rw [Option.map_eq_some_iff] at h
                 rcases h with ⟨⟨p, r2⟩, hb, heq⟩; dsimp only at heq; injection heq with hv hr; subst hv; subst hr
                 have h1 := bitCodec_decode_nat_len_lt ht; obtain ⟨h2, hw⟩ := ih pt.1 pt.2 r2 p hb; exact ⟨by omega, by simp [wfVal, hw]⟩
  · intro _ _ _ _ h; cases h
  · intro _ _ ihs ihss t bs rest v h; cases t with | zero => simpa [wfValBranch] using ihs bs rest v h | succ t => simpa [wfValBranch] using ihss t bs rest v h

theorem decodeCore_len_le {fitW : Option Nat} {s : WireSchema} {bs rest : List Bool} {v : FVal} (h : decodeCore fitW s bs = some (v, rest)) : rest.length ≤ bs.length := (decodeCore_props fitW s bs rest v h).1
theorem decodeCore_wfVal {fitW : Option Nat} {s : WireSchema} {bs rest : List Bool} {v : FVal} (h : decodeCore fitW s bs = some (v, rest)) : wfVal s v := (decodeCore_props fitW s bs rest v h).2
theorem decode_len_le {s : WireSchema} {bs rest : List Bool} {v : FVal} (h : decode s bs = some (v, rest)) : rest.length ≤ bs.length := decodeCore_len_le h
theorem decodeW_len_le {w : Nat} {s : WireSchema} {bs rest : List Bool} {v : FVal} (h : decodeW w s bs = some (v, rest)) : rest.length ≤ bs.length := decodeCore_len_le h
theorem decode_wfVal {s : WireSchema} {bs rest : List Bool} {v : FVal} (h : decode s bs = some (v, rest)) : wfVal s v := decodeCore_wfVal h
theorem decodeW_wfVal {w : Nat} {s : WireSchema} {bs rest : List Bool} {v : FVal} (h : decodeW w s bs = some (v, rest)) : wfVal s v := decodeCore_wfVal h

private theorem decodeCore_encode (fitW : Option Nat) (s : WireSchema) (v : FVal) (bs rest : List Bool) :
    (∀ w, fitW = some w → v.fitsW w) → encode s v = some bs → decodeCore fitW s (bs ++ rest) = some (v, rest) := by
  refine WireSchema.rec
    (motive_1 := fun s => ∀ v bs rest, (∀ w, fitW = some w → v.fitsW w) → encode s v = some bs → decodeCore fitW s (bs ++ rest) = some (v, rest))
    (motive_2 := fun brs => ∀ t v bs rest, (∀ w, fitW = some w → v.fitsW w) → encodeBranch brs t v = some bs → decodeCoreBranch fitW brs t (bs ++ rest) = some (v, rest))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ s v bs rest
  · intro v bs _ _ h; cases v with | unit => simp [encode] at h; subst h; rfl | _ => simp [encode] at h
  · intro v bs _ _ h; cases v with | bool b => simp [encode] at h; subst h; rfl | _ => simp [encode] at h
  · intro v bs rest hFit h; cases v with
    | nat n => simp [encode] at h; subst h; simp only [decodeCore, bitCodec_decode_nat_encode]; cases fitW with | none => rfl | some w => have hn : n < 2 ^ w := hFit w rfl; simp [hn]
    | _ => simp [encode] at h
  · intro _ v bs _ _ h; cases v with | nat n => simp [encode] at h; rcases h with ⟨hlt, rfl⟩; simp [decodeCore, bitCodec_decode_nat_encode, hlt] | _ => simp [encode] at h
  · intro v bs rest _ h; cases v with
    | nat n =>
        simp only [encode] at h; split_ifs at h with hlt; simp only [Option.some.injEq] at h; subst h
        have hLen : (BitCodec.encode (UInt8.ofNat n)).length = 8 := by simp [bitCodec_encode_uint8_eq]
        have hGe : ¬ (BitCodec.encode (UInt8.ofNat n) ++ rest).length < 8 := by simp [hLen]
        have hToNat : (UInt8.ofNat n).toNat = n := by change n % 256 = n; exact Nat.mod_eq_of_lt hlt
        change (if (BitCodec.encode (UInt8.ofNat n) ++ rest).length < 8 then none else some (FVal.nat (bitsToNat ((BitCodec.encode (UInt8.ofNat n) ++ rest).take 8)), (BitCodec.encode (UInt8.ofNat n) ++ rest).drop 8)) = some (FVal.nat n, rest)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hGe), take_append_exact hLen, drop_append_exact hLen, bitCodec_encode_uint8_eq, hToNat, bitsToNat_ofFn_testBit (by omega : n < 2 ^ 8)]
    | _ => simp [encode] at h
  · intro v bs rest _ h; cases v with
    | nat n =>
        simp only [encode] at h; split_ifs at h with hlt; simp only [Option.some.injEq] at h; subst h
        have hLen : (BitCodec.encode (UInt32.ofNat n)).length = 32 := by simp [bitCodec_encode_uint32_eq]
        have hGe : ¬ (BitCodec.encode (UInt32.ofNat n) ++ rest).length < 32 := by simp [hLen]
        have hToNat : (UInt32.ofNat n).toNat = n := by change n % 2 ^ 32 = n; exact Nat.mod_eq_of_lt hlt
        change (if (BitCodec.encode (UInt32.ofNat n) ++ rest).length < 32 then none else some (FVal.nat (bitsToNat ((BitCodec.encode (UInt32.ofNat n) ++ rest).take 32)), (BitCodec.encode (UInt32.ofNat n) ++ rest).drop 32)) = some (FVal.nat n, rest)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hGe), take_append_exact hLen, drop_append_exact hLen, bitCodec_encode_uint32_eq, hToNat, bitsToNat_ofFn_testBit hlt]
    | _ => simp [encode] at h
  · intro v bs _ _ h; cases v with | bytes xs => simp [encode] at h; subst h; simp [decodeCore, bitCodec_decode_bytes_encode] | _ => simp [encode] at h
  · intro len v bs _ _ h; cases v with
    | bytes xs => simp [encode] at h; rcases h with ⟨hlen, rfl⟩; let vec : List.Vector UInt8 len := ⟨xs, hlen⟩
                  have hEnc : xs.flatMap BitCodec.encode = BitCodec.encode vec := rfl
                  simp only [decodeCore, hEnc, bitCodec_decode_fixedBytes_encode, Option.map_some]; rfl
    | _ => simp [encode] at h
  · intro _ ih v bs rest hFit h; cases v with
    | tagged t p => match t, p with
        | 0, .unit => simp only [encode, Option.some.injEq] at h; subst h; rfl
        | 1, p => simp only [encode, Option.map_eq_some_iff] at h; rcases h with ⟨bi, he, rfl⟩; simp only [List.cons_append, decodeCore]; rw [ih p bi rest (fun w hw => (hFit w hw).2) he]; rfl
        | 0, .bool _ | 0, .nat _ | 0, .bytes _ | 0, .tuple _ | 0, .tagged _ _ | 0, .list _ | _ + 2, _ => simp [encode] at h
    | _ => simp [encode] at h
  · intro _ _ iha ihb v bs rest hFit h; cases v with
    | tagged t p => match t with
        | 0 => simp only [encode, Option.map_eq_some_iff] at h; rcases h with ⟨ba, he, rfl⟩; simp only [List.cons_append, decodeCore]; rw [iha p ba rest (fun w hw => (hFit w hw).2) he]; rfl
        | 1 => simp only [encode, Option.map_eq_some_iff] at h; rcases h with ⟨bb, he, rfl⟩; simp only [List.cons_append, decodeCore]; rw [ihb p bb rest (fun w hw => (hFit w hw).2) he]; rfl
        | _ + 2 => simp [encode] at h
    | _ => simp [encode] at h
  · intro a b iha ihb v bs rest hFit h; cases v with
    | tuple vs => match vs with
        | [va, vb] =>
            simp only [encode] at h; cases hea : encode a va with
            | none => rw [hea] at h; cases h
            | some ba => rw [hea] at h; dsimp only at h; rw [Option.map_eq_some_iff] at h; rcases h with ⟨bb, heb, rfl⟩
                         simp only [List.append_assoc, decodeCore]; rw [iha va ba (bb ++ rest) (fun w hw => (hFit w hw).2.1) hea]; dsimp only
                         rw [ihb vb bb rest (fun w hw => (hFit w hw).2.2.1) heb]; rfl
        | [] | [_] | _ :: _ :: _ :: _ => simp [encode] at h
    | _ => simp [encode] at h
  · intro elem ih v bs rest hFit h; cases v with
    | list xs =>
        simp only [encode] at h
        have hAux : ∀ (l : List FVal) (bl : List Bool) (fuel : Nat), (∀ w, fitW = some w → FVal.fitsWList w l) → encodeListAux (encode elem) l = some bl →
            (bl ++ rest).length ≤ fuel → decodeListAux (decodeCore fitW elem) fuel (bl ++ rest) = some (l, rest) := by
          intro l; induction l with
          | nil => intro bl fuel _ hl hf; simp only [encodeListAux, Option.some.injEq] at hl; subst hl; cases fuel with | zero => simp at hf | succ _ => rfl
          | cons x xs ihxs =>
              intro bl fuel hFl hl hf; simp only [encodeListAux] at hl; cases hx : encode elem x with
              | none => rw [hx] at hl; cases hl
              | some bx => rw [hx] at hl; dsimp only at hl; rw [Option.map_eq_some_iff] at hl; rcases hl with ⟨bxs, hxs, rfl⟩
                           cases fuel with | zero => simp at hf | succ f =>
                             simp only [List.cons_append, List.append_assoc, decodeListAux]; rw [ih x bx (bxs ++ rest) (fun w hw => (hFl w hw).1) hx]; dsimp only
                             have hf' : (bxs ++ rest).length ≤ f := by simp only [List.cons_append, List.length_cons, List.length_append] at hf ⊢; omega
                             rw [ihxs bxs f (fun w hw => (hFl w hw).2) hxs hf']; rfl
        simp only [decodeCore]; rw [hAux xs bs (bs ++ rest).length hFit h (Nat.le_refl _)]; rfl
    | _ => simp [encode] at h
  · intro brs ih v bs rest hFit h; cases v with
    | tagged t p => simp only [encode, Option.map_eq_some_iff] at h; rcases h with ⟨bp, hb, rfl⟩
                    simp only [List.append_assoc, decodeCore, bitCodec_decode_nat_encode]; rw [ih t p bp rest (fun w hw => (hFit w hw).2) hb]; rfl
    | _ => simp [encode] at h
  · intro _ _ _ _ _ h; cases h
  · intro _ _ ihs ihss t v bs rest hFit h; cases t with | zero => simpa [decodeCoreBranch] using ihs v bs rest hFit h | succ t => simpa [decodeCoreBranch] using ihss t v bs rest hFit h

theorem decode_encode {s : WireSchema} {v : FVal} {bs : List Bool} (hEnc : encode s v = some bs) (rest : List Bool) :
    decode s (bs ++ rest) = some (v, rest) := decodeCore_encode none s v bs rest (fun _ h => by cases h) hEnc

theorem decodeW_encode {w : Nat} {s : WireSchema} {v : FVal} {bs : List Bool}
    (hFit : v.fitsW w) (hEnc : encode s v = some bs) (rest : List Bool) :
    decodeW w s (bs ++ rest) = some (v, rest) :=
  decodeCore_encode (some w) s v bs rest (fun w' hw' => by injection hw' with heq; subst heq; exact hFit) hEnc

private theorem tag_map_iff {w t : Nat} {mW mN : Option (FVal × List Bool)} {v : FVal} {rest : List Bool}
    (ht : Fits w t) (h : ∀ x r, mW = some (x, r) ↔ mN = some (x, r) ∧ x.fitsW w) :
    mW.map (fun p => (FVal.tagged t p.1, p.2)) = some (v, rest) ↔
      mN.map (fun p => (FVal.tagged t p.1, p.2)) = some (v, rest) ∧ v.fitsW w := by
  simp only [Option.map_eq_some_iff]; constructor
  · rintro ⟨⟨x, r⟩, hx, heq⟩; dsimp only at heq; injection heq with hv hr; subst hv; subst hr
    obtain ⟨hx', hfx⟩ := (h x r).mp hx; exact ⟨⟨(x, r), hx', rfl⟩, ⟨ht, hfx⟩⟩
  · rintro ⟨⟨⟨x, r⟩, hx', heq⟩, hfv⟩; dsimp only at heq; injection heq with hv hr; subst hv; subst hr
    exact ⟨(x, r), (h x r).mpr ⟨hx', hfv.2⟩, rfl⟩

theorem decodeW_eq_iff {w : Nat} (hw64 : 64 ≤ w) {s : WireSchema} (hS : s.fitsW w)
    {bs rest : List Bool} (hLen : Fits w bs.length) {v : FVal} :
    decodeW w s bs = some (v, rest) ↔ decode s bs = some (v, rest) ∧ v.fitsW w := by
  have hPow256 : 256 < 2 ^ w := Nat.lt_of_lt_of_le (by omega : 256 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw64)
  have hPow32 : 2 ^ 32 < 2 ^ w := Nat.pow_lt_pow_right (by omega) (by omega)
  have hPow2 : 2 < 2 ^ w := Nat.lt_of_lt_of_le (by omega : 2 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw64)
  refine WireSchema.rec
    (motive_1 := fun s => ∀ bs rest v, s.fitsW w → Fits w bs.length → (decodeCore (some w) s bs = some (v, rest) ↔ decodeCore none s bs = some (v, rest) ∧ v.fitsW w))
    (motive_2 := fun brs => ∀ t bs rest v, WireSchema.fitsWList w brs → Fits w bs.length → (decodeCoreBranch (some w) brs t bs = some (v, rest) ↔ decodeCoreBranch none brs t bs = some (v, rest) ∧ v.fitsW w))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ s bs rest v hS hLen
  · intro _ _ _ _ _; simp only [decodeCore, Option.some.injEq, Prod.mk.injEq]; exact ⟨fun ⟨h1, h2⟩ => by subst h1; subst h2; exact ⟨⟨rfl, rfl⟩, trivial⟩, fun ⟨h, _⟩ => h⟩
  · intro bs _ _ _ _; cases bs with | nil => simp [decodeCore] | cons _ _ => simp only [decodeCore, Option.some.injEq, Prod.mk.injEq]; exact ⟨fun ⟨h1, h2⟩ => by subst h1; subst h2; exact ⟨⟨rfl, rfl⟩, trivial⟩, fun ⟨h, _⟩ => h⟩
  · intro bs _ _ _ _; simp only [decodeCore]; cases BitCodec.decode (α := Nat) bs with | none => simp | some p =>
      dsimp only; constructor
      · intro h; split_ifs at h with hlt; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, hlt⟩
      · rintro ⟨h, hfit⟩; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; have hlt : p.1 < 2 ^ w := hfit; simp [hlt]
  · intro _ bs _ _ hS _; simp only [decodeCore]; cases BitCodec.decode (α := Nat) bs with | none => simp | some p =>
      dsimp only; split_ifs with hlt
      · exact ⟨fun h => by simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, Nat.lt_trans hlt hS⟩, fun ⟨h, _⟩ => h⟩
      · simp
  · intro bs _ _ _ _; simp only [decodeCore]; split_ifs with hlt; · simp
    · exact ⟨fun h => by simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; have hlen : (bs.take 8).length = 8 := by simp; omega
                         have hlt8 := bitsToNat_lt_pow (bs.take 8); rw [hlen] at hlt8; exact ⟨rfl, Nat.lt_trans hlt8 hPow256⟩, fun ⟨h, _⟩ => h⟩
  · intro bs _ _ _ _; simp only [decodeCore]; split_ifs with hlt; · simp
    · exact ⟨fun h => by simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; have hlen : (bs.take 32).length = 32 := by simp; omega
                         have hlt32 := bitsToNat_lt_pow (bs.take 32); rw [hlen] at hlt32; exact ⟨rfl, Nat.lt_trans hlt32 hPow32⟩, fun ⟨h, _⟩ => h⟩
  · intro bs _ _ _ hLen; simp only [decodeCore]; cases hd : BitCodec.decode (α := List UInt8) bs with
    | none => simp
    | some _ => simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
                exact ⟨fun ⟨h1, h2⟩ => by subst h1; subst h2; have := bitCodec_decode_bytes_len hd; exact ⟨⟨rfl, rfl⟩, Nat.lt_of_le_of_lt (by omega) hLen⟩, fun ⟨h, _⟩ => h⟩
  · intro _ bs _ _ hS _; simp only [decodeCore]; cases BitCodec.decode (α := List.Vector UInt8 _) bs with
    | none => simp
    | some p => simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
                exact ⟨fun ⟨h1, h2⟩ => by subst h1; subst h2; exact ⟨⟨rfl, rfl⟩, by change Fits w p.1.1.length; rw [p.1.2]; exact hS⟩, fun ⟨h, _⟩ => h⟩
  · intro _ ih bs _ _ hS hLen; cases bs with | nil => simp [decodeCore] | cons b tail =>
      have hTl : Fits w tail.length := Nat.lt_of_le_of_lt (by simp) hLen; cases b with
      | false => simp only [decodeCore, Option.some.injEq, Prod.mk.injEq]; exact ⟨fun ⟨h1, h2⟩ => by subst h1; subst h2; exact ⟨⟨rfl, rfl⟩, ⟨Nat.lt_trans (by omega) hPow2, trivial⟩⟩, fun ⟨h, _⟩ => h⟩
      | true => exact tag_map_iff (Nat.lt_trans (by omega) hPow2) (fun x r => ih tail r x hS hTl)
  · intro _ _ iha ihb bs _ _ hS hLen; cases bs with | nil => simp [decodeCore] | cons flag tail =>
      have hTl : Fits w tail.length := Nat.lt_of_le_of_lt (by simp) hLen; cases flag with
      | false => exact tag_map_iff (Nat.lt_trans (by omega) hPow2) (fun x r => iha tail r x hS.1 hTl)
      | true => exact tag_map_iff (Nat.lt_trans (by omega) hPow2) (fun x r => ihb tail r x hS.2 hTl)
  · intro a b iha ihb bs _ _ hS hLen; simp only [decodeCore]; constructor
    · intro h; cases ha : decodeCore (some w) a bs with | none => rw [ha] at h; cases h | some pa =>
        rw [ha] at h; dsimp only at h; rw [Option.map_eq_some_iff] at h; rcases h with ⟨⟨vb, r2⟩, hb, heq⟩; dsimp only at heq; injection heq with hv hr; subst hv; subst hr
        obtain ⟨ha', hfa⟩ := (iha bs pa.2 pa.1 hS.1 hLen).mp ha; obtain ⟨hb', hfb⟩ := (ihb pa.2 r2 vb hS.2 (Nat.lt_of_le_of_lt (decodeCore_len_le ha) hLen)).mp hb
        rw [ha']; dsimp only; rw [hb']; exact ⟨rfl, ⟨hPow2, hfa, hfb, trivial⟩⟩
    · rintro ⟨h, hfv⟩; cases ha : decodeCore none a bs with | none => rw [ha] at h; cases h | some pa =>
        rw [ha] at h; dsimp only at h; rw [Option.map_eq_some_iff] at h; rcases h with ⟨⟨vb, r2⟩, hb, heq⟩; dsimp only at heq; injection heq with hv hr; subst hv; subst hr
        rw [(iha bs pa.2 pa.1 hS.1 hLen).mpr ⟨ha, hfv.2.1⟩]; dsimp only
        rw [(ihb pa.2 r2 vb hS.2 (Nat.lt_of_le_of_lt (decodeCore_len_le ha) hLen)).mpr ⟨hb, hfv.2.2.1⟩]; rfl
  · intro elem ih bs _ _ hS hLen
    have hAux : ∀ (fuel : Nat) (l r : List Bool) (xs : List FVal), Fits w l.length →
        (decodeListAux (decodeCore (some w) elem) fuel l = some (xs, r) ↔ decodeListAux (decodeCore none elem) fuel l = some (xs, r) ∧ FVal.fitsWList w xs) := by
      intro fuel; induction fuel with | zero => intro _ _ _ _; simp [decodeListAux] | succ f ihf =>
        intro l r xs hLl; match l with
        | [] => simp [decodeListAux]
        | false :: _ => simp only [decodeListAux, Option.some.injEq, Prod.mk.injEq]; exact ⟨fun ⟨h1, h2⟩ => by subst h1; subst h2; exact ⟨⟨rfl, rfl⟩, trivial⟩, fun ⟨h, _⟩ => h⟩
        | true :: tail =>
            have hTl : Fits w tail.length := Nat.lt_of_le_of_lt (by simp) hLl; simp only [decodeListAux]; constructor
            · intro h; cases h1 : decodeCore (some w) elem tail with | none => rw [h1] at h; cases h | some q1 =>
                rw [h1] at h; dsimp only at h; rw [Option.map_eq_some_iff] at h; rcases h with ⟨⟨ys, r2⟩, h2, heq⟩; dsimp only at heq; injection heq with hxs hr; subst hxs; subst hr
                obtain ⟨h1', hf1⟩ := (ih tail q1.2 q1.1 hS hTl).mp h1; obtain ⟨h2', hf2⟩ := (ihf q1.2 r2 ys (Nat.lt_of_le_of_lt (decodeCore_len_le h1) hTl)).mp h2
                rw [h1']; dsimp only; rw [h2']; exact ⟨rfl, hf1, hf2⟩
            · rintro ⟨h, hfx⟩; cases h1 : decodeCore none elem tail with | none => rw [h1] at h; cases h | some q1 =>
                rw [h1] at h; dsimp only at h; rw [Option.map_eq_some_iff] at h; rcases h with ⟨⟨ys, r2⟩, h2, heq⟩; dsimp only at heq; injection heq with hxs hr; subst hxs; subst hr
                rw [(ih tail q1.2 q1.1 hS hTl).mpr ⟨h1, hfx.1⟩]; dsimp only
                rw [(ihf q1.2 r2 ys (Nat.lt_of_le_of_lt (decodeCore_len_le h1) hTl)).mpr ⟨h2, hfx.2⟩]; rfl
    simp only [decodeCore, Option.map_eq_some_iff]
    exact ⟨fun ⟨⟨xs, r⟩, hxs, heq⟩ => by dsimp only at heq; injection heq with hv hr; subst hv; subst hr; obtain ⟨hxs', hfx⟩ := (hAux bs.length bs r xs hLen).mp hxs; exact ⟨⟨(xs, r), hxs', rfl⟩, hfx⟩,
           fun ⟨⟨⟨xs, r⟩, hxs', heq⟩, hfv⟩ => by dsimp only at heq; injection heq with hv hr; subst hv; subst hr; exact ⟨(xs, r), (hAux bs.length bs r xs hLen).mpr ⟨hxs', hfv⟩, rfl⟩⟩
  · intro brs ih bs _ _ hS hLen; simp only [decodeCore]; cases ht : BitCodec.decode (α := Nat) bs with
    | none => simp
    | some pt =>
        have hPtL : Fits w pt.2.length := Nat.lt_of_le_of_lt (by have := bitCodec_decode_nat_len_lt ht; omega) hLen
        by_cases hlt : pt.1 < brs.length
        · exact tag_map_iff (Nat.lt_trans hlt hS.1) (fun x r => ih pt.1 pt.2 r x hS.2 hPtL)
        · have hnoneW : decodeCoreBranch (some w) brs pt.1 pt.2 = none := by rw [decodeCoreBranch_eq, List.getElem?_eq_none (by omega)]
          have hnoneN : decodeCoreBranch none brs pt.1 pt.2 = none := by rw [decodeCoreBranch_eq, List.getElem?_eq_none (by omega)]
          simp [hnoneW, hnoneN]
  · intro _ _ _ _ _ _; simp [decodeCoreBranch]
  · intro _ _ ihs ihss t bs rest v hS hLen; cases t with | zero => simpa [decodeCoreBranch] using ihs bs rest v hS.1 hLen | succ t => simpa [decodeCoreBranch] using ihss t bs rest v hS.2 hLen

/-! ## 4. Bit-for-Bit Agreement with `MainSecurity.BitCodec` & Length Bounds -/

theorem encode_unit_eq : encode .unit .unit = some (BitCodec.encode ()) := rfl
theorem decode_unit_eq (bs : List Bool) : decode .unit bs = (BitCodec.decode (α := Unit) bs).map fun (_, r) => (.unit, r) := rfl
theorem encode_bool_eq (b : Bool) : encode .bool (.bool b) = some (BitCodec.encode b) := rfl
theorem decode_bool_eq (bs : List Bool) : decode .bool bs = (BitCodec.decode (α := Bool) bs).map fun (b, r) => (.bool b, r) := by cases bs <;> rfl
theorem encode_nat_eq (n : Nat) : encode .nat (.nat n) = some (BitCodec.encode n) := rfl
theorem decode_nat_eq (bs : List Bool) : decode .nat bs = (BitCodec.decode (α := Nat) bs).map fun (n, r) => (.nat n, r) := by
  simp only [decode, decodeCore]; cases BitCodec.decode (α := Nat) bs <;> rfl
theorem encode_fin_eq {bound : Nat} (i : Fin bound) : encode (.fin bound) (.nat i.val) = some (BitCodec.encode i) := by simp [encode, i.isLt]; rfl
theorem decode_fin_eq (bound : Nat) (bs : List Bool) :
    decode (.fin bound) bs = (BitCodec.decode (α := Fin bound) bs).map fun (i, r) => (.nat i.val, r) := by
  change (match BitCodec.decode (α := Nat) bs with | none => none | some (n, rest) => if n < bound then some (FVal.nat n, rest) else none) =
    Option.map (fun p : Fin bound × List Bool => (FVal.nat p.1.val, p.2))
      (match BitCodec.decode (α := Nat) bs with | some (v, rest) => if h : v < bound then some (⟨v, h⟩, rest) else none | none => none)
  cases BitCodec.decode (α := Nat) bs with | none => rfl | some p => by_cases h : p.1 < bound <;> simp [h]
theorem encode_uint8_eq (b : UInt8) : encode .uint8 (.nat b.toNat) = some (BitCodec.encode b) := by simp [encode, b.toNat_lt]
theorem decode_uint8_eq (bs : List Bool) : decode .uint8 bs = (BitCodec.decode (α := UInt8) bs).map fun (b, r) => (.nat b.toNat, r) := by
  rw [bitCodec_decode_uint8_eq]; change (if bs.length < 8 then none else some (FVal.nat (bitsToNat (bs.take 8)), bs.drop 8)) = _
  split_ifs with hlt; · rfl
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, FVal.nat.injEq]
    have hlen : (bs.take 8).length = 8 := by simp; omega
    have hlt8 := bitsToNat_lt_pow (bs.take 8); rw [hlen] at hlt8
    exact ⟨Eq.symm (by change bitsToNat (bs.take 8) % 256 = bitsToNat (bs.take 8); exact Nat.mod_eq_of_lt (by omega)), trivial⟩
theorem encode_uint32_eq (x : UInt32) : encode .uint32 (.nat x.toNat) = some (BitCodec.encode x) := by simp [encode, x.toNat_lt]
theorem decode_uint32_eq (bs : List Bool) : decode .uint32 bs = (BitCodec.decode (α := UInt32) bs).map fun (x, r) => (.nat x.toNat, r) := by
  rw [bitCodec_decode_uint32_eq]; change (if bs.length < 32 then none else some (FVal.nat (bitsToNat (bs.take 32)), bs.drop 32)) = _
  split_ifs with hlt; · rfl
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, FVal.nat.injEq]
    have hlen : (bs.take 32).length = 32 := by simp; omega
    have hlt32 := bitsToNat_lt_pow (bs.take 32); rw [hlen] at hlt32
    exact ⟨Eq.symm (by change bitsToNat (bs.take 32) % 2 ^ 32 = bitsToNat (bs.take 32); exact Nat.mod_eq_of_lt (by omega)), trivial⟩
theorem encode_bytes_eq (xs : List UInt8) : encode .bytes (.bytes xs) = some (BitCodec.encode xs) := rfl
theorem decode_bytes_eq (bs : List Bool) : decode .bytes bs = (BitCodec.decode (α := List UInt8) bs).map fun (xs, r) => (.bytes xs, r) := rfl
theorem encode_fixedBytes_eq {len : Nat} (v : List.Vector UInt8 len) : encode (.fixedBytes len) (.bytes v.toList) = some (BitCodec.encode v) := by simp [encode]; rfl
theorem decode_fixedBytes_eq (len : Nat) (bs : List Bool) :
    decode (.fixedBytes len) bs = (BitCodec.decode (α := List.Vector UInt8 len) bs).map fun (v, r) => (.bytes v.toList, r) := rfl

theorem encode_opt_eq {α : Type} [BitCodec α] {s : WireSchema} {toF : α → FVal}
    (hEnc : ∀ a, encode s (toF a) = some (BitCodec.encode a)) (o : Option α) :
    encode (.opt s) (match o with | none => .tagged 0 .unit | some a => .tagged 1 (toF a)) = some (BitCodec.encode o) := by
  cases o with | none => rfl | some a => simp [encode, hEnc a]; rfl
theorem decode_opt_eq {α : Type} [BitCodec α] {s : WireSchema} {toF : α → FVal}
    (hDec : ∀ bs, decode s bs = (BitCodec.decode (α := α) bs).map fun (a, r) => (toF a, r)) (bs : List Bool) :
    decode (.opt s) bs = (BitCodec.decode (α := Option α) bs).map fun (o, r) => (match o with | none => .tagged 0 .unit | some a => .tagged 1 (toF a), r) := by
  cases bs with | nil => rfl | cons b tail => cases b with | false => rfl | true =>
    change (decode s tail).map (fun p => (FVal.tagged 1 p.1, p.2)) = Option.map (fun p : Option α × List Bool => (match p.1 with | none => .tagged 0 .unit | some a => .tagged 1 (toF a), p.2)) ((BitCodec.decode (α := α) tail).map fun p => (some p.1, p.2))
    rw [hDec tail]; cases BitCodec.decode (α := α) tail <;> rfl

theorem encode_sum_eq {α β : Type} [BitCodec α] [BitCodec β] {sa sb : WireSchema} {toA : α → FVal} {toB : β → FVal}
    (hA : ∀ a, encode sa (toA a) = some (BitCodec.encode a)) (hB : ∀ b, encode sb (toB b) = some (BitCodec.encode b)) (x : α ⊕ β) :
    encode (.sum sa sb) (match x with | .inl a => .tagged 0 (toA a) | .inr b => .tagged 1 (toB b)) = some (BitCodec.encode x) := by
  cases x with | inl a => simp [encode, hA a]; rfl | inr b => simp [encode, hB b]; rfl
theorem decode_sum_eq {α β : Type} [BitCodec α] [BitCodec β] {sa sb : WireSchema} {toA : α → FVal} {toB : β → FVal}
    (hA : ∀ bs, decode sa bs = (BitCodec.decode (α := α) bs).map fun (a, r) => (toA a, r))
    (hB : ∀ bs, decode sb bs = (BitCodec.decode (α := β) bs).map fun (b, r) => (toB b, r)) (bs : List Bool) :
    decode (.sum sa sb) bs = (BitCodec.decode (α := α ⊕ β) bs).map fun (x, r) => (match x with | .inl a => .tagged 0 (toA a) | .inr b => .tagged 1 (toB b), r) := by
  cases bs with | nil => rfl | cons flag tail => cases flag with
    | false => change (decode sa tail).map (fun p => (FVal.tagged 0 p.1, p.2)) = Option.map (fun p : (α ⊕ β) × List Bool => (match p.1 with | .inl a => .tagged 0 (toA a) | .inr b => .tagged 1 (toB b), p.2)) ((BitCodec.decode (α := α) tail).map fun p => (.inl p.1, p.2))
               rw [hA tail]; cases BitCodec.decode (α := α) tail <;> rfl
    | true => change (decode sb tail).map (fun p => (FVal.tagged 1 p.1, p.2)) = Option.map (fun p : (α ⊕ β) × List Bool => (match p.1 with | .inl a => .tagged 0 (toA a) | .inr b => .tagged 1 (toB b), p.2)) ((BitCodec.decode (α := β) tail).map fun p => (.inr p.1, p.2))
              rw [hB tail]; cases BitCodec.decode (α := β) tail <;> rfl

theorem encode_pair_eq {α β : Type} [BitCodec α] [BitCodec β] {sa sb : WireSchema} {toA : α → FVal} {toB : β → FVal}
    (hA : ∀ a, encode sa (toA a) = some (BitCodec.encode a)) (hB : ∀ b, encode sb (toB b) = some (BitCodec.encode b)) (p : α × β) :
    encode (.pair sa sb) (.tuple [toA p.1, toB p.2]) = some (BitCodec.encode p) := by simp [encode, hA p.1, hB p.2]; rfl
theorem decode_pair_eq {α β : Type} [BitCodec α] [BitCodec β] {sa sb : WireSchema} {toA : α → FVal} {toB : β → FVal}
    (hA : ∀ bs, decode sa bs = (BitCodec.decode (α := α) bs).map fun (a, r) => (toA a, r))
    (hB : ∀ bs, decode sb bs = (BitCodec.decode (α := β) bs).map fun (b, r) => (toB b, r)) (bs : List Bool) :
    decode (.pair sa sb) bs = (BitCodec.decode (α := α × β) bs).map fun (p, r) => (.tuple [toA p.1, toB p.2], r) := by
  change (match decode sa bs with | none => none | some (va, r1) => (decode sb r1).map fun (vb, r2) => (FVal.tuple [va, vb], r2)) =
    Option.map _ (do let (a, r1) ← BitCodec.decode (α := α) bs; let (b, r2) ← BitCodec.decode (α := β) r1; some ((a, b), r2))
  rw [hA bs]; cases BitCodec.decode (α := α) bs with | none => rfl | some pa => dsimp only [Option.map_some, bind, Option.bind]; rw [hB pa.2]; cases BitCodec.decode (α := β) pa.2 <;> rfl

theorem encode_list_eq {α : Type} [BitCodec α] {s : WireSchema} {toF : α → FVal}
    (hEnc : ∀ a, encode s (toF a) = some (BitCodec.encode a)) (xs : List α) :
    encode (.list s) (.list (xs.map toF)) = some (BitCodec.encode xs) := by
  induction xs with | nil => rfl | cons x xs ih =>
    simp only [List.map_cons, encode, encodeListAux, hEnc x]
    change (encode (.list s) (.list (xs.map toF))).map (fun bxs => true :: (BitCodec.encode x ++ bxs)) = _; rw [ih]; rfl
theorem decode_list_eq {α : Type} [BitCodec α] {s : WireSchema} {toF : α → FVal}
    (hDec : ∀ bs, decode s bs = (BitCodec.decode (α := α) bs).map fun (a, r) => (toF a, r)) (bs : List Bool) :
    decode (.list s) bs = (BitCodec.decode (α := List α) bs).map fun (xs, r) => (.list (xs.map toF), r) := by
  have hAux : ∀ (fuel : Nat) (l : List Bool), decodeListAux (decode s) fuel l =
      (MainSecurity.instBitCodecList.decodeList (α := α) fuel l).map fun (xs, r) => (xs.map toF, r) := by
    intro fuel; induction fuel with | zero => intro _; rfl | succ f ih => intro l; match l with
      | [] | false :: _ => rfl
      | true :: tail => simp only [decodeListAux, MainSecurity.instBitCodecList.decodeList, hDec tail]
                        cases BitCodec.decode (α := α) tail with | none => rfl | some pa => dsimp only [Option.map_some, bind, Option.bind]; rw [ih pa.2]; cases MainSecurity.instBitCodecList.decodeList (α := α) f pa.2 <;> rfl
  change (decodeListAux (decode s) bs.length bs).map (fun p => (FVal.list p.1, p.2)) =
    Option.map (fun p : List α × List Bool => (FVal.list (p.1.map toF), p.2)) (MainSecurity.instBitCodecList.decodeList (α := α) bs.length bs)
  rw [hAux bs.length bs]; cases MainSecurity.instBitCodecList.decodeList (α := α) bs.length bs <;> rfl

theorem encode_natTagged_eq (branches : List WireSchema) {t : Nat} {s : WireSchema}
    (hget : branches[t]? = some s) {v : FVal} {bv : List Bool} (hEnc : encode s v = some bv) :
    encode (.natTagged branches) (.tagged t v) = some (BitCodec.encode t ++ bv) := by simp [encode, encodeBranch_eq, hget, hEnc]
theorem decode_natTagged_eq (branches : List WireSchema) (bs : List Bool) :
    decode (.natTagged branches) bs =
      match BitCodec.decode (α := Nat) bs with
      | none => none
      | some (t, r1) => match branches[t]? with | none => none | some s => (decode s r1).map fun (v, r2) => (.tagged t v, r2) := by
  simp only [decode, decodeCore, decodeCoreBranch_eq]; cases BitCodec.decode (α := Nat) bs with | none => rfl | some pt => dsimp only; cases branches[pt.1]? <;> rfl

theorem encode_nat_length (n : Nat) : (BitCodec.encode n).length = 2 * (natToBits n).length + 2 := by
  change (((natToBits n).flatMap fun b => [true, b]) ++ [false, false]).length = _
  have hAux : ∀ l : List Bool, (l.flatMap fun b => [true, b]).length = 2 * l.length := by intro l; induction l with | nil => simp | cons _ _ ih => simp [ih]; omega
  simp [hAux]
theorem encode_nat_length_le {n k : Nat} (h : n < 2 ^ k) : (BitCodec.encode n).length ≤ 2 * k + 2 := by rw [encode_nat_length]; have := natToBits_length_le_of_lt_pow h; omega
theorem encode_bytes_length (xs : List UInt8) : (BitCodec.encode xs).length = 9 * xs.length + 1 := bitCodec_encode_bytes_length xs
theorem encode_fixedBytes_length {len : Nat} {xs : List UInt8} (h : xs.length = len) : (xs.flatMap BitCodec.encode).length = 8 * len := bitCodec_encode_fixedBytes_length (⟨xs, h⟩ : List.Vector UInt8 len)

/-! ## 5. Little-Endian Word-Buffer Algebra (`memBit` ↔ `packBits` / `unpackWords`) -/

@[expose] def memBit (w : Nat) (mem : Nat → Nat) (bufPtr bitPos : Nat) : Bool := (mem (bufPtr + bitPos / w)).testBit (bitPos % w)
@[expose] def BufFits (w : Nat) (mem : Nat → Nat) (bufPtr nWords : Nat) : Prop := ∀ j < nWords, Fits w (mem (bufPtr + j))
@[expose] def BufZeroTail (w : Nat) (mem : Nat → Nat) (bufPtr bitPos nWords : Nat) : Prop := ∀ i, bitPos ≤ i → i < nWords * w → memBit w mem bufPtr i = false
@[expose] def BufSliceEq (w : Nat) (mem : Nat → Nat) (bufPtr bitPos : Nat) (bs : List Bool) : Prop := ∀ k (hk : k < bs.length), memBit w mem bufPtr (bitPos + k) = bs[k]

theorem wordsFor_pos_mul {w n : Nat} (hw : 0 < w) : n ≤ wordsFor w n * w := by
  have hne : w ≠ 0 := by omega
  simp only [wordsFor, hne, ↓reduceIte]; have := Nat.div_add_mod (n + w - 1) w; have := Nat.mod_lt (n + w - 1) hw
  have : w * ((n + w - 1) / w) = (n + w - 1) / w * w := Nat.mul_comm _ _; omega

theorem wordsFor_mono {w a b : Nat} (hab : a ≤ b) : wordsFor w a ≤ wordsFor w b := by
  unfold wordsFor; split_ifs; exact Nat.le_refl 0; exact Nat.div_le_div_right (by omega)

theorem div_lt_wordsFor {w n i : Nat} (hw : 0 < w) (hi : i < n) : i / w < wordsFor w n :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_le hi (wordsFor_pos_mul hw))

theorem memBit_agree {w bufPtr bitPos : Nat} {mem1 mem2 : Nat → Nat} (h : mem1 (bufPtr + bitPos / w) = mem2 (bufPtr + bitPos / w)) :
    memBit w mem1 bufPtr bitPos = memBit w mem2 bufPtr bitPos := by simp [memBit, h]

theorem bufSliceEq_agree {w bufPtr bitPos : Nat} {mem1 mem2 : Nat → Nat} {bs : List Bool}
    (h : BufSliceEq w mem1 bufPtr bitPos bs) (hEq : ∀ k < bs.length, mem2 (bufPtr + (bitPos + k) / w) = mem1 (bufPtr + (bitPos + k) / w)) :
    BufSliceEq w mem2 bufPtr bitPos bs := fun k hk => by rw [memBit_agree (hEq k hk)]; exact h k hk

theorem bufSliceEq_nil (w : Nat) (mem : Nat → Nat) (bufPtr bitPos : Nat) : BufSliceEq w mem bufPtr bitPos [] := fun _ hk => by cases hk

theorem bufSliceEq_append {w bufPtr bitPos : Nat} {mem : Nat → Nat} {bs1 bs2 : List Bool}
    (h1 : BufSliceEq w mem bufPtr bitPos bs1) (h2 : BufSliceEq w mem bufPtr (bitPos + bs1.length) bs2) :
    BufSliceEq w mem bufPtr bitPos (bs1 ++ bs2) := by
  intro k hk; by_cases hlt : k < bs1.length
  · rw [List.getElem_append_left hlt]; exact h1 k hlt
  · rw [List.getElem_append_right (by omega)]
    have hEq : bitPos + k = bitPos + bs1.length + (k - bs1.length) := by omega
    rw [hEq]; exact h2 (k - bs1.length) (by simp at hk; omega)

theorem bufSliceEq_cons {w bufPtr bitPos : Nat} {mem : Nat → Nat} {b : Bool} {bs : List Bool}
    (hb : memBit w mem bufPtr bitPos = b) (hbs : BufSliceEq w mem bufPtr (bitPos + 1) bs) :
    BufSliceEq w mem bufPtr bitPos (b :: bs) := by
  intro k hk; cases k with | zero => simpa using hb | succ k =>
    have hEq : bitPos + (k + 1) = bitPos + 1 + k := by omega
    rw [hEq]; exact hbs k (by simp at hk; omega)

/-- Single-bit OR write into a zero-tailed `w`-bit word buffer preserves `BufFits`, advances
`BufZeroTail`, writes bit `pos`, and preserves all earlier bits `< pos`. -/
theorem memBit_write_bit {w bufPtr pos nWords b : Nat} {mem : Nat → Nat}
    (hw : 0 < w) (hb : b ≤ 1) (hpos : pos < nWords * w)
    (hFits : BufFits w mem bufPtr nWords) (hZero : BufZeroTail w mem bufPtr pos nWords) :
    let addr := bufPtr + pos / w
    let newWord := mem addr ||| (b <<< (pos % w))
    let mem' := Function.update mem addr newWord
    Fits w (b <<< (pos % w)) ∧ Fits w newWord ∧ BufFits w mem' bufPtr nWords ∧
    memBit w mem' bufPtr pos = decide (b = 1) ∧ BufZeroTail w mem' bufPtr (pos + 1) nWords ∧
    (∀ i < pos, memBit w mem' bufPtr i = memBit w mem bufPtr i) := by
  have hDiv : pos / w < nWords := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hMod : pos % w < w := Nat.mod_lt pos hw
  have hShFit : Fits w (b <<< (pos % w)) := shiftLeft_bit_lt_two_pow hb hMod
  have hNewFit : Fits w (mem (bufPtr + pos / w) ||| (b <<< (pos % w))) := or_lt_two_pow (hFits _ hDiv) hShFit
  refine ⟨hShFit, hNewFit, ?_, ?_, ?_, ?_⟩
  · intro j hj; by_cases hje : j = pos / w
    · subst hje; simp only [Function.update_self]; exact hNewFit
    · rw [Function.update_of_ne (by omega)]; exact hFits j hj
  · simp only [memBit, Function.update_self, Nat.testBit_or, testBit_shiftLeft_bit _ _ _ hb, decide_true, Bool.true_and]
    have hz : (mem (bufPtr + pos / w)).testBit (pos % w) = false := hZero pos (Nat.le_refl _) hpos
    rw [hz, Bool.false_or]
  · intro i hi1 hi2; simp only [memBit]
    by_cases hde : i / w = pos / w
    · rw [hde, Function.update_self, Nat.testBit_or, testBit_shiftLeft_bit _ _ _ hb]
      have hne : ¬ (i % w = pos % w) := by
        intro hm; have h1 := Nat.div_add_mod i w; have h2 := Nat.div_add_mod pos w; rw [hde, hm] at h1; omega
      have hz : (mem (bufPtr + pos / w)).testBit (i % w) = false := by rw [← hde]; exact hZero i (by omega) hi2
      simp [hz, hne]
    · rw [Function.update_of_ne (by omega)]; exact hZero i (by omega) hi2
  · intro i hi; simp only [memBit]
    by_cases hde : i / w = pos / w
    · rw [hde, Function.update_self, Nat.testBit_or, testBit_shiftLeft_bit _ _ _ hb]
      have hne : ¬ (i % w = pos % w) := by
        intro hm; have h1 := Nat.div_add_mod i w; have h2 := Nat.div_add_mod pos w; rw [hde, hm] at h1; omega
      simp [hne]
    · rw [Function.update_of_ne (by omega)]

theorem packBitsAux_length {w : Nat} (hw : 0 < w) :
    ∀ (fuel : Nat) (bs : List Bool), bs.length ≤ fuel * w → (packBitsAux w fuel bs).length = wordsFor w bs.length
  | 0, bs, hlen => by have h0 : bs.length = 0 := by omega
                      simp [packBitsAux, wordsFor, h0, Nat.div_eq_of_lt (by omega : w - 1 < w)]
  | fuel + 1, [], _ => by have hne : w ≠ 0 := by omega
                          simp [packBitsAux, wordsFor, hne, Nat.div_eq_of_lt (by omega : w - 1 < w)]
  | fuel + 1, b :: bs, hlen => by
      have hne : w ≠ 0 := by omega
      simp only [packBitsAux, List.length_cons]
      have hDropLen : ((b :: bs).drop w).length ≤ fuel * w := by
        simp only [List.length_drop, List.length_cons] at hlen ⊢; have : (fuel + 1) * w = fuel * w + w := Nat.succ_mul fuel w; omega
      rw [packBitsAux_length hw fuel ((b :: bs).drop w) hDropLen]
      simp only [wordsFor, hne, ↓reduceIte, List.length_drop, List.length_cons]
      by_cases hlt : bs.length + 1 ≤ w
      · have hzero : bs.length + 1 - w = 0 := by omega
        rw [hzero, Nat.zero_add, Nat.div_eq_of_lt (by omega : w - 1 < w)]
        have h1 : (bs.length + 1 + w - 1) / w = 1 := by
          have : bs.length + 1 + w - 1 = bs.length + 1 * w := by omega
          rw [this, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt (by omega : bs.length < w)]
        omega
      · have hsub : bs.length + 1 - w + w - 1 + w = bs.length + 1 + w - 1 := by omega
        have hdiv : (bs.length + 1 + w - 1) / w = (bs.length + 1 - w + w - 1) / w + 1 := by rw [← hsub]; exact Nat.add_div_right _ hw
        omega

theorem packBits_length {w : Nat} (hw : 0 < w) (bs : List Bool) : (packBits w bs).length = wordsFor w bs.length :=
  packBitsAux_length hw (wordsFor w bs.length) bs (wordsFor_pos_mul hw)

theorem packBitsAux_getElem {w : Nat} (hw : 0 < w) :
    ∀ (fuel : Nat) (bs : List Bool) (j : Nat) (hj : j < (packBitsAux w fuel bs).length),
      (packBitsAux w fuel bs)[j] = bitsToNat ((bs.drop (j * w)).take w)
  | 0, _, _, hj => by simp [packBitsAux] at hj
  | fuel + 1, [], _, hj => by simp [packBitsAux] at hj
  | fuel + 1, b :: bs, 0, _ => by simp [packBitsAux]
  | fuel + 1, b :: bs, j + 1, hj => by
      simp only [packBitsAux, List.getElem_cons_succ]
      rw [packBitsAux_getElem hw fuel ((b :: bs).drop w) j (by simp [packBitsAux] at hj; exact hj)]
      rw [List.drop_drop, Nat.add_comm w (j * w), ← Nat.succ_mul]

theorem packBits_getElem {w : Nat} (hw : 0 < w) (bs : List Bool) {j : Nat} (hj : j < (packBits w bs).length) :
    (packBits w bs)[j] = bitsToNat ((bs.drop (j * w)).take w) := packBitsAux_getElem hw (wordsFor w bs.length) bs j hj

theorem packBits_fits {w : Nat} (hw : 0 < w) (bs : List Bool) {j : Nat} (hj : j < (packBits w bs).length) : Fits w (packBits w bs)[j] := by
  rw [packBits_getElem hw bs hj]; exact Nat.lt_of_lt_of_le (bitsToNat_lt_pow _) (Nat.pow_le_pow_right (by omega) (List.length_take_le _ _))

theorem mem_eq_packBits_of_buf {w : Nat} (hw : 0 < w) {mem : Nat → Nat} {bufPtr : Nat} {bs : List Bool}
    (hFits : BufFits w mem bufPtr (wordsFor w bs.length)) (hSlice : BufSliceEq w mem bufPtr 0 bs)
    (hZero : BufZeroTail w mem bufPtr bs.length (wordsFor w bs.length)) (j : Nat) (hj : j < wordsFor w bs.length) :
    mem (bufPtr + j) = (packBits w bs)[j]'(by rw [packBits_length hw]; exact hj) := by
  rw [packBits_getElem hw bs (by rw [packBits_length hw]; exact hj)]
  apply Nat.eq_of_testBit_eq; intro b; rw [testBit_bitsToNat]
  by_cases hbw : b < w
  · have hDiv : (j * w + b) / w = j := by rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hbw, Nat.add_zero]
    have hMod : (j * w + b) % w = b := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hbw]
    have hMemBit : (mem (bufPtr + j)).testBit b = memBit w mem bufPtr (j * w + b) := by simp [memBit, hDiv, hMod]
    rw [hMemBit]; by_cases hIn : j * w + b < bs.length
    · have hS := hSlice (j * w + b) hIn; simp only [Nat.zero_add] at hS
      rw [hS, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hbw, List.getElem?_drop, List.getElem?_eq_getElem hIn, Option.getD_some]
    · have hLtTot : j * w + b < wordsFor w bs.length * w := by
        have : (j + 1) * w ≤ wordsFor w bs.length * w := Nat.mul_le_mul_right w (by omega)
        have : (j + 1) * w = j * w + w := Nat.succ_mul j w; omega
      rw [hZero (j * w + b) (by omega) hLtTot, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hbw, List.getElem?_drop, List.getElem?_eq_none (by omega), Option.getD_none]
  · have hMemZero : (mem (bufPtr + j)).testBit b = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hFits j hj) (Nat.pow_le_pow_right (by omega) (by omega)))
    have hTakeLen : ((bs.drop (j * w)).take w).length ≤ b := Nat.le_trans (List.length_take_le _ _) (by omega)
    rw [hMemZero, List.getD_eq_getElem?_getD, List.getElem?_eq_none hTakeLen, Option.getD_none]

theorem ofFn_eq_packBits_of_buf {w : Nat} (hw : 0 < w) {mem : Nat → Nat} {bufPtr : Nat} {bs : List Bool}
    (hFits : BufFits w mem bufPtr (wordsFor w bs.length)) (hSlice : BufSliceEq w mem bufPtr 0 bs)
    (hZero : BufZeroTail w mem bufPtr bs.length (wordsFor w bs.length)) :
    List.ofFn (fun j : Fin (wordsFor w bs.length) => mem (bufPtr + j.val)) = packBits w bs := by
  apply List.ext_getElem; · rw [List.length_ofFn, packBits_length hw]
  · intro j hj1 _; rw [List.getElem_ofFn]; exact mem_eq_packBits_of_buf hw hFits hSlice hZero j (by simpa using hj1)

private theorem flatMap_wordBits_length (w : Nat) (mem : Nat → Nat) (a m : Nat) :
    ((List.range m).flatMap fun i => wordBits w (mem (a + i))).length = m * w := by
  induction m with | zero => simp | succ m ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [wordBits, Nat.succ_mul]

private theorem flatMap_wordBits_getElem {w : Nat} (hw : 0 < w) (mem : Nat → Nat) (a m k : Nat)
    (hk : k < ((List.range m).flatMap fun i => wordBits w (mem (a + i))).length) :
    ((List.range m).flatMap fun i => wordBits w (mem (a + i)))[k] = memBit w mem a k := by
  induction m generalizing k with
  | zero => simp at hk
  | succ m ih =>
      have hk' : k < (m + 1) * w := by rwa [flatMap_wordBits_length] at hk
      simp only [List.range_succ, List.flatMap_append]; by_cases hlt : k < m * w
      · have hL : k < ((List.range m).flatMap fun i => wordBits w (mem (a + i))).length := by rw [flatMap_wordBits_length]; exact hlt
        rw [List.getElem_append_left hL]; exact ih k hL
      · have hL := flatMap_wordBits_length w mem a m
        simp only [List.getElem_append_right (by omega : (List.flatMap (fun i => wordBits w (mem (a + i))) (List.range m)).length ≤ k), hL]
        have hSub : k - m * w < w := by have : (m + 1) * w = m * w + w := Nat.succ_mul m w; omega
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, wordBits, List.getElem_ofFn]
        have hEq : k = w * m + (k - m * w) := by rw [Nat.mul_comm]; omega
        have hDiv : k / w = m := by rw [hEq, Nat.mul_add_div hw, Nat.div_eq_of_lt hSub, Nat.add_zero]
        have hMod : k % w = k - m * w := by conv_lhs => rw [hEq]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hSub]
        simp [memBit, hDiv, hMod]

theorem unpackWords_length {w : Nat} (hw : 0 < w) (mem : Nat → Nat) (a n : Nat) : (unpackWords w mem a n).length = n := by
  unfold unpackWords; rw [List.length_take, flatMap_wordBits_length]; exact Nat.min_eq_left (wordsFor_pos_mul hw)

theorem unpackWords_getElem {w : Nat} (hw : 0 < w) (mem : Nat → Nat) (a n k : Nat)
    (hk : k < (unpackWords w mem a n).length) : (unpackWords w mem a n)[k] = memBit w mem a k := by
  simp only [unpackWords, List.getElem_take]
  exact flatMap_wordBits_getElem hw mem a (wordsFor w n) k (by
    rw [flatMap_wordBits_length]
    have hkn : k < n := by rwa [unpackWords_length hw] at hk
    exact Nat.lt_of_lt_of_le hkn (wordsFor_pos_mul hw))

theorem unpackWords_eq_of_buf {w : Nat} (hw : 0 < w) {mem : Nat → Nat} {bufPtr : Nat} {bs : List Bool}
    (hSlice : BufSliceEq w mem bufPtr 0 bs) : unpackWords w mem bufPtr bs.length = bs := by
  apply List.ext_getElem; · exact unpackWords_length hw mem bufPtr bs.length
  · intro k hk1 hk2; rw [unpackWords_getElem hw mem bufPtr bs.length k hk1]; simpa using hSlice k hk2

theorem bufSliceEq_of_unpackWords {w : Nat} (hw : 0 < w) (mem : Nat → Nat) (bufPtr n : Nat) :
    BufSliceEq w mem bufPtr 0 (unpackWords w mem bufPtr n) := fun k hk => by rw [Nat.zero_add, unpackWords_getElem hw mem bufPtr n k hk]

theorem bufSliceEq_writeWords_packBits {w : Nat} (hw : 0 < w) (mem : Nat → Nat) (bufPtr : Nat) (bs : List Bool) :
    BufSliceEq w (writeWords mem bufPtr (packBits w bs)) bufPtr 0 bs := by
  intro k hk; have hDiv : k / w < (packBits w bs).length := by rw [packBits_length hw]; exact div_lt_wordsFor hw hk
  have hMod : k % w < w := Nat.mod_lt k hw
  have hCond : bufPtr ≤ bufPtr + k / w ∧ bufPtr + k / w < bufPtr + (packBits w bs).length := ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hDiv _⟩
  simp only [Nat.zero_add, memBit, writeWords, hCond, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hDiv, Option.getD_some, packBits_getElem hw bs hDiv,
    testBit_bitsToNat, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hMod, List.getElem?_drop]
  have hIdx : k / w * w + k % w = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k w
  rw [hIdx, List.getElem?_eq_getElem hk, Option.getD_some]

theorem bufFits_writeWords_packBits {w : Nat} (hw : 0 < w) (mem : Nat → Nat) (bufPtr : Nat) (bs : List Bool) :
    BufFits w (writeWords mem bufPtr (packBits w bs)) bufPtr (wordsFor w bs.length) := by
  intro j hj; have hj' : j < (packBits w bs).length := by rwa [packBits_length hw]
  have hCond : bufPtr ≤ bufPtr + j ∧ bufPtr + j < bufPtr + (packBits w bs).length := ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj' _⟩
  simp only [writeWords, hCond, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]; exact packBits_fits hw bs hj'

/-! ## 6. Pure Step-Safety Kernel & `ExecAt` Combinators -/

/-- Pure-instruction host safety predicate matching `Interpreter.VMInstrSafe` field-for-field when
`fba = vmBase + layout.frameBase` and `csc = layout.frameBase - layout.callStackBase`. -/
@[expose] def PureInstrSafe (w fba csc : Nat) (st : VMState) : VMInstr → Prop
  | .const d _ => Fits w (fba + st.fp + d)
  | .mov d s => Fits w (fba + st.fp + d) ∧ Fits w (fba + st.fp + s)
  | .bin op d a b => Fits w (fba + st.fp + d) ∧ Fits w (fba + st.fp + a) ∧ Fits w (fba + st.fp + b) ∧ Fits w (op.eval (st.reg a) (st.reg b))
  | .load d base off => Fits w (fba + st.fp + d) ∧ Fits w (fba + st.fp + base) ∧ Fits w (fba + (st.reg base + off))
  | .store base off val => Fits w (fba + st.fp + base) ∧ Fits w (fba + st.fp + val) ∧ Fits w (fba + (st.reg base + off))
  | .alloc d nReg => Fits w (fba + st.fp + d) ∧ Fits w (fba + st.fp + nReg) ∧ Fits w (st.hp + st.reg nReg)
  | .jmp _ => True
  | .brEq a b _ | .brLt a b _ => Fits w (fba + st.fp + a) ∧ Fits w (fba + st.fp + b)
  | .call _ frameOff => 3 * (st.callStack.length + 1) ≤ csc ∧ Fits w (st.fp + frameOff)
  | .ret => st.callStack ≠ [] ∧ 3 * st.callStack.length ≤ csc
  | _ => False

/-- Static word-width fit predicate for structured pure `Stmt`s. -/
@[expose] def StmtFitsW (w : Nat) : Stmt → Prop
  | .skip => True
  | .const d imm => Fits w d ∧ Fits w imm
  | .mov d s => Fits w d ∧ Fits w s
  | .bin _ d a b => Fits w d ∧ Fits w a ∧ b < 2 ^ 32
  | .load d base off => Fits w d ∧ Fits w base ∧ Fits w off
  | .store base off val => Fits w base ∧ Fits w off ∧ Fits w val
  | .alloc d nReg => Fits w d ∧ Fits w nReg
  | .seq s1 s2 => StmtFitsW w s1 ∧ StmtFitsW w s2
  | .iteEq a b sT sE | .iteLt a b sT sE => Fits w a ∧ Fits w b ∧ StmtFitsW w sT ∧ StmtFitsW w sE
  | .whileLt a b body | .whileNeq a b body => Fits w a ∧ Fits w b ∧ StmtFitsW w body
  | .call fnId frameOff => Fits w fnId ∧ Fits w frameOff
  | _ => False

theorem compileStmt_instrFitsW {w basePC : Nat} {s : Stmt} (hS : StmtFitsW w s) (hPC : Fits w (basePC + stmtCodeLen s)) :
    ∀ ins ∈ compileStmt basePC s, instrFitsW w ins := by
  induction s generalizing basePC with
  | skip => intro _ h; cases h
  | const _ _ | mov _ _ | bin _ _ _ _ | load _ _ _ | store _ _ _ | alloc _ _ | call _ _ =>
      intro _ h; simp [compileStmt] at h; subst h; exact hS
  | seq s1 s2 ih1 ih2 =>
      intro ins h; simp only [compileStmt, List.mem_append] at h; simp only [stmtCodeLen] at hPC
      rcases h with h1 | h2
      · exact ih1 hS.1 (Nat.lt_of_le_of_lt (by omega) hPC) ins h1
      · exact ih2 hS.2 (by simpa [Nat.add_assoc] using hPC) ins h2
  | iteEq _ _ _ _ ihT ihE | iteLt _ _ _ _ ihT ihE =>
      intro ins h; simp only [compileStmt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h; simp only [stmtCodeLen] at hPC
      rcases h with ((rfl | hE) | rfl) | hT
      · exact ⟨hS.1, hS.2.1, Nat.lt_of_le_of_lt (by omega) hPC⟩
      · exact ihE hS.2.2.2 (Nat.lt_of_le_of_lt (by omega) hPC) ins hE
      · exact Nat.lt_of_le_of_lt (by omega) hPC
      · exact ihT hS.2.2.1 (Nat.lt_of_le_of_lt (by omega) hPC) ins hT
  | whileLt _ _ _ ih =>
      intro ins h; simp only [compileStmt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h; simp only [stmtCodeLen] at hPC
      rcases h with ((rfl | rfl) | hB) | rfl
      · exact ⟨hS.1, hS.2.1, Nat.lt_of_le_of_lt (by omega) hPC⟩
      · exact Nat.lt_of_le_of_lt (by omega) hPC
      · exact ih hS.2.2 (Nat.lt_of_le_of_lt (by omega) hPC) ins hB
      · exact Nat.lt_of_le_of_lt (by omega) hPC
  | whileNeq _ _ _ ih =>
      intro ins h; simp only [compileStmt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h; simp only [stmtCodeLen] at hPC
      rcases h with (rfl | hB) | rfl
      · exact ⟨hS.1, hS.2.1, Nat.lt_of_le_of_lt (by omega) hPC⟩
      · exact ih hS.2.2 (Nat.lt_of_le_of_lt (by omega) hPC) ins hB
      · exact Nat.lt_of_le_of_lt (by omega) hPC
  | _ => cases hS

theorem compileFunc_instrFitsW {w : Nat} {body : Stmt} (hS : StmtFitsW w body) (hLen : Fits w (stmtCodeLen body + 1)) :
    ∀ ins ∈ (compileFunc body).toList, instrFitsW w ins := by
  intro ins h; simp only [compileFunc, List.toList_toArray, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with hB | rfl
  · exact compileStmt_instrFitsW hS (by rw [Nat.zero_add]; exact Nat.lt_of_le_of_lt (by omega) hLen) ins hB
  · trivial

@[expose] def pureStep (w : Nat) (prog : VMProg) (st : VMState) : Option VMState :=
  match fetchInstr prog st.curFn st.pc with
  | none => none
  | some ins => match ins with
      | .const d imm => if Fits w imm then some { st.setReg d imm with pc := st.pc + 1, steps := st.steps + 1 } else none
      | .mov d s => some { st.setReg d (st.reg s) with pc := st.pc + 1, steps := st.steps + 1 }
      | .bin op d a b => let v := op.eval (st.reg a) (st.reg b); if Fits w v then some { st.setReg d v with pc := st.pc + 1, steps := st.steps + 1 } else none
      | .load d base off => some { st.setReg d (st.mem (st.reg base + off)) with pc := st.pc + 1, steps := st.steps + 1 }
      | .store base off val => some { st.writeMem (st.reg base + off) (st.reg val) with pc := st.pc + 1, steps := st.steps + 1 }
      | .alloc d nReg => some { st.setReg d st.hp with pc := st.pc + 1, hp := st.hp + st.reg nReg, steps := st.steps + 1 }
      | .jmp tgt => some { st with pc := tgt, steps := st.steps + 1 }
      | .brEq a b tgt => some { st with pc := if st.reg a = st.reg b then tgt else st.pc + 1, steps := st.steps + 1 }
      | .brLt a b tgt => some { st with pc := if st.reg a < st.reg b then tgt else st.pc + 1, steps := st.steps + 1 }
      | .call fnId frameOff => some (vmCallEnter fnId frameOff st)
      | .ret => match st.callStack with
          | [] => none
          | (retFn, retPC, oldFP) :: rest => some { st with curFn := retFn, pc := retPC, fp := oldFP, callStack := rest, steps := st.steps + 1 }
      | _ => none

theorem vmStep_of_pureStep {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w : Nat} {prog : VMProg} {st st' : VMState} (h : pureStep w prog st = some st') :
    vmStep (W := W) w prog st = pure (some (.running st')) := by
  unfold pureStep at h; unfold vmStep; cases hf : fetchInstr prog st.curFn st.pc with
  | none => rw [hf] at h; cases h
  | some ins => rw [hf] at h; dsimp only at h ⊢; cases ins with
      | const _ _ | bin _ _ _ _ => dsimp only at h ⊢; split_ifs at h with hfit; simp only [Option.some.injEq] at h; subst h; simp [hfit]
      | ret => cases hcs : st.callStack with | nil => rw [hcs] at h; cases h | cons _ _ => rw [hcs] at h; simp only [Option.some.injEq] at h; subst h; rfl
      | mov _ _ | load _ _ _ | store _ _ _ | alloc _ _ | jmp _ | brEq _ _ _ | brLt _ _ _ | call _ _ => simp only [Option.some.injEq] at h; subst h; rfl
      | rand _ _ | query _ _ _ _ | yieldAdv | bulk _ _ _ _ | stop _ _ _ => cases h

inductive PureStepsSafe (w fba csc : Nat) (prog : VMProg) : Nat → VMState → VMState → Prop where
  | zero (st : VMState) : PureStepsSafe w fba csc prog 0 st st
  | step {k : Nat} {st st1 st2 : VMState} {ins : VMInstr}
      (hFetch : fetchInstr prog st.curFn st.pc = some ins) (hFitFP : Fits w (fba + st.fp))
      (hStack : 3 * st.callStack.length ≤ csc) (hIns : PureInstrSafe w fba csc st ins)
      (hStep : pureStep w prog st = some st1) (hRest : PureStepsSafe w fba csc prog k st1 st2) :
      PureStepsSafe w fba csc prog (k + 1) st st2

theorem PureStepsSafe.trans {w fba csc : Nat} {prog : VMProg} {k1 k2 : Nat} {st0 st1 st2 : VMState}
    (h1 : PureStepsSafe w fba csc prog k1 st0 st1) (h2 : PureStepsSafe w fba csc prog k2 st1 st2) :
    PureStepsSafe w fba csc prog (k1 + k2) st0 st2 := by
  induction h1 with | zero => simpa using h2 | step hF hFP hCS hI hS _ ih => rw [Nat.succ_add]; exact .step hF hFP hCS hI hS (ih h2)

private theorem pureStep_invariants {w : Nat} {prog : VMProg} {st st' : VMState} (h : pureStep w prog st = some st') :
    st'.steps = st.steps + 1 ∧ st'.bulkWords = st.bulkWords ∧ st'.queries = st.queries ∧ st'.bank0 = st.bank0 ∧ st.hp ≤ st'.hp := by
  unfold pureStep at h; cases hf : fetchInstr prog st.curFn st.pc with
  | none => rw [hf] at h; cases h
  | some ins => rw [hf] at h; dsimp only at h; cases ins with
      | const _ _ | bin _ _ _ _ => dsimp only at h; split_ifs at h; simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
      | alloc _ _ => simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, Nat.le_add_right _ _⟩
      | ret => cases hcs : st.callStack with | nil => rw [hcs] at h; cases h | cons _ _ => rw [hcs] at h; simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
      | mov _ _ | load _ _ _ | store _ _ _ | jmp _ | brEq _ _ _ | brLt _ _ _ | call _ _ => simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
      | rand _ _ | query _ _ _ _ | yieldAdv | bulk _ _ _ _ | stop _ _ _ => cases h

theorem PureStepsSafe.invariants {w fba csc k : Nat} {prog : VMProg} {st0 st1 : VMState} (h : PureStepsSafe w fba csc prog k st0 st1) :
    st1.steps = st0.steps + k ∧ st1.bulkWords = st0.bulkWords ∧ st1.queries = st0.queries ∧ st1.bank0 = st0.bank0 ∧ st0.hp ≤ st1.hp := by
  induction h with
  | zero => exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  | step _ _ _ _ hS _ ih =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := pureStep_invariants hS; obtain ⟨i1, i2, i3, i4, i5⟩ := ih
      exact ⟨by omega, by rw [i2, h2], by rw [i3, h3], by rw [i4, h4], Nat.le_trans h5 i5⟩

theorem PureStepsSafe.vmRun_eq {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w fba csc k : Nat} {prog : VMProg} {st0 st1 : VMState} (h : PureStepsSafe w fba csc prog k st0 st1) {fuel : Nat} (hFuel : k ≤ fuel) :
    vmRun (W := W) w prog fuel st0 = vmRun (W := W) w prog (fuel - k) st1 := by
  induction h generalizing fuel with
  | zero => simp
  | @step _ _ _ _ _ _ _ _ _ hS _ ih => cases fuel with | zero => omega | succ f =>
      rw [vmRun_succ, vmStep_of_pureStep hS]; simp only [pure_bind, Nat.succ_sub_succ]; exact ih (by omega)

structure SafeOracle {ι : Type} (W : OracleSpec ι) [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] (w fba csc : Nat) (prog : VMProg) where
  Safe : Nat → VMState → Prop
  hZero : ∀ st, Safe 0 st
  hStep : ∀ fuel st ins st', fetchInstr prog st.curFn st.pc = some ins → Fits w (fba + st.fp) →
    3 * st.callStack.length ≤ csc → PureInstrSafe w fba csc st ins → vmStep (W := W) w prog st = pure (some (.running st')) → Safe fuel st' → Safe (fuel + 1) st

theorem PureStepsSafe.safe_cps {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w fba csc k : Nat} {prog : VMProg} {st0 st1 : VMState} (S : SafeOracle W w fba csc prog)
    (h : PureStepsSafe w fba csc prog k st0 st1) (fuel : Nat) (hCont : k ≤ fuel → S.Safe (fuel - k) st1) : S.Safe fuel st0 := by
  induction h generalizing fuel with
  | zero => exact hCont (Nat.zero_le fuel)
  | step hF hFP hCS hI hS _ ih => cases fuel with | zero => exact S.hZero _ | succ f =>
      exact S.hStep f _ _ _ hF hFP hCS hI (vmStep_of_pureStep hS) (ih f fun hk => by simpa [Nat.succ_sub_succ] using hCont (by omega))

@[expose] def ExecAt (w fba csc : Nat) (prog : VMProg) (fnId basePC : Nat) (s : Stmt)
    (st0 : VMState) (stepB heapB : Nat) (Post : VMState → Prop) : Prop :=
  ∃ k st1, PureStepsSafe w fba csc prog k st0 st1 ∧ k ≤ stepB ∧ st1.hp - st0.hp ≤ heapB ∧
    st1.curFn = fnId ∧ st1.pc = basePC + stmtCodeLen s ∧ st1.fp = st0.fp ∧ st1.callStack = st0.callStack ∧ Post st1

@[expose] def SafePureTriple (w fba csc : Nat) (prog : VMProg) (fnId basePC : Nat) (s : Stmt)
    (Pre : VMState → Prop) (Post : VMState → VMState → Prop) (stepB heapB : VMState → Nat) : Prop :=
  CodeAt prog fnId basePC (compileStmt basePC s) → ∀ st0, Pre st0 → st0.curFn = fnId → st0.pc = basePC →
    ExecAt w fba csc prog fnId basePC s st0 (stepB st0) (heapB st0) (Post st0)

structure SafePureFnSpec (w fba csc : Nat) (prog : VMProg) (fnId : Nat) where
  Pre : VMState → Prop
  Post : VMState → (Nat → Nat) → Nat → Prop
  stepB : VMState → Nat
  heapB : VMState → Nat
  run : ∀ (st0 : VMState) (retFn retPC oldFP : Nat) (cs : List (Nat × Nat × Nat)),
    Pre st0 → st0.curFn = fnId → st0.pc = 0 → st0.callStack = (retFn, retPC, oldFP) :: cs →
    ∃ k st1, PureStepsSafe w fba csc prog k st0 st1 ∧ k ≤ stepB st0 ∧ st1.hp - st0.hp ≤ heapB st0 ∧
      st1.curFn = retFn ∧ st1.pc = retPC ∧ st1.fp = oldFP ∧ st1.callStack = cs ∧ Post st0 st1.mem st1.hp

def mkSafePureFnSpec {w fba csc : Nat} {prog : VMProg} {fnId : Nat} {body : Stmt}
    {Pre : VMState → Prop} {Post : VMState → (Nat → Nat) → Nat → Prop} {stepB heapB : VMState → Nat}
    (hFnDef : prog[fnId]? = some (compileFunc body))
    (hBody : SafePureTriple w fba csc prog fnId 0 body Pre (fun st0 st1 => Post st0 st1.mem st1.hp) stepB heapB)
    (hRetSafe : ∀ st0, Pre st0 → Fits w (fba + st0.fp) ∧ 3 * st0.callStack.length ≤ csc) : SafePureFnSpec w fba csc prog fnId where
  Pre := Pre; Post := Post; stepB := fun st => stepB st + 1; heapB := heapB
  run st0 retFn retPC oldFP cs hP hFn hPC hCS := by
    obtain ⟨k, st1, hSteps, hk, hhp, h1Fn, h1PC, h1FP, h1CS, hPost⟩ := hBody (CodeAt_compileFunc_body hFnDef) st0 hP hFn hPC
    have hRetFetch : fetchInstr prog st1.curFn st1.pc = some .ret := by rw [h1Fn, h1PC, Nat.zero_add]; exact CodeAt_compileFunc_ret hFnDef
    obtain ⟨hFitFP, hStack⟩ := hRetSafe st0 hP; have hCS1 : st1.callStack = (retFn, retPC, oldFP) :: cs := by rw [h1CS, hCS]
    let st2 : VMState := { st1 with curFn := retFn, pc := retPC, fp := oldFP, callStack := cs, steps := st1.steps + 1 }
    have hRetStep : pureStep w prog st1 = some st2 := by unfold pureStep; rw [hRetFetch, hCS1]
    exact ⟨k + 1, st2, hSteps.trans (.step hRetFetch (by rwa [h1FP]) (by rwa [h1CS]) ⟨by rw [hCS1]; simp, by rwa [h1CS]⟩ hRetStep (.zero st2)), by omega, hhp, rfl, rfl, rfl, rfl, hPost⟩

@[expose] def PresOutside2 (mem0 mem1 : Nat → Nat) (lo1 hi1 lo2 hi2 : Nat) : Prop :=
  ∀ a, (a < lo1 ∨ hi1 ≤ a) → (a < lo2 ∨ hi2 ≤ a) → mem1 a = mem0 a
theorem presOutside2_refl (mem : Nat → Nat) (lo1 hi1 lo2 hi2 : Nat) : PresOutside2 mem mem lo1 hi1 lo2 hi2 := fun _ _ _ => rfl
theorem presOutside2_trans {m0 m1 m2 : Nat → Nat} {lo1 hi1 lo2 hi2 : Nat}
    (h1 : PresOutside2 m0 m1 lo1 hi1 lo2 hi2) (h2 : PresOutside2 m1 m2 lo1 hi1 lo2 hi2) : PresOutside2 m0 m2 lo1 hi1 lo2 hi2 :=
  fun a ha1 ha2 => (h2 a ha1 ha2).trans (h1 a ha1 ha2)
theorem presOutside2_mono {m0 m1 : Nat → Nat} {lo1 hi1 lo2 hi2 lo1' hi1' lo2' hi2' : Nat}
    (h : PresOutside2 m0 m1 lo1 hi1 lo2 hi2) (h1 : lo1' ≤ lo1 ∧ hi1 ≤ hi1') (h2 : lo2' ≤ lo2 ∧ hi2 ≤ hi2') :
    PresOutside2 m0 m1 lo1' hi1' lo2' hi2' := fun a ha1 ha2 => h a (by omega) (by omega)
theorem presOutside2_update_left {m : Nat → Nat} {lo1 hi1 lo2 hi2 a v : Nat} (h1 : lo1 ≤ a) (h2 : a < hi1) :
    PresOutside2 m (Function.update m a v) lo1 hi1 lo2 hi2 := fun _ hx1 _ => Function.update_of_ne (by omega) v m
theorem presOutside2_update_right {m : Nat → Nat} {lo1 hi1 lo2 hi2 a v : Nat} (h1 : lo2 ≤ a) (h2 : a < hi2) :
    PresOutside2 m (Function.update m a v) lo1 hi1 lo2 hi2 := fun _ _ hx2 => Function.update_of_ne (by omega) v m

theorem reg_setReg_self (st : VMState) (d v : Nat) : (st.setReg d v).reg d = v := by simp [VMState.setReg, VMState.reg]
theorem reg_setReg_ne (st : VMState) {d r : Nat} (hne : r ≠ d) (v : Nat) : (st.setReg d v).reg r = st.reg r := by simp [VMState.setReg, VMState.reg, Function.update, hne]
theorem reg_writeMem_of_ne (st : VMState) {a r : Nat} (hne : st.fp + r ≠ a) (v : Nat) : (st.writeMem a v).reg r = st.reg r := by simp [VMState.writeMem, VMState.reg, Function.update, hne]

theorem shr_and_one_eq_testBit (x k : Nat) : (x >>> k) &&& 1 = if x.testBit k then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  cases h : (x / 2 ^ k) % 2 with
  | zero => simp
  | succ n =>
      have := Nat.mod_lt (x / 2 ^ k) (by omega : 0 < 2)
      have hn : n = 0 := by omega
      subst hn; simp

theorem fit_reg {w fba fp maxR r : Nat} (h : Fits w (fba + fp + maxR)) (hr : r ≤ maxR) : Fits w (fba + fp + r) := Nat.lt_of_le_of_lt (by omega) h
theorem fit_const {w c : Nat} (hw : 64 ≤ w) (hc : c < 2 ^ 64) : Fits w c := Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) hw)

section ExecComb
variable {w fba csc : Nat} {prog : VMProg} {fnId basePC : Nat} {st0 : VMState} {Post : VMState → Prop}

theorem exec_weaken {s : Stmt} {k1 h1 k2 h2 : Nat} {P Q : VMState → Prop}
    (h : ExecAt w fba csc prog fnId basePC s st0 k1 h1 P) (hk : k1 ≤ k2) (hh : h1 ≤ h2) (hPQ : ∀ st1, P st1 → Q st1) :
    ExecAt w fba csc prog fnId basePC s st0 k2 h2 Q := by
  obtain ⟨k, st1, hs, hkle, hhle, h1, h2, h3, h4, hp⟩ := h; exact ⟨k, st1, hs, Nat.le_trans hkle hk, Nat.le_trans hhle hh, h1, h2, h3, h4, hPQ st1 hp⟩

theorem exec_tighten {s : Stmt} {k1 h1 k2 h2 : Nat} {P Q : VMState → Prop}
    (h : ExecAt w fba csc prog fnId basePC s st0 k1 h1 P)
    (hPQ : ∀ st1, P st1 → st1.steps - st0.steps ≤ k2 ∧ st1.hp - st0.hp ≤ h2 ∧ Q st1) :
    ExecAt w fba csc prog fnId basePC s st0 k2 h2 Q := by
  obtain ⟨k, st1, hs, _, _, h1, h2, h3, h4, hp⟩ := h; have hInv := hs.invariants; obtain ⟨hk, hh, hq⟩ := hPQ st1 hp
  exact ⟨k, st1, hs, by omega, hh, h1, h2, h3, h4, hq⟩

theorem exec_skip (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hP : Post st0) :
    ExecAt w fba csc prog fnId basePC .skip st0 0 0 Post :=
  ⟨0, st0, .zero st0, Nat.le_refl _, by simp, hFn, by simp [stmtCodeLen, hPC], rfl, rfl, hP⟩

private theorem fetch_atomic {s : Stmt} {ins : VMInstr} (hCode : CodeAt prog fnId basePC (compileStmt basePC s)) (hEq : compileStmt basePC s = [ins]) :
    fetchInstr prog fnId basePC = some ins := by rw [hEq] at hCode; exact hCode.singleton

theorem exec_seq {s1 s2 : Stmt} {k1 h1 k2 h2 : Nat} {Mid : VMState → Prop}
    (h1Exec : ExecAt w fba csc prog fnId basePC s1 st0 k1 h1 Mid)
    (h2Exec : ∀ st1, Mid st1 → st1.curFn = fnId → st1.pc = basePC + stmtCodeLen s1 →
      st1.fp = st0.fp → st1.callStack = st0.callStack → st0.hp ≤ st1.hp → st1.hp - st0.hp ≤ h1 →
      st0.steps ≤ st1.steps → st1.steps - st0.steps ≤ k1 → st1.bank0 = st0.bank0 →
      ExecAt w fba csc prog fnId (basePC + stmtCodeLen s1) s2 st1 k2 h2 Post) :
    ExecAt w fba csc prog fnId basePC (.seq s1 s2) st0 (k1 + k2) (h1 + h2) Post := by
  obtain ⟨m1, st1, hs1, hm1, hhp1, hFn1, hPC1, hFP1, hCS1, hMid⟩ := h1Exec; have hInv1 := hs1.invariants
  obtain ⟨m2, st2, hs2, hm2, hhp2, hFn2, hPC2, hFP2, hCS2, hPost⟩ :=
    h2Exec st1 hMid hFn1 hPC1 hFP1 hCS1 hInv1.2.2.2.2 hhp1 (by omega) (by omega) hInv1.2.2.2.1
  have hInv2 := hs2.invariants
  exact ⟨m1 + m2, st2, hs1.trans hs2, by omega, by omega, hFn2, by simp only [stmtCodeLen]; omega, by rw [hFP2, hFP1], by rw [hCS2, hCS1], hPost⟩

theorem exec_step_one {s : Stmt} {ins : VMInstr} {st1 : VMState} {heapB : Nat}
    (hFetch : fetchInstr prog st0.curFn st0.pc = some ins) (hFP : Fits w (fba + st0.fp)) (hCS : 3 * st0.callStack.length ≤ csc)
    (hIns : PureInstrSafe w fba csc st0 ins) (hStep : pureStep w prog st0 = some st1) (hHp : st1.hp - st0.hp ≤ heapB)
    (hFn1 : st1.curFn = fnId) (hPC1 : st1.pc = basePC + stmtCodeLen s) (hFP1 : st1.fp = st0.fp) (hCS1 : st1.callStack = st0.callStack) (hPost : Post st1) :
    ExecAt w fba csc prog fnId basePC s st0 1 heapB Post :=
  ⟨1, st1, .step hFetch hFP hCS hIns hStep (.zero st1), Nat.le_refl _, hHp, hFn1, hPC1, hFP1, hCS1, hPost⟩

theorem exec_const {d imm : Nat} (hCode : CodeAt prog fnId basePC (compileStmt basePC (.const d imm))) (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hFP : Fits w (fba + st0.fp)) (hCS : 3 * st0.callStack.length ≤ csc) (hD : Fits w (fba + st0.fp + d)) (hImm : Fits w imm)
    (hPost : Post { st0.setReg d imm with pc := basePC + 1, steps := st0.steps + 1 }) : ExecAt w fba csc prog fnId basePC (.const d imm) st0 1 0 Post := by
  have hF : fetchInstr prog st0.curFn st0.pc = some (.const d imm) := by rw [hFn, hPC]; exact fetch_atomic hCode rfl
  let st1 := { st0.setReg d imm with pc := basePC + 1, steps := st0.steps + 1 }
  exact exec_step_one (st1 := st1) hF hFP hCS hD (by unfold pureStep; rw [hF]; simp [hImm, hPC, st1]) (by simp [st1, VMState.setReg]) hFn (by simp [stmtCodeLen, st1]) rfl rfl hPost

theorem exec_mov {d s : Nat} (hCode : CodeAt prog fnId basePC (compileStmt basePC (.mov d s))) (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hFP : Fits w (fba + st0.fp)) (hCS : 3 * st0.callStack.length ≤ csc) (hD : Fits w (fba + st0.fp + d)) (hS : Fits w (fba + st0.fp + s))
    (hPost : Post { st0.setReg d (st0.reg s) with pc := basePC + 1, steps := st0.steps + 1 }) : ExecAt w fba csc prog fnId basePC (.mov d s) st0 1 0 Post := by
  have hF : fetchInstr prog st0.curFn st0.pc = some (.mov d s) := by rw [hFn, hPC]; exact fetch_atomic hCode rfl
  let st1 := { st0.setReg d (st0.reg s) with pc := basePC + 1, steps := st0.steps + 1 }
  exact exec_step_one (st1 := st1) hF hFP hCS ⟨hD, hS⟩ (by unfold pureStep; rw [hF]; simp [hPC, st1]) (by simp [st1, VMState.setReg]) hFn (by simp [stmtCodeLen, st1]) rfl rfl hPost

theorem exec_bin {op : RAMBinOp} {d a b : Nat} (hCode : CodeAt prog fnId basePC (compileStmt basePC (.bin op d a b))) (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hFP : Fits w (fba + st0.fp)) (hCS : 3 * st0.callStack.length ≤ csc) (hD : Fits w (fba + st0.fp + d)) (hA : Fits w (fba + st0.fp + a)) (hB : Fits w (fba + st0.fp + b))
    (hV : Fits w (op.eval (st0.reg a) (st0.reg b))) (hPost : Post { st0.setReg d (op.eval (st0.reg a) (st0.reg b)) with pc := basePC + 1, steps := st0.steps + 1 }) :
    ExecAt w fba csc prog fnId basePC (.bin op d a b) st0 1 0 Post := by
  have hF : fetchInstr prog st0.curFn st0.pc = some (.bin op d a b) := by rw [hFn, hPC]; exact fetch_atomic hCode rfl
  let st1 := { st0.setReg d (op.eval (st0.reg a) (st0.reg b)) with pc := basePC + 1, steps := st0.steps + 1 }
  exact exec_step_one (st1 := st1) hF hFP hCS ⟨hD, hA, hB, hV⟩ (by unfold pureStep; rw [hF]; simp [hV, hPC, st1]) (by simp [st1, VMState.setReg]) hFn (by simp [stmtCodeLen, st1]) rfl rfl hPost

theorem exec_load {d base off : Nat} (hCode : CodeAt prog fnId basePC (compileStmt basePC (.load d base off))) (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hFP : Fits w (fba + st0.fp)) (hCS : 3 * st0.callStack.length ≤ csc) (hD : Fits w (fba + st0.fp + d)) (hB : Fits w (fba + st0.fp + base))
    (hAddr : Fits w (fba + (st0.reg base + off))) (hPost : Post { st0.setReg d (st0.mem (st0.reg base + off)) with pc := basePC + 1, steps := st0.steps + 1 }) :
    ExecAt w fba csc prog fnId basePC (.load d base off) st0 1 0 Post := by
  have hF : fetchInstr prog st0.curFn st0.pc = some (.load d base off) := by rw [hFn, hPC]; exact fetch_atomic hCode rfl
  let st1 := { st0.setReg d (st0.mem (st0.reg base + off)) with pc := basePC + 1, steps := st0.steps + 1 }
  exact exec_step_one (st1 := st1) hF hFP hCS ⟨hD, hB, hAddr⟩ (by unfold pureStep; rw [hF]; simp [hPC, st1]) (by simp [st1, VMState.setReg]) hFn (by simp [stmtCodeLen, st1]) rfl rfl hPost

theorem exec_store {base off val : Nat} (hCode : CodeAt prog fnId basePC (compileStmt basePC (.store base off val))) (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hFP : Fits w (fba + st0.fp)) (hCS : 3 * st0.callStack.length ≤ csc) (hB : Fits w (fba + st0.fp + base)) (hV : Fits w (fba + st0.fp + val))
    (hAddr : Fits w (fba + (st0.reg base + off))) (hPost : Post { st0.writeMem (st0.reg base + off) (st0.reg val) with pc := basePC + 1, steps := st0.steps + 1 }) :
    ExecAt w fba csc prog fnId basePC (.store base off val) st0 1 0 Post := by
  have hF : fetchInstr prog st0.curFn st0.pc = some (.store base off val) := by rw [hFn, hPC]; exact fetch_atomic hCode rfl
  let st1 := { st0.writeMem (st0.reg base + off) (st0.reg val) with pc := basePC + 1, steps := st0.steps + 1 }
  exact exec_step_one (st1 := st1) hF hFP hCS ⟨hB, hV, hAddr⟩ (by unfold pureStep; rw [hF]; simp [hPC, st1]) (by simp [st1, VMState.writeMem]) hFn (by simp [stmtCodeLen, st1]) rfl rfl hPost

theorem exec_alloc {d nReg : Nat} (hCode : CodeAt prog fnId basePC (compileStmt basePC (.alloc d nReg))) (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hFP : Fits w (fba + st0.fp)) (hCS : 3 * st0.callStack.length ≤ csc) (hD : Fits w (fba + st0.fp + d)) (hN : Fits w (fba + st0.fp + nReg))
    (hHp : Fits w (st0.hp + st0.reg nReg)) (hPost : Post { st0.setReg d st0.hp with pc := basePC + 1, hp := st0.hp + st0.reg nReg, steps := st0.steps + 1 }) :
    ExecAt w fba csc prog fnId basePC (.alloc d nReg) st0 1 (st0.reg nReg) Post := by
  have hF : fetchInstr prog st0.curFn st0.pc = some (.alloc d nReg) := by rw [hFn, hPC]; exact fetch_atomic hCode rfl
  let st1 := { st0.setReg d st0.hp with pc := basePC + 1, hp := st0.hp + st0.reg nReg, steps := st0.steps + 1 }
  exact exec_step_one (st1 := st1) hF hFP hCS ⟨hD, hN, hHp⟩ (by unfold pureStep; rw [hF]; simp [hPC, st1]) (by simp [st1]) hFn (by simp [stmtCodeLen, st1]) rfl rfl hPost

private theorem exec_seq_atomic0 {s1 s2 : Stmt} {st1 : VMState} {k2 h2 : Nat}
    (hLen : stmtCodeLen s1 = 1) (h1Exec : ExecAt w fba csc prog fnId basePC s1 st0 1 0 (· = st1))
    (h2Exec : ExecAt w fba csc prog fnId (basePC + 1) s2 st1 k2 h2 Post) : ExecAt w fba csc prog fnId basePC (.seq s1 s2) st0 (1 + k2) h2 Post := by
  simpa [Nat.zero_add] using exec_seq h1Exec fun _ heq _ _ _ _ _ _ _ _ _ => by subst heq; rw [hLen]; exact h2Exec

theorem exec_const_seq {d imm : Nat} {s2 : Stmt} {k2 h2 : Nat} (hCode : CodeAt prog fnId basePC (compileStmt basePC (.seq (.const d imm) s2)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hFP : Fits w (fba + st0.fp)) (hCS : 3 * st0.callStack.length ≤ csc) (hD : Fits w (fba + st0.fp + d)) (hImm : Fits w imm)
    (hRest : ExecAt w fba csc prog fnId (basePC + 1) s2 { st0.setReg d imm with pc := basePC + 1, steps := st0.steps + 1 } k2 h2 Post) :
    ExecAt w fba csc prog fnId basePC (.seq (.const d imm) s2) st0 (1 + k2) h2 Post :=
  exec_seq_atomic0 rfl (exec_const (Post := (· = _)) (CodeAt_seq_left hCode) hFn hPC hFP hCS hD hImm rfl) hRest

theorem exec_mov_seq {d s : Nat} {s2 : Stmt} {k2 h2 : Nat} (hCode : CodeAt prog fnId basePC (compileStmt basePC (.seq (.mov d s) s2)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hFP : Fits w (fba + st0.fp)) (hCS : 3 * st0.callStack.length ≤ csc) (hD : Fits w (fba + st0.fp + d)) (hS : Fits w (fba + st0.fp + s))
    (hRest : ExecAt w fba csc prog fnId (basePC + 1) s2 { st0.setReg d (st0.reg s) with pc := basePC + 1, steps := st0.steps + 1 } k2 h2 Post) :
    ExecAt w fba csc prog fnId basePC (.seq (.mov d s) s2) st0 (1 + k2) h2 Post :=
  exec_seq_atomic0 rfl (exec_mov (Post := (· = _)) (CodeAt_seq_left hCode) hFn hPC hFP hCS hD hS rfl) hRest

theorem exec_bin_seq {op : RAMBinOp} {d a b : Nat} {s2 : Stmt} {k2 h2 : Nat} (hCode : CodeAt prog fnId basePC (compileStmt basePC (.seq (.bin op d a b) s2)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hFP : Fits w (fba + st0.fp)) (hCS : 3 * st0.callStack.length ≤ csc)
    (hD : Fits w (fba + st0.fp + d)) (hA : Fits w (fba + st0.fp + a)) (hB : Fits w (fba + st0.fp + b)) (hV : Fits w (op.eval (st0.reg a) (st0.reg b)))
    (hRest : ExecAt w fba csc prog fnId (basePC + 1) s2 { st0.setReg d (op.eval (st0.reg a) (st0.reg b)) with pc := basePC + 1, steps := st0.steps + 1 } k2 h2 Post) :
    ExecAt w fba csc prog fnId basePC (.seq (.bin op d a b) s2) st0 (1 + k2) h2 Post :=
  exec_seq_atomic0 rfl (exec_bin (Post := (· = _)) (CodeAt_seq_left hCode) hFn hPC hFP hCS hD hA hB hV rfl) hRest

theorem exec_load_seq {d base off : Nat} {s2 : Stmt} {k2 h2 : Nat} (hCode : CodeAt prog fnId basePC (compileStmt basePC (.seq (.load d base off) s2)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hFP : Fits w (fba + st0.fp)) (hCS : 3 * st0.callStack.length ≤ csc)
    (hD : Fits w (fba + st0.fp + d)) (hB : Fits w (fba + st0.fp + base)) (hAddr : Fits w (fba + (st0.reg base + off)))
    (hRest : ExecAt w fba csc prog fnId (basePC + 1) s2 { st0.setReg d (st0.mem (st0.reg base + off)) with pc := basePC + 1, steps := st0.steps + 1 } k2 h2 Post) :
    ExecAt w fba csc prog fnId basePC (.seq (.load d base off) s2) st0 (1 + k2) h2 Post :=
  exec_seq_atomic0 rfl (exec_load (Post := (· = _)) (CodeAt_seq_left hCode) hFn hPC hFP hCS hD hB hAddr rfl) hRest

theorem exec_store_seq {base off val : Nat} {s2 : Stmt} {k2 h2 : Nat} (hCode : CodeAt prog fnId basePC (compileStmt basePC (.seq (.store base off val) s2)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hFP : Fits w (fba + st0.fp)) (hCS : 3 * st0.callStack.length ≤ csc)
    (hB : Fits w (fba + st0.fp + base)) (hV : Fits w (fba + st0.fp + val)) (hAddr : Fits w (fba + (st0.reg base + off)))
    (hRest : ExecAt w fba csc prog fnId (basePC + 1) s2 { st0.writeMem (st0.reg base + off) (st0.reg val) with pc := basePC + 1, steps := st0.steps + 1 } k2 h2 Post) :
    ExecAt w fba csc prog fnId basePC (.seq (.store base off val) s2) st0 (1 + k2) h2 Post :=
  exec_seq_atomic0 rfl (exec_store (Post := (· = _)) (CodeAt_seq_left hCode) hFn hPC hFP hCS hB hV hAddr rfl) hRest

theorem exec_alloc_seq {d nReg : Nat} {s2 : Stmt} {k2 h2 : Nat} (hCode : CodeAt prog fnId basePC (compileStmt basePC (.seq (.alloc d nReg) s2)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hFP : Fits w (fba + st0.fp)) (hCS : 3 * st0.callStack.length ≤ csc)
    (hD : Fits w (fba + st0.fp + d)) (hN : Fits w (fba + st0.fp + nReg)) (hHp : Fits w (st0.hp + st0.reg nReg))
    (hRest : ExecAt w fba csc prog fnId (basePC + 1) s2 { st0.setReg d st0.hp with pc := basePC + 1, hp := st0.hp + st0.reg nReg, steps := st0.steps + 1 } k2 h2 Post) :
    ExecAt w fba csc prog fnId basePC (.seq (.alloc d nReg) s2) st0 (1 + k2) (st0.reg nReg + h2) Post :=
  exec_seq (exec_alloc (Post := (· = _)) (CodeAt_seq_left hCode) hFn hPC hFP hCS hD hN hHp rfl) fun _ heq _ _ _ _ _ _ _ _ _ => by subst heq; exact hRest

theorem exec_call {calleeId frameOff : Nat} (callee : SafePureFnSpec w fba csc prog calleeId)
    (hCode : CodeAt prog fnId basePC (compileStmt basePC (.call calleeId frameOff))) (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hFP : Fits w (fba + st0.fp)) (hCS : 3 * (st0.callStack.length + 1) ≤ csc) (hOff : Fits w (st0.fp + frameOff))
    (hPre : callee.Pre (vmCallEnter calleeId frameOff st0))
    (hPost : ∀ st1, callee.Post (vmCallEnter calleeId frameOff st0) st1.mem st1.hp → st1.curFn = fnId → st1.pc = basePC + 1 → st1.fp = st0.fp →
      st1.callStack = st0.callStack → st0.hp ≤ st1.hp → st1.hp - st0.hp ≤ callee.heapB (vmCallEnter calleeId frameOff st0) → st1.bank0 = st0.bank0 → Post st1) :
    ExecAt w fba csc prog fnId basePC (.call calleeId frameOff) st0 (callee.stepB (vmCallEnter calleeId frameOff st0) + 1) (callee.heapB (vmCallEnter calleeId frameOff st0)) Post := by
  have hF : fetchInstr prog st0.curFn st0.pc = some (.call calleeId frameOff) := by rw [hFn, hPC]; exact fetch_atomic hCode rfl
  let stE := vmCallEnter calleeId frameOff st0; have hStep : pureStep w prog st0 = some stE := by unfold pureStep; rw [hF]
  obtain ⟨k, st1, hSteps, hk, hhp, h1Fn, h1PC, h1FP, h1CS, hCalPost⟩ := callee.run stE st0.curFn (st0.pc + 1) st0.fp st0.callStack hPre rfl rfl rfl
  have hInv := hSteps.invariants
  exact ⟨k + 1, st1, .step hF hFP (by omega) ⟨hCS, hOff⟩ hStep hSteps, Nat.add_le_add_right hk 1, hhp, by rw [h1Fn, hFn], by simp [stmtCodeLen, h1PC, hPC], h1FP, h1CS,
    hPost st1 hCalPost (by rw [h1Fn, hFn]) (by rw [h1PC, hPC]) h1FP h1CS hInv.2.2.2.2 hhp hInv.2.2.2.1⟩

theorem exec_iteEq {a b : Nat} {sT sE : Stmt} {kT hT kE hE : Nat} (hCode : CodeAt prog fnId basePC (compileStmt basePC (.iteEq a b sT sE)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hFP : Fits w (fba + st0.fp)) (hCS : 3 * st0.callStack.length ≤ csc) (hA : Fits w (fba + st0.fp + a)) (hB : Fits w (fba + st0.fp + b))
    (hThen : st0.reg a = st0.reg b → ExecAt w fba csc prog fnId (basePC + stmtCodeLen sE + 2) sT { st0 with pc := basePC + stmtCodeLen sE + 2, steps := st0.steps + 1 } kT hT Post)
    (hElse : st0.reg a ≠ st0.reg b → ExecAt w fba csc prog fnId (basePC + 1) sE { st0 with pc := basePC + 1, steps := st0.steps + 1 } kE hE
      (fun st1 => Post { st1 with pc := basePC + stmtCodeLen (.iteEq a b sT sE), steps := st1.steps + 1 })) :
    ExecAt w fba csc prog fnId basePC (.iteEq a b sT sE) st0 (if st0.reg a = st0.reg b then kT + 1 else kE + 2) (if st0.reg a = st0.reg b then hT else hE) Post := by
  have hBr : fetchInstr prog st0.curFn st0.pc = some (.brEq a b (basePC + stmtCodeLen sE + 2)) := by rw [hFn, hPC]; exact CodeAt_iteEq_branch hCode
  by_cases heq : st0.reg a = st0.reg b
  · simp only [heq, ↓reduceIte]; have hStep : pureStep w prog st0 = some { st0 with pc := basePC + stmtCodeLen sE + 2, steps := st0.steps + 1 } := by unfold pureStep; rw [hBr]; simp [heq]
    obtain ⟨k, st2, hs, hk, hhp, h2Fn, h2PC, h2FP, h2CS, hP⟩ := hThen heq
    exact ⟨k + 1, st2, .step hBr hFP hCS ⟨hA, hB⟩ hStep hs, by omega, hhp, h2Fn, by simp only [stmtCodeLen] at h2PC ⊢; omega, h2FP, h2CS, hP⟩
  · simp only [heq, ↓reduceIte]; have hStep : pureStep w prog st0 = some { st0 with pc := basePC + 1, steps := st0.steps + 1 } := by unfold pureStep; rw [hBr]; simp [heq, hPC]
    obtain ⟨k, st2, hs, hk, hhp, h2Fn, h2PC, h2FP, h2CS, hP⟩ := hElse heq
    have hJmp : fetchInstr prog st2.curFn st2.pc = some (.jmp (basePC + stmtCodeLen sE + stmtCodeLen sT + 2)) := by rw [h2Fn, h2PC]; exact CodeAt_iteEq_jmp hCode
    let st3 := { st2 with pc := basePC + stmtCodeLen (.iteEq a b sT sE), steps := st2.steps + 1 }
    have hJmpStep : pureStep w prog st2 = some st3 := by unfold pureStep; rw [hJmp]; simp only [Option.some.injEq, st3, stmtCodeLen]; congr 1; omega
    exact ⟨k + 1 + 1, st3, (PureStepsSafe.step hBr hFP hCS ⟨hA, hB⟩ hStep hs).trans (.step hJmp (by rwa [h2FP]) (by rwa [h2CS]) trivial hJmpStep (.zero st3)), by omega, hhp, h2Fn, rfl, h2FP, h2CS, hP⟩

theorem exec_iteLt {a b : Nat} {sT sE : Stmt} {kT hT kE hE : Nat} (hCode : CodeAt prog fnId basePC (compileStmt basePC (.iteLt a b sT sE)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hFP : Fits w (fba + st0.fp)) (hCS : 3 * st0.callStack.length ≤ csc) (hA : Fits w (fba + st0.fp + a)) (hB : Fits w (fba + st0.fp + b))
    (hThen : st0.reg a < st0.reg b → ExecAt w fba csc prog fnId (basePC + stmtCodeLen sE + 2) sT { st0 with pc := basePC + stmtCodeLen sE + 2, steps := st0.steps + 1 } kT hT Post)
    (hElse : ¬ st0.reg a < st0.reg b → ExecAt w fba csc prog fnId (basePC + 1) sE { st0 with pc := basePC + 1, steps := st0.steps + 1 } kE hE
      (fun st1 => Post { st1 with pc := basePC + stmtCodeLen (.iteLt a b sT sE), steps := st1.steps + 1 })) :
    ExecAt w fba csc prog fnId basePC (.iteLt a b sT sE) st0 (if st0.reg a < st0.reg b then kT + 1 else kE + 2) (if st0.reg a < st0.reg b then hT else hE) Post := by
  have hBr : fetchInstr prog st0.curFn st0.pc = some (.brLt a b (basePC + stmtCodeLen sE + 2)) := by rw [hFn, hPC]; exact CodeAt_iteLt_branch hCode
  by_cases hlt : st0.reg a < st0.reg b
  · simp only [hlt, ↓reduceIte]; have hStep : pureStep w prog st0 = some { st0 with pc := basePC + stmtCodeLen sE + 2, steps := st0.steps + 1 } := by unfold pureStep; rw [hBr]; simp [hlt]
    obtain ⟨k, st2, hs, hk, hhp, h2Fn, h2PC, h2FP, h2CS, hP⟩ := hThen hlt
    exact ⟨k + 1, st2, .step hBr hFP hCS ⟨hA, hB⟩ hStep hs, by omega, hhp, h2Fn, by simp only [stmtCodeLen] at h2PC ⊢; omega, h2FP, h2CS, hP⟩
  · simp only [hlt, ↓reduceIte]; have hStep : pureStep w prog st0 = some { st0 with pc := basePC + 1, steps := st0.steps + 1 } := by unfold pureStep; rw [hBr]; simp [hlt, hPC]
    obtain ⟨k, st2, hs, hk, hhp, h2Fn, h2PC, h2FP, h2CS, hP⟩ := hElse hlt
    have hJmp : fetchInstr prog st2.curFn st2.pc = some (.jmp (basePC + stmtCodeLen sE + stmtCodeLen sT + 2)) := by rw [h2Fn, h2PC]; exact CodeAt_iteLt_jmp hCode
    let st3 := { st2 with pc := basePC + stmtCodeLen (.iteLt a b sT sE), steps := st2.steps + 1 }
    have hJmpStep : pureStep w prog st2 = some st3 := by unfold pureStep; rw [hJmp]; simp only [Option.some.injEq, st3, stmtCodeLen]; congr 1; omega
    exact ⟨k + 1 + 1, st3, (PureStepsSafe.step hBr hFP hCS ⟨hA, hB⟩ hStep hs).trans (.step hJmp (by rwa [h2FP]) (by rwa [h2CS]) trivial hJmpStep (.zero st3)), by omega, hhp, h2Fn, rfl, h2FP, h2CS, hP⟩

theorem exec_whileLt {a b : Nat} {body : Stmt} (Inv : VMState → Prop) (variant stepB heapB : VMState → Nat) (PostW : VMState → VMState → Prop)
    (hCode : CodeAt prog fnId basePC (compileStmt basePC (.whileLt a b body)))
    (hFit : ∀ st, Inv st → Fits w (fba + st.fp) ∧ 3 * st.callStack.length ≤ csc ∧ Fits w (fba + st.fp + a) ∧ Fits w (fba + st.fp + b))
    (hExit : ∀ st, Inv st → ¬ st.reg a < st.reg b → 2 ≤ stepB st ∧ PostW st { st with pc := basePC + stmtCodeLen (.whileLt a b body), steps := st.steps + 2 })
    (hStep : ∀ st, Inv st → st.curFn = fnId → st.pc = basePC → st.reg a < st.reg b →
      ∃ kB hB, ExecAt w fba csc prog fnId (basePC + 2) body { st with pc := basePC + 2, steps := st.steps + 1 } kB hB
        (fun st1 => let stN := { st1 with pc := basePC, steps := st1.steps + 1 }; Inv stN ∧ variant stN < variant st ∧
          kB + 2 + stepB stN ≤ stepB st ∧ hB + heapB stN ≤ heapB st ∧ ∀ st2, PostW stN st2 → PostW st st2))
    (hInv : Inv st0) (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) : ExecAt w fba csc prog fnId basePC (.whileLt a b body) st0 (stepB st0) (heapB st0) (PostW st0) := by
  suffices ∀ n st, variant st = n → Inv st → st.curFn = fnId → st.pc = basePC → ExecAt w fba csc prog fnId basePC (.whileLt a b body) st (stepB st) (heapB st) (PostW st) by
    exact this (variant st0) st0 rfl hInv hFn hPC
  intro n; refine Nat.strongRecOn n fun n ih st hv hI hF hP => ?_; obtain ⟨hFP, hCS, hA, hB⟩ := hFit st hI
  have hBr : fetchInstr prog st.curFn st.pc = some (.brLt a b (basePC + 2)) := by rw [hF, hP]; exact CodeAt_whileLt_branch hCode
  by_cases hlt : st.reg a < st.reg b
  · have hS1 : pureStep w prog st = some { st with pc := basePC + 2, steps := st.steps + 1 } := by unfold pureStep; rw [hBr]; simp [hlt]
    obtain ⟨kB, hBnd, mB, st1, hsB, hmB, hhpB, h1Fn, h1PC, h1FP, h1CS, hI', hltV, hSB, hHB, hLift⟩ := hStep st hI hF hP hlt
    have hBack : fetchInstr prog st1.curFn st1.pc = some (.jmp basePC) := by rw [h1Fn, h1PC]; exact CodeAt_whileLt_backJmp hCode
    let stN := { st1 with pc := basePC, steps := st1.steps + 1 }; have hSBack : pureStep w prog st1 = some stN := by unfold pureStep; rw [hBack]
    obtain ⟨mR, st2, hsR, hmR, hhpR, h2Fn, h2PC, h2FP, h2CS, hPR⟩ := ih (variant stN) (by rw [← hv]; exact hltV) stN rfl hI' h1Fn rfl
    have hIB := hsB.invariants; have hIR := hsR.invariants
    have hStepEq : mB + 1 + (mR + 1) ≤ stepB st := by have h1 : mR ≤ stepB stN := hmR; have h2 : kB + 2 + stepB stN ≤ stepB st := hSB; omega
    have hHpEq : st2.hp - st.hp ≤ heapB st := by
      have h1 : st2.hp - st1.hp ≤ heapB stN := hhpR; have h2 : hBnd + heapB stN ≤ heapB st := hHB
      have h3 : st1.hp - st.hp ≤ hBnd := hhpB; have h4 : st.hp ≤ st1.hp := hIB.2.2.2.2; have h5 : st1.hp ≤ st2.hp := hIR.2.2.2.2; omega
    exact ⟨mB + 1 + (mR + 1), st2, (PureStepsSafe.step hBr hFP hCS ⟨hA, hB⟩ hS1 hsB).trans (.step hBack (by rwa [h1FP]) (by rwa [h1CS]) trivial hSBack hsR),
      hStepEq, hHpEq, h2Fn, h2PC, by rw [h2FP, h1FP], by rw [h2CS, h1CS], hLift st2 hPR⟩
  · obtain ⟨hSB, hPo⟩ := hExit st hI hlt; let st1 := { st with pc := basePC + 1, steps := st.steps + 1 }
    have hS1 : pureStep w prog st = some st1 := by unfold pureStep; rw [hBr]; simp [hlt, hP, st1]
    have hJmp : fetchInstr prog st1.curFn st1.pc = some (.jmp (basePC + stmtCodeLen body + 3)) := by simp only [st1, hF]; exact CodeAt_whileLt_exitJmp hCode
    let st2 := { st with pc := basePC + stmtCodeLen (.whileLt a b body), steps := st.steps + 2 }
    have hS2 : pureStep w prog st1 = some st2 := by unfold pureStep; rw [hJmp]; simp only [Option.some.injEq, st1, st2, stmtCodeLen]; congr 1
    exact ⟨2, st2, .step hBr hFP hCS ⟨hA, hB⟩ hS1 (.step hJmp hFP hCS trivial hS2 (.zero st2)), hSB, by simp [st2], hF, rfl, rfl, rfl, hPo⟩

theorem exec_whileNeq {a b : Nat} {body : Stmt} (Inv : VMState → Prop) (variant stepB heapB : VMState → Nat) (PostW : VMState → VMState → Prop)
    (hCode : CodeAt prog fnId basePC (compileStmt basePC (.whileNeq a b body)))
    (hFit : ∀ st, Inv st → Fits w (fba + st.fp) ∧ 3 * st.callStack.length ≤ csc ∧ Fits w (fba + st.fp + a) ∧ Fits w (fba + st.fp + b))
    (hExit : ∀ st, Inv st → st.reg a = st.reg b → 1 ≤ stepB st ∧ PostW st { st with pc := basePC + stmtCodeLen (.whileNeq a b body), steps := st.steps + 1 })
    (hStep : ∀ st, Inv st → st.curFn = fnId → st.pc = basePC → st.reg a ≠ st.reg b →
      ∃ kB hB, ExecAt w fba csc prog fnId (basePC + 1) body { st with pc := basePC + 1, steps := st.steps + 1 } kB hB
        (fun st1 => let stN := { st1 with pc := basePC, steps := st1.steps + 1 }; Inv stN ∧ variant stN < variant st ∧
          kB + 2 + stepB stN ≤ stepB st ∧ hB + heapB stN ≤ heapB st ∧ ∀ st2, PostW stN st2 → PostW st st2))
    (hInv : Inv st0) (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) : ExecAt w fba csc prog fnId basePC (.whileNeq a b body) st0 (stepB st0) (heapB st0) (PostW st0) := by
  suffices ∀ n st, variant st = n → Inv st → st.curFn = fnId → st.pc = basePC → ExecAt w fba csc prog fnId basePC (.whileNeq a b body) st (stepB st) (heapB st) (PostW st) by
    exact this (variant st0) st0 rfl hInv hFn hPC
  intro n; refine Nat.strongRecOn n fun n ih st hv hI hF hP => ?_; obtain ⟨hFP, hCS, hA, hB⟩ := hFit st hI
  have hBr : fetchInstr prog st.curFn st.pc = some (.brEq a b (basePC + stmtCodeLen body + 2)) := by rw [hF, hP]; exact CodeAt_whileNeq_branch hCode
  by_cases heq : st.reg a = st.reg b
  · obtain ⟨hSB, hPo⟩ := hExit st hI heq; let st1 := { st with pc := basePC + stmtCodeLen (.whileNeq a b body), steps := st.steps + 1 }
    have hS1 : pureStep w prog st = some st1 := by unfold pureStep; rw [hBr]; simp only [heq, ↓reduceIte, Option.some.injEq, st1, stmtCodeLen]; congr 1
    exact ⟨1, st1, .step hBr hFP hCS ⟨hA, hB⟩ hS1 (.zero st1), hSB, by simp [st1], hF, rfl, rfl, rfl, hPo⟩
  · have hS1 : pureStep w prog st = some { st with pc := basePC + 1, steps := st.steps + 1 } := by unfold pureStep; rw [hBr]; simp [heq, hP]
    obtain ⟨kB, hBnd, mB, st1, hsB, hmB, hhpB, h1Fn, h1PC, h1FP, h1CS, hI', hltV, hSB, hHB, hLift⟩ := hStep st hI hF hP heq
    have hBack : fetchInstr prog st1.curFn st1.pc = some (.jmp basePC) := by rw [h1Fn, h1PC]; exact CodeAt_whileNeq_backJmp hCode
    let stN := { st1 with pc := basePC, steps := st1.steps + 1 }; have hSBack : pureStep w prog st1 = some stN := by unfold pureStep; rw [hBack]
    obtain ⟨mR, st2, hsR, hmR, hhpR, h2Fn, h2PC, h2FP, h2CS, hPR⟩ := ih (variant stN) (by rw [← hv]; exact hltV) stN rfl hI' h1Fn rfl
    have hIB := hsB.invariants; have hIR := hsR.invariants
    have hStepEq : mB + 1 + (mR + 1) ≤ stepB st := by have h1 : mR ≤ stepB stN := hmR; have h2 : kB + 2 + stepB stN ≤ stepB st := hSB; omega
    have hHpEq : st2.hp - st.hp ≤ heapB st := by
      have h1 : st2.hp - st1.hp ≤ heapB stN := hhpR; have h2 : hBnd + heapB stN ≤ heapB st := hHB
      have h3 : st1.hp - st.hp ≤ hBnd := hhpB; have h4 : st.hp ≤ st1.hp := hIB.2.2.2.2; have h5 : st1.hp ≤ st2.hp := hIR.2.2.2.2; omega
    exact ⟨mB + 1 + (mR + 1), st2, (PureStepsSafe.step hBr hFP hCS ⟨hA, hB⟩ hS1 hsB).trans (.step hBack (by rwa [h1FP]) (by rwa [h1CS]) trivial hSBack hsR),
      hStepEq, hHpEq, h2Fn, h2PC, by rw [h2FP, h1FP], by rw [h2CS, h1CS], hLift st2 hPR⟩

end ExecComb

end Computational.Proofs.WordRAMVM.FunVM.WireCodec
