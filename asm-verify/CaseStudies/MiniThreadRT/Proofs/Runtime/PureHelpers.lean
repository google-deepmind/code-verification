/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Proofs.Pure.Models
public import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
public import ProofLib.Arm64.Concurrent.Lib.ElfBridge
public import ProofLib.Arm64.Concurrent.Lib.SpinLock
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Object.StaticTypes

import CaseStudies.MiniThreadRT.Generated.MtAtoms
import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Arm64.Concurrent.Lib.SeqLift
import ProofLib.Arm64.BV.Decode
import ProofLib.Core.LinuxMemHelpers
import ProofLib.Arm64.Core.MtWorld
import ProofLib.Arm64.Object.ElfSlice
import Iris.BI.DerivedLaws

/-!
# Shared Array Ownership, Code Bridges, and Memory Step Rules for Pure `MiniThreadRT` Helpers

Provides the shared `MtWpUnified` building blocks used by `Runtime/Crc32.lean` and
`Runtime/SortU64.lean` (and by downstream `CaseStudies.MiniThreadRT` program proofs):

1. `u64ArrayBytes` & `ptsToU64sRaw`: little-endian `uint64_t` array ownership over `ptsToBytes` /
   `ptsTo64`, with `.bss` zero-array and `bytesToU64s` conversions plus splitting/appending.
   (`u64ArrayBytes`, `sortStackDepth`, and `sortStackNeed` are reused directly from
   `Runtime/Interface.lean`.)
2. `sortStackDepth` & `sortStackNeed` lemmas: exact stack frame budget for `mt_sort_u64` (`832`
   bytes at `n = 8192`).
3. `mtCrc32UpdateWords`, `mtMergeU64Words`, `mtSortU64Words`, `codeWords_of_codeAtom_eq`, and
   `mtSortU64_codeWords_of_codeAtom`: placement-generic `CodeAtom` → `codeWords` bridges pinned
   at compile time against `MtAtoms`.
4. `wpOneStep_ldrb_regOff`, `wpOneStep_ldr64_regOff`, `wpOneStep_ldr64_postIdx`,
   `wpOneStep_str64_regOff`, `wpOneStep_str64_postIdx`, `wpOneStep_str64_preIdx`,
   `wpOneStep_stp64_offset`, `wpOneStep_ldp64_offset`: single-step `.tot` memory rules.
-/

set_option autoImplicit false
set_option maxRecDepth 200000
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Runtime

open Arm64 Arm64.Process AsmCore AsmCore.Process
open AtomSep (MachineRegs MachineFrag UserVaMapped SigStateInvCore
  fragPtsTo fragPtsToUninit fragCodeAt fragRegs)
open AtomSep.MtIris
open AtomSep.ObjLink
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT.Proofs.Pure
open Iris Iris.BI

/-! ## 0. Private BI & BitVec Helpers -/

private theorem uPred_eq_of_equiv {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P ⊣⊢ Q) : P = Q := by
  cases P; cases Q
  congr 1; funext n x
  exact propext ⟨h.mp n x, h.mpr n x⟩

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (BIBase.sep (PROP := MtIPropFor Extra)) where
  assoc _ _ _ := uPred_eq_of_equiv sep_assoc

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (BIBase.sep (PROP := MtIPropFor Extra)) where
  comm _ _ := uPred_eq_of_equiv sep_comm

private theorem entails_of_ac {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P = Q) : P ⊢ Q := by rw [h]

private theorem pure_elim_sep_l {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q : MtIPropFor Extra} (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  Entails.trans BI.sep_and (BI.pure_elim_left h)

private theorem pure_intro_sep {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q : MtIPropFor Extra} (hφ : φ) (h : P ⊢ Q) : P ⊢ iprop(⌜φ⌝ ∗ Q) :=
  Entails.trans BI.emp_sep.mpr (BI.sep_mono (BI.pure_intro hφ) h)

private theorem persist_extract_pure {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q R : MtIPropFor Extra}
    (hobs : P ⊢ ⌜φ⌝) (hcont : φ → iprop(P ∗ Q) ⊢ R) : iprop(P ∗ Q) ⊢ R := by
  have h1 : iprop(P ∗ Q) ⊢ iprop((⌜φ⌝ ∧ P) ∗ Q) :=
    BI.sep_mono_left (BI.and_intro hobs .rfl)
  have h2 : iprop((⌜φ⌝ ∧ P) ∗ Q) ⊢ iprop(⌜φ⌝ ∗ (P ∗ Q)) :=
    Entails.trans (BI.sep_mono_left BI.persistent_and_sep.mp) BI.sep_assoc.mp
  exact Entails.trans (Entails.trans h1 h2) (pure_elim_sep_l hcont)

private theorem bupd_step {Extra : Nat → Iris.GFunctor} {P A B R Q : MtIPropFor Extra}
    (hupd : A ⊢ |==> B) (hsplit : P ⊢ iprop(A ∗ R)) (hcont : iprop(B ∗ R) ⊢ |==> Q) :
    P ⊢ |==> Q :=
  hsplit.trans ((sep_mono hupd .rfl).trans (bupd_frame_right.trans ((bupd_mono hcont).trans bupd_trans)))

private theorem leBytes64_len (v : BitVec 64) : (leBytes64 v).length = 8 := rfl

private theorem list_replicate_add {α : Type} (a b : Nat) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem read64_of_read8_leBytes64 {m : Memory} {addr : BitVec 64} {v : BitVec 64}
    (h : ∀ (i : Nat) (hi : i < 8), m.read8 (addr + BitVec.ofNat 64 i) = (leBytes64 v)[i]'hi) :
    m.read64 addr = v := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [leBytes64, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  unfold AsmCore.Mem.read64
  rw [h0, h1, h2, h3, h4, h5, h6, h7]; dsimp only
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases c0 : i < 8; · simp [c0]
  by_cases c1 : i < 16; · simp [c0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  by_cases c2 : i < 24
  · simp [c0, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
  by_cases c3 : i < 32
  · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
      show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]
  by_cases c4 : i < 40
  · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
      show ¬ i - 8 - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 - 8 < 8 by omega,
      show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
  by_cases c5 : i < 48
  · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
      show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
      show i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
  by_cases c6 : i < 56
  · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
      show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
      show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
      show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
  · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
      show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
      show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
      show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
      show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]

private theorem word32OfBytesLE_leBytes32 (w : BitVec 32) :
    Arm64.word32OfBytesLE (leBytes32 w) 0 = w := by
  unfold leBytes32 Arm64.word32OfBytesLE
  simp only [Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases c0 : i < 8; · simp [c0]
  by_cases c1 : i < 16; · simp [c0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  by_cases c2 : i < 24
  · simp [c0, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
  · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
      show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

/-! ## 1. `u64ArrayBytes`, `ptsToU64sRaw`, and Stack Depth Helpers -/

public theorem u64ArrayBytes_nil : u64ArrayBytes [] = [] := rfl

public theorem u64ArrayBytes_cons (x : BitVec 64) (xs : List (BitVec 64)) :
    u64ArrayBytes (x :: xs) = leBytes64 x ++ u64ArrayBytes xs := rfl

public theorem u64ArrayBytes_append (xs ys : List (BitVec 64)) :
    u64ArrayBytes (xs ++ ys) = u64ArrayBytes xs ++ u64ArrayBytes ys := by
  simp [u64ArrayBytes, List.flatMap_append]

public theorem u64ArrayBytes_length (xs : List (BitVec 64)) :
    (u64ArrayBytes xs).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [u64ArrayBytes_cons, List.length_append, leBytes64_len, ih, List.length_cons]
    omega

public theorem u64ArrayBytes_replicate_zero (n : Nat) :
    u64ArrayBytes (List.replicate n 0#64) = List.replicate (8 * n) 0#8 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, u64ArrayBytes_cons, ih]
    have h8 : leBytes64 0#64 = List.replicate 8 0#8 := rfl
    rw [h8, show 8 * (k + 1) = 8 + 8 * k by omega, list_replicate_add]

private theorem getLsbD_byteShift (b : BitVec 8) (s j : Nat) :
    ((b.zeroExtend 64) <<< s).getLsbD j =
      (decide (j < 64 ∧ s ≤ j ∧ j < s + 8) && b.getLsbD (j - s)) := by
  simp only [BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
  by_cases hj : j < 64
  · by_cases h1 : s ≤ j
    · by_cases h2 : j < s + 8
      · have h3 : j - s < 64 := by omega
        simp [hj, h1, h2, h3]
      · have hfalse : b.getLsbD (j - s) = false := by
          rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_none (by omega : 8 ≤ j - s)]; rfl
        simp [hj, h1, h2, hfalse]
    · simp [hj, h1]
  · simp [hj]

private theorem getLsbD_byte0 (b : BitVec 8) (j : Nat) :
    (b.zeroExtend 64).getLsbD j = (decide (j < 8) && b.getLsbD j) := by
  simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth]
  by_cases hj : j < 8
  · have h64 : j < 64 := by omega
    simp [hj, h64]
  · have hfalse : b.getLsbD j = false := by
      rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_none (by omega : 8 ≤ j)]; rfl
    simp [hj, hfalse]

private theorem leBytes64_loadLe64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    leBytes64 (loadLe64 b0 b1 b2 b3 b4 b5 b6 b7) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  unfold leBytes64 loadLe64
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi
     simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, hi, _root_.decide_true,
       Bool.true_and, getLsbD_byteShift, getLsbD_byte0]
     repeat (first | rw [decide_eq_true (by omega)] | rw [decide_eq_false (by omega)])
     simp)

public theorem u64ArrayBytes_bytesToU64s (bs : List (BitVec 8)) (h8 : bs.length % 8 = 0) :
    u64ArrayBytes (bytesToU64s bs) = bs := by
  match bs with
  | [] => rfl
  | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] => simp at h8
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    have hrest : rest.length % 8 = 0 := by simp at h8; omega
    simp only [bytesToU64s, u64ArrayBytes_cons, leBytes64_loadLe64]
    exact congrArg (fun tl => b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tl)
      (u64ArrayBytes_bytesToU64s rest hrest)

/-- Thread-independent `MtWpUnified` ownership of a contiguous little-endian `uint64_t` array.
    Matches `Interface.ptsToU64s` identically (`ptsToBytes addr dq (u64ArrayBytes xs)`),
    exported with `ptsToU64sRaw_eq_ptsToBytes` so proofs can unfold it without modifying
    `Interface.lean`. -/
public def ptsToU64sRaw {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (xs : List (BitVec 64)) : MtIPropFor Extra :=
  ptsToBytes addr dq (u64ArrayBytes xs)

public theorem ptsToU64sRaw_eq_ptsToBytes {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (xs : List (BitVec 64)) :
    ptsToU64sRaw (Extra := Extra) addr dq xs = ptsToBytes addr dq (u64ArrayBytes xs) := by
  unfold ptsToU64sRaw; rfl

public instance instTimelessPtsToU64sRaw {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (xs : List (BitVec 64)) :
    Timeless (ptsToU64sRaw (Extra := Extra) addr dq xs) := by
  unfold ptsToU64sRaw; infer_instance

public instance instPersistentPtsToU64sRawDiscard {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (xs : List (BitVec 64)) :
    Persistent (ptsToU64sRaw (Extra := Extra) addr .discard xs) := by
  unfold ptsToU64sRaw; infer_instance

public theorem ptsToU64sRaw_nil {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) :
    ptsToU64sRaw (Extra := Extra) addr dq [] = iprop(emp) := by
  unfold ptsToU64sRaw u64ArrayBytes; exact ptsToBytes_nil addr dq

public theorem ptsToU64sRaw_singleton {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (v : BitVec 64) :
    ptsToU64sRaw (Extra := Extra) addr dq [v] = ptsTo64 addr dq v := by
  unfold ptsToU64sRaw u64ArrayBytes
  simpa using ptsToBytes_leBytes64_eq (Extra := Extra) addr dq v

public theorem ptsToU64sRaw_op {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq1 dq2 : DFrac) (xs : List (BitVec 64)) :
    ptsToU64sRaw (Extra := Extra) addr (dq1 • dq2) xs =
      iprop(ptsToU64sRaw addr dq1 xs ∗ ptsToU64sRaw addr dq2 xs) := by
  unfold ptsToU64sRaw; exact ptsToBytes_op addr dq1 dq2 (u64ArrayBytes xs)

public theorem ptsToU64sRaw_append {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (xs ys : List (BitVec 64))
    (hlen : 8 * (xs.length + ys.length) ≤ 2 ^ 64) :
    ptsToU64sRaw (Extra := Extra) addr dq (xs ++ ys) =
      iprop(ptsToU64sRaw addr dq xs ∗ ptsToU64sRaw (addr + BitVec.ofNat 64 (8 * xs.length)) dq ys) := by
  unfold ptsToU64sRaw
  rw [u64ArrayBytes_append, ptsToBytes_append addr dq (u64ArrayBytes xs) (u64ArrayBytes ys)
    (by rw [u64ArrayBytes_length, u64ArrayBytes_length]; omega), u64ArrayBytes_length]

public theorem ptsToU64sRaw_cons {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (x : BitVec 64) (xs : List (BitVec 64))
    (hlen : 8 * (xs.length + 1) ≤ 2 ^ 64) :
    ptsToU64sRaw (Extra := Extra) addr dq (x :: xs) =
      iprop(ptsTo64 addr dq x ∗ ptsToU64sRaw (addr + 8#64) dq xs) := by
  have h := ptsToU64sRaw_append (Extra := Extra) addr dq [x] xs (by simp; omega)
  simpa [ptsToU64sRaw_singleton] using h

public theorem ptsToU64sRaw_split_at {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (xs : List (BitVec 64)) (mid : Nat)
    (hmid : mid ≤ xs.length) (hlen : 8 * xs.length ≤ 2 ^ 64) :
    ptsToU64sRaw (Extra := Extra) addr dq xs =
      iprop(ptsToU64sRaw addr dq (xs.take mid) ∗
            ptsToU64sRaw (addr + BitVec.ofNat 64 (8 * mid)) dq (xs.drop mid)) := by
  have hlt : (xs.take mid).length = mid := by simp [List.length_take, Nat.min_eq_left hmid]
  have hld : (xs.drop mid).length = xs.length - mid := List.length_drop
  conv => lhs; rw [← List.take_append_drop mid xs]
  rw [ptsToU64sRaw_append addr dq (xs.take mid) (xs.drop mid) (by omega), hlt]

public theorem ptsToU64sRaw_of_ptsToBytes_zero {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (n : Nat) :
    ptsToBytes (Extra := Extra) addr dq (List.replicate (8 * n) 0#8) =
      ptsToU64sRaw addr dq (List.replicate n 0#64) := by
  rw [ptsToU64sRaw_eq_ptsToBytes, u64ArrayBytes_replicate_zero]

public theorem ptsToU64sRaw_of_ptsToBytes {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8)) (h8 : bs.length % 8 = 0) :
    ptsToBytes (Extra := Extra) addr dq bs = ptsToU64sRaw addr dq (bytesToU64s bs) := by
  rw [ptsToU64sRaw_eq_ptsToBytes, u64ArrayBytes_bytesToU64s bs h8]

private theorem log2_mono : ∀ (b a : Nat), a ≤ b → Nat.log2 a ≤ Nat.log2 b := by
  intro b
  refine Nat.strongRecOn b fun b ih a h => ?_
  rw [Nat.log2_def a, Nat.log2_def b]
  by_cases hb : 2 ≤ b
  · by_cases ha : 2 ≤ a
    · simp only [ha, hb, ↓reduceIte]
      exact Nat.add_le_add_right (ih (b / 2) (by omega) (a / 2) (by omega)) 1
    · simp [ha, hb]
  · have ha : ¬ 2 ≤ a := by omega
    simp [ha, hb]

public theorem sortStackDepth_mono {a b : Nat} (h : a ≤ b) :
    sortStackDepth a ≤ sortStackDepth b := by
  unfold sortStackDepth
  split
  · omega
  · split
    · omega
    · exact Nat.add_le_add_right (log2_mono _ _ (by omega)) 1

public theorem sortStackNeed_le_of_le {a b : Nat} (h : a ≤ b) :
    sortStackNeed a ≤ sortStackNeed b :=
  Nat.mul_le_mul_left 64 (sortStackDepth_mono h)

public theorem sortStackNeed_8192 : sortStackNeed 8192 = 832 := by decide

public theorem sortStackNeed_left_le {n : Nat} (hn : 2 ≤ n) :
    sortStackNeed (n / 2) + 64 ≤ sortStackNeed n := by
  have h1 : sortStackDepth (n / 2) ≤ sortStackDepth (n - n / 2) := sortStackDepth_mono (by omega)
  have h2 : sortStackDepth (n - n / 2) + 1 ≤ sortStackDepth n := by
    unfold sortStackDepth
    have h1n : ¬ n ≤ 1 := by omega
    simp only [h1n, ↓reduceIte]
    split
    · omega
    · have hdiv : n - n / 2 - 1 ≤ (n - 1) / 2 := by omega
      have hpos : 2 ≤ n - 1 := by omega
      have hlog2 := Nat.log2_def (n - 1)
      simp only [hpos, ↓reduceIte] at hlog2
      have hmono := log2_mono _ _ hdiv
      omega
  unfold sortStackNeed; omega

public theorem sortStackNeed_right_le {n : Nat} (hn : 2 ≤ n) :
    sortStackNeed (n - n / 2) + 64 ≤ sortStackNeed n := by
  have h2 : sortStackDepth (n - n / 2) + 1 ≤ sortStackDepth n := by
    unfold sortStackDepth
    have h1n : ¬ n ≤ 1 := by omega
    simp only [h1n, ↓reduceIte]
    split
    · omega
    · have hdiv : n - n / 2 - 1 ≤ (n - 1) / 2 := by omega
      have hpos : 2 ≤ n - 1 := by omega
      have hlog2 := Nat.log2_def (n - 1)
      simp only [hpos, ↓reduceIte] at hlog2
      have hmono := log2_mono _ _ hdiv
      omega
  unfold sortStackNeed; omega

/-! ## 2. Machine Code Words & Placement-Generic `CodeAtom` Bridges -/

/-- Exact 18 machine words of `mt_crc32_update` (0 relocations). -/
@[expose] public def mtCrc32UpdateWords : List (BitVec 32) :=
  [ 0xb4000222#32, 0x5290640a#32, 0xaa1f03e9#32, 0x2a2003e8#32,
    0x72bdb70a#32, 0x3869682b#32, 0x4a0b0108#32, 0x5280010b#32,
    0x1300010c#32, 0x7100056b#32, 0x0a0a018c#32, 0x4a480588#32,
    0x54ffff81#32, 0x91000529#32, 0xeb02013f#32, 0x54fffec1#32,
    0x2a2803e0#32, 0xd65f03c0#32 ]

/-- Exact 39 machine words of `mt_merge_u64` (0 relocations). -/
@[expose] public def mtMergeU64Words : List (BitVec 32) :=
  [ 0xaa1f03ea#32, 0xaa1f03e8#32, 0xaa1f03e9#32, 0xb4000202#32,
    0xb40001e4#32, 0xaa1f03e9#32, 0xaa1f03e8#32, 0xaa1f03ea#32,
    0xf86a782b#32, 0xf868786c#32, 0xeb0c017f#32, 0x9a8a854a#32,
    0x9a8c316b#32, 0x9a889508#32, 0xeb02015f#32, 0xf829780b#32,
    0x91000529#32, 0xfa443102#32, 0x54fffec3#32, 0xeb0a004b#32,
    0x54000149#32, 0x8b02012d#32, 0x8b090c09#32, 0x8b0a0c2c#32,
    0xcb0a01aa#32, 0xf840858d#32, 0xf100056b#32, 0xf800852d#32,
    0x54ffffa1#32, 0xaa0a03e9#32, 0xeb08008a#32, 0x540000e9#32,
    0x8b090c09#32, 0x8b080c68#32, 0xf840850b#32, 0xf100054a#32,
    0xf800852b#32, 0x54ffffa1#32, 0xd65f03c0#32 ]

/-- Exact 33 linked machine words of `mt_sort_u64`, parameterized by the relocated
    `BL mt_merge_u64` instruction word `wMerge` at offset `+0x5c`. -/
@[expose] public def mtSortU64Words (wMerge : BitVec 32) : List (BitVec 32) :=
  [ 0xf100085f#32, 0x540003e3#32, 0xf81c0ffe#32, 0xa90257f6#32,
    0xd341fc56#32, 0xaa0003f5#32, 0xa9034ff4#32, 0xaa0203f3#32,
    0xaa0103f4#32, 0xaa1603e2#32, 0xa9015ff8#32, 0x97fffff5#32,
    0x8b160eb7#32, 0xcb530678#32, 0x8b160e81#32, 0xaa1703e0#32,
    0xaa1803e2#32, 0x97ffffef#32, 0xaa1403e0#32, 0xaa1503e1#32,
    0xaa1603e2#32, 0xaa1703e3#32, 0xaa1803e4#32, wMerge,
    0xf8408688#32, 0xf1000673#32, 0xf80086a8#32, 0x54ffffa1#32,
    0xa9434ff4#32, 0xa94257f6#32, 0xa9415ff8#32, 0xf84407fe#32,
    0xd65f03c0#32 ]

/-- Unrelocated template words of `mt_sort_u64` matching `MtAtoms.mt_sort_u64Atom.bytes`. -/
@[expose] public def mtSortU64TemplateWords : List (BitVec 32) :=
  [ 0xf100085f#32, 0x540003e3#32, 0xf81c0ffe#32, 0xa90257f6#32,
    0xd341fc56#32, 0xaa0003f5#32, 0xa9034ff4#32, 0xaa0203f3#32,
    0xaa0103f4#32, 0xaa1603e2#32, 0xa9015ff8#32, 0x94000000#32,
    0x8b160eb7#32, 0xcb530678#32, 0x8b160e81#32, 0xaa1703e0#32,
    0xaa1803e2#32, 0x94000000#32, 0xaa1403e0#32, 0xaa1503e1#32,
    0xaa1603e2#32, 0xaa1703e3#32, 0xaa1803e4#32, 0x94000000#32,
    0xf8408688#32, 0xf1000673#32, 0xf80086a8#32, 0x54ffffa1#32,
    0xa9434ff4#32, 0xa94257f6#32, 0xa9415ff8#32, 0xf84407fe#32,
    0xd65f03c0#32 ]

/-- Relocations of `mt_sort_u64` matching `MtAtoms.mt_sort_u64Atom.relocs`. -/
@[expose] public def mtSortU64Relocs : List RelocSite :=
  [ { offset := 0x2c, kind := .call26, target := .sym "mt_sort_u64" false, addend := 0 },
    { offset := 0x44, kind := .call26, target := .sym "mt_sort_u64" false, addend := 0 },
    { offset := 0x5c, kind := .call26, target := .sym "mt_merge_u64" false, addend := 0 } ]

private theorem mt_crc32_updateAtom_bytes_eq :
    CaseStudies.MiniThreadRT.Mt.mt_crc32_updateAtom.bytes =
      wordsToBytes mtCrc32UpdateWords := by decide

private theorem mt_crc32_updateAtom_relocs_eq :
    CaseStudies.MiniThreadRT.Mt.mt_crc32_updateAtom.relocs = [] := rfl

private theorem mt_merge_u64Atom_bytes_eq :
    CaseStudies.MiniThreadRT.Mt.mt_merge_u64Atom.bytes =
      wordsToBytes mtMergeU64Words := by decide

private theorem mt_merge_u64Atom_relocs_eq :
    CaseStudies.MiniThreadRT.Mt.mt_merge_u64Atom.relocs = [] := rfl

private theorem mt_sort_u64Atom_bytes_eq :
    CaseStudies.MiniThreadRT.Mt.mt_sort_u64Atom.bytes =
      wordsToBytes mtSortU64TemplateWords := by decide

private theorem mt_sort_u64Atom_relocs_eq :
    CaseStudies.MiniThreadRT.Mt.mt_sort_u64Atom.relocs = mtSortU64Relocs := by decide

private theorem bytesToWords32_wordsToBytes (ws : List (BitVec 32)) :
    bytesToWords32 (wordsToBytes ws) = ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    have hcons : wordsToBytes (w :: rest) = leBytes32 w ++ wordsToBytes rest := rfl
    have h4 : bytesToWords32 (leBytes32 w ++ wordsToBytes rest) =
        Arm64.word32OfBytesLE (leBytes32 w) 0 :: bytesToWords32 (wordsToBytes rest) := rfl
    rw [hcons, h4, word32OfBytesLE_leBytes32, ih]

/-- Placement-generic conversion from any relocation-free `CodeAtom` realized slice to
    `codeWords (pl.atomAddr atom.id) ws` plus 4-byte PC alignment. -/
public theorem codeWords_of_codeAtom_eq {Extra : Nat → Iris.GFunctor}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {ws : List (BitVec 32)}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign4 : Nat.max atom.align 4 % 4 = 0)
    (hno : atom.relocs = [])
    (hbytes : atom.bytes = wordsToBytes ws) :
    (pl.atomAddr atom.id).toNat % 4 = 0 ∧
    (ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ⊢
      codeWords (pl.atomAddr atom.id) ws) := by
  have hb := codeAtomRealizesSlice_bounds hreal
  have halign : (pl.atomAddr atom.id).toNat % 4 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero halign4)
      (Nat.dvd_of_mod_eq_zero hb.2.2.1))
  have hslice : slice = wordsToBytes ws := by
    rw [codeAtomRealizesSlice_eq_bytes_of_noRelocs hno hreal, hbytes]
  refine ⟨halign, ?_⟩
  have hcw := mtOwnCodeWords_of_codeAtom (Extra := Extra) hreal
  have hbw : bytesToWords32 slice = ws := by rw [hslice, bytesToWords32_wordsToBytes]
  rwa [hbw] at hcw

private theorem bytesToWords32_getElem {bs : List (BitVec 8)} {i : Nat}
    (h4 : bs.length % 4 = 0) (hi : i < (bytesToWords32 bs).length) :
    (bytesToWords32 bs)[i]'hi = Arm64.word32OfBytesLE bs (4 * i) := by
  fun_induction bytesToWords32 bs generalizing i with
  | case1 b0 b1 b2 b3 rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.mul_zero]
      simp [Arm64.word32OfBytesLE]
    | succ j =>
      have hrest4 : rest.length % 4 = 0 := by simp at h4; omega
      simp only [List.length_cons] at hi
      simp only [List.getElem_cons_succ]
      rw [ih hrest4 (by omega)]
      simp only [Arm64.word32OfBytesLE]
      congr 1 <;> congr 1 <;>
        (simp only [show 4 * (j + 1) = (4 * j) + 4 by omega,
          show 4 * j + 4 + 1 = (4 * j + 1) + 4 by omega,
          show 4 * j + 4 + 2 = (4 * j + 2) + 4 by omega,
          show 4 * j + 4 + 3 = (4 * j + 3) + 4 by omega]; rfl)
  | case2 bs _ => simp at hi

private theorem bytesToWords32_eq_of_words {bs : List (BitVec 8)} {ws : List (BitVec 32)}
    (hlen : bs.length = 4 * ws.length)
    (hget : ∀ (i : Nat) (hi : i < ws.length), Arm64.word32OfBytesLE bs (4 * i) = ws[i]'hi) :
    bytesToWords32 bs = ws := by
  have h4 : bs.length % 4 = 0 := by omega
  have hlen' : (bytesToWords32 bs).length = ws.length := by rw [bytesToWords32_length, hlen]; omega
  apply List.ext_getElem hlen'
  intro i h1 h2
  rw [bytesToWords32_getElem h4 h1, hget i h2]

private theorem mtSortU64Template_eq_words (w : BitVec 32) (i : Nat) (hi : i < 33)
    (h11 : i ≠ 11) (h17 : i ≠ 17) (h23 : i ≠ 23) :
    mtSortU64TemplateWords[i]'hi = (mtSortU64Words w)[i]'hi := by
  match i, hi, h11, h17, h23 with
  | 0, _, _, _, _ | 1, _, _, _, _ | 2, _, _, _, _ | 3, _, _, _, _ | 4, _, _, _, _
  | 5, _, _, _, _ | 6, _, _, _, _ | 7, _, _, _, _ | 8, _, _, _, _ | 9, _, _, _, _
  | 10, _, _, _, _ | 12, _, _, _, _ | 13, _, _, _, _ | 14, _, _, _, _ | 15, _, _, _, _
  | 16, _, _, _, _ | 18, _, _, _, _ | 19, _, _, _, _ | 20, _, _, _, _ | 21, _, _, _, _
  | 22, _, _, _, _ | 24, _, _, _, _ | 25, _, _, _, _ | 26, _, _, _, _ | 27, _, _, _, _
  | 28, _, _, _, _ | 29, _, _, _, _ | 30, _, _, _, _ | 31, _, _, _, _ | 32, _, _, _, _ => rfl
  | 11, _, h, _, _ | 17, _, _, h, _ | 23, _, _, _, h => exact False.elim (h rfl)
  | _ + 33, h, _, _, _ => exact False.elim (by omega)

/-- Placement-generic conversion from a realized `mt_sort_u64` `CodeAtom` slice to
    `codeWords (pl.atomAddr atom.id) (mtSortU64Words wMerge)` plus alignment and
    decoded `BL mt_merge_u64` word. -/
public theorem mtSortU64_codeWords_of_codeAtom {Extra : Nat → Iris.GFunctor}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {mergePc : BitVec 64}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign4 : Nat.max atom.align 4 % 4 = 0)
    (hbytes : atom.bytes = wordsToBytes mtSortU64TemplateWords)
    (hrelocs : atom.relocs = mtSortU64Relocs)
    (hself : pl.symAddr "mt_sort_u64" = pl.atomAddr atom.id)
    (hmerge : pl.symAddr "mt_merge_u64" = mergePc)
    (hdefSelf : pl.isUndefWeakTarget (.sym "mt_sort_u64" false) = false)
    (hdefMerge : pl.isUndefWeakTarget (.sym "mt_merge_u64" false) = false)
    (hv1 : pl.veneerAt atom.id 0x2c = none)
    (hv2 : pl.veneerAt atom.id 0x44 = none)
    (hv3 : pl.veneerAt atom.id 0x5c = none) :
    ∃ wMerge : BitVec 32,
      (pl.atomAddr atom.id).toNat % 4 = 0 ∧
      Arm64.decode wMerge = some (.bl (mergePc - (pl.atomAddr atom.id + 0x5c#64))) ∧
      (ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ⊢
        codeWords (pl.atomAddr atom.id) (mtSortU64Words wMerge)) := by
  have hb := codeAtomRealizesSlice_bounds hreal
  have halign : (pl.atomAddr atom.id).toNat % 4 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero halign4)
      (Nat.dvd_of_mod_eq_zero hb.2.2.1))
  have hatom_len : atom.bytes.length = 132 := by rw [hbytes]; decide
  have hslice_len : slice.length = 132 := hb.2.1.trans hatom_len
  have hnotp : ∀ off, (off = 0x2c ∨ off = 0x44 ∨ off = 0x5c) → isInRelaxablePair atom off = false := by
    intro off hoff
    rcases hoff with rfl | rfl | rfl <;>
      simp [isInRelaxablePair, isRelaxableSecondWord, relaxableAdrpAddAt, relaxableGotPairAt,
        relaxableTlsIePairAt, hrelocs, mtSortU64Relocs, relocSiteAt]
  have hrel1 := codeAtomRealizesSlice_singleReloc hreal (off := 0x2c)
    (r := { offset := 0x2c, kind := .call26, target := .sym "mt_sort_u64" false, addend := 0 })
    (by rw [hrelocs]; decide) (hnotp 0x2c (Or.inl rfl))
  have hrel2 := codeAtomRealizesSlice_singleReloc hreal (off := 0x44)
    (r := { offset := 0x44, kind := .call26, target := .sym "mt_sort_u64" false, addend := 0 })
    (by rw [hrelocs]; decide) (hnotp 0x44 (Or.inr (Or.inl rfl)))
  have hrel3 := codeAtomRealizesSlice_singleReloc hreal (off := 0x5c)
    (r := { offset := 0x5c, kind := .call26, target := .sym "mt_merge_u64" false, addend := 0 })
    (by rw [hrelocs]; decide) (hnotp 0x5c (Or.inr (Or.inr rfl)))
  have hw0_1 : Arm64.word32OfBytesLE atom.bytes 0x2c = 0x94000000#32 := by rw [hbytes]; decide
  have hw0_2 : Arm64.word32OfBytesLE atom.bytes 0x44 = 0x94000000#32 := by rw [hbytes]; decide
  have hw0_3 : Arm64.word32OfBytesLE atom.bytes 0x5c = 0x94000000#32 := by rw [hbytes]; decide
  have hresSelf : pl.resolveTarget (.sym "mt_sort_u64" false) 0 = pl.atomAddr atom.id := by
    simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hself]
  have hresMerge : pl.resolveTarget (.sym "mt_merge_u64" false) 0 = mergePc := by
    simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hmerge]
  have hp1 := hrel1.2.2.1
  unfold singleRelocRealizesWord at hp1
  simp only [hdefSelf, hv1, hw0_1, hresSelf, Bool.false_eq_true, ↓reduceIte, Option.getD_none,
    Bool.and_eq_true, beq_iff_eq] at hp1
  have hw1 : Arm64.word32OfBytesLE slice 0x2c = 0x97fffff5#32 := by
    rw [hp1.2]; unfold Arm64.Obj.branchWord
    have hdiff : pl.atomAddr atom.id - (pl.atomAddr atom.id + 0x2c#64) = -0x2c#64 := by bv_omega
    rw [hdiff]; decide
  have hp2 := hrel2.2.2.1
  unfold singleRelocRealizesWord at hp2
  simp only [hdefSelf, hv2, hw0_2, hresSelf, Bool.false_eq_true, ↓reduceIte, Option.getD_none,
    Bool.and_eq_true, beq_iff_eq] at hp2
  have hw2 : Arm64.word32OfBytesLE slice 0x44 = 0x97ffffef#32 := by
    rw [hp2.2]; unfold Arm64.Obj.branchWord
    have hdiff : pl.atomAddr atom.id - (pl.atomAddr atom.id + 0x44#64) = -0x44#64 := by bv_omega
    rw [hdiff]; decide
  have hp3 := hrel3.2.2.1
  unfold singleRelocRealizesWord at hp3
  simp only [hdefMerge, hv3, hw0_3, hresMerge, Bool.false_eq_true, ↓reduceIte, Option.getD_none,
    Bool.and_eq_true, beq_iff_eq, branchInRangeBV_iff] at hp3
  refine ⟨Arm64.word32OfBytesLE slice 0x5c, halign, ?_, ?_⟩
  · rw [hp3.2]; exact AtomSep.decode_branchWord_bl (by decide) hp3.1
  · have hwords : bytesToWords32 slice = mtSortU64Words (Arm64.word32OfBytesLE slice 0x5c) := by
      apply bytesToWords32_eq_of_words (by simpa [mtSortU64Words] using hslice_len)
      intro i hi
      by_cases h11 : i = 11; · subst h11; exact hw1
      by_cases h17 : i = 17; · subst h17; exact hw2
      by_cases h23 : i = 23; · subst h23; rfl
      have hnone : relocSiteAt atom.relocs (4 * i) = none := by
        rw [hrelocs]; unfold relocSiteAt
        simp [mtSortU64Relocs, show 44 ≠ 4 * i by omega, show 68 ≠ 4 * i by omega,
          show 92 ≠ 4 * i by omega]
      have hnr := codeAtomRealizesSlice_noReloc hreal (off := 4 * i) (by omega)
        (by simp [mtSortU64Words] at hi; omega) hnone
      rw [hnr, hbytes]
      have hidx : i < 33 := by simpa [mtSortU64Words] using hi
      have hgetT : Arm64.word32OfBytesLE (wordsToBytes mtSortU64TemplateWords) (4 * i) =
          mtSortU64TemplateWords[i]'hidx := by
        have h1 := bytesToWords32_getElem (bs := wordsToBytes mtSortU64TemplateWords) (i := i)
          (by rw [wordsToBytes_length]; omega)
          (by rw [bytesToWords32_wordsToBytes]; exact hidx)
        exact h1.symm.trans (by simp only [bytesToWords32_wordsToBytes]; rfl)
      rw [hgetT]
      exact mtSortU64Template_eq_words _ i hidx h11 h17 h23
    have hcw := mtOwnCodeWords_of_codeAtom (Extra := Extra) hreal
    rwa [hwords] at hcw

/-! ## 3. Generic Memory Read / Write Single-Step Rules (`MtWpUnified`) -/

private theorem ptsToBytes_read_of_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : DFrac} {bs : List (BitVec 8)}
    (hts : ms.threads tid = some ts)
    (hrel : MtMachineRelProp ms (atTid tid (fragPtsTo addr dq bs))) :
    ms.shared.mem.canRead addr bs.length = true ∧
    ∀ (i : Nat) (hi : i < bs.length),
      ms.shared.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi := by
  have hiff := (mtMachineRelProp_threadSingle_iff hts _).mp hrel
  have hm := hiff.2.1; rw [projectTid_atTid] at hm
  have hm' : AtomSep.MachineRelProp (ms.toThreadSingle ts)
      (fragPtsTo addr dq bs • Iris.HasUnit.unit) := by rwa [Iris.ORA.unit_right_id_L]
  have hcr := AtomSep.canRead_and_readBytes_of_fragPtsToCore AtomSep.arm64LinuxCpuView hm'
  exact ⟨by simpa [AtomSep.arm64LinuxCpuView, GhostMtState.toThreadSingle, MtState.toThreadSingle] using hcr.2.1,
         fun i hi => hcr.2.2.2 i hi⟩

private theorem ownMtStateAuth_ptsToBytes_read {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : DFrac} {bs : List (BitVec 8)}
    (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsToBytes addr dq bs) ⊢
      ⌜ms.shared.mem.canRead addr bs.length = true ∧
       ∀ (i : Nat) (hi : i < bs.length),
         ms.shared.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi⌝ := by
  rw [ptsToBytes_eq_atTid tid]
  exact (ownMtStateAuth_frag_agree ms _).trans (BI.pure_mono fun h => ptsToBytes_read_of_mtRel hts h.2.2)

private theorem ptsToBytes_canWrite_of_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {bs : List (BitVec 8)} (hlen : bs.length ≤ 2 ^ 64)
    (hts : ms.threads tid = some ts)
    (hrel : MtMachineRelProp ms (atTid tid (fragPtsTo addr (.own 1) bs))) :
    ms.shared.mem.canWrite addr bs.length = true := by
  have hiff := (mtMachineRelProp_threadSingle_iff hts _).mp hrel
  have hm := hiff.2.1; rw [projectTid_atTid] at hm
  have hm' : AtomSep.MachineRelProp (ms.toThreadSingle ts)
      (fragPtsTo addr (.own 1) bs • Iris.HasUnit.unit) := by rwa [Iris.ORA.unit_right_id_L]
  have hcw := AtomSep.canWrite_of_fragPtsToUninitCore AtomSep.arm64LinuxCpuView (ptsTo_to_uninit_rel hlen hm')
  simpa [AtomSep.arm64LinuxCpuView, GhostMtState.toThreadSingle, MtState.toThreadSingle] using hcw.2

private theorem ownMtStateAuth_ptsToBytes_canWrite {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {bs : List (BitVec 8)} (hlen : bs.length ≤ 2 ^ 64)
    (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsToBytes addr (.own 1) bs) ⊢
      ⌜ms.shared.mem.canWrite addr bs.length = true⌝ := by
  rw [ptsToBytes_eq_atTid tid]
  exact (ownMtStateAuth_frag_agree ms _).trans (BI.pure_mono fun h => ptsToBytes_canWrite_of_mtRel hlen hts h.2.2)

private theorem mtHwMonRel_conc_regs_applyThreadSingle_ph
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {s' : Arm64.State} {newMon : Option ExclMonitor} {invOthers : Bool}
    {f f' : MachineFrag} {ff : MtMachineFrag}
    (hf_hw : f.hwMon = { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none })
    (hf'_hw : f'.hwMon = { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none })
    (hzva : s'.zvaGranule = ms.shared.zvaGranule)
    (hcache : s'.cacheLine = ms.shared.cacheLine)
    (hcpu : s'.cpu = ms.shared.cpu)
    (hhw : MtHwMonRel .conc ms (atTid tid f • ff)) :
    MtHwMonRel .conc (ms.applyThreadSingle tid ts s' newMon invOthers) (atTid tid f' • ff) := by
  have heq_excl : ∀ t, ((atTid tid f' • ff).threads t).exclMonAddr =
      ((atTid tid f • ff).threads t).exclMonAddr := fun t => by
    simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMonAddr]
    split <;> simp [hf_hw, hf'_hw]
  have heq_conc : ∀ t, ((atTid tid f' • ff).threads t).concExclMonAddr =
      ((atTid tid f • ff).threads t).concExclMonAddr := fun t => by
    simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_concExclMonAddr]
    split <;> rfl
  have hzf : (atTid tid f').zvaGranule = (atTid tid f).zvaGranule := by simp [atTid, hf_hw, hf'_hw]
  have hcf : (atTid tid f').cacheLine = (atTid tid f).cacheLine := by simp [atTid, hf_hw, hf'_hw]
  have hcpuf : (atTid tid f').cpuBits = (atTid tid f).cpuBits := by simp [atTid, hf_hw, hf'_hw]
  refine ⟨⟨fun t => by rw [heq_excl t]; exact hhw.1.1 t, fun t ts' hts' => ?_,
    fun t => by rw [heq_conc t]; exact hhw.1.2.2.1 t,
    fun t => by rw [heq_excl t, heq_conc t]; exact hhw.1.2.2.2 t⟩,
    fun ag hag => ?_, fun ag hag => ?_, fun ag hag => ?_⟩
  · rw [heq_conc t]
    by_cases ht : t = tid
    · subst t
      have hnone : ((atTid tid f • ff).threads tid).concExclMonAddr = none :=
        mtExclMonAddrConcDisjoint_conc_none_of_excl_some hhw.1.2.2.2 (by
          simp only [MtMachineFrag.op_threads, atTid, beq_self_eq_true, ↓reduceIte, toThreadCpu,
            ThreadCpuFrag.op_exclMonAddr, hf_hw]
          cases (ff.threads tid).exclMonAddr <;> rfl)
      rw [hnone]; trivial
    · rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ ht] at hts'
      cases invOthers with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hts'
        exact hhw.1.2.1 t ts' hts'
      | true =>
        simp only [↓reduceIte] at hts'
        cases hprev : ms.threads t with
        | none => rw [hprev] at hts'; cases hts'
        | some ts0 =>
          rw [hprev] at hts'; simp only [Option.map_some, Option.some.injEq] at hts'; subst hts'
          have hrel0 := hhw.1.2.1 t ts0 hprev
          unfold ThreadState.invalidateExclMonIfChanged
          cases hm0 : ts0.exclMon with
          | none => exact exclMonAddrRelConc_none_mon (hhw.1.2.2.1 t)
          | some mon0 =>
            dsimp only
            split
            · exact exclMonAddrRelConc_none_mon (hhw.1.2.2.1 t)
            · rw [← hm0]; exact hrel0
  · have hag' : (atTid tid f • ff).zvaGranule = some ag := by
      simpa only [MtMachineFrag.op_zvaGranule, hzf] using hag
    have hsz : (ms.applyThreadSingle tid ts s' newMon invOthers).shared.zvaGranule =
        ms.shared.zvaGranule := hzva
    rw [hsz]; exact hhw.2.1 ag hag'
  · have hag' : (atTid tid f • ff).cacheLine = some ag := by
      simpa only [MtMachineFrag.op_cacheLine, hcf] using hag
    have hsc : (ms.applyThreadSingle tid ts s' newMon invOthers).shared.cacheLine =
        ms.shared.cacheLine := hcache
    rw [hsc]; exact hhw.2.2.1 ag hag'
  · have hag' : (atTid tid f • ff).cpuBits = some ag := by
      simpa only [MtMachineFrag.op_cpuBits, hcpuf] using hag
    have hsc : (ms.applyThreadSingle tid ts s' newMon invOthers).shared.cpu =
        ms.shared.cpu := hcpu
    rw [hsc]; exact hhw.2.2.2 ag hag'

private theorem mtStateAuth_update_regs_writeBytes_apply {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {s' : Arm64.State} {newMon : Option ExclMonitor} {invOthers : Bool}
    {rb rb' : MachineRegs} {ea : BitVec 64} {oldBs newBs : List (BitVec 8)}
    (hts : ms.threads tid = some ts) (hva : UserVaMapped ms.shared.mem) (hsig : MtSigStateInv ms)
    (hlen_eq : oldBs.length = newBs.length) (hlen : oldBs.length ≤ 2 ^ 64)
    (hrb' : MachineRegs.ofState s' = rb') (hmem : s'.mem = ms.shared.mem.writeBytes ea newBs)
    (htpidr : s'.tpidrEl0 = ts.tpidrEl0) (hdit : s'.dit = ts.dit)
    (hos : s'.os = (ms.toThreadSingle ts).os) (hexcl : s'.exclFails.length ≤ ts.exclFails.length)
    (hicache : ∀ a, (ms.shared.icache a).rank ≤ (s'.icache a).rank)
    (hfpcr : s'.fpcr = ts.fpcr := by rfl)
    (hmov : ts.sve.pendingMovprfx = none → s'.sve.pendingMovprfx = none := by intro h; exact h)
    (hzva : s'.zvaGranule = ms.shared.zvaGranule := by rfl)
    (hcache : s'.cacheLine = ms.shared.cacheLine := by rfl)
    (hcpu : s'.cpu = ms.shared.cpu := by rfl) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗
          ptsToBytes ea (.own 1) oldBs) ⊢
      |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' newMon invOthers) ∗
                 regsOwnAt tid rb' ∗ ptsToBytes ea (.own 1) newBs) := by
  simp only [regsOwnAt_eq, ptsToBytes_eq_atTid tid]
  rw [← ownMtFrag_op (atTid tid (fragRegs rb)), ← ownMtFrag_op (atTid tid (fragRegs rb')),
      ← atTid_op, ← atTid_op]
  refine ownMtStateAuth_frag_update
    (hva' := by change UserVaMapped s'.mem; rw [hmem]; exact AtomSep.LinuxMem.writeBytes_userVaMapped hva ea newBs)
    (hsig' := mtSigStateInv_applyThreadSingle hts hsig hos)
    (hrel := fun ff _ _ hmr => ?_)
    (hnoOwn := fun _ => (mtTpidrDiscardOnly_atTid_iff tid _).mpr trivial)
    (hdit := fun ff hd => mtDitRel_applyThreadSingle hts hdit (mtDitRel_mono_right hd))
    (hmon := fun _ => (mtExclMonUnknownOnly_atTid_iff tid _).mpr trivial)
    (hfpcr' := fun h => mtFpcrInv_applyThreadSingle hts h hfpcr)
    (hmov' := fun h => mtMovprfxInv_applyThreadSingle hts h (hmov (mtMovprfxInv_toThreadSingle h hts)))
    (hhw' := fun ff _ hhw => mtHwMonRel_conc_regs_applyThreadSingle_ph rfl rfl hzva hcache hcpu hhw)
  have hts_mr := (mtMachineRelProp_threadSingle_iff hts _).mp hmr
  refine mtMachineRelProp_applyThreadSingle hts (mtMachineRelProp_mono_right hmr) ?_ ?_ ?_
  · have hs := hts_mr.2.1; rw [projectTid_op, projectTid_atTid] at hs
    have hswap1 : (fragRegs rb • fragPtsTo ea (.own 1) oldBs) • projectTid tid ff =
        fragPtsTo ea (.own 1) oldBs • (fragRegs rb • projectTid tid ff) := by
      rw [Iris.ORA.comm (x := fragRegs rb), ← Iris.ORA.assoc]
    have hswap2 : fragPtsToUninit ea newBs.length • (fragRegs rb • projectTid tid ff) =
        (fragRegs rb • fragPtsToUninit ea newBs.length) • projectTid tid ff := by
      rw [Iris.ORA.assoc, Iris.ORA.comm (x := fragPtsToUninit ea _)]
    rw [hswap1] at hs
    have hu := ptsTo_to_uninit_rel hlen hs
    rw [hlen_eq, hswap2] at hu
    have hu_ef := machineRelProp_exclFails_le (ef' := s'.exclFails) hexcl hu
    exact AtomSep.machineRelPropCore_update_regs_writeBytes_uninit AtomSep.arm64LinuxCpuView
      (s := { ms.toThreadSingle ts with exclFails := s'.exclFails }) (s' := s')
      hrb' (by simpa [AtomSep.arm64LinuxCpuView, GhostMtState.toThreadSingle, MtState.toThreadSingle] using hmem)
      htpidr ⟨congrArg (·.brkStart) hos, congrArg (·.brk) hos⟩
      (congrArg (·.physMemAvail) hos) (congrArg (·.fs) hos) (congrArg (·.trace) hos)
      (congrArg (·.sigActions) hos) (congrArg (·.sigAltStack) hos) rfl hu_ef
      (congrArg (·.sigMask) hos) (congrArg (·.sigPending) hos) (hicache := hicache)
      (hstk := congrArg (·.isStackByte) hos)
  · simpa [atTid, projectTid, toThreadCpu, fragRegs, AtomSep.fragRegsCore, fragPtsTo,
      AtomSep.fragPtsToCore] using hts_mr.2.2.2.2.1
  · have hhw := hts_mr.2.2.2.2.2.1; rw [projectTid_op, projectTid_atTid] at hhw; exact hhw

private theorem wpOneStep_memRead {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {inst : Instr}
    {dq : DFrac} {bs : List (BitVec 8)} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hexecThread : ∀ ms tid ts, execThreadPure ms tid ts inst =
      ms.applyThreadSingle tid ts (Arm64.execInstPure inst (ms.toThreadSingle ts))
        (Arm64.execInstPure inst (ms.toThreadSingle ts)).exclMon false)
    (hexec : ∀ s : Arm64.State,
      UserVaMapped s.mem →
      s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canRead ea bs.length = true →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := Arm64.execInstPure inst s
      s'.pc = pc + 4#64 ∧ s'.status = .Running ∧ MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.dit = s.dit ∧
      s'.os = s.os ∧ s'.exclFails.length ≤ s.exclFails.length ∧ s'.icache = s.icache ∧
      s'.fpcr = s.fpcr ∧ s'.sve = s.sve ∧ s'.zvaGranule = s.zvaGranule ∧
      s'.cacheLine = s.cacheLine ∧ s'.cpu = s.cpu ∧ s'.exclMon = s.exclMon)
    (hdet : ∀ s : Arm64.State, Arm64.execInstCore inst s = .det (Arm64.execInstPure inst s) := by intro _; rfl) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsToBytes ea dq bs) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb' ∗ ptsToBytes ea dq bs)) := by
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl htrun).2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ codeWord pc word) ∗
            erasedTrace ∗ regsOwnAt tid rb ∗ ptsToBytes ea dq bs ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure
    (by rw [codeWord_eq_atTid tid]; exact ownMtStateAuth_frag_agree ms _) fun hagree => ?_
  have hva : UserVaMapped ms.shared.mem := hagree.1
  have hsig : MtSigStateInv ms := hagree.2.1
  have hfetch : prog.fetchState (ms.toThreadSingle ts) = some inst :=
    fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
            codeWord pc word ∗ erasedTrace ∗ ptsToBytes ea dq bs ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_regs_eq hts) fun hrb_eq => ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsToBytes ea dq bs) ∗
            codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_ptsToBytes_read hts) fun hread => ?_
  refine persist_extract_pure (BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)) fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  let s := ms.toThreadSingle ts
  let s' := Arm64.execInstPure inst s
  obtain ⟨hpc', hrun', hrb', hmem', htpidr', hdit', hos', hexcl', hicache', hfpcr',
    hsve', hzva', hcache', hcpu', hexclMon'⟩ :=
    hexec s hva htrun hts_pc hrb_eq hread.1 hread.2
  have hex_det : (Arm64.execInst inst s).Rel s' := by
    unfold Arm64.execInst; rw [show s.sve.pendingMovprfx = none from hmov, hdet s]; rfl
  refine pure_intro_sep ⟨execThreadPure ms.ms os ts inst,
    MtStep.exec hge hos_ms htrun hts_fw hfetch hnot_svc hex_det⟩ ?_
  apply BI.forall_intro; intro ms'_raw; apply BI.wand_intro_left
  refine pure_elim_sep_l fun hstep => ?_
  have hms' : ms'_raw = ms.ms.applyThreadSingle os ts s' s'.exclMon false := by
    rw [mtStep_exec_inv hos_ms hts_fw hfetch hnot_svc hstep hmov (hdet s)
      (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
      (hdep := mtStateWfU_sigTrampolineDepth hwf hts), hexecThread]
  subst hms'
  let ms1 := ms.applyThreadSingle tid ts s' s'.exclMon false
  have htn : threadNextU ms1 tid = .runnable (pc + 4#64) := by
    rw [threadNextU_applyThreadSingle_running hge hrun', hpc']
  have hmon_pres : ExclMonPreservedOrCleared ms ms1 :=
    exclMonPreserved_applyThreadSingle hts (Or.inr hexclMon')
  have hnot_gt : ¬ ms1.nextTid > ms.nextTid := Nat.lt_irrefl _
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem, ownTraceChanAuth (Extra := Extra) tr rem) ∗
            (ownMtStateAuth ms ∗ regsOwnAt tid rb ∗ ownExclMonAuth ms ∗
             erasedTrace ∗ codeWord pc word ∗ ptsToBytes ea dq bs ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem => ?_)
  refine bupd_step
    (mtStateAuth_update_regs_apply (newMon := s'.exclMon) (invOthers := false)
      hts hva hsig hrb' hmem' htpidr' hdit' hos' hexcl'
      (hicache := fun a => by rw [hicache']; exact Nat.le_refl _)
      (hfpcr := hfpcr')
      (hmov := fun h => by rw [hsve']; exact h)
      (hzva := hzva')
      (hcache := hcache')
      (hcpu := hcpu'))
    (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
            (ownTraceChanAuth tr rem ∗ ownExclMonAuth ms ∗ erasedTrace ∗ codeWord pc word ∗
             ptsToBytes ea dq bs ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step
    (exclMon_step_ro (ms := ms) (ms' := ms1) hmem' (Nat.le_refl _) hmon_pres)
    (entails_of_ac (show _ =
      iprop(ownExclMonAuth (Extra := Extra) ms ∗
            (ownMtStateAuth ms1 ∗
             regsOwnAt tid rb' ∗ ownTraceChanAuth tr rem ∗ erasedTrace ∗
             codeWord pc word ∗ ptsToBytes ea dq bs ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step
    (traceChan_erased_bupd tr (mtStepEffects prog ms.ms os
      (ms.ms.applyThreadSingle os ts s' s'.exclMon false)) rem)
    (entails_of_ac (show _ =
      iprop((ownTraceChanAuth (Extra := Extra) tr rem ∗ erasedTrace) ∗
            (ownExclMonAuth ms1 ∗
             ownMtStateAuth ms1 ∗
             regsOwnAt tid rb' ∗ codeWord pc word ∗ ptsToBytes ea dq bs ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem', ownTraceChanAuth (Extra := Extra)
              (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' s'.exclMon false)) rem') ∗
            (ownMtStateAuth ms1 ∗
             regsOwnAt tid rb' ∗ ownExclMonAuth ms1 ∗
             erasedTrace ∗ codeWord pc word ∗ ptsToBytes ea dq bs ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem' => ?_)
  refine Entails.trans ?_ BIUpdate.intro
  refine Entails.trans ?_ (BI.exists_intro ms1)
  simp only [hnot_gt, ↓reduceIte]
  refine pure_intro_sep ⟨ms_applyThreadSingle_of_lthreads hl,
    ghostMtStepRel_applyThreadSingle ms tid ts s' s'.exclMon false⟩ ?_
  have hsi := mtStateInterpStop_applyThreadSingle_running (Extra := Extra)
    (prog := prog) (stop := stop) (newMon := s'.exclMon) (invOthers := false)
    (tr' := tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' s'.exclMon false))
    (rem' := rem') hwf hge hts htrun hts_fw hrun'
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms1 ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗
             ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os
               (ms.ms.applyThreadSingle os ts s' s'.exclMon false)) rem' ∗
             blockedRegsPoolU ms (ms.nextTid - 1) ∗
             ownExclMonAuth ms1) ∗
            (regsOwnAt tid rb' ∗ ptsToBytes ea dq bs) ∗
            (erasedTrace ∗ codeWord pc word)) by ac_rfl)) ?_
  exact (BI.sep_mono_left hsi).trans <| (BI.sep_mono_right BI.sep_elim_left).trans <|
    BI.sep_mono_right <| (pure_intro_sep htn .rfl).trans <| BI.sep_emp.mpr.trans <|
    BI.sep_mono_right <| BI.sep_emp.mpr.trans (BI.sep_mono_left wokenRegsPoolU_applyThreadSingle)

private theorem wpOneStep_memWrite {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {inst : Instr}
    {oldBs newBs : List (BitVec 8)} {rb rb' : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hexecThread : ∀ ms tid ts, execThreadPure ms tid ts inst =
      ms.applyThreadSingle tid ts (Arm64.execInstPure inst (ms.toThreadSingle ts))
        (Arm64.execInstPure inst (ms.toThreadSingle ts)).exclMon true)
    (hlen_eq : oldBs.length = newBs.length) (hlen : oldBs.length ≤ 2 ^ 64)
    (hexec : ∀ s : Arm64.State,
      UserVaMapped s.mem →
      s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canWrite ea oldBs.length = true →
      let s' := Arm64.execInstPure inst s
      s'.pc = pc + 4#64 ∧ s'.status = .Running ∧ MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem.writeBytes ea newBs ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.dit = s.dit ∧
      s'.os = s.os ∧ s'.exclFails.length ≤ s.exclFails.length ∧ s'.icache = s.icache ∧
      s'.fpcr = s.fpcr ∧ s'.sve = s.sve ∧ s'.zvaGranule = s.zvaGranule ∧
      s'.cacheLine = s.cacheLine ∧ s'.cpu = s.cpu)
    (hdet : ∀ s : Arm64.State, Arm64.execInstCore inst s = .det (Arm64.execInstPure inst s) := by intro _; rfl) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsToBytes ea (.own 1) oldBs) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb' ∗
              exclMonAt tid none ∗ ptsToBytes ea (.own 1) newBs)) := by
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl htrun).2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ codeWord pc word) ∗
            erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsToBytes ea (.own 1) oldBs ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure
    (by rw [codeWord_eq_atTid tid]; exact ownMtStateAuth_frag_agree ms _) fun hagree => ?_
  have hva : UserVaMapped ms.shared.mem := hagree.1
  have hsig : MtSigStateInv ms := hagree.2.1
  have hfetch : prog.fetchState (ms.toThreadSingle ts) = some inst :=
    fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
            codeWord pc word ∗ erasedTrace ∗ exclMonAt tid r ∗ ptsToBytes ea (.own 1) oldBs ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_regs_eq hts) fun hrb_eq => ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsToBytes ea (.own 1) oldBs) ∗
            codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_ptsToBytes_canWrite hlen hts) fun hcw => ?_
  refine persist_extract_pure (BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)) fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  let s := ms.toThreadSingle ts
  let s' := Arm64.execInstPure inst s
  obtain ⟨hpc', hrun', hrb', hmem', htpidr', hdit', hos', hexcl', hicache', hfpcr',
    hsve', hzva', hcache', hcpu'⟩ :=
    hexec s hva htrun hts_pc hrb_eq hcw
  have hex_det : (Arm64.execInst inst s).Rel s' := by
    unfold Arm64.execInst; rw [show s.sve.pendingMovprfx = none from hmov, hdet s]; rfl
  refine pure_intro_sep ⟨execThreadPure ms.ms os ts inst,
    MtStep.exec hge hos_ms htrun hts_fw hfetch hnot_svc hex_det⟩ ?_
  apply BI.forall_intro; intro ms'_raw; apply BI.wand_intro_left
  refine pure_elim_sep_l fun hstep => ?_
  have hms' : ms'_raw = ms.ms.applyThreadSingle os ts s' s'.exclMon true := by
    rw [mtStep_exec_inv hos_ms hts_fw hfetch hnot_svc hstep hmov (hdet s)
      (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
      (hdep := mtStateWfU_sigTrampolineDepth hwf hts), hexecThread]
  subst hms'
  let ms1 := ms.applyThreadSingle tid ts s' s'.exclMon true
  have htn : threadNextU ms1 tid = .runnable (pc + 4#64) := by
    rw [threadNextU_applyThreadSingle_running hge hrun', hpc']
  have hnot_gt : ¬ ms1.nextTid > ms.nextTid := Nat.lt_irrefl _
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem, ownTraceChanAuth (Extra := Extra) tr rem) ∗
            (ownMtStateAuth ms ∗ regsOwnAt tid rb ∗ ptsToBytes ea (.own 1) oldBs ∗
             ownExclMonAuth ms ∗ exclMonAt tid r ∗
             erasedTrace ∗ codeWord pc word ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem => ?_)
  refine bupd_step
    (mtStateAuth_update_regs_writeBytes_apply (newMon := s'.exclMon) (invOthers := true)
      hts hva hsig hlen_eq hlen hrb' hmem' htpidr' hdit' hos' hexcl'
      (hicache := fun a => by rw [hicache']; exact Nat.le_refl _)
      (hfpcr := hfpcr')
      (hmov := fun h => by rw [hsve']; exact h)
      (hzva := hzva')
      (hcache := hcache')
      (hcpu := hcpu'))
    (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗ ptsToBytes ea (.own 1) oldBs) ∗
            (ownTraceChanAuth tr rem ∗ ownExclMonAuth ms ∗ exclMonAt tid r ∗
             erasedTrace ∗ codeWord pc word ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step
    (exclMon_step_write (ms := ms) (tid := tid) (ts := ts) (s' := s') (newMon := s'.exclMon) (r := r))
    (entails_of_ac (show _ =
      iprop((ownExclMonAuth (Extra := Extra) ms ∗ exclMonAt tid r) ∗
            (ownMtStateAuth ms1 ∗
             regsOwnAt tid rb' ∗ ptsToBytes ea (.own 1) newBs ∗
             ownTraceChanAuth tr rem ∗ erasedTrace ∗ codeWord pc word ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step
    (traceChan_erased_bupd tr (mtStepEffects prog ms.ms os
      (ms.ms.applyThreadSingle os ts s' s'.exclMon true)) rem)
    (entails_of_ac (show _ =
      iprop((ownTraceChanAuth (Extra := Extra) tr rem ∗ erasedTrace) ∗
            (ownExclMonAuth ms1 ∗
             exclMonAt tid none ∗
             ownMtStateAuth ms1 ∗
             regsOwnAt tid rb' ∗ ptsToBytes ea (.own 1) newBs ∗ codeWord pc word ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem', ownTraceChanAuth (Extra := Extra)
              (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' s'.exclMon true)) rem') ∗
            (ownMtStateAuth ms1 ∗
             regsOwnAt tid rb' ∗ ptsToBytes ea (.own 1) newBs ∗
             ownExclMonAuth ms1 ∗
             exclMonAt tid none ∗ erasedTrace ∗ codeWord pc word ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem' => ?_)
  refine Entails.trans ?_ BIUpdate.intro
  refine Entails.trans ?_ (BI.exists_intro ms1)
  simp only [hnot_gt, ↓reduceIte]
  refine pure_intro_sep ⟨ms_applyThreadSingle_of_lthreads hl,
    ghostMtStepRel_applyThreadSingle ms tid ts s' s'.exclMon true⟩ ?_
  have hsi := mtStateInterpStop_applyThreadSingle_running (Extra := Extra)
    (prog := prog) (stop := stop) (newMon := s'.exclMon) (invOthers := true)
    (tr' := tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' s'.exclMon true))
    (rem' := rem') hwf hge hts htrun hts_fw hrun'
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms1 ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗
             ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os
               (ms.ms.applyThreadSingle os ts s' s'.exclMon true)) rem' ∗
             blockedRegsPoolU ms (ms.nextTid - 1) ∗
             ownExclMonAuth ms1) ∗
            (regsOwnAt tid rb' ∗ exclMonAt tid none ∗ ptsToBytes ea (.own 1) newBs) ∗
            (erasedTrace ∗ codeWord pc word)) by ac_rfl)) ?_
  exact (BI.sep_mono_left hsi).trans <| (BI.sep_mono_right BI.sep_elim_left).trans <|
    BI.sep_mono_right <| (pure_intro_sep htn .rfl).trans <| BI.sep_emp.mpr.trans <|
    BI.sep_mono_right <| BI.sep_emp.mpr.trans (BI.sep_mono_left wokenRegsPoolU_applyThreadSingle)

private theorem checkRegSPAligned_of_sp {s : Arm64.State} {rn : Reg} {rb : MachineRegs}
    (hrb : MachineRegs.ofState s = rb) (hsp : rn = .sp → rb.sp.toNat % 16 = 0) :
    Arm64.checkRegSPAligned s rn = true := by
  by_cases h : rn = .sp
  · subst h
    have hmod : s.sp.toNat % 16 = 0 := by
      have : s.sp = rb.sp := by rw [← hrb]; rfl
      rw [this]; exact hsp rfl
    simp only [Arm64.checkRegSPAligned, CpuState.spAligned, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    have h15 : (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
    rw [BitVec.toNat_and, h15, Nat.and_two_pow_sub_one_eq_mod]
    simpa using hmod
  · exact checkRegSPAligned_of_ne_sp h

private theorem allPerm_split_add (m : Memory) (p : Option Perm → Bool)
    (ea : BitVec 64) (k1 k2 : Nat) :
    m.allPerm p ea (k1 + k2) = (m.allPerm p ea k1 && m.allPerm p (ea + BitVec.ofNat 64 k1) k2) := by
  induction k1 generalizing ea with
  | zero => simp [AsmCore.Mem.allPerm]
  | succ n ih =>
    rw [Nat.succ_add, AsmCore.Mem.allPerm, AsmCore.Mem.allPerm, ih (ea + 1#64), Bool.and_assoc]
    congr 2; rw [BitVec.add_assoc]; congr 1; bv_omega

private theorem allMetaReadable_split_add (m : Memory) (ea : BitVec 64) (k1 k2 : Nat) :
    m.allMetaReadable ea (k1 + k2) =
      (m.allMetaReadable ea k1 && m.allMetaReadable (ea + BitVec.ofNat 64 k1) k2) := by
  induction k1 generalizing ea with
  | zero => simp [AsmCore.Mem.allMetaReadable]
  | succ n ih =>
    rw [Nat.succ_add, AsmCore.Mem.allMetaReadable, AsmCore.Mem.allMetaReadable,
      ih (ea + 1#64), Bool.and_assoc]
    congr 2; rw [BitVec.add_assoc]; congr 1; bv_omega

private theorem canRead_split_16 {m : Memory} {ea : BitVec 64} (h : m.canRead ea 16 = true) :
    m.canRead ea 8 = true ∧ m.canRead (ea + 8#64) 8 = true := by
  simp only [AsmCore.Mem.canRead, Bool.and_eq_true] at h ⊢
  have h1 := h.1; have h2 := h.2
  rw [show (16 : Nat) = 8 + 8 from rfl, allPerm_split_add, Bool.and_eq_true] at h1
  rw [show (16 : Nat) = 8 + 8 from rfl, allMetaReadable_split_add, Bool.and_eq_true] at h2
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

private theorem canWrite_split_16 {m : Memory} {ea : BitVec 64} (h : m.canWrite ea 16 = true) :
    m.canWrite ea 8 = true ∧ m.canWrite (ea + 8#64) 8 = true := by
  simp only [AsmCore.Mem.canWrite] at h ⊢
  rw [show (16 : Nat) = 8 + 8 from rfl, allPerm_split_add, Bool.and_eq_true] at h
  exact h

private theorem writeBytes_append_mem (m : Memory) (ea : BitVec 64) (bs1 bs2 : List (BitVec 8)) :
    m.writeBytes ea (bs1 ++ bs2) =
      (m.writeBytes ea bs1).writeBytes (ea + BitVec.ofNat 64 bs1.length) bs2 := by
  induction bs1 generalizing m ea with
  | nil => simp [AsmCore.Mem.writeBytes]
  | cons b rest ih =>
    simp only [List.cons_append, AsmCore.Mem.writeBytes, List.length_cons]
    rw [ih (m.write8 ea b) (ea + 1#64)]; congr 1; bv_omega

public theorem wpOneStep_ldrb_regOff {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {b : BitVec 8}
    {rn rm rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W32 .W8 false rt (.RegOffset rn rm .UXTX 0)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + rb.readReg64 rm = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsToBytes ea dq [b]) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid (rb.writeReg .W32 rt (b.zeroExtend 64)) ∗ ptsToBytes ea dq [b])) := by
  refine wpOneStep_memRead halign hdec (by simp) (fun _ _ _ => rfl) ?_
  intro s hva hrun hpc hrb hcr hr8
  have hbase : s.readReg64 rn = rb.readReg64 rn := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hidx : s.readReg64 rm = rb.readReg64 rm := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hb0 : s.mem.read8 ea = b := by simpa using hr8 0 (by simp)
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (n := 1) (by decide) (by decide) (by simpa using hcr)
  have hs' : Arm64.execInstPure (.ldr .W32 .W8 false rt (.RegOffset rn rm .UXTX 0)) s =
      (s.writeReg .W32 rt (b.zeroExtend 64)).advancePC := by
    simp only [Arm64.execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_ne_sp hrn, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, hbase, hidx, extendVal, BitVec.shiftLeft_zero, hea, huntag, MemWidth.bytes,
      List.length_singleton] at hcr ⊢
    simp [hcr, AsmCore.Mem.readSized, hb0]
  rw [hs']
  refine ⟨?_, ?_, by rw [← hrb]; exact MachineRegs.ofState_writeReg s .W32 rt (b.zeroExtend 64),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, CpuState.zvaGranule, CpuState.cacheLine, hpc, hrun]

public theorem wpOneStep_ldr64_regOff {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {v : BitVec 64}
    {rn rm rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W64 .W64 false rt (.RegOffset rn rm .UXTX 3)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + (rb.readReg64 rm <<< 3) = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid (rb.writeReg64 rt v) ∗ ptsTo64 ea dq v)) := by
  rw [← ptsToBytes_leBytes64_eq]
  refine wpOneStep_memRead halign hdec (by simp) (fun _ _ _ => rfl) ?_
  intro s hva hrun hpc hrb hcr hr8
  have hbase : s.readReg64 rn = rb.readReg64 rn := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hidx : s.readReg64 rm = rb.readReg64 rm := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hr64 : s.mem.read64 ea = v := read64_of_read8_leBytes64 hr8
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (n := 8) (by decide) (by decide) (by simpa [leBytes64_len] using hcr)
  have hs' : Arm64.execInstPure (.ldr .W64 .W64 false rt (.RegOffset rn rm .UXTX 3)) s =
      (s.writeReg .W64 rt v).advancePC := by
    simp only [Arm64.execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_ne_sp hrn, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, hbase, hidx, extendVal, hea, huntag, MemWidth.bytes, leBytes64_len] at hcr ⊢
    simp [hcr, AsmCore.Mem.readSized, hr64]
  rw [hs']
  refine ⟨?_, ?_, by rw [← hrb]; exact MachineRegs.ofState_writeReg64 s rt v,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, CpuState.zvaGranule, CpuState.cacheLine, hpc, hrun]

public theorem wpOneStep_ldr64_postIdx {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {v : BitVec 64}
    {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W64 .W64 false rt (.PostIndex rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg64 rt v) ∗ ptsTo64 ea dq v)) := by
  rw [← ptsToBytes_leBytes64_eq]
  refine wpOneStep_memRead halign hdec (by simp) (fun _ _ _ => rfl) ?_
  intro s hva hrun hpc hrb hcr hr8
  have hbase : s.readReg64 rn = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
  have hr64 : s.mem.read64 ea = v := read64_of_read8_leBytes64 hr8
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (n := 8) (by decide) (by decide) (by simpa [leBytes64_len] using hcr)
  have hs' : Arm64.execInstPure (.ldr .W64 .W64 false rt (.PostIndex rn off)) s =
      ((s.writeReg64 rn (ea + off)).writeReg .W64 rt v).advancePC := by
    simp only [Arm64.execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_sp hrb hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, hbase, huntag, MemWidth.bytes, leBytes64_len] at hcr ⊢
    simp [hcr, AsmCore.Mem.readSized, hr64]
  rw [hs']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hpc]
  · simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hrun]
  · change MachineRegs.ofState ((s.writeReg64 rn (ea + off)).writeReg64 rt v) = _
    rw [MachineRegs.ofState_writeReg64, MachineRegs.ofState_writeReg64, hrb]
  all_goals simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, CpuState.zvaGranule, CpuState.cacheLine]

public theorem wpOneStep_str64_regOff {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {old : BitVec 64}
    {rn rm rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W64 rt (.RegOffset rn rm .UXTX 3)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + (rb.readReg64 rm <<< 3) = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb ∗
              exclMonAt tid none ∗ ptsTo64 ea (.own 1) (rb.readReg64 rt))) := by
  rw [← ptsToBytes_leBytes64_eq, ← ptsToBytes_leBytes64_eq]
  refine wpOneStep_memWrite halign hdec (by simp) (fun _ _ _ => rfl) rfl (by simp) ?_
  intro s hva hrun hpc hrb hcw
  have hbase : s.readReg64 rn = rb.readReg64 rn := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hidx : s.readReg64 rm = rb.readReg64 rm := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hrt : s.readReg64 rt = rb.readReg64 rt := by rw [← MachineRegs.readReg64_ofState, hrb]
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (n := 8) (by decide) (by decide) (by simpa [leBytes64_len] using hcw)
  have hs' : Arm64.execInstPure (.str .W64 rt (.RegOffset rn rm .UXTX 3)) s =
      (s.storeMem (s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt)))).advancePC := by
    simp only [Arm64.execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_ne_sp hrn, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, hbase, hidx, extendVal, hea, huntag, MemWidth.bytes, leBytes64_len] at hcw ⊢
    simp [hcw, hrt, AsmCore.Mem.writeSized, AtomSep.write64_eq_writeBytes_core]
  rw [hs']
  refine ⟨?_, ?_, hrb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [CpuState.advancePC, CpuState.storeMem, CpuState.zvaGranule, CpuState.cacheLine, hpc, hrun]

public theorem wpOneStep_str64_postIdx {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {old : BitVec 64}
    {rn rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W64 rt (.PostIndex rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid (rb.writeReg64 rn (ea + off)) ∗
              exclMonAt tid none ∗ ptsTo64 ea (.own 1) (rb.readReg64 rt))) := by
  rw [← ptsToBytes_leBytes64_eq, ← ptsToBytes_leBytes64_eq]
  refine wpOneStep_memWrite halign hdec (by simp) (fun _ _ _ => rfl) rfl (by simp) ?_
  intro s hva hrun hpc hrb hcw
  have hbase : s.readReg64 rn = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
  have hrt : s.readReg64 rt = rb.readReg64 rt := by rw [← MachineRegs.readReg64_ofState, hrb]
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (n := 8) (by decide) (by decide) (by simpa [leBytes64_len] using hcw)
  have hs' : Arm64.execInstPure (.str .W64 rt (.PostIndex rn off)) s =
      ((s.storeMem (s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt)))).writeReg64 rn (ea + off)).advancePC := by
    simp only [Arm64.execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_ne_sp hrn, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, hbase, huntag, MemWidth.bytes, leBytes64_len] at hcw ⊢
    simp [hcw, hrt, AsmCore.Mem.writeSized, AtomSep.write64_eq_writeBytes_core]
  rw [hs']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, hpc]
  · simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, hrun]
  · change MachineRegs.ofState ((s.storeMem _).writeReg64 rn (ea + off)) = _
    rw [MachineRegs.ofState_writeReg64]; exact congrArg (fun x => x.writeReg64 rn (ea + off)) hrb
  all_goals simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, CpuState.zvaGranule, CpuState.cacheLine]

public theorem wpOneStep_str64_preIdx {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {old : BitVec 64}
    {rn rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W64 rt (.PreIndex rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid (rb.writeReg64 rn ea) ∗
              exclMonAt tid none ∗ ptsTo64 ea (.own 1) (rb.readReg64 rt))) := by
  rw [← ptsToBytes_leBytes64_eq, ← ptsToBytes_leBytes64_eq]
  refine wpOneStep_memWrite halign hdec (by simp) (fun _ _ _ => rfl) rfl (by simp) ?_
  intro s hva hrun hpc hrb hcw
  have hbase : s.readReg64 rn = rb.readReg64 rn := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hrt : s.readReg64 rt = rb.readReg64 rt := by rw [← MachineRegs.readReg64_ofState, hrb]
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (n := 8) (by decide) (by decide) (by simpa [leBytes64_len] using hcw)
  have hs' : Arm64.execInstPure (.str .W64 rt (.PreIndex rn off)) s =
      ((s.storeMem (s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt)))).writeReg64 rn ea).advancePC := by
    simp only [Arm64.execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_sp hrb hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, hbase, hea, huntag, MemWidth.bytes, leBytes64_len] at hcw ⊢
    simp [hcw, hrt, AsmCore.Mem.writeSized, AtomSep.write64_eq_writeBytes_core]
  rw [hs']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, hpc]
  · simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, hrun]
  · change MachineRegs.ofState ((s.storeMem _).writeReg64 rn ea) = _
    rw [MachineRegs.ofState_writeReg64]; exact congrArg (fun x => x.writeReg64 rn ea) hrb
  all_goals simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, CpuState.zvaGranule, CpuState.cacheLine]

public theorem wpOneStep_stp64_offset {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {old1 old2 : BitVec 64}
    {rn rt1 rt2 : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stp .W64 rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗
              ptsTo64 ea (.own 1) (rb.readReg64 rt1) ∗
              ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2))) := by
  have hpair : ∀ v1 v2 : BitVec 64,
      iprop(ptsTo64 (Extra := Extra) ea (.own 1) v1 ∗ ptsTo64 (ea + 8#64) (.own 1) v2) =
        ptsToBytes ea (.own 1) (leBytes64 v1 ++ leBytes64 v2) := fun v1 v2 => by
    rw [← ptsToBytes_leBytes64_eq, ← ptsToBytes_leBytes64_eq,
      ptsToBytes_append ea (.own 1) (leBytes64 v1) (leBytes64 v2) (by simp)]; rfl
  rw [show iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        exclMonAt tid r ∗ ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2) =
      iprop(codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        exclMonAt tid r ∗ (ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2)) by ac_rfl,
    hpair]
  have hpost : (fun tn : ThreadNextU => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt (Extra := Extra) tid rb ∗
        exclMonAt tid none ∗ ptsTo64 ea (.own 1) (rb.readReg64 rt1) ∗
        ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2))) =
      (fun tn : ThreadNextU => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb ∗
        exclMonAt tid none ∗
        ptsToBytes ea (.own 1) (leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2)))) := by
    funext tn; rw [← hpair]
  rw [hpost]
  refine wpOneStep_memWrite halign hdec (by simp) (fun _ _ _ => rfl) rfl (by simp) ?_
  intro s hva hrun hpc hrb hcw
  have hbase : s.readReg64 rn = rb.readReg64 rn := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hrt1 : s.readReg64 rt1 = rb.readReg64 rt1 := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hrt2 : s.readReg64 rt2 = rb.readReg64 rt2 := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hcw16 : s.mem.canWrite ea 16 = true := by simpa [leBytes64_len] using hcw
  obtain ⟨hcw1, hcw2⟩ := canWrite_split_16 hcw16
  have huntag1 : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (by decide) (by decide) hcw1
  have huntag2 : s.untagDataAddr (ea + 8#64) = ea + 8#64 :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (by decide) (by decide) hcw2
  have hm : (s.mem.write64 ea (rb.readReg64 rt1)).write64 (ea + 8#64) (rb.readReg64 rt2) =
      s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2)) := by
    rw [writeBytes_append_mem, AtomSep.write64_eq_writeBytes_core,
      AtomSep.write64_eq_writeBytes_core, leBytes64_len]
  have hs' : Arm64.execInstPure (.stp .W64 rt1 rt2 (.Offset rn off)) s =
      (s.storeMem (s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2)))).advancePC := by
    simp only [Arm64.execInstPure, execStp, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_sp hrb hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, hbase, hea, huntag1, huntag2, MemWidth.bytes, hcw1, hcw2, Bool.and_self, hrt1, hrt2,
      AsmCore.Mem.writeSized, hm]
  rw [hs']
  refine ⟨?_, ?_, hrb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [CpuState.advancePC, CpuState.storeMem, CpuState.zvaGranule, CpuState.cacheLine, hpc, hrun]

public theorem wpOneStep_ldp64_offset {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {v1 v2 : BitVec 64}
    {rn rt1 rt2 : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldp .W64 false rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid ((rb.writeReg64 rt1 v1).writeReg64 rt2 v2) ∗
              ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2)) := by
  have hpair : iprop(ptsTo64 (Extra := Extra) ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2) =
      ptsToBytes ea dq (leBytes64 v1 ++ leBytes64 v2) := by
    rw [← ptsToBytes_leBytes64_eq, ← ptsToBytes_leBytes64_eq,
      ptsToBytes_append ea dq (leBytes64 v1) (leBytes64 v2) (by simp)]; rfl
  rw [show iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2) =
      iprop(codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        (ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2)) by ac_rfl, hpair]
  refine wpOneStep_memRead halign hdec (by simp) (fun _ _ _ => rfl) ?_
  intro s hva hrun hpc hrb hcr hr8
  have hbase : s.readReg64 rn = rb.readReg64 rn := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hcr16 : s.mem.canRead ea 16 = true := by simpa [leBytes64_len] using hcr
  obtain ⟨hcr1, hcr2⟩ := canRead_split_16 hcr16
  have huntag1 : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hcr1
  have huntag2 : s.untagDataAddr (ea + 8#64) = ea + 8#64 :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hcr2
  have hr1 : s.mem.read64 ea = v1 := read64_of_read8_leBytes64 fun i hi => by
    have h := hr8 i (by simp; omega)
    rw [List.getElem_append_left (by show i < (leBytes64 v1).length; rw [leBytes64_len]; omega)] at h
    exact h
  have hr2 : s.mem.read64 (ea + 8#64) = v2 := read64_of_read8_leBytes64 fun i hi => by
    have h := hr8 (8 + i) (by simp; omega)
    have haddr : ea + 8#64 + BitVec.ofNat 64 i = ea + BitVec.ofNat 64 (8 + i) := by
      rw [BitVec.add_assoc]; congr 1; bv_omega
    rw [haddr, h, List.getElem_append_right (by show (leBytes64 v1).length ≤ 8 + i; rw [leBytes64_len]; omega)]
    simp only [leBytes64_len, Nat.add_sub_cancel_left]; rfl
  have hs' : Arm64.execInstPure (.ldp .W64 false rt1 rt2 (.Offset rn off)) s =
      ((s.writeReg .W64 rt1 v1).writeReg .W64 rt2 v2).advancePC := by
    simp only [Arm64.execInstPure, execLdp, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_sp hrb hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, hbase, hea, huntag1, huntag2, MemWidth.bytes, hcr1, hcr2, Bool.and_self,
      AsmCore.Mem.readSized, hr1, hr2]
  rw [hs']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hpc]
  · simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hrun]
  · change MachineRegs.ofState ((s.writeReg64 rt1 v1).writeReg64 rt2 v2) = _
    rw [MachineRegs.ofState_writeReg64, MachineRegs.ofState_writeReg64, hrb]
  all_goals simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, CpuState.zvaGranule, CpuState.cacheLine]

end CaseStudies.MiniThreadRT.Proofs.Runtime
