/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Sha2.HaclPure

/-!
# Linear SHA-256 Recurrences & Instruction-AST Folding Lemmas for `hacl::sha256_update`

Defines the $O(1)$-lookup linear message schedule `sha256W`, sliding working-state recurrences
`sha256A` / `sha256E`, `sha256CompressBlock_eq_sha256AE`, and HACL instruction-AST folding lemmas
consumed by `LibsignalBinary.Proofs.Crypto.Sha2.HaclUpdate` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Sha2.HaclUpdateDefs

open Arm64 (Instr Reg word32OfBytesLE rev32_64)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Entails MachineRegs Reaches CodeAtomLoaded regsOwn)
open AtomSep.ObjLink (LinkPlacement)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref
  (sha256K beU32OfBytes
   sha256SmallSigma0 sha256SmallSigma1 sha256BigSigma0 sha256BigSigma1
   sha256Ch sha256Maj sha256Schedule sha256Round sha256CompressBlock)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclPure (rev32_word32OfBytesLE_eq_beU32OfBytes)

/-! ## 1. Bitwise 32-Bit Identity Bridges (`Ch`, `Maj`, $\Sigma_0$, $\Sigma_1$, $\sigma_0$, $\sigma_1$) -/

private theorem bv32_add_left_comm (a b c : BitVec 32) : a + (b + c) = b + (a + c) := by
  rw [← BitVec.add_assoc, BitVec.add_comm a b, BitVec.add_assoc]

private theorem bv32_xor_left_comm (a b c : BitVec 32) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm a b, BitVec.xor_assoc]

local macro "bv32_add_ac" : tactic =>
  `(tactic| simp only [BitVec.add_assoc, BitVec.add_comm, bv32_add_left_comm])

local macro "bv32_xor_ac" : tactic =>
  `(tactic| simp only [BitVec.xor_assoc, BitVec.xor_comm, bv32_xor_left_comm])

theorem sha256Ch_eq_orr_bic (e f g : BitVec 32) :
    (e &&& f) ||| (g &&& ~~~e) = sha256Ch e f g := by
  unfold sha256Ch; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor,
    hi, decide_true, Bool.true_and]
  cases e.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;> rfl

theorem sha256Ch_eq_add_bic (e f g : BitVec 32) :
    (e &&& f) + (g &&& ~~~e) = sha256Ch e f g := by
  have hand : (e &&& f) &&& (g &&& ~~~e) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
      hi, decide_true, Bool.true_and]
    cases e.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;> rfl
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hand, sha256Ch_eq_orr_bic]

theorem sha256Ch_add_1 (e f g x : BitVec 32) :
    ((e &&& f) + x) + (g &&& ~~~e) = x + sha256Ch e f g := by
  rw [← sha256Ch_eq_add_bic]; bv32_add_ac

theorem sha256Ch_add_2 (e f g x : BitVec 32) :
    (x + (g &&& ~~~e)) + (e &&& f) = x + sha256Ch e f g := by
  rw [← sha256Ch_eq_add_bic]; bv32_add_ac

theorem sha256Maj_eq_and_xor (a b c : BitVec 32) :
    (a &&& (b ^^^ c)) ^^^ (b &&& c) = sha256Maj a b c := by
  unfold sha256Maj; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

theorem sha256Maj_eq_and_xor_comm (a b c : BitVec 32) :
    ((a ^^^ b) &&& c) ^^^ (a &&& b) = sha256Maj a b c := by
  unfold sha256Maj; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

private theorem rotateRight32_eq_rotateLeft32 (x : BitVec 32) (r l : Nat)
    (hr : r < 32 := by decide) (hl : l < 32 := by decide)
    (h1 : 32 - r = l := by rfl) (h2 : 32 - l = r := by rfl) :
    x.rotateRight r = x.rotateLeft l := by
  rw [BitVec.rotateRight_eq_rotateRightAux_of_lt hr, BitVec.rotateLeft_eq_rotateLeftAux_of_lt hl]
  unfold BitVec.rotateRightAux BitVec.rotateLeftAux; rw [h1, h2, BitVec.or_comm]

private theorem setWidth32_append_ushiftRight_eq_rotateLeft (x : BitVec 32) (r l : Nat)
    (hl : l < 32 := by decide) (hrl : r + l = 32 := by rfl) :
    BitVec.setWidth 32 ((x ++ x) >>> r) = x.rotateLeft l := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
      BitVec.getLsbD_rotateLeft_of_le hl]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hlt : i < l
  · have hlt2 : r + i < 32 := by omega
    simp only [hlt, hlt2, ↓reduceIte]; congr 1; omega
  · have hlt2 : ¬(r + i < 32) := by omega
    simp only [hlt, hlt2, ↓reduceIte]; congr 1; omega

theorem extr32_2 (x : BitVec 32) : BitVec.setWidth 32 ((x ++ x) >>> 2) = x.rotateRight 2 := by
  rw [setWidth32_append_ushiftRight_eq_rotateLeft x 2 30, ← rotateRight32_eq_rotateLeft32 x 2 30]
theorem extr32_6 (x : BitVec 32) : BitVec.setWidth 32 ((x ++ x) >>> 6) = x.rotateRight 6 := by
  rw [setWidth32_append_ushiftRight_eq_rotateLeft x 6 26, ← rotateRight32_eq_rotateLeft32 x 6 26]
theorem extr32_11 (x : BitVec 32) : BitVec.setWidth 32 ((x ++ x) >>> 11) = x.rotateRight 11 := by
  rw [setWidth32_append_ushiftRight_eq_rotateLeft x 11 21, ← rotateRight32_eq_rotateLeft32 x 11 21]
theorem extr32_13 (x : BitVec 32) : BitVec.setWidth 32 ((x ++ x) >>> 13) = x.rotateRight 13 := by
  rw [setWidth32_append_ushiftRight_eq_rotateLeft x 13 19, ← rotateRight32_eq_rotateLeft32 x 13 19]
theorem extr32_18 (x : BitVec 32) : BitVec.setWidth 32 ((x ++ x) >>> 18) = x.rotateRight 18 := by
  rw [setWidth32_append_ushiftRight_eq_rotateLeft x 18 14, ← rotateRight32_eq_rotateLeft32 x 18 14]
theorem extr32_19 (x : BitVec 32) : BitVec.setWidth 32 ((x ++ x) >>> 19) = x.rotateRight 19 := by
  rw [setWidth32_append_ushiftRight_eq_rotateLeft x 19 13, ← rotateRight32_eq_rotateLeft32 x 19 13]

theorem sha256SmallSigma0_eq_18_3_7 (x : BitVec 32) :
    ((BitVec.setWidth 32 ((x ++ x) >>> 18) ^^^ (x >>> 3)) ^^^ x.rotateRight 7) = sha256SmallSigma0 x := by
  unfold sha256SmallSigma0; rw [extr32_18]; bv32_xor_ac

theorem sha256SmallSigma1_eq_19_10_17 (x : BitVec 32) :
    ((BitVec.setWidth 32 ((x ++ x) >>> 19) ^^^ (x >>> 10)) ^^^ x.rotateRight 17) = sha256SmallSigma1 x := by
  unfold sha256SmallSigma1; rw [extr32_19]; bv32_xor_ac

theorem sha256BigSigma0_eq (x : BitVec 32) :
    ((BitVec.setWidth 32 ((x ++ x) >>> 2) ^^^ x.rotateRight 13) ^^^ x.rotateRight 22) = sha256BigSigma0 x := by
  unfold sha256BigSigma0; rw [extr32_2]

theorem sha256BigSigma0_eq_13_22_2 (x : BitVec 32) :
    ((BitVec.setWidth 32 ((x ++ x) >>> 13) ^^^ x.rotateRight 22) ^^^ x.rotateRight 2) = sha256BigSigma0 x := by
  unfold sha256BigSigma0; rw [extr32_13]; bv32_xor_ac

theorem sha256BigSigma1_eq (x : BitVec 32) :
    ((BitVec.setWidth 32 ((x ++ x) >>> 6) ^^^ x.rotateRight 11) ^^^ x.rotateRight 25) = sha256BigSigma1 x := by
  unfold sha256BigSigma1; rw [extr32_6]

theorem sha256BigSigma1_eq_11_25_6 (x : BitVec 32) :
    ((BitVec.setWidth 32 ((x ++ x) >>> 11) ^^^ x.rotateRight 25) ^^^ x.rotateRight 6) = sha256BigSigma1 x := by
  unfold sha256BigSigma1; rw [extr32_11]; bv32_xor_ac

/-! ## 2. Linear Schedule (`sha256W`) & Linear Working-State Window (`sha256A`, `sha256E`) -/

private def sha256ScheduleStep (ws : List (BitVec 32)) (i : Nat) : List (BitVec 32) :=
  let w16_back := ws.getD i 0#32
  let w15_back := ws.getD (i + 1) 0#32
  let w7_back  := ws.getD (i + 9) 0#32
  let w2_back  := ws.getD (i + 14) 0#32
  let next := w16_back + sha256SmallSigma0 w15_back + w7_back + sha256SmallSigma1 w2_back
  ws ++ [next]

private def sha256ScheduleN (n : Nat) (w16 : List (BitVec 32)) : List (BitVec 32) :=
  (List.range n).foldl sha256ScheduleStep (w16.take 16)

private theorem sha256Schedule_eq_sha256ScheduleN (w16 : List (BitVec 32)) :
    sha256Schedule w16 = sha256ScheduleN 48 w16 := by
  unfold sha256Schedule sha256ScheduleN sha256ScheduleStep
  rfl

/-- Linear `i`-th schedule word `W_i` ($0 \le i < 64$). -/
def sha256W (block : List (BitVec 8)) (i : Nat) : BitVec 32 :=
  (sha256ScheduleN 48 ((List.range 16).map fun j => beU32OfBytes ((block.drop (4 * j)).take 4))).getD i 0#32

theorem sha256Schedule_getD_eq_sha256W (block : List (BitVec 8)) (i : Nat) :
    (sha256Schedule ((List.range 16).map fun j => beU32OfBytes ((block.drop (4 * j)).take 4))).getD i 0#32 =
      sha256W block i := by
  unfold sha256W
  rw [sha256Schedule_eq_sha256ScheduleN]

private theorem getD_append_singleton {α : Type} (xs : List α) (x d : α) (k : Nat) :
    (xs ++ [x]).getD k d = if k < xs.length then xs.getD k d else if k = xs.length then x else d := by
  induction xs generalizing k with
  | nil =>
    rcases k with _ | _ | k <;> simp
  | cons y ys ih =>
    rcases k with _ | k
    · simp
    · simp only [List.cons_append, List.getD_cons_succ, List.length_cons, ih k]
      by_cases h1 : k < ys.length
      · have h2 : k + 1 < ys.length + 1 := by omega
        simp [h1, h2]
      · by_cases h2 : k = ys.length
        · subst h2; simp
        · have h3 : ¬(k + 1 < ys.length + 1) := by omega
          simp [h1, h2, h3]

private theorem sha256ScheduleN_zero (w16 : List (BitVec 32)) :
    sha256ScheduleN 0 w16 = w16.take 16 := rfl

private theorem sha256ScheduleN_succ (n : Nat) (w16 : List (BitVec 32)) :
    sha256ScheduleN (n + 1) w16 = sha256ScheduleStep (sha256ScheduleN n w16) n := by
  unfold sha256ScheduleN
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

attribute [local irreducible] sha256ScheduleN

private theorem sha256ScheduleN_spec (block : List (BitVec 8)) (n : Nat) :
    let w16 := (List.range 16).map fun j => beU32OfBytes ((block.drop (4 * j)).take 4)
    (sha256ScheduleN n w16).length = 16 + n ∧
      (∀ k < 16, (sha256ScheduleN n w16).getD k 0#32 = beU32OfBytes ((block.drop (4 * k)).take 4)) ∧
      (∀ k, 16 ≤ k → k < 16 + n →
        (sha256ScheduleN n w16).getD k 0#32 =
          (sha256ScheduleN n w16).getD (k - 16) 0#32 +
            sha256SmallSigma0 ((sha256ScheduleN n w16).getD (k - 15) 0#32) +
            (sha256ScheduleN n w16).getD (k - 7) 0#32 +
            sha256SmallSigma1 ((sha256ScheduleN n w16).getD (k - 2) 0#32)) := by
  intro w16
  induction n with
  | zero =>
    rw [sha256ScheduleN_zero]
    have htake : w16.take 16 = w16 := List.take_of_length_le (by simp [w16])
    rw [htake]
    refine ⟨by simp [w16], fun k hk => ?_, fun _ h16 hk => by omega⟩
    dsimp only [w16]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
        Option.map_some, Option.getD_some]
  | succ n ih =>
    rcases ih with ⟨hlen, hlt16, hge16⟩
    rw [sha256ScheduleN_succ]
    unfold sha256ScheduleStep
    refine ⟨by rw [List.length_append, List.length_singleton, hlen]; omega,
      fun k hk => ?_, fun k h16 hk => ?_⟩
    · rw [getD_append_singleton, hlen, ite_eq_left_iff.mpr (by omega)]
      exact hlt16 k hk
    · by_cases hlt : k < 16 + n
      · rw [getD_append_singleton, hlen, ite_eq_left_iff.mpr (by omega),
            getD_append_singleton, hlen, ite_eq_left_iff.mpr (by omega),
            getD_append_singleton, hlen, ite_eq_left_iff.mpr (by omega),
            getD_append_singleton, hlen, ite_eq_left_iff.mpr (by omega),
            getD_append_singleton, hlen, ite_eq_left_iff.mpr (by omega)]
        exact hge16 k h16 hlt
      · have heq : k = 16 + n := by omega
        subst heq
        rw [getD_append_singleton, hlen, ite_eq_right_iff.mpr (by omega),
            ite_eq_left_iff.mpr (by omega),
            getD_append_singleton, hlen, ite_eq_left_iff.mpr (by omega),
            getD_append_singleton, hlen, ite_eq_left_iff.mpr (by omega),
            getD_append_singleton, hlen, ite_eq_left_iff.mpr (by omega),
            getD_append_singleton, hlen, ite_eq_left_iff.mpr (by omega)]
        congr 1; congr 1; congr 1
        · congr 1; omega
        · congr 2; omega
        · congr 1; omega
        · congr 2; omega

theorem sha256W_lt_16 (block : List (BitVec 8)) (i : Nat) (hi : i < 16 := by decide) :
    sha256W block i = beU32OfBytes ((block.drop (4 * i)).take 4) := by
  unfold sha256W
  exact (sha256ScheduleN_spec block 48).2.1 i hi

theorem sha256W_ge_16 (block : List (BitVec 8)) (i : Nat)
    (h16 : 16 ≤ i := by decide) (hi64 : i < 64 := by decide) :
    sha256W block i =
      sha256W block (i - 16) + sha256SmallSigma0 (sha256W block (i - 15)) +
        sha256W block (i - 7) + sha256SmallSigma1 (sha256W block (i - 2)) := by
  unfold sha256W
  exact (sha256ScheduleN_spec block 48).2.2 i h16 (by omega)

theorem sha256W_init (block : List (BitVec 8)) (i : Nat)
    (hblock : block.length = 64) (hi : i < 16 := by decide) :
    (rev32_64 ((word32OfBytesLE block (4 * i)).zeroExtend 64)).truncate 32 = sha256W block i := by
  rw [rev32_word32OfBytesLE_eq_beU32OfBytes block (4 * i) (by omega), sha256W_lt_16 block i hi]

theorem sha256W_init_off (block : List (BitVec 8)) (off i : Nat)
    (hblock : block.length = 64) (hi : i < 16 := by decide) (hoff : 4 * i = off := by decide) :
    (rev32_64 ((word32OfBytesLE block off).zeroExtend 64)).truncate 32 = sha256W block i := by
  subst hoff
  exact sha256W_init block i hblock hi

@[expose] def sha256T1 (e f g h k w : BitVec 32) : BitVec 32 :=
  h + sha256BigSigma1 e + sha256Ch e f g + k + w

@[expose] def sha256T2 (a b c : BitVec 32) : BitVec 32 :=
  sha256BigSigma0 a + sha256Maj a b c

@[expose] def sha256Window (st : List (BitVec 32)) (block : List (BitVec 8)) :
    Nat → (BitVec 32 × BitVec 32) × (BitVec 32 × BitVec 32) ×
          (BitVec 32 × BitVec 32) × (BitVec 32 × BitVec 32)
  | 0 => ((st.getD 0 0#32, st.getD 4 0#32),
          (st.getD 1 0#32, st.getD 5 0#32),
          (st.getD 2 0#32, st.getD 6 0#32),
          (st.getD 3 0#32, st.getD 7 0#32))
  | i + 1 =>
    let ((a3, e3), (a2, e2), (a1, e1), (a0, e0)) := sha256Window st block i
    let t1 := sha256T1 e3 e2 e1 e0 (sha256K.getD i 0#32) (sha256W block i)
    let t2 := sha256T2 a3 a2 a1
    ((t1 + t2, a0 + t1), (a3, e3), (a2, e2), (a1, e1))

def sha256AE (st : List (BitVec 32)) (block : List (BitVec 8)) : Nat → BitVec 32 × BitVec 32
  | 0 => (st.getD 3 0#32, st.getD 7 0#32)
  | 1 => (st.getD 2 0#32, st.getD 6 0#32)
  | 2 => (st.getD 1 0#32, st.getD 5 0#32)
  | k + 3 => (sha256Window st block k).1

def sha256A (st : List (BitVec 32)) (block : List (BitVec 8)) (k : Nat) : BitVec 32 :=
  (sha256AE st block k).1

def sha256E (st : List (BitVec 32)) (block : List (BitVec 8)) (k : Nat) : BitVec 32 :=
  (sha256AE st block k).2

private theorem sha256Window_eq (st : List (BitVec 32)) (block : List (BitVec 8)) (i : Nat) :
    sha256Window st block i =
      (sha256AE st block (i + 3), sha256AE st block (i + 2),
       sha256AE st block (i + 1), sha256AE st block i) := by
  induction i with
  | zero => simp only [sha256Window, sha256AE]
  | succ i ih =>
    have hstep : sha256AE st block (i + 1 + 3) = (sha256Window st block (i + 1)).1 := by
      simp only [sha256AE]
    rw [hstep]; simp only [sha256Window, ih]

theorem sha256A_0 (st : List (BitVec 32)) (block : List (BitVec 8)) :
    st.getD 3 0#32 = sha256A st block 0 := by simp only [sha256A, sha256AE]
theorem sha256A_1 (st : List (BitVec 32)) (block : List (BitVec 8)) :
    st.getD 2 0#32 = sha256A st block 1 := by simp only [sha256A, sha256AE]
theorem sha256A_2 (st : List (BitVec 32)) (block : List (BitVec 8)) :
    st.getD 1 0#32 = sha256A st block 2 := by simp only [sha256A, sha256AE]
theorem sha256A_3 (st : List (BitVec 32)) (block : List (BitVec 8)) :
    st.getD 0 0#32 = sha256A st block 3 := by simp only [sha256A, sha256AE, sha256Window]
theorem sha256E_0 (st : List (BitVec 32)) (block : List (BitVec 8)) :
    st.getD 7 0#32 = sha256E st block 0 := by simp only [sha256E, sha256AE]
theorem sha256E_1 (st : List (BitVec 32)) (block : List (BitVec 8)) :
    st.getD 6 0#32 = sha256E st block 1 := by simp only [sha256E, sha256AE]
theorem sha256E_2 (st : List (BitVec 32)) (block : List (BitVec 8)) :
    st.getD 5 0#32 = sha256E st block 2 := by simp only [sha256E, sha256AE]
theorem sha256E_3 (st : List (BitVec 32)) (block : List (BitVec 8)) :
    st.getD 4 0#32 = sha256E st block 3 := by simp only [sha256E, sha256AE, sha256Window]

theorem sha256A_step (st : List (BitVec 32)) (block : List (BitVec 8)) (i : Nat) :
    sha256A st block (i + 4) =
      sha256T1 (sha256E st block (i + 3)) (sha256E st block (i + 2))
        (sha256E st block (i + 1)) (sha256E st block i) (sha256K.getD i 0#32) (sha256W block i) +
      sha256T2 (sha256A st block (i + 3)) (sha256A st block (i + 2)) (sha256A st block (i + 1)) := by
  have h : sha256A st block (i + 4) = (sha256Window st block (i + 1)).1.1 := by
    simp only [sha256A, sha256AE]
  rw [h]; simp only [sha256Window, sha256Window_eq, sha256A, sha256E]

theorem sha256E_step (st : List (BitVec 32)) (block : List (BitVec 8)) (i : Nat) :
    sha256E st block (i + 4) =
      sha256A st block i +
      sha256T1 (sha256E st block (i + 3)) (sha256E st block (i + 2))
        (sha256E st block (i + 1)) (sha256E st block i) (sha256K.getD i 0#32) (sha256W block i) := by
  have h : sha256E st block (i + 4) = (sha256Window st block (i + 1)).1.2 := by
    simp only [sha256E, sha256AE]
  rw [h]; simp only [sha256Window, sha256Window_eq, sha256A, sha256E]

attribute [local irreducible] sha256W sha256Window sha256AE sha256A sha256E

private def sha256CompressRounds (n : Nat) (st : List (BitVec 32)) (ws : List (BitVec 32)) :
    List (BitVec 32) :=
  (List.range n).foldl (fun cur i => sha256Round cur (sha256K.getD i 0#32) (ws.getD i 0#32)) st

private theorem sha256CompressRounds_zero (st ws : List (BitVec 32)) :
    sha256CompressRounds 0 st ws = st := rfl

private theorem sha256CompressRounds_succ (n : Nat) (st ws : List (BitVec 32)) :
    sha256CompressRounds (n + 1) st ws =
      sha256Round (sha256CompressRounds n st ws) (sha256K.getD n 0#32) (ws.getD n 0#32) := by
  unfold sha256CompressRounds
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem sha256CompressBlock_eq_rounds (st : List (BitVec 32)) (block : List (BitVec 8)) :
    sha256CompressBlock st block =
      let w16 := (List.range 16).map fun i => beU32OfBytes ((block.drop (4 * i)).take 4)
      let ws := sha256Schedule w16
      let st' := sha256CompressRounds 64 st ws
      (List.range 8).map fun i => st.getD i 0#32 + st'.getD i 0#32 := rfl

attribute [local irreducible] sha256CompressRounds

private theorem sha256CompressRounds_eq_sha256AE (st : List (BitVec 32)) (block : List (BitVec 8))
    (hst : st.length = 8) (n : Nat) :
    sha256CompressRounds n st
      (sha256Schedule ((List.range 16).map fun i => beU32OfBytes ((block.drop (4 * i)).take 4))) =
      [sha256A st block (n + 3), sha256A st block (n + 2),
       sha256A st block (n + 1), sha256A st block n,
       sha256E st block (n + 3), sha256E st block (n + 2),
       sha256E st block (n + 1), sha256E st block n] := by
  induction n with
  | zero =>
    rw [sha256CompressRounds_zero]
    rcases st with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | ⟨s7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      try (simp at hst)
    simp only [Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ,
      ← sha256A_0, ← sha256A_1, ← sha256A_2, ← sha256A_3,
      ← sha256E_0, ← sha256E_1, ← sha256E_2, ← sha256E_3]
  | succ n ih =>
    rw [sha256CompressRounds_succ, ih, sha256Schedule_getD_eq_sha256W block n]
    unfold sha256Round
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    have ha : n + 1 + 3 = n + 4 := by omega
    have he : n + 1 + 2 = n + 3 := by omega
    have hf : n + 1 + 1 = n + 2 := by omega
    rw [ha, he, hf, sha256A_step, sha256E_step]
    unfold sha256T1 sha256T2
    rfl

private theorem map_range8_add (st st' : List (BitVec 32)) :
    ((List.range 8).map fun i => st.getD i 0#32 + st'.getD i 0#32) =
      [st.getD 0 0#32 + st'.getD 0 0#32,
       st.getD 1 0#32 + st'.getD 1 0#32,
       st.getD 2 0#32 + st'.getD 2 0#32,
       st.getD 3 0#32 + st'.getD 3 0#32,
       st.getD 4 0#32 + st'.getD 4 0#32,
       st.getD 5 0#32 + st'.getD 5 0#32,
       st.getD 6 0#32 + st'.getD 6 0#32,
       st.getD 7 0#32 + st'.getD 7 0#32] := rfl

theorem sha256CompressBlock_eq_sha256AE (st : List (BitVec 32)) (block : List (BitVec 8))
    (hst : st.length = 8) :
    sha256CompressBlock st block =
      [st.getD 0 0#32 + sha256A st block 67,
       st.getD 1 0#32 + sha256A st block 66,
       st.getD 2 0#32 + sha256A st block 65,
       st.getD 3 0#32 + sha256A st block 64,
       st.getD 4 0#32 + sha256E st block 67,
       st.getD 5 0#32 + sha256E st block 66,
       st.getD 6 0#32 + sha256E st block 65,
       st.getD 7 0#32 + sha256E st block 64] := by
  rw [sha256CompressBlock_eq_rounds, map_range8_add, sha256CompressRounds_eq_sha256AE st block hst 64]
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]

/-! ## 3. HACL Instruction-AST Step-Folding Lemmas -/

theorem sha256T2_eq (a b c : BitVec 32) :
    ((BitVec.setWidth 32 ((a ++ a) >>> 2) ^^^ a.rotateRight 13) ^^^ a.rotateRight 22) +
      ((a &&& (b ^^^ c)) ^^^ (b &&& c)) =
      sha256T2 a b c := by
  unfold sha256T2; rw [sha256BigSigma0_eq, sha256Maj_eq_and_xor]

theorem sha256T1_eq1 (e f g h k w : BitVec 32) :
    (((((e &&& f) + h) + (g &&& ~~~e)) + w) + k) +
      ((BitVec.setWidth 32 ((e ++ e) >>> 6) ^^^ e.rotateRight 11) ^^^ e.rotateRight 25) =
      sha256T1 e f g h k w := by
  unfold sha256T1; rw [sha256Ch_add_1, sha256BigSigma1_eq]; bv32_add_ac

theorem sha256T1_eq2 (e f g h k w : BitVec 32) :
    ((((k + w) + h) + (g &&& ~~~e)) + (e &&& f)) +
      ((BitVec.setWidth 32 ((e ++ e) >>> 6) ^^^ e.rotateRight 11) ^^^ e.rotateRight 25) =
      sha256T1 e f g h k w := by
  unfold sha256T1; rw [sha256Ch_add_2, sha256BigSigma1_eq]; bv32_add_ac

theorem sha256E_from_t1 (st : List (BitVec 32)) (block : List (BitVec 8))
    (i3 i2 i1 i i4 : Nat)
    (hi1 : i + 1 = i1 := by decide) (hi2 : i + 2 = i2 := by decide)
    (hi3 : i + 3 = i3 := by decide) (hi4 : i + 4 = i4 := by decide) :
    sha256T1 (sha256E st block i3) (sha256E st block i2) (sha256E st block i1)
      (sha256E st block i) (sha256K.getD i 0#32) (sha256W block i) +
      sha256A st block i =
      sha256E st block i4 := by
  subst hi1 hi2 hi3 hi4; rw [sha256E_step]; exact BitVec.add_comm _ _

theorem sha256A_from_t1_t2' (st : List (BitVec 32)) (block : List (BitVec 8))
    (i3 i2 i1 i i4 : Nat)
    (hi1 : i + 1 = i1 := by decide) (hi2 : i + 2 = i2 := by decide)
    (hi3 : i + 3 = i3 := by decide) (hi4 : i + 4 = i4 := by decide) :
    sha256T2 (sha256A st block i3) (sha256A st block i2) (sha256A st block i1) +
      sha256T1 (sha256E st block i3) (sha256E st block i2) (sha256E st block i1)
        (sha256E st block i) (sha256K.getD i 0#32) (sha256W block i) =
      sha256A st block i4 := by
  subst hi1 hi2 hi3 hi4; rw [sha256A_step]; exact BitVec.add_comm _ _

theorem sha256Final4 (st : List (BitVec 32)) (block : List (BitVec 8)) :
    (sha256A st block 63 + st.getD 4 0#32) +
      sha256T1 (sha256E st block 66) (sha256E st block 65) (sha256E st block 64)
        (sha256E st block 63) (sha256K.getD 63 0#32) (sha256W block 63) =
      st.getD 4 0#32 + sha256E st block 67 := by
  have h67 := sha256E_step st block 63
  simp only [Nat.reduceAdd] at h67
  rw [h67]; bv32_add_ac

attribute [local irreducible] sha256T1 sha256T2

theorem haclW_step1 (block : List (BitVec 8)) (i15 i16 i7 i2 i : Nat)
    (h16 : 16 ≤ i := by decide) (hi64 : i < 64 := by decide)
    (hi16 : i - 16 = i16 := by decide) (hi15 : i - 15 = i15 := by decide)
    (hi7 : i - 7 = i7 := by decide) (hi2 : i - 2 = i2 := by decide) :
    ((((BitVec.setWidth 32 ((sha256W block i15 ++ sha256W block i15) >>> 18) ^^^
        (sha256W block i15 >>> 3)) ^^^ (sha256W block i15).rotateRight 7) +
      sha256W block i16 + sha256W block i7) +
     ((BitVec.setWidth 32 ((sha256W block i2 ++ sha256W block i2) >>> 19) ^^^
       (sha256W block i2 >>> 10)) ^^^ (sha256W block i2).rotateRight 17)) =
      sha256W block i := by
  subst hi16 hi15 hi7 hi2
  rw [sha256SmallSigma0_eq_18_3_7, sha256SmallSigma1_eq_19_10_17, sha256W_ge_16 block i h16 hi64]
  bv32_add_ac

theorem haclW_step2 (block : List (BitVec 8)) (i15 i16 i7 i2 i : Nat)
    (h16 : 16 ≤ i := by decide) (hi64 : i < 64 := by decide)
    (hi16 : i - 16 = i16 := by decide) (hi15 : i - 15 = i15 := by decide)
    (hi7 : i - 7 = i7 := by decide) (hi2 : i - 2 = i2 := by decide) :
    ((((BitVec.setWidth 32 ((sha256W block i15 ++ sha256W block i15) >>> 18) ^^^
        (sha256W block i15 >>> 3)) ^^^ (sha256W block i15).rotateRight 7) +
      (sha256W block i16 + sha256W block i7)) +
     ((BitVec.setWidth 32 ((sha256W block i2 ++ sha256W block i2) >>> 19) ^^^
       (sha256W block i2 >>> 10)) ^^^ (sha256W block i2).rotateRight 17)) =
      sha256W block i := by
  subst hi16 hi15 hi7 hi2
  rw [sha256SmallSigma0_eq_18_3_7, sha256SmallSigma1_eq_19_10_17, sha256W_ge_16 block i h16 hi64]
  bv32_add_ac

theorem haclW_step3 (block : List (BitVec 8)) (i16 i15 i7 i2 i : Nat)
    (h16 : 16 ≤ i := by decide) (hi64 : i < 64 := by decide)
    (hi16 : i - 16 = i16 := by decide) (hi15 : i - 15 = i15 := by decide)
    (hi7 : i - 7 = i7 := by decide) (hi2 : i - 2 = i2 := by decide) :
    (((sha256W block i16 +
       ((BitVec.setWidth 32 ((sha256W block i15 ++ sha256W block i15) >>> 18) ^^^
         (sha256W block i15 >>> 3)) ^^^ (sha256W block i15).rotateRight 7)) +
      sha256W block i7) +
     ((BitVec.setWidth 32 ((sha256W block i2 ++ sha256W block i2) >>> 19) ^^^
       (sha256W block i2 >>> 10)) ^^^ (sha256W block i2).rotateRight 17)) =
      sha256W block i := by
  subst hi16 hi15 hi7 hi2
  rw [sha256SmallSigma0_eq_18_3_7, sha256SmallSigma1_eq_19_10_17, sha256W_ge_16 block i h16 hi64]

theorem haclT1_eq1 (st : List (BitVec 32)) (block : List (BitVec 8))
    (i2 i3 i i1 : Nat) (k : BitVec 32)
    (hi1 : i + 1 = i1 := by decide) (hi2 : i + 2 = i2 := by decide)
    (hi3 : i + 3 = i3 := by decide) (hk : k = sha256K.getD i 0#32 := by decide) :
    (((((sha256E st block i2 &&& sha256E st block i3) + sha256E st block i) +
        (sha256E st block i1 &&& ~~~sha256E st block i3)) + sha256W block i) + k) +
      ((BitVec.setWidth 32 ((sha256E st block i3 ++ sha256E st block i3) >>> 11) ^^^
        (sha256E st block i3).rotateRight 25) ^^^ (sha256E st block i3).rotateRight 6) =
      sha256T1 (sha256E st block i3) (sha256E st block i2) (sha256E st block i1)
        (sha256E st block i) (sha256K.getD i 0#32) (sha256W block i) := by
  subst hi1 hi2 hi3 hk
  rw [BitVec.and_comm (sha256E st block (i + 2)),
      sha256BigSigma1_eq_11_25_6, ← sha256BigSigma1_eq, sha256T1_eq1]

theorem haclT1_eq2 (st : List (BitVec 32)) (block : List (BitVec 8))
    (i i1 i3 i2 : Nat) (k : BitVec 32)
    (hi1 : i + 1 = i1 := by decide) (hi2 : i + 2 = i2 := by decide)
    (hi3 : i + 3 = i3 := by decide) (hk : k = sha256K.getD i 0#32 := by decide) :
    ((((sha256E st block i + (sha256E st block i1 &&& ~~~sha256E st block i3)) +
        (sha256E st block i3 &&& sha256E st block i2)) + sha256W block i) + k) +
      ((BitVec.setWidth 32 ((sha256E st block i3 ++ sha256E st block i3) >>> 11) ^^^
        (sha256E st block i3).rotateRight 25) ^^^ (sha256E st block i3).rotateRight 6) =
      sha256T1 (sha256E st block i3) (sha256E st block i2) (sha256E st block i1)
        (sha256E st block i) (sha256K.getD i 0#32) (sha256W block i) := by
  subst hi1 hi2 hi3 hk
  have hac (h x y w kv s : BitVec 32) :
      ((((h + x) + y) + w) + kv) + s = ((((kv + w) + h) + x) + y) + s := by
    congr 1; bv32_add_ac
  rw [hac, sha256BigSigma1_eq_11_25_6, ← sha256BigSigma1_eq, sha256T1_eq2]

theorem haclT1_eq3 (st : List (BitVec 32)) (block : List (BitVec 8))
    (i i1 i3 i2 : Nat) (k : BitVec 32)
    (hi1 : i + 1 = i1 := by decide) (hi2 : i + 2 = i2 := by decide)
    (hi3 : i + 3 = i3 := by decide) (hk : k = sha256K.getD i 0#32 := by decide) :
    ((((sha256E st block i + sha256W block i) + (sha256E st block i1 &&& ~~~sha256E st block i3)) +
        (sha256E st block i3 &&& sha256E st block i2)) + k) +
      ((BitVec.setWidth 32 ((sha256E st block i3 ++ sha256E st block i3) >>> 11) ^^^
        (sha256E st block i3).rotateRight 25) ^^^ (sha256E st block i3).rotateRight 6) =
      sha256T1 (sha256E st block i3) (sha256E st block i2) (sha256E st block i1)
        (sha256E st block i) (sha256K.getD i 0#32) (sha256W block i) := by
  subst hi1 hi2 hi3 hk
  have hac (h w x y kv s : BitVec 32) :
      ((((h + w) + x) + y) + kv) + s = ((((kv + w) + h) + x) + y) + s := by
    congr 1; bv32_add_ac
  rw [hac, sha256BigSigma1_eq_11_25_6, ← sha256BigSigma1_eq, sha256T1_eq2]

theorem haclT1_eq4 (st : List (BitVec 32)) (block : List (BitVec 8))
    (i i1 i3 i2 : Nat) (k : BitVec 32)
    (hi1 : i + 1 = i1 := by decide) (hi2 : i + 2 = i2 := by decide)
    (hi3 : i + 3 = i3 := by decide) (hk : k = sha256K.getD i 0#32 := by decide) :
    ((((sha256W block i + sha256E st block i) + (sha256E st block i1 &&& ~~~sha256E st block i3)) +
        (sha256E st block i3 &&& sha256E st block i2)) + k) +
      ((BitVec.setWidth 32 ((sha256E st block i3 ++ sha256E st block i3) >>> 11) ^^^
        (sha256E st block i3).rotateRight 25) ^^^ (sha256E st block i3).rotateRight 6) =
      sha256T1 (sha256E st block i3) (sha256E st block i2) (sha256E st block i1)
        (sha256E st block i) (sha256K.getD i 0#32) (sha256W block i) := by
  subst hi1 hi2 hi3 hk
  have hac (w h x y kv s : BitVec 32) :
      ((((w + h) + x) + y) + kv) + s = ((((kv + w) + h) + x) + y) + s := by
    congr 1; bv32_add_ac
  rw [hac, sha256BigSigma1_eq_11_25_6, ← sha256BigSigma1_eq, sha256T1_eq2]

theorem haclT2_eq1 (a b c : BitVec 32) :
    (((b ^^^ a) &&& c) ^^^ (b &&& a)) +
      ((BitVec.setWidth 32 ((a ++ a) >>> 13) ^^^ a.rotateRight 22) ^^^ a.rotateRight 2) =
      sha256T2 a b c := by
  rw [BitVec.xor_comm b a, BitVec.and_comm b a, sha256Maj_eq_and_xor_comm, ← sha256Maj_eq_and_xor,
      sha256BigSigma0_eq_13_22_2, ← sha256BigSigma0_eq, BitVec.add_comm, sha256T2_eq]

theorem haclT2_eq2 (a b c : BitVec 32) :
    ((BitVec.setWidth 32 ((a ++ a) >>> 13) ^^^ a.rotateRight 22) ^^^ a.rotateRight 2) +
      (((a ^^^ b) &&& c) ^^^ (a &&& b)) =
      sha256T2 a b c := by
  rw [sha256Maj_eq_and_xor_comm, ← sha256Maj_eq_and_xor,
      sha256BigSigma0_eq_13_22_2, ← sha256BigSigma0_eq, sha256T2_eq]

theorem haclFinal0 (st : List (BitVec 32)) (block : List (BitVec 8)) :
    sha256A st block 67 + sha256A st block 3 = st.getD 0 0#32 + sha256A st block 67 := by
  rw [← sha256A_3, BitVec.add_comm]
theorem haclFinal1 (st : List (BitVec 32)) (block : List (BitVec 8)) :
    sha256A st block 66 + sha256A st block 2 = st.getD 1 0#32 + sha256A st block 66 := by
  rw [← sha256A_2, BitVec.add_comm]
theorem haclFinal2 (st : List (BitVec 32)) (block : List (BitVec 8)) :
    sha256A st block 65 + sha256A st block 1 = st.getD 2 0#32 + sha256A st block 65 := by
  rw [← sha256A_1, BitVec.add_comm]
theorem haclFinal3 (st : List (BitVec 32)) (block : List (BitVec 8)) :
    sha256A st block 64 + sha256A st block 0 = st.getD 3 0#32 + sha256A st block 64 := by
  rw [← sha256A_0, BitVec.add_comm]
theorem haclFinal4 (st : List (BitVec 32)) (block : List (BitVec 8)) :
    sha256T1 (sha256E st block 66) (sha256E st block 65) (sha256E st block 64)
      (sha256E st block 63) (sha256K.getD 63 0#32) (sha256W block 63) +
      (sha256A st block 63 + sha256E st block 3) =
      st.getD 4 0#32 + sha256E st block 67 := by
  rw [← sha256E_3, BitVec.add_comm (sha256T1 _ _ _ _ _ _), sha256Final4]
theorem haclFinal5 (st : List (BitVec 32)) (block : List (BitVec 8)) :
    sha256E st block 66 + sha256E st block 2 = st.getD 5 0#32 + sha256E st block 66 := by
  rw [← sha256E_2, BitVec.add_comm]
theorem haclFinal6 (st : List (BitVec 32)) (block : List (BitVec 8)) :
    sha256E st block 65 + sha256E st block 1 = st.getD 6 0#32 + sha256E st block 65 := by
  rw [← sha256E_1, BitVec.add_comm]
theorem haclFinal7 (st : List (BitVec 32)) (block : List (BitVec 8)) :
    sha256E st block 64 + sha256E st block 0 = st.getD 7 0#32 + sha256E st block 64 := by
  rw [← sha256E_0, BitVec.add_comm]

/-! ## 4. Sub-Atom Slicing & $O(\log N)$ `WordTree` Pure-Step Lemmas -/

theorem trunc32_zext64 (a : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 a) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; dsimp [BitVec.truncate, BitVec.zeroExtend]; simp [hi]

theorem trunc32_zext64_and (a b : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 a &&& BitVec.zeroExtend 64 b) = a &&& b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; dsimp [BitVec.truncate, BitVec.zeroExtend]; simp [hi]

theorem trunc32_zext64_bic (a b : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 a &&& ~~~BitVec.zeroExtend 64 b) = a &&& ~~~b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; dsimp [BitVec.truncate, BitVec.zeroExtend]; simp [hi]

theorem trunc32_zext64_xor (a b : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 a ^^^ BitVec.zeroExtend 64 b) = a ^^^ b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; dsimp [BitVec.truncate, BitVec.zeroExtend]; simp [hi]

private theorem getD_take_of_lt {α : Type} (xs : List α) (len k : Nat) (d : α) (hk : k < len) :
    (xs.take len).getD k d = xs.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]

theorem word32_readSlice_eq (block : List (BitVec 8)) (off len sub : Nat) (hbnd : sub + 4 ≤ len) :
    word32OfBytesLE (AtomSep.Pure.readSlice block off len) sub =
      word32OfBytesLE block (off + sub) := by
  unfold AtomSep.Pure.readSlice word32OfBytesLE
  rw [getD_take_of_lt _ len (sub + 3) 0#8 (by omega), getD_take_of_lt _ len (sub + 2) 0#8 (by omega),
      getD_take_of_lt _ len (sub + 1) 0#8 (by omega), getD_take_of_lt _ len sub 0#8 (by omega)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]

theorem sha256W_init_readSlice (block : List (BitVec 8)) (off len sub i : Nat)
    (hblock : block.length = 64) (hi : i < 16 := by decide)
    (hoff : 4 * i = off + sub := by decide) (hbnd : sub + 4 ≤ len := by decide) :
    BitVec.truncate 32
      (rev32_64 (BitVec.zeroExtend 64 (word32OfBytesLE (AtomSep.Pure.readSlice block off len) sub))) =
      sha256W block i := by
  rw [word32_readSlice_eq block off len sub hbnd]
  exact sha256W_init_off block (off + sub) i hblock hi hoff

theorem congr_zext64 {x y : BitVec 32} (h : x = y) :
    BitVec.zeroExtend 64 x = BitVec.zeroExtend 64 y := congrArg (BitVec.zeroExtend 64) h

theorem rw_pre_eq {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post : BitVec 64 → SepProp}
    (h : P = P') (hnext : Reaches onExit pc P' post) : Reaches onExit pc P post := by
  rw [h]; exact hnext

theorem with_cur_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A Rest : SepProp} {rbCur : MachineRegs} {post : BitVec 64 → SepProp}
    (k : ∀ rb' : MachineRegs, (∀ {α : Type} (f : MachineRegs → α), f rb' = f rbCur) →
      Reaches onExit pc (A ∗ regsOwn rb' ∗ Rest) post) :
    Reaches onExit pc (A ∗ regsOwn rbCur ∗ Rest) post :=
  k rbCur (fun _ => rfl)

@[expose] def subAtom (idx : Nat) (bs : List (BitVec 8)) : AtomSep.ObjLink.CodeAtom :=
  { id := { unit := "hacl_sha256_update_seg", idx := idx }, align := 4, bytes := bs, relocs := [] }

@[expose] def shiftPl (pl : LinkPlacement) (base : BitVec 64) : LinkPlacement :=
  { pl with atomAddr := fun _ => base }

private theorem realizesWords_empty_relocs (idx : Nat) (bs : List (BitVec 8))
    (pl : LinkPlacement) (base : BitVec 64) (k : Nat) :
    ∀ (off : Nat) (restA restS : List (BitVec 8)),
      (∀ j < k, word32OfBytesLE restS (4 * j) = word32OfBytesLE restA (4 * j)) →
      AtomSep.ObjLink.codeAtomRealizesWords (subAtom idx bs) pl base k off restA restS = true := by
  match k with
  | 0 => intros; rfl
  | 1 =>
    intro off restA restS h
    have h0 : word32OfBytesLE restS 0 = word32OfBytesLE restA 0 := h 0 (by omega)
    unfold AtomSep.ObjLink.codeAtomRealizesWords
    simp [subAtom, AtomSep.ObjLink.relocSiteAt, h0]
  | k' + 2 =>
    intro off restA restS h
    have h0 : word32OfBytesLE restS 0 = word32OfBytesLE restA 0 := h 0 (by omega)
    have hrec := realizesWords_empty_relocs idx bs pl base (k' + 1) (off + 4)
      (restA.drop 4) (restS.drop 4) fun j hj => by
        rw [AtomSep.ObjLink.word32OfBytesLE_drop, AtomSep.ObjLink.word32OfBytesLE_drop]
        simpa [Nat.mul_add, Nat.add_comm 4] using h (j + 1) (by omega)
    unfold AtomSep.ObjLink.codeAtomRealizesWords
    simpa [subAtom, AtomSep.ObjLink.relaxableAdrpAddAt, AtomSep.ObjLink.relaxableGotPairAt,
      AtomSep.ObjLink.relaxableTlsIePairAt, AtomSep.ObjLink.relocSiteAt, h0] using hrec

private theorem relocSiteAt_none_of_all_ge {relocs : List AtomSep.ObjLink.RelocSite} {bound off : Nat}
    (hall : relocs.all (fun r => decide (bound ≤ r.offset)) = true) (hoff : off < bound) :
    AtomSep.ObjLink.relocSiteAt relocs off = none := by
  unfold AtomSep.ObjLink.relocSiteAt; rw [List.find?_eq_none]; intro r hr
  have hge : bound ≤ r.offset := of_decide_eq_true ((List.all_eq_true.mp hall) r hr)
  simp only [beq_iff_eq]; omega

theorem codeAtomLoaded_subslice_noRelocs {atom : AtomSep.ObjLink.CodeAtom}
    {pl : LinkPlacement} {idx : Nat} {bs : List (BitVec 8)} {start len : Nat}
    (hbs : bs = (atom.bytes.drop start).take len)
    (hlen4 : len % 4 = 0 := by decide) (hstart4 : start % 4 = 0 := by decide)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hbnd : start + len ≤ atom.bytes.length := by decide)
    (hrel : atom.relocs.all (fun r => decide (start + len ≤ r.offset)) = true := by decide) :
    CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded (subAtom idx bs) (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)) := by
  unfold CodeAtomLoaded; apply AtomSep.sepExists_elim; intro slice
  apply AtomSep.pure_sepConj_elim_left; intro hreal
  have hb := AtomSep.ObjLink.codeAtomRealizesSlice_bounds hreal
  have hbs_len : bs.length = len := by rw [hbs, List.length_take, List.length_drop]; omega
  let subSlice := (slice.drop start).take len
  have hsub_len : subSlice.length = len := by
    dsimp [subSlice]; rw [List.length_take, List.length_drop]; omega
  apply AtomSep.Entails.trans
    (AtomSep.ObjLink.codeAt_subslice (off := start) (len := len) (by omega) (by omega))
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ subSlice)
  refine AtomSep.pure_sepConj_intro_left ?_ (Entails.refl _)
  unfold AtomSep.ObjLink.codeAtomRealizesSlice
  have hbase_al : (pl.atomAddr atom.id + BitVec.ofNat 64 start).toNat % 4 = 0 :=
    AtomSep.ObjLink.atomOffset_align4 hb.2.2.1 hstart4 halign
  have hwords :
      AtomSep.ObjLink.codeAtomRealizesWords (subAtom idx bs)
        (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start))
        (pl.atomAddr atom.id + BitVec.ofNat 64 start) (bs.length / 4) 0 bs subSlice = true := by
    apply realizesWords_empty_relocs; intro j hj
    have hj4 : 4 * j + 4 ≤ len := by omega
    have h1 : word32OfBytesLE subSlice (4 * j) = word32OfBytesLE slice (start + 4 * j) :=
      word32_readSlice_eq slice start len (4 * j) hj4
    have h2 : word32OfBytesLE bs (4 * j) = word32OfBytesLE atom.bytes (start + 4 * j) := by
      rw [hbs]; exact word32_readSlice_eq atom.bytes start len (4 * j) hj4
    have hnone := relocSiteAt_none_of_all_ge hrel (off := start + 4 * j) (by omega)
    have h3 := AtomSep.ObjLink.codeAtomRealizesSlice_noReloc hreal (by omega) (by omega) hnone
    rw [h1, h2, h3]
  have hb48 : (pl.atomAddr atom.id + BitVec.ofNat 64 start).toNat + bs.length ≤ 2 ^ 48 := by
    rw [BitVec.toNat_add_of_lt]
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; have := hb.2.2.2.1; omega
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; have := hb.2.2.2.1; omega
  have hal_sub : (subAtom idx bs).align.max 4 = 4 := rfl
  have hrel_sub : (subAtom idx bs).relocs = [] := rfl
  have haddr_sub :
      (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr (subAtom idx bs).id =
        pl.atomAddr atom.id + BitVec.ofNat 64 start := rfl
  have hbytes_sub : (subAtom idx bs).bytes = bs := rfl
  simp only [hbytes_sub, hal_sub, hrel_sub, haddr_sub, hbs_len, hsub_len, hlen4, hbase_al,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_nil, and_true, true_and]
  exact ⟨by rwa [← hbs_len], by rwa [← hbs_len]⟩

inductive WordTree where
  | leaf (b0 b1 b2 b3 : BitVec 8)
  | node (mid : Nat) (l r : WordTree)

@[expose] def WordTree.toBytes : WordTree → List (BitVec 8)
  | .leaf b0 b1 b2 b3 => [b0, b1, b2, b3]
  | .node _ l r => l.toBytes ++ r.toBytes

@[expose] def WordTree.size : WordTree → Nat
  | .leaf _ _ _ _ => 1
  | .node _ l r => l.size + r.size

@[expose] def WordTree.Wf : WordTree → Bool
  | .leaf _ _ _ _ => true
  | .node mid l r => (mid == l.size) && l.Wf && r.Wf

@[expose] def WordTree.get : WordTree → Nat → BitVec 32
  | .leaf b0 b1 b2 b3, _ => b3 ++ b2 ++ b1 ++ b0
  | .node mid l r, i => if i < mid then l.get i else r.get (i - mid)

theorem WordTree.length_toBytes (t : WordTree) : t.toBytes.length = 4 * t.size := by
  induction t with
  | leaf _ _ _ _ => rfl
  | node _ l r ihL ihR => simp [WordTree.toBytes, WordTree.size, ihL, ihR, Nat.mul_add]

private theorem word32_append_left {xs ys : List (BitVec 8)} {off : Nat} (h : off + 4 ≤ xs.length) :
    word32OfBytesLE (xs ++ ys) off = word32OfBytesLE xs off := by
  unfold word32OfBytesLE; simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
      List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]

private theorem word32_append_right {xs ys : List (BitVec 8)} {off : Nat} (h : xs.length ≤ off) :
    word32OfBytesLE (xs ++ ys) off = word32OfBytesLE ys (off - xs.length) := by
  unfold word32OfBytesLE; simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
  rw [show off + 1 - xs.length = off - xs.length + 1 by omega,
      show off + 2 - xs.length = off - xs.length + 2 by omega,
      show off + 3 - xs.length = off - xs.length + 3 by omega]

theorem WordTree.word32_eq_get {t : WordTree} (hwf : t.Wf = true) (idx : Nat) (hidx : idx < t.size) :
    word32OfBytesLE t.toBytes (4 * idx) = t.get idx := by
  induction t generalizing idx with
  | leaf _ _ _ _ =>
    have hi0 : idx = 0 := by simp [WordTree.size] at hidx; omega
    subst hi0; rfl
  | node mid l r ihL ihR =>
    simp only [WordTree.Wf, Bool.and_eq_true, beq_iff_eq] at hwf
    rcases hwf with ⟨⟨rfl, hwfL⟩, hwfR⟩
    simp only [WordTree.size] at hidx
    by_cases hlt : idx < l.size
    · simp only [WordTree.toBytes, WordTree.get, hlt, ↓reduceIte]
      rw [word32_append_left (by rw [l.length_toBytes]; omega)]; exact ihL hwfL idx hlt
    · simp only [WordTree.toBytes, WordTree.get, hlt, ↓reduceIte]
      rw [word32_append_right (by rw [l.length_toBytes]; omega), l.length_toBytes,
          show 4 * idx - 4 * l.size = 4 * (idx - l.size) by omega]
      exact ihR hwfR (idx - l.size) (by omega)

theorem step_seg_pure_tree {onExit : ProcessOutcome → Prop} {R : SepProp}
    {atom : AtomSep.ObjLink.CodeAtom} {t : WordTree} {pl : LinkPlacement}
    {sz idx off off4 : Nat} {w : BitVec 32}
    {inst : Instr} {rb rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (ht_bytes : t.toBytes = atom.bytes) (ht_wf : t.Wf = true) (ht_sz : t.size = sz)
    (hnorel : atom.relocs = []) (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hidx : Nat.ble (idx + 1) sz = true) (hoff : 4 * idx = off) (hoff4 : off + 4 = off4)
    (hw : t.get idx = w) (hdec : Arm64.decode w = some inst)
    (heval : AtomSep.evalPureInstr? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb =
      some ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64, rb'))
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4)
      (CodeAtomLoaded atom pl ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ R) post := by
  have hlt : idx < t.size := by rw [ht_sz]; exact Nat.le_of_ble_eq_true hidx
  have hlen : atom.bytes.length = 4 * t.size := by rw [← ht_bytes, t.length_toBytes]
  have hrel_none : AtomSep.ObjLink.relocSiteAt atom.relocs off = none := by rw [hnorel]; rfl
  have hw0 : word32OfBytesLE atom.bytes off = w := by
    rw [← ht_bytes, ← hoff, t.word32_eq_get ht_wf idx hlt]; exact hw
  have hdec' : Arm64.decode (word32OfBytesLE atom.bytes off) = some inst := by rw [hw0]; exact hdec
  refine AtomSep.ObjLink.step_atom_pure_noReloc (Entails.refl _) (by omega)
    (by omega) hrel_none hal_atom hdec' heval ?_
  rw [AtomSep.atomAddr_add_off_add4, hoff4]; exact hcont

end LibsignalBinary.Proofs.Crypto.Sha2.HaclUpdateDefs
