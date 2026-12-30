/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Sort.QuicksortU32UsizeHelpers
import ProofLib.Arm64.Sep.Tactics

/-!
# ProofLib V5 Small-Sort Proofs (`len ≤ 32`) for `quicksort<(u32, usize)>`

Proves Rust 1.98.1 `small_sort_general` inlined inside `quicksort<(u32, usize)>` (`blk 1..3, 48..98`):
- `smallsort_scc0_buf_ok`: bidirectional merge (`blk 85..95`) over scratch + output buffers.
- `smallsort_scc2_step_buf_ok`: left half insertion-sort step (`blk 56..67 -> blk 55`).
- `smallsort_scc1_step_buf_ok`: right half insertion-sort step (`blk 73..84 -> blk 72`).
- `smallsort_ok`: full dispatch for `len ≤ 32` (`len < 2`, `sort8_stable` for `16 ≤ len`,
  `sort4_stable` for `8 ≤ len < 16`, 1-element presort for `2 ≤ len < 8`, insertion sorts, and
  bidirectional merge).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort.QuicksortU32Usize

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5 ProofLib.V4.Tactics
open VerifiedLibraries.RustStd.Pure VerifiedLibraries.RustStd.Sort
open VerifiedLibraries.RustStd.Generated.Sort.QuicksortU32UsizeDecomp

local instance : DecidableRel u32UsizeLt := decU32UsizeLt
local instance : DecidableRel u32UsizeLe := decU32UsizeLe

/-! ## 1. Bidirectional Merge Pointer Helpers (`blk 85..95`) -/

private theorem scc0_up_sel_ptr (base : BitVec 64) (ul ur : Nat) (b : Bool) :
    (if ((if !b then 0#32 else 1#32) != 0#32) then base + BitVec.ofNat 64 (16 * ur) else base + BitVec.ofNat 64 (16 * ul)) =
      base + BitVec.ofNat 64 (16 * (if b then ur else ul)) := by
  cases b <;> simp

private theorem scc0_up_adv_l (base : BitVec 64) (ul : Nat) (b : Bool) :
    base + BitVec.ofNat 64 (16 * ul) + (if (!((if !b then 0#32 else 1#32) != 0#32)) then 16#64 else 0#64) =
      base + BitVec.ofNat 64 (16 * (if b then ul else ul + 1)) := by
  cases b
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.not_false]
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_add]; congr 2
  · simp

private theorem scc0_up_adv_r (base : BitVec 64) (ur : Nat) (b : Bool) :
    base + BitVec.ofNat 64 (16 * ur) + (if (!((if !b then 0#32 else 1#32) != 0#32)) then 0#64 else 16#64) =
      base + BitVec.ofNat 64 (16 * (if b then ur + 1 else ur)) := by
  cases b
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have h1 : ((1#32 : BitVec 32) != 0#32) = true := by decide
    simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_add]; congr 2

private theorem scc0_dn_sel_ptr (base : BitVec 64) (dl dr : Nat) (b : Bool) :
    (if ((if !b then 0#32 else 1#32) != 0#32) then base + BitVec.ofNat 64 (16 * (dl - 1)) else base + BitVec.ofNat 64 (16 * (dr - 1))) =
      base + BitVec.ofNat 64 (16 * (if b then dl - 1 else dr - 1)) := by
  cases b <;> simp

private theorem scc0_dn_adv_l (base : BitVec 64) (dl : Nat) (hdl : 2 ≤ dl) (b : Bool) :
    base + BitVec.ofNat 64 (16 * (dl - 1)) + ((((if !b then 0#32 else 1#32).zeroExtend 64 <<< 63).sshiftRight 63) <<< 4) =
      base + BitVec.ofNat 64 (16 * ((if b then dl - 1 else dl) - 1)) := by
  cases b
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show (((1#32 : BitVec 32).zeroExtend 64 <<< 63).sshiftRight 63) <<< 4 = -(BitVec.ofNat 64 16) by decide]
    rw [BitVec.add_assoc, ← BitVec.sub_eq_add_neg, ofNat64_sub_ofNat (by omega)]
    congr 1; congr 1; omega

private theorem scc0_dn_adv_l_end (base : BitVec 64) (dl : Nat) (hdl : 1 ≤ dl) (b : Bool) :
    base + BitVec.ofNat 64 (16 * (dl - 1)) + ((((if !b then 0#32 else 1#32).zeroExtend 64 <<< 63).sshiftRight 63) <<< 4) + 16#64 =
      base + BitVec.ofNat 64 (16 * (if b then dl - 1 else dl)) := by
  cases b
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    rw [show (((0#32 : BitVec 32).zeroExtend 64 <<< 63).sshiftRight 63) <<< 4 = 0#64 by decide, BitVec.add_zero]
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_add]
    congr 1; congr 1; omega
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show (((1#32 : BitVec 32).zeroExtend 64 <<< 63).sshiftRight 63) <<< 4 = -(16#64) by decide]
    bv_solve

private theorem scc0_dn_adv_r (base : BitVec 64) (dr : Nat) (hdr : 2 ≤ dr) (b : Bool) :
    base + BitVec.ofNat 64 (16 * (dr - 1)) + ((if !b then 0#32 else 1#32).zeroExtend 64 <<< 4) - 16#64 =
      base + BitVec.ofNat 64 (16 * ((if b then dr else dr - 1) - 1)) := by
  cases b
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    rw [show (0#32 : BitVec 32).zeroExtend 64 <<< 4 = 0#64 by decide]
    have h16 : BitVec.ofNat 64 (16 * (dr - 1)) = BitVec.ofNat 64 (16 * (dr - 1 - 1)) + 16#64 := by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ofNat64_add_ofNat]; congr 1; omega
    rw [h16]; bv_solve
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show (1#32 : BitVec 32).zeroExtend 64 <<< 4 = 16#64 by decide]
    bv_solve

private theorem scc0_dn_adv_r_end (base : BitVec 64) (dr : Nat) (hdr : 1 ≤ dr) (b : Bool) :
    base + BitVec.ofNat 64 (16 * (dr - 1)) + ((if !b then 0#32 else 1#32).zeroExtend 64 <<< 4) - 16#64 + 16#64 =
      base + BitVec.ofNat 64 (16 * (if b then dr else dr - 1)) := by
  cases b
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    rw [show (0#32 : BitVec 32).zeroExtend 64 <<< 4 = 0#64 by decide]; bv_solve
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show (1#32 : BitVec 32).zeroExtend 64 <<< 4 = 16#64 by decide]
    have h16 : BitVec.ofNat 64 (16 * dr) = BitVec.ofNat 64 (16 * (dr - 1)) + 16#64 := by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ofNat64_add_ofNat]; congr 1; omega
    rw [h16]; bv_solve

/-! ## 2. Bidirectional Merge (`blk 85..95`) -/

private theorem smallsort_scc0_buf_ok (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (v0 v1 : Val) (ptr : BitVec 64) (len half : Nat) (bs bsScr : List (BitVec 8))
    (hlen2 : 2 ≤ len) (hlen32 : len ≤ 32) (hhalf : half = len / 2)
    (hbs : bs.length = 16 * len) (hscr : bsScr.length = 16 * len)
    (hvaScr : (ab 0).toNat + 16 * len ≤ USER_VA_LIMIT)
    (hsL : ∀ a b, a ≤ b → b < half → u32UsizeLe (decodeU32UsizeAt bsScr a) (decodeU32UsizeAt bsScr b))
    (hsR : ∀ a b, half ≤ a → a ≤ b → b < len → u32UsizeLe (decodeU32UsizeAt bsScr a) (decodeU32UsizeAt bsScr b)) :
    BufReaches qsPfn symAddr ab 0#64
      (fun out m' => (∃ nrs, out = .ret [v0] nrs) ∧
        ∃ bsOut : List (BitVec 8),
          bsOut.length = 16 * len ∧
          List.Perm (decodeU32UsizeSlice bsOut) (decodeU32UsizeSlice bsScr) ∧
          List.Pairwise u32UsizeLe (decodeU32UsizeSlice bsOut) ∧
          m' = [.init ptr .full bsOut, .init (ab 0) .full bsScr])
      85 [v0, v1, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 (BitVec.ofNat 64 half),
          .int .w64 (ab 0), .int .w64 (ab 0 + BitVec.ofNat 64 (16 * half))] []
      [.init ptr .full bs, .init (ab 0) .full bsScr] := by
  let s : Nat → U32UsizePair := decodeU32UsizeAt bsScr
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    (∃ nrs, out = .ret [v0] nrs) ∧
    ∃ bsOut : List (BitVec 8),
      bsOut.length = 16 * len ∧
      List.Perm (decodeU32UsizeSlice bsOut) (decodeU32UsizeSlice bsScr) ∧
      List.Pairwise u32UsizeLe (decodeU32UsizeSlice bsOut) ∧
      m' = [.init ptr .full bsOut, .init (ab 0) .full bsScr]
  have hmerge := merge_bidir_ok s half len (by omega) (by omega) hsL hsR
  let upRes := bidirRunUp s half 0 half
  let dnRes := bidirRunDn s half half len
  let ulF := upRes.2.1; let urF := upRes.2.2
  let dlF := dnRes.2.1; let drF := dnRes.2.2
  have hmerge' : ulF ≤ dlF ∧ urF ≤ drF ∧
      (len = 2 * half → ulF = dlF ∧ urF = drF ∧ List.Pairwise u32UsizeLe (upRes.1 ++ dnRes.1) ∧
        List.Perm (upRes.1 ++ dnRes.1) (List.ofFn (fun i : Fin len => s i.val))) ∧
      (len = 2 * half + 1 →
        (ulF + 1 = dlF ∧ urF = drF ∧ List.Pairwise u32UsizeLe (upRes.1 ++ [s ulF] ++ dnRes.1) ∧
          List.Perm (upRes.1 ++ [s ulF] ++ dnRes.1) (List.ofFn (fun i : Fin len => s i.val))) ∨
        (ulF = dlF ∧ urF + 1 = drF ∧ List.Pairwise u32UsizeLe (upRes.1 ++ [s urF] ++ dnRes.1) ∧
          List.Perm (upRes.1 ++ [s urF] ++ dnRes.1) (List.ofFn (fun i : Fin len => s i.val)))) := hmerge
  rcases hmerge' with ⟨hul_dl, hur_dr, hEvenM, hOddM⟩
  have hdecScr : decodeU32UsizeSlice bsScr = List.ofFn (fun i : Fin len => s i.val) := by
    refine List.ext_getElem (by simp [decodeU32UsizeSlice, hscr]) fun i hi _ => ?_
    simp only [decodeU32UsizeSlice, List.getElem_ofFn, s]
  have h91 : ∀ (bsEnd : List (BitVec 8)) (dL_addr : BitVec 64),
      bsEnd.length = 16 * len →
      dL_addr = ab 0 + BitVec.ofNat 64 (16 * dlF) - 16#64 →
      List.ofFn (fun i : Fin half => decodeU32UsizeAt bsEnd i.val) = upRes.1 →
      List.ofFn (fun i : Fin half => decodeU32UsizeAt bsEnd (len - half + i.val)) = dnRes.1 →
      BufReaches qsPfn symAddr ab 0#64 Stop 91
        [v0, v1, .int .w64 (ptr + BitVec.ofNat 64 (16 * half)), .int .w64 (BitVec.ofNat 64 len),
         .int .w64 (ab 0 + BitVec.ofNat 64 (16 * ulF)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (16 * drF) - 16#64),
         .int .w64 (ab 0 + BitVec.ofNat 64 (16 * urF)),
         .int .w64 dL_addr] []
        [.init ptr .full bsEnd, .init (ab 0) .full bsScr] := by
    intro bsEnd dL_addr hbsE hdL hupE hdnE
    have hdlF_add : dL_addr + 16#64 = ab 0 + BitVec.ofNat 64 (16 * dlF) := by rw [hdL]; bv_solve
    have hdrF_add : ab 0 + BitVec.ofNat 64 (16 * drF) - 16#64 + 16#64 = ab 0 + BitVec.ofNat 64 (16 * drF) := by bv_solve
    have hclose93 : ∀ (bsFin : List (BitVec 8)),
        bsFin.length = 16 * len →
        List.Perm (decodeU32UsizeSlice bsFin) (List.ofFn (fun i : Fin len => s i.val)) →
        List.Pairwise u32UsizeLe (decodeU32UsizeSlice bsFin) →
        BufReaches qsPfn symAddr ab 0#64 Stop 93
          [v0, v1, .int .w64 (ab 0 + BitVec.ofNat 64 (16 * dlF)),
           .int .w64 (ab 0 + BitVec.ofNat 64 (16 * dlF)),
           .int .w64 (ab 0 + BitVec.ofNat 64 (16 * drF) - 16#64),
           .int .w64 (ab 0 + BitVec.ofNat 64 (16 * drF))] []
          [.init ptr .full bsFin, .init (ab 0) .full bsScr] := by
      intro bsFin hbsF hpF hpwF
      buf_enter; buf_pure
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      buf_enter; buf_pure
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      buf_enter; buf_ret
      refine ⟨⟨[], rfl⟩, bsFin, hbsF, ?_, hpwF, rfl⟩
      rw [hdecScr]; exact hpF
    buf_enter; buf_pure
    rw [hdlF_add]
    have hbit : ((BitVec.ofNat 64 len &&& 1#64) == 0#64) = decide (len = 2 * half) := by
      have h1 : (BitVec.ofNat 64 len &&& 1#64).toNat = len % 2 := by
        simp [BitVec.toNat_and, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64), Nat.and_one_is_mod]
      by_cases he : len = 2 * half
      · have h0 : BitVec.ofNat 64 len &&& 1#64 = 0#64 := BitVec.eq_of_toNat_eq (by rw [h1]; simp; omega)
        rw [h0]; simp [he]
      · have h1' : BitVec.ofNat 64 len &&& 1#64 ≠ 0#64 := fun h => by
          have := congrArg BitVec.toNat h; rw [h1] at this; simp at this; omega
        simp [he, h1']
    rw [hbit]
    by_cases heven : len = 2 * half
    · simp only [heven, decide_true, ↓reduceIte]
      rcases hEvenM heven with ⟨hl, hr, hpwE, hpE⟩
      rw [hl, hr]
      have hdecE : decodeU32UsizeSlice bsEnd = upRes.1 ++ dnRes.1 := by
        have hlen_dec : (decodeU32UsizeSlice bsEnd).length = len := decodeU32UsizeSlice_length hbsE
        have hsp : decodeU32UsizeSlice bsEnd = (decodeU32UsizeSlice bsEnd).take half ++ (decodeU32UsizeSlice bsEnd).drop half :=
          (List.take_append_drop half _).symm
        have htk : (decodeU32UsizeSlice bsEnd).take half = upRes.1 := by
          rw [← hupE]; refine List.ext_getElem (by simp [hlen_dec]; omega) fun i hi _ => ?_
          simp only [List.length_take, hlen_dec] at hi
          rw [List.getElem_take, List.getElem_ofFn, decodeU32UsizeSlice_getElem hbsE (by omega)]
        have hdr : (decodeU32UsizeSlice bsEnd).drop half = dnRes.1 := by
          rw [← hdnE]; refine List.ext_getElem (by simp [hlen_dec]; omega) fun i hi _ => ?_
          simp only [List.length_drop, hlen_dec] at hi
          rw [List.getElem_drop, List.getElem_ofFn, decodeU32UsizeSlice_getElem hbsE (by omega)]
          congr 1; dsimp only; omega
        rw [hsp, htk, hdr]
      exact hclose93 bsEnd hbsE (hdecE ▸ hpE) (hdecE ▸ hpwE)
    · simp only [heven, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hodd : len = 2 * half + 1 := by omega
      have hcases := hOddM hodd
      have huSpec := bidirRunUp_spec s half len hsL hsR half 0 half upRes.1 ulF urF (by omega) (by omega) (by omega) (by omega) (by omega) rfl
      have hdSpec := bidirRunDn_spec s half len hsL hsR half half len dnRes.1 dlF drF (by omega) (by omega) (by omega) (by omega) (by omega) rfl
      have hul_le : ulF ≤ len := by omega
      have hdl_le : dlF ≤ len := by omega
      have hur_le : urF ≤ len := by omega
      have hup_len' : upRes.1.length = half := huSpec.2.2.2.2.2.1
      have hdn_len' : dnRes.1.length = half := hdSpec.2.2.2.2.1
      buf_enter; buf_pure
      have hcmp_ult : ((ab 0 + BitVec.ofNat 64 (16 * ulF)).ult (ab 0 + BitVec.ofNat 64 (16 * dlF))) = decide (ulF < dlF) := by
        rw [BitVec.ult_eq_decide]
        exact decide_eq_decide.mpr (by rw [← BitVec.lt_def]; exact ptr_va_lt_iff hvaScr hul_le hdl_le)
      let midIdx := if ulF < dlF then ulF else urF
      have hmid_lt : midIdx < len := by dsimp only [midIdx]; rcases hcases with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> (split <;> omega)
      have hsel_mid : (if ((ab 0 + BitVec.ofNat 64 (16 * ulF)).ult (ab 0 + BitVec.ofNat 64 (16 * dlF))) = true then
          ab 0 + BitVec.ofNat 64 (16 * ulF) else ab 0 + BitVec.ofNat 64 (16 * urF)) =
          ab 0 + BitVec.ofNat 64 (16 * midIdx) := by
        rw [hcmp_ult]; dsimp only [midIdx]; by_cases h : ulF < dlF <;> simp [h]
      buf_load 1
      · rw [hsel_mid]; exact BufCell.read_init_w128 (ab 0) .full bsScr (16 * midIdx) (by omega) (by omega)
      buf_pure
      buf_store 0; · exact buf_write_init_w128 ptr .full bsEnd (16 * half) _ (by omega) (by omega)
      buf_pure
      rw [val_encodeLE_w128, updateBytes_eq_writeSlice, leBytes128_word128OfBytesLE_eq_readSlice (by rw [hscr]; omega)]
      have h16m : (readSlice bsScr (16 * midIdx) 16).length = 16 := readSlice_length (by omega)
      let bsFin := writeSlice bsEnd (16 * half) (readSlice bsScr (16 * midIdx) 16)
      have hbsF : bsFin.length = 16 * len := by dsimp only [bsFin]; rw [writeSlice_length (by omega), hbsE]
      have hadvU : ab 0 + BitVec.ofNat 64 (16 * ulF) +
          (if ((ab 0 + BitVec.ofNat 64 (16 * ulF)).ult (ab 0 + BitVec.ofNat 64 (16 * dlF))) = true then 16#64 else 0#64) =
          ab 0 + BitVec.ofNat 64 (16 * dlF) := by
        rw [hcmp_ult]
        rcases hcases with ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩
        · simp only [show ulF < dlF by omega, decide_true, ↓reduceIte]
          rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_add]; congr 2; omega
        · simp only [h1, Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
      have hadvR : ab 0 + BitVec.ofNat 64 (16 * urF) +
          (if ((ab 0 + BitVec.ofNat 64 (16 * ulF)).ult (ab 0 + BitVec.ofNat 64 (16 * dlF))) = true then 0#64 else 16#64) =
          ab 0 + BitVec.ofNat 64 (16 * drF) := by
        rw [hcmp_ult]
        rcases hcases with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
        · simp only [show ulF < dlF by omega, decide_true, ↓reduceIte, BitVec.add_zero, h2]
        · simp only [show ¬ ulF < dlF by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_add]; congr 2; omega
      rw [hadvU, hadvR]
      have hdecF : decodeU32UsizeSlice bsFin = upRes.1 ++ [s midIdx] ++ dnRes.1 := by
        have hdec : decodeU32UsizeSlice bsFin = (decodeU32UsizeSlice bsEnd).set half (s midIdx) := by
          dsimp only [bsFin]
          rw [decodeU32UsizeSlice_writeSlice hbsE h16m (by omega), decodeU32UsizeAt_readSlice (by omega)]
        rw [hdec]
        have hlen_dec : (decodeU32UsizeSlice bsEnd).length = len := decodeU32UsizeSlice_length hbsE
        refine List.ext_getElem (by simp [hlen_dec, hup_len', hdn_len']; omega) fun i hi _ => ?_
        simp only [List.length_set, hlen_dec] at hi
        rw [List.getElem_set]
        by_cases h1 : i < half
        · rw [ite_eq_right (fun h => by omega), List.getElem_append_left (by simp [hup_len']; omega), List.getElem_append_left (by simp [hup_len']; omega)]
          have hg := congrArg (fun l => l[i]?) hupE
          rw [List.getElem?_eq_getElem (by simp; exact h1), List.getElem?_eq_getElem (by rw [hup_len']; exact h1)] at hg
          have := Option.some.inj hg; simp only [List.getElem_ofFn] at this
          rw [decodeU32UsizeSlice_getElem hbsE (by omega), this]
        · by_cases h2 : i = half
          · subst h2; rw [ite_eq_left rfl, List.getElem_append_left (by simp [hup_len']), List.getElem_append_right (by simp [hup_len'])]
            simp [hup_len']
          · rw [ite_eq_right (fun h => by omega), List.getElem_append_right (by simp [hup_len']; omega)]
            have hg := congrArg (fun l => l[i - (half + 1)]?) hdnE
            rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by rw [hdn_len']; omega)] at hg
            have := Option.some.inj hg; simp only [List.getElem_ofFn] at this
            rw [decodeU32UsizeSlice_getElem hbsE (by omega)]
            simp only [List.length_append, List.length_singleton, hup_len']
            rw [← this]; congr 1; omega
      rcases hcases with ⟨h1, _, hpwO, hpO⟩ | ⟨h1, _, hpwO, hpO⟩
      · have hmid : midIdx = ulF := by dsimp only [midIdx]; simp [show ulF < dlF by omega]
        rw [hmid] at hdecF
        exact hclose93 bsFin hbsF (hdecF ▸ hpO) (hdecF ▸ hpwO)
      · have hmid : midIdx = urF := by dsimp only [midIdx]; simp [show ¬ ulF < dlF by omega]
        rw [hmid] at hdecF
        exact hclose93 bsFin hbsF (hdecF ▸ hpO) (hdecF ▸ hpwO)
  have hup_len0 : upRes.1.length = half :=
    (bidirRunUp_spec s half len hsL hsR half 0 half upRes.1 ulF urF (by omega) (by omega) (by omega) (by omega) (by omega) rfl).2.2.2.2.2.1
  have hdn_len0 : dnRes.1.length = half :=
    (bidirRunDn_spec s half len hsL hsR half half len dnRes.1 dlF drF (by omega) (by omega) (by omega) (by omega) (by omega) rfl).2.2.2.2.1
  have hloop : ∀ (rem k ul ur dl dr : Nat) (bsCur : List (BitVec 8)),
      (hrem1 : 1 ≤ rem) → (hk : k + rem = half) →
      ul ≤ half → half ≤ ur → ur ≤ len → ul + (ur - half) = k →
      dl ≤ half → half ≤ dr → dr ≤ len → (half - dl) + (len - dr) = k →
      bsCur.length = 16 * len →
      (∀ i (hi : i < k), decodeU32UsizeAt bsCur i = (upRes.1)[i]'(by rw [hup_len0]; omega)) →
      (∀ i (hi : i < k), decodeU32UsizeAt bsCur (len - 1 - i) = (dnRes.1)[half - 1 - i]'(by rw [hdn_len0]; omega)) →
      bidirRunUp s rem ul ur = (upRes.1.drop k, ulF, urF) →
      bidirRunDn s rem dl dr = (dnRes.1.take rem, dlF, drF) →
      BufReaches qsPfn symAddr ab 0#64 Stop 87
        [v0, v1, .int .w64 (ptr + BitVec.ofNat 64 (16 * k)), .int .w64 (BitVec.ofNat 64 len),
         .int .w64 (BitVec.ofNat 64 rem),
         .int .w64 (ab 0 + BitVec.ofNat 64 (16 * ul)),
         .int .w64 (ptr + BitVec.ofNat 64 (16 * (len - 1 - k))),
         .int .w64 (ab 0 + BitVec.ofNat 64 (16 * (dr - 1))),
         .int .w64 (ab 0 + BitVec.ofNat 64 (16 * ur)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (16 * (dl - 1))),
         .int .w64 16#64] []
        [.init ptr .full bsCur, .init (ab 0) .full bsScr] := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _ _ h1; omega
    | succ rem' ih =>
      intro k ul ur dl dr bsCur _ hk hul hur1 hur2 hsumU' hdl hdr1 hdr2 hsumD' hbsC hpreU hpreD hupEq hdnEq
      have hul_lt : ul < half := by omega
      have hur_lt : ur < len := by omega
      have hdl_pos : 1 ≤ dl := by omega
      have hdr_pos : half + 1 ≤ dr := by omega
      let bu : Bool := @decide (u32UsizeLt (s ur) (s ul)) (decU32UsizeLt _ _)
      let ui := if bu then ur else ul
      let ul' := if bu then ul else ul + 1
      let ur' := if bu then ur + 1 else ur
      let bd : Bool := @decide (u32UsizeLt (s (dr - 1)) (s (dl - 1))) (decU32UsizeLt _ _)
      let di := if bd then dl - 1 else dr - 1
      let dl' := if bd then dl - 1 else dl
      let dr' := if bd then dr else dr - 1
      have hupUnfold : bidirRunUp s (rem' + 1) ul ur =
          let r := bidirRunUp s rem' ul' ur'; (s ui :: r.1, r.2) := by
        dsimp only [bidirRunUp, bidirUpStep, bu, ui, ul', ur']
        by_cases h : u32UsizeLt (s ur) (s ul) <;> simp [h]
      have hdnUnfold : bidirRunDn s (rem' + 1) dl dr =
          let r := bidirRunDn s rem' dl' dr'; (r.1 ++ [s di], r.2) := by
        dsimp only [bidirRunDn, bidirDnStep, bd, di, dl', dr']
        by_cases h : u32UsizeLt (s (dr - 1)) (s (dl - 1)) <;> simp [h]
      rw [hupUnfold] at hupEq; rw [hdnUnfold] at hdnEq
      have hup_len : upRes.1.length = half := hup_len0
      have hdn_len : dnRes.1.length = half := hdn_len0
      have hup_head : s ui = upRes.1[k]'(by omega) := by
        have h1 := congrArg (fun p => p.1[0]?) hupEq
        simp only [List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero,
          List.getElem?_eq_getElem (by omega : k < upRes.1.length)] at h1
        exact Option.some.inj h1
      have hup_tail : bidirRunUp s rem' ul' ur' = (upRes.1.drop (k + 1), ulF, urF) := by
        have h1 := congrArg (fun p => p.1.tail) hupEq
        simp only [List.tail_cons, List.tail_drop] at h1
        have h2 := congrArg (fun p => p.2) hupEq
        exact Prod.ext h1 h2
      have hdn_last : s di = dnRes.1[rem']'(by omega) := by
        have h1 := congrArg (fun p => p.1[rem']?) hdnEq
        have hr1 : (bidirRunDn s rem' dl' dr').1.length = rem' := by
          have := congrArg (fun p => p.1.length) hdnEq; simp [hdn_len] at this; omega
        rw [List.getElem?_append_right (by omega), hr1, Nat.sub_self, List.getElem?_cons_zero,
            List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega : rem' < dnRes.1.length)] at h1
        exact Option.some.inj h1
      have hdn_init : bidirRunDn s rem' dl' dr' = (dnRes.1.take rem', dlF, drF) := by
        have h1 := congrArg (fun p => p.1.take rem') hdnEq
        have hr1 : (bidirRunDn s rem' dl' dr').1.length = rem' := by
          have := congrArg (fun p => p.1.length) hdnEq; simp [hdn_len] at this; omega
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
            List.take_take, Nat.min_eq_left (by omega)] at h1
        have h2 := congrArg (fun p => p.2) hdnEq
        exact Prod.ext h1 h2
      have hui_lt : ui < len := by dsimp only [ui]; split <;> omega
      have hdi_lt : di < len := by dsimp only [di]; split <;> omega
      let bs1 := writeSlice bsCur (16 * k) (readSlice bsScr (16 * ui) 16)
      let bs2 := writeSlice bs1 (16 * (len - 1 - k)) (readSlice bsScr (16 * di) 16)
      have h16u : (readSlice bsScr (16 * ui) 16).length = 16 := readSlice_length (by omega)
      have h16d : (readSlice bsScr (16 * di) 16).length = 16 := readSlice_length (by omega)
      have hbs1 : bs1.length = 16 * len := by dsimp only [bs1]; rw [writeSlice_length (by omega), hbsC]
      have hbs2 : bs2.length = 16 * len := by dsimp only [bs2]; rw [writeSlice_length (by omega), hbs1]
      have hpreU' : ∀ i (hi : i < k + 1), decodeU32UsizeAt bs2 i = upRes.1[i]'(by rw [hup_len]; omega) := fun i hi => by
        dsimp only [bs2]
        rw [decodeU32UsizeAt_writeSlice_miss h16d (by rw [hbs1]; omega) (by rw [hbs1]; omega) (by omega)]
        dsimp only [bs1]
        by_cases hik : i = k
        · subst hik; rw [decodeU32UsizeAt_writeSlice_hit h16u (by rw [hbsC]; omega), decodeU32UsizeAt_readSlice (by omega)]; exact hup_head
        · rw [decodeU32UsizeAt_writeSlice_miss h16u (by rw [hbsC]; omega) (by rw [hbsC]; omega) hik]; exact hpreU i (by omega)
      have hpreD' : ∀ i (hi : i < k + 1), decodeU32UsizeAt bs2 (len - 1 - i) = dnRes.1[half - 1 - i]'(by rw [hdn_len]; omega) := fun i hi => by
        dsimp only [bs2]
        by_cases hik : i = k
        · subst hik; rw [decodeU32UsizeAt_writeSlice_hit h16d (by rw [hbs1]; omega), decodeU32UsizeAt_readSlice (by omega)]
          have hidx : half - 1 - i = rem' := by omega
          exact hdn_last.trans (by congr 1; exact hidx.symm)
        · rw [decodeU32UsizeAt_writeSlice_miss h16d (by rw [hbs1]; omega) (by rw [hbs1]; omega) (by omega)]
          dsimp only [bs1]
          rw [decodeU32UsizeAt_writeSlice_miss h16u (by rw [hbsC]; omega) (by rw [hbsC]; omega) (by omega)]
          exact hpreD i (by omega)
      have h86 : ∀ (bd_flag : Bool), bd_flag = !bd →
          BufReaches qsPfn symAddr ab 0#64 Stop 86
            [v0, v1, .int .w64 (ptr + BitVec.ofNat 64 (16 * k)), .int .w64 (BitVec.ofNat 64 len),
             .int .w64 (BitVec.ofNat 64 (rem' + 1)),
             .int .w64 (ab 0 + BitVec.ofNat 64 (16 * ul)),
             .int .w64 (ptr + BitVec.ofNat 64 (16 * (len - 1 - k))),
             .bool bd_flag,
             .int .w64 (ab 0 + BitVec.ofNat 64 (16 * (dr - 1))),
             .int .w64 (ab 0 + BitVec.ofNat 64 (16 * ur)),
             .int .w64 (ab 0 + BitVec.ofNat 64 (16 * (dl - 1))),
             .int .w64 16#64,
             .int .w64 (if bu then 16#64 else 0#64),
             .int .w64 (if bu then 0#64 else 16#64)] []
            [.init ptr .full bs1, .init (ab 0) .full bsScr] := by
        intro bd_flag hbd
        buf_enter; buf_pure
        have hadvUL : ab 0 + BitVec.ofNat 64 (16 * ul) + (if bu then 0#64 else 16#64) = ab 0 + BitVec.ofNat 64 (16 * ul') := by
          dsimp only [ul']; split
          · simp
          · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_add]; congr 2
        have hadvUR : ab 0 + BitVec.ofNat 64 (16 * ur) + (if bu then 16#64 else 0#64) = ab 0 + BitVec.ofNat 64 (16 * ur') := by
          dsimp only [ur']; split
          · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_add]; congr 2
          · simp
        buf_load 1
        · rw [hbd, scc0_dn_sel_ptr]; exact BufCell.read_init_w128 (ab 0) .full bsScr (16 * di) (by omega) (by omega)
        buf_pure
        buf_store 0; · exact buf_write_init_w128 ptr .full bs1 (16 * (len - 1 - k)) _ (by omega) (by omega)
        buf_pure
        rw [val_encodeLE_w128, updateBytes_eq_writeSlice, leBytes128_word128OfBytesLE_eq_readSlice (by omega)]
        rw [hadvUL, hadvUR]
        have hptrL : ptr + BitVec.ofNat 64 (16 * k) + 16#64 = ptr + BitVec.ofNat 64 (16 * (k + 1)) := by
          rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_add]; congr 2
        rw [hptrL]
        cases rem' with
        | zero =>
          have hk_half : k + 1 = half := by omega
          have heq1 : (BitVec.ofNat 64 1 == 1#64) = true := by decide
          simp only [Nat.zero_add, heq1, ↓reduceIte]
          have hup_f : ul' = ulF ∧ ur' = urF := by simp [bidirRunUp] at hup_tail; exact ⟨hup_tail.2.1, hup_tail.2.2⟩
          have hdn_f : dl' = dlF ∧ dr' = drF := by simp [bidirRunDn] at hdn_init; exact ⟨hdn_init.1, hdn_init.2⟩
          have hdl_e : ab 0 + BitVec.ofNat 64 (16 * (dl - 1)) +
              ((((if bd_flag then 0#32 else 1#32).zeroExtend 64 <<< 63).sshiftRight 63) <<< 4) =
              ab 0 + BitVec.ofNat 64 (16 * dlF) - 16#64 := by
            have h1 := scc0_dn_adv_l_end (ab 0) dl hdl_pos bd
            rw [← hbd] at h1; rw [← hdn_f.1]; dsimp only [dl']; rw [← h1]; bv_solve
          have hdr_e : ab 0 + BitVec.ofNat 64 (16 * (dr - 1)) +
              ((if bd_flag then 0#32 else 1#32).zeroExtend 64 <<< 4) - 16#64 =
              ab 0 + BitVec.ofNat 64 (16 * drF) - 16#64 := by
            have h1 := scc0_dn_adv_r_end (ab 0) dr (by omega) bd
            rw [← hbd] at h1; rw [← hdn_f.2]; dsimp only [dr']; rw [← h1]; bv_solve
          rw [hk_half, hup_f.1, hup_f.2, hdr_e]
          refine h91 bs2 _ hbs2 hdl_e ?_ ?_
          · refine List.ext_getElem (by simp [hup_len]) fun i hi _ => ?_
            simp only [List.getElem_ofFn]; exact hpreU' i (by simp at hi; omega)
          · refine List.ext_getElem (by simp [hdn_len]) fun i hi _ => ?_
            simp only [List.getElem_ofFn]
            have h1 := hpreD' (half - 1 - i) (by simp at hi; omega)
            rw [show len - 1 - (half - 1 - i) = len - half + i by omega] at h1
            have hidx : half - 1 - (half - 1 - i) = i := by omega
            exact h1.trans (by congr 1)
        | succ r'' =>
          have hne1 : (BitVec.ofNat 64 (r'' + 1 + 1) == 1#64) = false := bv64_beq_false (by omega) (by omega) (by omega)
          simp only [hne1, Bool.false_eq_true, ↓reduceIte]
          have hsub1 : BitVec.ofNat 64 (r'' + 1 + 1) - 1#64 = BitVec.ofNat 64 (r'' + 1) := by
            rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ofNat64_sub_ofNat (by omega)]; congr 1
          have hptrR : ptr + BitVec.ofNat 64 (16 * (len - 1 - k)) + 18446744073709551600#64 =
              ptr + BitVec.ofNat 64 (16 * (len - 1 - (k + 1))) := by
            rw [show (18446744073709551600#64 : BitVec 64) = 0xfffffffffffffff0#64 from rfl,
                ptr_add_neg16 ptr (len - 1 - k) (by omega)]; congr 2
          have hdl_step : ab 0 + BitVec.ofNat 64 (16 * (dl - 1)) +
              ((((if bd_flag then 0#32 else 1#32).zeroExtend 64 <<< 63).sshiftRight 63) <<< 4) =
              ab 0 + BitVec.ofNat 64 (16 * (dl' - 1)) := by
            rw [hbd]; exact scc0_dn_adv_l (ab 0) dl (by omega) bd
          have hdr_step : ab 0 + BitVec.ofNat 64 (16 * (dr - 1)) +
              ((if bd_flag then 0#32 else 1#32).zeroExtend 64 <<< 4) - 16#64 =
              ab 0 + BitVec.ofNat 64 (16 * (dr' - 1)) := by
            rw [hbd]; exact scc0_dn_adv_r (ab 0) dr (by omega) bd
          rw [hsub1, hptrR, hdl_step, hdr_step]
          exact ih (k + 1) ul' ur' dl' dr' bs2 (by omega) (by omega)
            (by dsimp only [ul']; split <;> omega) (by dsimp only [ur']; split <;> omega)
            (by dsimp only [ur']; split <;> omega) (by dsimp only [ul', ur']; split <;> omega)
            (by dsimp only [dl']; split <;> omega) (by dsimp only [dr']; split <;> omega)
            (by dsimp only [dr']; split <;> omega) (by dsimp only [dl', dr']; split <;> omega)
            hbs2 hpreU' hpreD' hup_tail hdn_init
      have h89 : ∀ (bu_flag : Bool), bu_flag = !bu →
          BufReaches qsPfn symAddr ab 0#64 Stop 89
            [v0, v1, .int .w64 (ptr + BitVec.ofNat 64 (16 * k)), .int .w64 (BitVec.ofNat 64 len),
             .int .w64 (BitVec.ofNat 64 (rem' + 1)),
             .int .w64 (ab 0 + BitVec.ofNat 64 (16 * ul)),
             .int .w64 (ptr + BitVec.ofNat 64 (16 * (len - 1 - k))),
             .bool bu_flag,
             .int .w64 (ab 0 + BitVec.ofNat 64 (16 * (dr - 1))),
             .int .w64 (ab 0 + BitVec.ofNat 64 (16 * ur)),
             .int .w64 (ab 0 + BitVec.ofNat 64 (16 * (dl - 1))),
             .int .w64 16#64] []
            [.init ptr .full bsCur, .init (ab 0) .full bsScr] := by
        intro bu_flag hbu
        buf_enter; buf_pure
        buf_load 1; · exact BufCell.read_init_w32 (ab 0) .full bsScr (16 * (dr - 1)) (by omega) (by omega)
        buf_load 1; · exact BufCell.read_init_w32 (ab 0) .full bsScr (16 * (dl - 1)) (by omega) (by omega)
        buf_pure
        buf_load 1
        · rw [hbu, scc0_up_sel_ptr]; exact BufCell.read_init_w128 (ab 0) .full bsScr (16 * ui) (by omega) (by omega)
        buf_pure
        buf_store 0; · exact buf_write_init_w128 ptr .full bsCur (16 * k) _ (by omega) (by omega)
        buf_pure
        rw [val_encodeLE_w128, updateBytes_eq_writeSlice, leBytes128_word128OfBytesLE_eq_readSlice (by omega)]
        have hincR : (if ((if bu_flag then 0#32 else 1#32) != 0#32) = true then 16#64 else 0#64) = (if bu then 16#64 else 0#64) := by
          rw [hbu]; cases bu <;> decide
        have hincL : (if ((if bu_flag then 0#32 else 1#32) != 0#32) = true then 0#64 else 16#64) = (if bu then 0#64 else 16#64) := by
          rw [hbu]; cases bu <;> decide
        buf_branch
        · rename_i hne
          have hne' : (s (dr - 1)).1 ≠ (s (dl - 1)).1 := by simpa [s, decodeU32UsizeAt] using hne
          rw [hincL, hincR]
          simpa [s, decodeU32UsizeAt] using h86 _ (ule_u32Usize_ne (s (dr - 1)) (s (dl - 1)) hne')
        · rename_i heq
          have heq' : (s (dr - 1)).1 = (s (dl - 1)).1 := by simpa [s, decodeU32UsizeAt] using heq
          buf_enter; buf_pure; rw [ptr_add_add]
          buf_load 1; · exact BufCell.read_init_w64 (ab 0) .full bsScr (16 * (dr - 1) + 8) (by omega) (by omega)
          buf_pure; rw [ptr_add_add]
          buf_load 1; · exact BufCell.read_init_w64 (ab 0) .full bsScr (16 * (dl - 1) + 8) (by omega) (by omega)
          buf_pure; rw [hincL, hincR]
          simpa [s, decodeU32UsizeAt] using h86 _ (ule_u32Usize_eq (s (dr - 1)) (s (dl - 1)) heq')
      buf_enter
      buf_load 1; · exact BufCell.read_init_w32 (ab 0) .full bsScr (16 * ur) (by omega) (by omega)
      buf_load 1; · exact BufCell.read_init_w32 (ab 0) .full bsScr (16 * ul) (by omega) (by omega)
      buf_pure; buf_branch
      · rename_i hne
        have hne' : (s ur).1 ≠ (s ul).1 := by simpa [s, decodeU32UsizeAt] using hne
        simpa [s, decodeU32UsizeAt] using h89 _ (ule_u32Usize_ne (s ur) (s ul) hne')
      · rename_i heq
        have heq' : (s ur).1 = (s ul).1 := by simpa [s, decodeU32UsizeAt] using heq
        buf_enter; buf_pure; rw [ptr_add_add]
        buf_load 1; · exact BufCell.read_init_w64 (ab 0) .full bsScr (16 * ur + 8) (by omega) (by omega)
        buf_pure; rw [ptr_add_add]
        buf_load 1; · exact BufCell.read_init_w64 (ab 0) .full bsScr (16 * ul + 8) (by omega) (by omega)
        buf_pure
        simpa [s, decodeU32UsizeAt] using h89 _ (ule_u32Usize_eq (s ur) (s ul) heq')
  buf_enter; buf_pure
  have h1 : ab 0 + BitVec.ofNat 64 (16 * half) - 16#64 = ab 0 + BitVec.ofNat 64 (16 * (half - 1)) := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_sub_nat _ _ _ (by omega)]; congr 2; omega
  have h2 : BitVec.ofNat 64 len <<< 4 - 16#64 = BitVec.ofNat 64 (16 * (len - 1)) := by
    rw [bv64_shl4, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ofNat64_sub_ofNat (by omega)]; congr 1; omega
  rw [h1, h2]
  have h0a : ptr = ptr + BitVec.ofNat 64 (16 * 0) := by simp
  have h0b : ab 0 = ab 0 + BitVec.ofNat 64 (16 * 0) := by simp
  have hup_len : upRes.1.length = half := hup_len0
  have hdn_len : dnRes.1.length = half := hdn_len0
  conv => arg 7; rw [h0a, h0b]
  simpa using hloop half 0 0 half half len bs (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hbs (fun _ h => by omega) (fun _ h => by omega)
    (by simp [upRes, ulF, urF]) (by rw [List.take_of_length_le (by omega)])

/-! ## 3. Left & Right Insertion-Sort Steps (`blk 56..67`, `blk 73..84`) -/

private theorem smallsort_scc2_step_buf_ok (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (v0 v1 : Val) (ptr : BitVec 64) (len half presorted i : Nat)
    (bs bsL : List (BitVec 8))
    (hlen32 : len ≤ 32) (hhalf : half = len / 2) (hi1 : 1 ≤ i) (hi : i < half)
    (hbs : bs.length = 16 * len) (hbsL : bsL.length = 16 * i)
    (hsL : ∀ a b, a ≤ b → b < i → u32UsizeLe (decodeU32UsizeAt bsL a) (decodeU32UsizeAt bsL b)) :
    BufReaches qsPfn symAddr ab 0#64
      (fun out m' =>
        out = .jump 55 [v0, v1, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
          .int .w64 (BitVec.ofNat 64 half), .int .w64 (BitVec.ofNat 64 (16 * half)),
          .int .w64 (ab 0), .int .w64 (BitVec.ofNat 64 (len - half)),
          .int .w64 (BitVec.ofNat 64 presorted), .int .w64 (BitVec.ofNat 64 (16 * i)),
          .int .w64 (BitVec.ofNat 64 i)] [] ∧
        ∃ bsL' tail16 : List (BitVec 8),
          bsL'.length = 16 * i ∧ tail16.length = 16 ∧
          List.Perm (decodeU32UsizeSlice (bsL' ++ tail16)) (decodeU32UsizeSlice bsL ++ [decodeU32UsizeAt bs i]) ∧
          (∀ a b, a ≤ b → b < i + 1 → u32UsizeLe (decodeU32UsizeAt (bsL' ++ tail16) a) (decodeU32UsizeAt (bsL' ++ tail16) b)) ∧
          m' = [.init ptr .full bs, .init (ab 0) .full bsL', .init (ab 0 + BitVec.ofNat 64 (16 * i)) .full tail16])
      56 [v0, v1, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
          .int .w64 (BitVec.ofNat 64 half), .int .w64 (BitVec.ofNat 64 (16 * half)),
          .int .w64 (ab 0), .int .w64 (BitVec.ofNat 64 (len - half)),
          .int .w64 (BitVec.ofNat 64 presorted), .int .w64 (BitVec.ofNat 64 (16 * i)),
          .int .w64 (BitVec.ofNat 64 i)] []
      [.init ptr .full bs, .init (ab 0) .full bsL, .uninit (ab 0 + BitVec.ofNat 64 (16 * i)) 16] := by
  let v := decodeU32UsizeAt bs i
  let s0 := decodeU32UsizeAt bsL
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    out = .jump 55 [v0, v1, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
      .int .w64 (BitVec.ofNat 64 half), .int .w64 (BitVec.ofNat 64 (16 * half)),
      .int .w64 (ab 0), .int .w64 (BitVec.ofNat 64 (len - half)),
      .int .w64 (BitVec.ofNat 64 presorted), .int .w64 (BitVec.ofNat 64 (16 * i)),
      .int .w64 (BitVec.ofNat 64 i)] [] ∧
    ∃ bsL' tail16 : List (BitVec 8),
      bsL'.length = 16 * i ∧ tail16.length = 16 ∧
      List.Perm (decodeU32UsizeSlice (bsL' ++ tail16)) (decodeU32UsizeSlice bsL ++ [v]) ∧
      (∀ a b, a ≤ b → b < i + 1 → u32UsizeLe (decodeU32UsizeAt (bsL' ++ tail16) a) (decodeU32UsizeAt (bsL' ++ tail16) b)) ∧
      m' = [.init ptr .full bs, .init (ab 0) .full bsL', .init (ab 0 + BitVec.ofNat 64 (16 * i)) .full tail16]
  have hdecApp : ∀ (b1 t : List (BitVec 8)) (k : Nat), b1.length = 16 * i → t.length = 16 → k < i + 1 →
      decodeU32UsizeAt (b1 ++ t) k = if k < i then decodeU32UsizeAt b1 k else decodeU32UsizeAt t 0 := by
    intro b1 t k hb1 ht hk
    by_cases hki : k < i
    · simp only [hki, ↓reduceIte]; apply Prod.ext
      · exact word32OfBytesLE_append_left (by omega)
      · exact word64OfBytesLE_append_left (by omega)
    · simp only [hki, ↓reduceIte]; have hke : k = i := by omega
      subst hke; apply Prod.ext
      · simpa [decodeU32UsizeAt, hb1] using word32OfBytesLE_append_right (a := b1) (b := t) (off := 0)
      · simpa [decodeU32UsizeAt, hb1] using word64OfBytesLE_append_right (a := b1) (b := t) (off := 8)
  have h54 : ∀ (pos : Nat) (bsCur tail16 : List (BitVec 8)),
      pos < i → bsCur.length = 16 * i → tail16.length = 16 →
      (∀ k < pos, decodeU32UsizeAt bsCur k = s0 k) →
      (∀ k, pos < k → k < i → decodeU32UsizeAt bsCur k = s0 (k - 1)) →
      decodeU32UsizeAt tail16 0 = s0 (i - 1) →
      (∀ k < pos, u32UsizeLe (s0 k) v) →
      (∀ k, pos ≤ k → k < i → u32UsizeLt v (s0 k)) →
      BufReaches qsPfn symAddr ab 0#64 Stop 54
        [v0, v1, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
         .int .w64 (BitVec.ofNat 64 half), .int .w64 (BitVec.ofNat 64 (16 * half)),
         .int .w64 (ab 0), .int .w64 (BitVec.ofNat 64 (len - half)),
         .int .w64 (BitVec.ofNat 64 presorted), .int .w64 (BitVec.ofNat 64 (16 * i)),
         .int .w64 (BitVec.ofNat 64 i), .int .w64 (v.1.zeroExtend 64), .int .w64 v.2,
         .int .w64 (ab 0 + BitVec.ofNat 64 (16 * pos))] []
        [.init ptr .full bs, .init (ab 0) .full bsCur, .init (ab 0 + BitVec.ofNat 64 (16 * i)) .full tail16] := by
    intro pos bsCur tail16 hpos hbsC ht16 hlo hhi htail hle hlt
    buf_enter; buf_pure
    buf_store 1; · exact buf_write_init_w32 (ab 0) .full bsCur (16 * pos) _ (by omega) (by omega)
    buf_pure; rw [ptr_add_add]
    buf_store 1; · exact buf_write_init_w64 (ab 0) .full _ (16 * pos + 8) _ (by rw [updateBytes_length (by rw [val_encodeLE_w32]; simp [Arm64.leBytes32]; omega)]; omega) (by rw [updateBytes_length (by rw [val_encodeLE_w32]; simp [Arm64.leBytes32]; omega)]; omega)
    buf_pure; refine .done _ _ _ _ ?_
    rw [val_encodeLE_w32, val_encodeLE_w64, updateBytes_eq_writeSlice, updateBytes_eq_writeSlice]
    have hwf := decodeU32UsizeAt_writeFields (bs := bsCur) (i := pos) (a := v.1) (b := v.2) (by omega)
    let bsF := writeSlice (writeSlice bsCur (16 * pos) (Arm64.leBytes32 v.1)) (16 * pos + 8) (Arm64.leBytes64 v.2)
    have hbsF : bsF.length = 16 * i := by dsimp only [bsF]; rw [hwf.1, hbsC]
    have hins := insertion_sort_insert_fn s0 v i pos (by omega) hsL hle hlt
    have hfn : ∀ k < i + 1, decodeU32UsizeAt (bsF ++ tail16) k = if k < pos then s0 k else if k = pos then v else s0 (k - 1) := fun k hk => by
      rw [hdecApp bsF tail16 k hbsF ht16 hk]
      by_cases hki : k < i
      · simp only [hki, ↓reduceIte]
        by_cases hkp : k = pos
        · subst hkp; simp only [Nat.lt_irrefl, ↓reduceIte]; exact hwf.2.1
        · rw [hwf.2.2 k (by omega) hkp]
          by_cases hltp : k < pos
          · simp only [hltp, ↓reduceIte]; exact hlo k hltp
          · simp only [hltp, hkp, ↓reduceIte]; exact hhi k (by omega) hki
      · have hke : k = i := by omega
        subst k; simp only [show ¬ i < i by omega, show ¬ i < pos by omega, show ¬ i = pos by omega, ↓reduceIte]; exact htail
    refine ⟨rfl, bsF, tail16, hbsF, ht16, ?_, ?_, rfl⟩
    · have h1 : decodeU32UsizeSlice (bsF ++ tail16) = List.ofFn (fun j : Fin (i + 1) => if j.val < pos then s0 j.val else if j.val = pos then v else s0 (j.val - 1)) := by
        refine List.ext_getElem (by simp [decodeU32UsizeSlice, hbsF, ht16]) fun j hj _ => ?_
        simp only [decodeU32UsizeSlice, List.getElem_ofFn]; exact hfn j (by simp [decodeU32UsizeSlice, hbsF, ht16] at hj; omega)
      have h2 : decodeU32UsizeSlice bsL = List.ofFn (fun j : Fin i => s0 j.val) := by
        refine List.ext_getElem (by simp [decodeU32UsizeSlice, hbsL]) fun j hj _ => ?_
        simp only [decodeU32UsizeSlice, List.getElem_ofFn, s0]
      rw [h1, h2]; exact hins.1
    · intro a b hab hb; rw [hfn a (by omega), hfn b hb]; exact hins.2 a b hab hb
  have h65 : ∀ (hole : Nat) (bsCur tail16 : List (BitVec 8)),
      1 ≤ hole → hole < i → bsCur.length = 16 * i → tail16.length = 16 →
      (∀ k < hole, decodeU32UsizeAt bsCur k = s0 k) →
      (∀ k, hole < k → k < i → decodeU32UsizeAt bsCur k = s0 (k - 1)) →
      decodeU32UsizeAt tail16 0 = s0 (i - 1) →
      (∀ k, hole ≤ k → k < i → u32UsizeLt v (s0 k)) →
      BufReaches qsPfn symAddr ab 0#64 Stop 65
        [v0, v1, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
         .int .w64 (BitVec.ofNat 64 half), .int .w64 (BitVec.ofNat 64 (16 * half)),
         .int .w64 (ab 0), .int .w64 (BitVec.ofNat 64 (len - half)),
         .int .w64 (BitVec.ofNat 64 presorted), .int .w64 (BitVec.ofNat 64 (16 * i)),
         .int .w64 (BitVec.ofNat 64 i), .int .w64 (v.1.zeroExtend 64),
         .int .w64 v.2, .int .w64 (ab 0 + BitVec.ofNat 64 (16 * hole)),
         .int .w64 (BitVec.ofNat 64 (16 * (hole + 1)))] []
        [.init ptr .full bs, .init (ab 0) .full bsCur, .init (ab 0 + BitVec.ofNat 64 (16 * i)) .full tail16] := by
    intro hole
    induction hole with
    | zero => intro _ _ h1; omega
    | succ h' ih =>
      intro bsCur tail16 _ hhi hbsC ht16 hlo hhi_eq htail hlt
      have hs_prev : decodeU32UsizeAt bsCur h' = s0 h' := hlo h' (by omega)
      have h64 : u32UsizeLt v (s0 h') →
          BufReaches qsPfn symAddr ab 0#64 Stop 64
            [v0, v1, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
             .int .w64 (BitVec.ofNat 64 half), .int .w64 (BitVec.ofNat 64 (16 * half)),
             .int .w64 (ab 0), .int .w64 (BitVec.ofNat 64 (len - half)),
             .int .w64 (BitVec.ofNat 64 presorted), .int .w64 (BitVec.ofNat 64 (16 * i)),
             .int .w64 (BitVec.ofNat 64 i), .int .w64 (v.1.zeroExtend 64),
             .int .w64 v.2, .int .w64 (ab 0 + BitVec.ofNat 64 (16 * (h' + 1))),
             .int .w64 (BitVec.ofNat 64 (16 * (h' + 2))),
             .int .w64 (ab 0 + BitVec.ofNat 64 (16 * h'))] []
            [.init ptr .full bs, .init (ab 0) .full bsCur, .init (ab 0 + BitVec.ofNat 64 (16 * i)) .full tail16] := by
        intro hlt_prev
        buf_enter
        buf_load 1; · exact BufCell.read_init_w128 (ab 0) .full bsCur (16 * h') (by omega) (by omega)
        buf_pure
        have hdst_eq : ab 0 + BitVec.ofNat 64 (16 * h') + 16#64 = ab 0 + BitVec.ofNat 64 (16 * (h' + 1)) := by
          rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_add]; congr 2
        buf_store 1; · rw [hdst_eq]; exact buf_write_init_w128 (ab 0) .full bsCur (16 * (h' + 1)) _ (by omega) (by omega)
        buf_pure
        rw [val_encodeLE_w128, updateBytes_eq_writeSlice, leBytes128_word128OfBytesLE_eq_readSlice (by omega)]
        let bsNext := writeSlice bsCur (16 * (h' + 1)) (readSlice bsCur (16 * h') 16)
        have h16p : (readSlice bsCur (16 * h') 16).length = 16 := readSlice_length (by omega)
        have hbsN : bsNext.length = 16 * i := by dsimp only [bsNext]; rw [writeSlice_length (by omega), hbsC]
        have hloN : ∀ k < h', decodeU32UsizeAt bsNext k = s0 k := fun k hk => by
          dsimp only [bsNext]; rw [decodeU32UsizeAt_writeSlice_miss h16p (by omega) (by omega) (by omega)]; exact hlo k (by omega)
        have hhiN : ∀ k, h' < k → k < i → decodeU32UsizeAt bsNext k = s0 (k - 1) := fun k hk1 hk2 => by
          dsimp only [bsNext]
          by_cases hke : k = h' + 1
          · subst hke; rw [decodeU32UsizeAt_writeSlice_hit h16p (by omega), decodeU32UsizeAt_readSlice (by omega)]; simpa using hs_prev
          · rw [decodeU32UsizeAt_writeSlice_miss h16p (by omega) (by omega) hke]; exact hhi_eq k (by omega) hk2
        have hltN : ∀ k, h' ≤ k → k < i → u32UsizeLt v (s0 k) := fun k hk1 hk2 => by
          by_cases hke : k = h'
          · subst hke; exact hlt_prev
          · exact hlt k (by omega) hk2
        have hsubA : BitVec.ofNat 64 (16 * (h' + 2)) - 16#64 = BitVec.ofNat 64 (16 * (h' + 1)) := by
          rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ofNat64_sub_ofNat (by omega)]
          congr 1
        rw [hsubA]
        cases h' with
        | zero =>
          have hcmp0 : (BitVec.ofNat 64 (16 * 1) == 16#64) = true := by decide
          simp only [Nat.zero_add, hcmp0, ↓reduceIte]
          buf_enter; buf_pure
          have h0ab : ab 0 + BitVec.ofNat 64 (16 * 0) = ab 0 := by simp
          have hres := h54 0 bsNext tail16 (by omega) hbsN ht16 hloN hhiN htail (fun _ h => by omega) hltN
          rw [h0ab] at hres; exact hres
        | succ h'' =>
          have hcmpne : (BitVec.ofNat 64 (16 * (h'' + 1 + 1)) == 16#64) = false := bv64_beq_false (by omega) (by omega) (by omega)
          simp only [hcmpne, Bool.false_eq_true, ↓reduceIte]
          have hsubP : ab 0 + BitVec.ofNat 64 (16 * (h'' + 1 + 1)) - 16#64 = ab 0 + BitVec.ofNat 64 (16 * (h'' + 1)) :=
            ptr_sub16 (ab 0) (h'' + 2) (by omega)
          rw [hsubP]
          exact ih bsNext tail16 (by omega) (by omega) hbsN ht16 hloN hhiN htail hltN
      buf_enter; buf_pure
      have haddr32 : ab 0 + BitVec.ofNat 64 (16 * (h' + 2)) + 18446744073709551584#64 = ab 0 + BitVec.ofNat 64 (16 * h') := by
        rw [show (18446744073709551584#64 : BitVec 64) = 0xffffffffffffffe0#64 from rfl, ptr_add_neg32 (ab 0) (h' + 2) (by omega)]; congr 2
      buf_load 1; · rw [haddr32]; exact BufCell.read_init_w32 (ab 0) .full bsCur (16 * h') (by omega) (by omega)
      buf_pure
      have hne_addr : ab 0 + BitVec.ofNat 64 (16 * (h' + 2)) + 18446744073709551584#64 = ab 0 + BitVec.ofNat 64 (16 * h') := haddr32
      have hnotlt_exit : ¬ u32UsizeLt v (s0 h') → ∀ k < h' + 1, u32UsizeLe (s0 k) v := fun hnot k hk =>
        u32UsizeLe_trans (hsL k h' (by omega) (by omega)) ((u32UsizeLe_iff_not_lt _ _).mpr hnot)
      buf_branch
      · rename_i heq
        have heq' : v.1 = (s0 h').1 := by simpa [← hs_prev, decodeU32UsizeAt] using heq
        buf_enter; buf_pure
        have haddr24 : ab 0 + BitVec.ofNat 64 (16 * (h' + 2)) + 18446744073709551592#64 = ab 0 + BitVec.ofNat 64 (16 * h' + 8) := by
          rw [show (18446744073709551592#64 : BitVec 64) = 0xffffffffffffffe8#64 from rfl, ptr_add_neg24 (ab 0) (h' + 2) (by omega)]; congr 2
        buf_load 1; · rw [haddr24]; exact BufCell.read_init_w64 (ab 0) .full bsCur (16 * h' + 8) (by omega) (by omega)
        buf_pure; rw [hne_addr]
        have hcmp : ((Arm64.word64OfBytesLE bsCur (16 * h' + 8)).ule v.2) = !@decide (u32UsizeLt v (s0 h')) (decU32UsizeLt _ _) := by
          simpa [← hs_prev, decodeU32UsizeAt] using ule_u32Usize_eq v (s0 h') heq'
        rw [hcmp]; by_cases h : u32UsizeLt v (s0 h')
        · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact h64 h
        · simp only [h, decide_false, Bool.not_false, ↓reduceIte]; exact h54 (h' + 1) bsCur tail16 hhi hbsC ht16 hlo hhi_eq htail (hnotlt_exit h) hlt
      · rename_i hne
        have hne' : v.1 ≠ (s0 h').1 := by simpa [← hs_prev, decodeU32UsizeAt] using hne
        buf_enter; buf_pure; rw [hne_addr]
        have hcmp : ((Arm64.word32OfBytesLE bsCur (16 * h')).ule v.1) = !@decide (u32UsizeLt v (s0 h')) (decU32UsizeLt _ _) := by
          simpa [← hs_prev, decodeU32UsizeAt] using ule_u32Usize_ne v (s0 h') hne'
        rw [hcmp]; by_cases h : u32UsizeLt v (s0 h')
        · simp only [h, decide_true, Bool.not_true]; exact h64 h
        · simp only [h, decide_false, Bool.not_false, ↓reduceIte]
          buf_enter; buf_pure; rw [ptr_sub16 (ab 0) (h' + 2) (by omega)]
          exact h54 (h' + 1) bsCur tail16 hhi hbsC ht16 hlo hhi_eq htail (hnotlt_exit h) hlt
  let elem16 := readSlice bs (16 * i) 16
  have h16e : elem16.length = 16 := readSlice_length (by omega)
  have h61 : u32UsizeLt v (s0 (i - 1)) →
      BufReaches qsPfn symAddr ab 0#64 Stop 61
        [v0, v1, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
         .int .w64 (BitVec.ofNat 64 half), .int .w64 (BitVec.ofNat 64 (16 * half)),
         .int .w64 (ab 0), .int .w64 (BitVec.ofNat 64 (len - half)),
         .int .w64 (BitVec.ofNat 64 presorted), .int .w64 (BitVec.ofNat 64 (16 * i)),
         .int .w64 (BitVec.ofNat 64 i), .int .w64 (v.1.zeroExtend 64),
         .int .w64 v.2, .int .w64 (ab 0 + BitVec.ofNat 64 (16 * (i - 1))),
         .int .w64 (ab 0 + BitVec.ofNat 64 (16 * i))] []
        [.init ptr .full bs, .init (ab 0) .full bsL, .init (ab 0 + BitVec.ofNat 64 (16 * i)) .full elem16] := by
    intro hlt_last
    buf_enter
    buf_load 1; · exact BufCell.read_init_w128 (ab 0) .full bsL (16 * (i - 1)) (by omega) (by omega)
    buf_pure
    buf_store 2; · exact buf_write_init_w128_0 (ab 0 + BitVec.ofNat 64 (16 * i)) elem16 _ (by omega) (by omega)
    buf_pure
    rw [val_encodeLE_w128, updateBytes_eq_writeSlice, leBytes128_word128OfBytesLE_eq_readSlice (by omega)]
    let tail16 := writeSlice elem16 0 (readSlice bsL (16 * (i - 1)) 16)
    have ht16_eq : tail16 = readSlice bsL (16 * (i - 1)) 16 := by
      dsimp only [tail16, writeSlice]; simp [h16e, readSlice_length (by omega : 16 * (i - 1) + 16 ≤ bsL.length)]
    have ht16_len : tail16.length = 16 := by rw [ht16_eq]; exact readSlice_length (by omega)
    have ht16_dec : decodeU32UsizeAt tail16 0 = s0 (i - 1) := by rw [ht16_eq]; exact decodeU32UsizeAt_readSlice (by omega)
    have hlt_all : ∀ k, i - 1 ≤ k → k < i → u32UsizeLt v (s0 k) := fun k hk1 hk2 => by
      have : k = i - 1 := by omega
      subst this; exact hlt_last
    by_cases hi_eq1 : i = 1
    · subst hi_eq1
      have hcmp : (BitVec.ofNat 64 1 == 1#64) = true := by decide
      simp only [hcmp, ↓reduceIte]
      exact h54 0 bsL tail16 (by omega) hbsL ht16_len (fun _ h => by omega) (fun _ h1 h2 => by omega) ht16_dec (fun _ h => by omega) hlt_all
    · have hcmp : (BitVec.ofNat 64 i == 1#64) = false := bv64_beq_false (by omega) (by omega) (by omega)
      simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
      buf_enter; buf_pure
      have h16i : 16 * (i - 1 + 1) = 16 * i := by omega
      simpa only [h16i] using h65 (i - 1) bsL tail16 (by omega) (by omega) hbsL ht16_len (fun _ _ => rfl) (fun _ h1 h2 => by omega) ht16_dec hlt_all
  have hnotlt_55 : ¬ u32UsizeLt v (s0 (i - 1)) →
      BufReaches qsPfn symAddr ab 0#64 Stop 55
        [v0, v1, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
         .int .w64 (BitVec.ofNat 64 half), .int .w64 (BitVec.ofNat 64 (16 * half)),
         .int .w64 (ab 0), .int .w64 (BitVec.ofNat 64 (len - half)),
         .int .w64 (BitVec.ofNat 64 presorted), .int .w64 (BitVec.ofNat 64 (16 * i)),
         .int .w64 (BitVec.ofNat 64 i)] []
        [.init ptr .full bs, .init (ab 0) .full bsL, .init (ab 0 + BitVec.ofNat 64 (16 * i)) .full elem16] := by
    intro hnot
    refine .done _ _ _ _ ?_
    have hins := insertion_sort_insert_fn s0 v i i (Nat.le_refl i) hsL
      (fun k hk => u32UsizeLe_trans (hsL k (i - 1) (by omega) (by omega)) ((u32UsizeLe_iff_not_lt _ _).mpr hnot))
      (fun _ h1 h2 => by omega)
    have hfn : ∀ k < i + 1, decodeU32UsizeAt (bsL ++ elem16) k = if k < i then s0 k else if k = i then v else s0 (k - 1) := fun k hk => by
      rw [hdecApp bsL elem16 k hbsL h16e hk]
      by_cases hki : k < i
      · simp [hki, s0]
      · have hke : k = i := by omega
        subst hke; simp only [Nat.lt_irrefl, ↓reduceIte]; exact decodeU32UsizeAt_readSlice (by omega)
    refine ⟨rfl, bsL, elem16, hbsL, h16e, ?_, ?_, rfl⟩
    · have h1 : decodeU32UsizeSlice (bsL ++ elem16) = List.ofFn (fun j : Fin (i + 1) => if j.val < i then s0 j.val else if j.val = i then v else s0 (j.val - 1)) := by
        refine List.ext_getElem (by simp [decodeU32UsizeSlice, hbsL, h16e]) fun j hj _ => ?_
        simp only [decodeU32UsizeSlice, List.getElem_ofFn]; exact hfn j (by simp [decodeU32UsizeSlice, hbsL, h16e] at hj; omega)
      have h2 : decodeU32UsizeSlice bsL = List.ofFn (fun j : Fin i => s0 j.val) := by
        refine List.ext_getElem (by simp [decodeU32UsizeSlice, hbsL]) fun j hj _ => ?_
        simp only [decodeU32UsizeSlice, List.getElem_ofFn, s0]
      rw [h1, h2]; exact hins.1
    · intro a b hab hb; rw [hfn a (by omega), hfn b hb]; exact hins.2 a b hab hb
  buf_enter; buf_pure; rw [bv64_shl4]
  buf_load 0; · exact BufCell.read_init_w128 ptr .full bs (16 * i) (by omega) (by omega)
  buf_pure
  buf_store 2; · exact BufCell.write_uninit_zero_eq (ab 0 + BitVec.ofNat 64 (16 * i)) .w128 _
  buf_pure
  rw [val_encodeLE_w128, leBytes128_word128OfBytesLE_eq_readSlice (by omega)]
  have hprev_addr : ab 0 + BitVec.ofNat 64 (16 * i) + 18446744073709551600#64 = ab 0 + BitVec.ofNat 64 (16 * (i - 1)) := by
    rw [show (18446744073709551600#64 : BitVec 64) = 0xfffffffffffffff0#64 from rfl, ptr_add_neg16 (ab 0) i hi1]
  buf_load 1; · rw [hprev_addr]; exact BufCell.read_init_w32 (ab 0) .full bsL (16 * (i - 1)) (by omega) (by omega)
  buf_load 2; · exact buf_read_init_w32_0 (ab 0 + BitVec.ofNat 64 (16 * i)) .full elem16 (by omega) (by omega)
  buf_pure
  have he1 : Arm64.word32OfBytesLE elem16 0 = v.1 := by
    simpa [elem16, v, decodeU32UsizeAt] using word32OfBytesLE_readSlice (bs := bs) (off := 16 * i) (k := 16) (d := 0) (by omega) (by omega)
  rw [he1, hprev_addr]
  buf_branch
  · rename_i hne
    have hne' : v.1 ≠ (s0 (i - 1)).1 := by simpa [s0, decodeU32UsizeAt] using hne
    buf_enter; buf_pure
    have hcmp : ((Arm64.word32OfBytesLE bsL (16 * (i - 1))).ule v.1) = !@decide (u32UsizeLt v (s0 (i - 1))) (decU32UsizeLt _ _) := by
      simpa [s0, decodeU32UsizeAt] using ule_u32Usize_ne v (s0 (i - 1)) hne'
    rw [hcmp]; by_cases h : u32UsizeLt v (s0 (i - 1))
    · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      buf_enter; buf_pure
      buf_load 2; · exact BufCell.read_init_w64 (ab 0 + BitVec.ofNat 64 (16 * i)) .full elem16 8 (by omega) (by omega)
      buf_pure
      have he2 : Arm64.word64OfBytesLE elem16 8 = v.2 := by
        simpa [elem16, v, decodeU32UsizeAt] using word64OfBytesLE_readSlice (bs := bs) (off := 16 * i) (k := 16) (d := 8) (by omega) (by omega)
      rw [he2]; exact h61 h
    · simp only [h, decide_false, Bool.not_false, ↓reduceIte]; exact hnotlt_55 h
  · rename_i heq
    have heq' : v.1 = (s0 (i - 1)).1 := by simpa [s0, decodeU32UsizeAt] using heq
    buf_enter; buf_pure
    buf_load 2; · exact BufCell.read_init_w64 (ab 0 + BitVec.ofNat 64 (16 * i)) .full elem16 8 (by omega) (by omega)
    buf_pure
    have hprev8 : ab 0 + BitVec.ofNat 64 (16 * i) + 18446744073709551608#64 = ab 0 + BitVec.ofNat 64 (16 * (i - 1) + 8) := by
      rw [show (18446744073709551608#64 : BitVec 64) = 0xfffffffffffffff8#64 from rfl, ptr_add_neg8 (ab 0) i hi1]
    buf_load 1; · rw [hprev8]; exact BufCell.read_init_w64 (ab 0) .full bsL (16 * (i - 1) + 8) (by omega) (by omega)
    buf_pure
    have he2 : Arm64.word64OfBytesLE elem16 8 = v.2 := by
      simpa [elem16, v, decodeU32UsizeAt] using word64OfBytesLE_readSlice (bs := bs) (off := 16 * i) (k := 16) (d := 8) (by omega) (by omega)
    rw [he2]
    have hcmp : ((Arm64.word64OfBytesLE bsL (16 * (i - 1) + 8)).ule v.2) = !@decide (u32UsizeLt v (s0 (i - 1))) (decU32UsizeLt _ _) := by
      simpa [s0, decodeU32UsizeAt] using ule_u32Usize_eq v (s0 (i - 1)) heq'
    rw [hcmp]; by_cases h : u32UsizeLt v (s0 (i - 1))
    · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      buf_enter; buf_pure; exact h61 h
    · simp only [h, decide_false, Bool.not_false, ↓reduceIte]; exact hnotlt_55 h

private theorem smallsort_scc1_step_buf_ok (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (v1 : Val) (ptr : BitVec 64) (len half presorted j : Nat)
    (bs bsR : List (BitVec 8))
    (hlen32 : len ≤ 32) (hhalf : half = len / 2) (hpre1 : 1 ≤ presorted) (hj_ge : presorted ≤ j) (hj : j < len - half)
    (hbs : bs.length = 16 * len) (hbsR : bsR.length = 16 * j)
    (hsR : ∀ a b, a ≤ b → b < j → u32UsizeLe (decodeU32UsizeAt bsR a) (decodeU32UsizeAt bsR b)) :
    let scrR := ab 0 + BitVec.ofNat 64 (16 * half)
    let x15 := scrR + BitVec.ofNat 64 (16 * (j - presorted))
    let x14 := 16#64 - BitVec.ofNat 64 (16 * (j - presorted))
    BufReaches qsPfn symAddr ab 0#64
      (fun out m' =>
        (∃ v0' v1' : Val, out = .jump 72 [v0', v1', .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
          .int .w64 (BitVec.ofNat 64 half), .int .w64 (ab 0),
          .int .w64 (BitVec.ofNat 64 (len - half)), .int .w64 (BitVec.ofNat 64 j),
          .int .w64 scrR, .int .w64 (BitVec.ofNat 64 (16 * presorted)),
          .int .w64 (ptr + BitVec.ofNat 64 (16 * half)), .int .w64 x15, .int .w64 x14] []) ∧
        ∃ bsR' tail16 : List (BitVec 8),
          bsR'.length = 16 * j ∧ tail16.length = 16 ∧
          List.Perm (decodeU32UsizeSlice (bsR' ++ tail16)) (decodeU32UsizeSlice bsR ++ [decodeU32UsizeAt bs (half + j)]) ∧
          (∀ a b, a ≤ b → b < j + 1 → u32UsizeLe (decodeU32UsizeAt (bsR' ++ tail16) a) (decodeU32UsizeAt (bsR' ++ tail16) b)) ∧
          m' = [.init ptr .full bs, .init scrR .full bsR', .init (scrR + BitVec.ofNat 64 (16 * j)) .full tail16])
      73 [v1, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
          .int .w64 (BitVec.ofNat 64 half), .int .w64 (ab 0),
          .int .w64 (BitVec.ofNat 64 (len - half)), .int .w64 (BitVec.ofNat 64 j),
          .int .w64 scrR, .int .w64 (BitVec.ofNat 64 (16 * presorted)),
          .int .w64 (ptr + BitVec.ofNat 64 (16 * half)), .int .w64 x15, .int .w64 x14] []
      [.init ptr .full bs, .init scrR .full bsR, .uninit (scrR + BitVec.ofNat 64 (16 * j)) 16] := by
  intro scrR x15 x14
  let v := decodeU32UsizeAt bs (half + j)
  let s0 := decodeU32UsizeAt bsR
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    (∃ v0' v1' : Val, out = .jump 72 [v0', v1', .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
      .int .w64 (BitVec.ofNat 64 half), .int .w64 (ab 0),
      .int .w64 (BitVec.ofNat 64 (len - half)), .int .w64 (BitVec.ofNat 64 j),
      .int .w64 scrR, .int .w64 (BitVec.ofNat 64 (16 * presorted)),
      .int .w64 (ptr + BitVec.ofNat 64 (16 * half)), .int .w64 x15, .int .w64 x14] []) ∧
    ∃ bsR' tail16 : List (BitVec 8),
      bsR'.length = 16 * j ∧ tail16.length = 16 ∧
      List.Perm (decodeU32UsizeSlice (bsR' ++ tail16)) (decodeU32UsizeSlice bsR ++ [v]) ∧
      (∀ a b, a ≤ b → b < j + 1 → u32UsizeLe (decodeU32UsizeAt (bsR' ++ tail16) a) (decodeU32UsizeAt (bsR' ++ tail16) b)) ∧
      m' = [.init ptr .full bs, .init scrR .full bsR', .init (scrR + BitVec.ofNat 64 (16 * j)) .full tail16]
  have hdecApp : ∀ (b1 t : List (BitVec 8)) (k : Nat), b1.length = 16 * j → t.length = 16 → k < j + 1 →
      decodeU32UsizeAt (b1 ++ t) k = if k < j then decodeU32UsizeAt b1 k else decodeU32UsizeAt t 0 := by
    intro b1 t k hb1 ht hk
    by_cases hkj : k < j
    · simp only [hkj, ↓reduceIte]; apply Prod.ext
      · exact word32OfBytesLE_append_left (by omega)
      · exact word64OfBytesLE_append_left (by omega)
    · simp only [hkj, ↓reduceIte]; have hke : k = j := by omega
      subst hke; apply Prod.ext
      · simpa [decodeU32UsizeAt, hb1] using word32OfBytesLE_append_right (a := b1) (b := t) (off := 0)
      · simpa [decodeU32UsizeAt, hb1] using word64OfBytesLE_append_right (a := b1) (b := t) (off := 8)
  have h71 : ∀ (v0' v1' : Val) (pos : Nat) (bsCur tail16 : List (BitVec 8)),
      pos < j → bsCur.length = 16 * j → tail16.length = 16 →
      (∀ k < pos, decodeU32UsizeAt bsCur k = s0 k) →
      (∀ k, pos < k → k < j → decodeU32UsizeAt bsCur k = s0 (k - 1)) →
      decodeU32UsizeAt tail16 0 = s0 (j - 1) →
      (∀ k < pos, u32UsizeLe (s0 k) v) →
      (∀ k, pos ≤ k → k < j → u32UsizeLt v (s0 k)) →
      BufReaches qsPfn symAddr ab 0#64 Stop 71
        [v0', v1', .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
         .int .w64 (BitVec.ofNat 64 half), .int .w64 (ab 0),
         .int .w64 (BitVec.ofNat 64 (len - half)), .int .w64 (BitVec.ofNat 64 j),
         .int .w64 scrR, .int .w64 (BitVec.ofNat 64 (16 * presorted)),
         .int .w64 (ptr + BitVec.ofNat 64 (16 * half)), .int .w64 x15, .int .w64 x14,
         .int .w64 (v.1.zeroExtend 64), .int .w64 (scrR + BitVec.ofNat 64 (16 * pos)), .int .w64 v.2] []
        [.init ptr .full bs, .init scrR .full bsCur, .init (scrR + BitVec.ofNat 64 (16 * j)) .full tail16] := by
    intro v0' v1' pos bsCur tail16 hpos hbsC ht16 hlo hhi htail hle hlt
    buf_enter; buf_pure
    buf_store 1; · exact buf_write_init_w32 scrR .full bsCur (16 * pos) _ (by omega) (by omega)
    buf_pure
    rw [show scrR + BitVec.ofNat 64 (16 * pos) + 8#64 = scrR + BitVec.ofNat 64 (16 * pos + 8) by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ptr_add_add]]
    buf_store 1; · exact buf_write_init_w64 scrR .full _ (16 * pos + 8) _ (by rw [updateBytes_length (by rw [val_encodeLE_w32]; simp [Arm64.leBytes32]; omega)]; omega) (by rw [updateBytes_length (by rw [val_encodeLE_w32]; simp [Arm64.leBytes32]; omega)]; omega)
    buf_pure; refine .done _ _ _ _ ?_
    rw [val_encodeLE_w32, val_encodeLE_w64, updateBytes_eq_writeSlice, updateBytes_eq_writeSlice]
    have hwf := decodeU32UsizeAt_writeFields (bs := bsCur) (i := pos) (a := v.1) (b := v.2) (by omega)
    let bsF := writeSlice (writeSlice bsCur (16 * pos) (Arm64.leBytes32 v.1)) (16 * pos + 8) (Arm64.leBytes64 v.2)
    have hbsF : bsF.length = 16 * j := by dsimp only [bsF]; rw [hwf.1, hbsC]
    have hins := insertion_sort_insert_fn s0 v j pos (by omega) hsR hle hlt
    have hfn : ∀ k < j + 1, decodeU32UsizeAt (bsF ++ tail16) k = if k < pos then s0 k else if k = pos then v else s0 (k - 1) := fun k hk => by
      rw [hdecApp bsF tail16 k hbsF ht16 hk]
      by_cases hkj : k < j
      · simp only [hkj, ↓reduceIte]
        by_cases hkp : k = pos
        · subst hkp; simp only [Nat.lt_irrefl, ↓reduceIte]; exact hwf.2.1
        · rw [hwf.2.2 k (by omega) hkp]
          by_cases hltp : k < pos
          · simp only [hltp, ↓reduceIte]; exact hlo k hltp
          · simp only [hltp, hkp, ↓reduceIte]; exact hhi k (by omega) hkj
      · have hke : k = j := by omega
        subst k; simp only [show ¬ j < j by omega, show ¬ j < pos by omega, show ¬ j = pos by omega, ↓reduceIte]; exact htail
    refine ⟨⟨v0', v1', rfl⟩, bsF, tail16, hbsF, ht16, ?_, ?_, rfl⟩
    · have h1 : decodeU32UsizeSlice (bsF ++ tail16) = List.ofFn (fun k : Fin (j + 1) => if k.val < pos then s0 k.val else if k.val = pos then v else s0 (k.val - 1)) := by
        refine List.ext_getElem (by simp [decodeU32UsizeSlice, hbsF, ht16]) fun k hk _ => ?_
        simp only [decodeU32UsizeSlice, List.getElem_ofFn]; exact hfn k (by simp [decodeU32UsizeSlice, hbsF, ht16] at hk; omega)
      have h2 : decodeU32UsizeSlice bsR = List.ofFn (fun k : Fin j => s0 k.val) := by
        refine List.ext_getElem (by simp [decodeU32UsizeSlice, hbsR]) fun k hk _ => ?_
        simp only [decodeU32UsizeSlice, List.getElem_ofFn, s0]
      rw [h1, h2]; exact hins.1
    · intro a b hab hb; rw [hfn a (by omega), hfn b hb]; exact hins.2 a b hab hb
  have h82 : ∀ (hole : Nat) (bsCur tail16 : List (BitVec 8)),
      1 ≤ hole → hole < j → bsCur.length = 16 * j → tail16.length = 16 →
      (∀ k < hole, decodeU32UsizeAt bsCur k = s0 k) →
      (∀ k, hole < k → k < j → decodeU32UsizeAt bsCur k = s0 (k - 1)) →
      decodeU32UsizeAt tail16 0 = s0 (j - 1) →
      (∀ k, hole ≤ k → k < j → u32UsizeLt v (s0 k)) →
      BufReaches qsPfn symAddr ab 0#64 Stop 82
        [.int .w64 (scrR + BitVec.ofNat 64 (16 * (hole + 1)) - BitVec.ofNat 64 (16 * presorted)),
         .int .w64 (BitVec.ofNat 64 (16 * presorted) - BitVec.ofNat 64 (16 * hole)),
         .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
         .int .w64 (BitVec.ofNat 64 half), .int .w64 (ab 0),
         .int .w64 (BitVec.ofNat 64 (len - half)), .int .w64 (BitVec.ofNat 64 j),
         .int .w64 scrR, .int .w64 (BitVec.ofNat 64 (16 * presorted)),
         .int .w64 (ptr + BitVec.ofNat 64 (16 * half)), .int .w64 x15, .int .w64 x14,
         .int .w64 (v.1.zeroExtend 64), .int .w64 (scrR + BitVec.ofNat 64 (16 * hole)), .int .w64 v.2] []
        [.init ptr .full bs, .init scrR .full bsCur, .init (scrR + BitVec.ofNat 64 (16 * j)) .full tail16] := by
    intro hole
    induction hole with
    | zero => intro _ _ h1; omega
    | succ h' ih =>
      intro bsCur tail16 _ hhi hbsC ht16 hlo hhi_eq htail hlt
      have hs_prev : decodeU32UsizeAt bsCur h' = s0 h' := hlo h' (by omega)
      have hbase_eq : scrR + BitVec.ofNat 64 (16 * (h' + 2)) - BitVec.ofNat 64 (16 * presorted) + BitVec.ofNat 64 (16 * presorted) =
          scrR + BitVec.ofNat 64 (16 * (h' + 2)) := by bv_solve
      have h81 : u32UsizeLt v (s0 h') →
          BufReaches qsPfn symAddr ab 0#64 Stop 81
            [.int .w64 (scrR + BitVec.ofNat 64 (16 * (h' + 2)) - BitVec.ofNat 64 (16 * presorted)),
             .int .w64 (BitVec.ofNat 64 (16 * presorted) - BitVec.ofNat 64 (16 * (h' + 1))),
             .int .w64 (scrR + BitVec.ofNat 64 (16 * h')),
             .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
             .int .w64 (BitVec.ofNat 64 half), .int .w64 (ab 0),
             .int .w64 (BitVec.ofNat 64 (len - half)), .int .w64 (BitVec.ofNat 64 j),
             .int .w64 scrR, .int .w64 (BitVec.ofNat 64 (16 * presorted)),
             .int .w64 (ptr + BitVec.ofNat 64 (16 * half)), .int .w64 x15, .int .w64 x14,
             .int .w64 (v.1.zeroExtend 64), .int .w64 (scrR + BitVec.ofNat 64 (16 * (h' + 1))), .int .w64 v.2] []
            [.init ptr .full bs, .init scrR .full bsCur, .init (scrR + BitVec.ofNat 64 (16 * j)) .full tail16] := by
        intro hlt_prev
        buf_enter
        buf_load 1; · exact BufCell.read_init_w128 scrR .full bsCur (16 * h') (by omega) (by omega)
        buf_pure
        have hdst_eq : scrR + BitVec.ofNat 64 (16 * h') + 16#64 = scrR + BitVec.ofNat 64 (16 * (h' + 1)) := by
          rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc, ofNat64_add_ofNat]; congr 2
        buf_store 1; · rw [hdst_eq]; exact buf_write_init_w128 scrR .full bsCur (16 * (h' + 1)) _ (by omega) (by omega)
        buf_pure
        rw [val_encodeLE_w128, updateBytes_eq_writeSlice, leBytes128_word128OfBytesLE_eq_readSlice (by omega)]
        let bsNext := writeSlice bsCur (16 * (h' + 1)) (readSlice bsCur (16 * h') 16)
        have h16p : (readSlice bsCur (16 * h') 16).length = 16 := readSlice_length (by omega)
        have hbsN : bsNext.length = 16 * j := by dsimp only [bsNext]; rw [writeSlice_length (by omega), hbsC]
        have hloN : ∀ k < h', decodeU32UsizeAt bsNext k = s0 k := fun k hk => by
          dsimp only [bsNext]; rw [decodeU32UsizeAt_writeSlice_miss h16p (by omega) (by omega) (by omega)]; exact hlo k (by omega)
        have hhiN : ∀ k, h' < k → k < j → decodeU32UsizeAt bsNext k = s0 (k - 1) := fun k hk1 hk2 => by
          dsimp only [bsNext]
          by_cases hke : k = h' + 1
          · subst hke; rw [decodeU32UsizeAt_writeSlice_hit h16p (by omega), decodeU32UsizeAt_readSlice (by omega)]; simpa using hs_prev
          · rw [decodeU32UsizeAt_writeSlice_miss h16p (by omega) (by omega) hke]; exact hhi_eq k (by omega) hk2
        have hltN : ∀ k, h' ≤ k → k < j → u32UsizeLt v (s0 k) := fun k hk1 hk2 => by
          by_cases hke : k = h'
          · subst hke; exact hlt_prev
          · exact hlt k (by omega) hk2
        have hx1_next : BitVec.ofNat 64 (16 * presorted) - BitVec.ofNat 64 (16 * (h' + 1)) + 16#64 =
            BitVec.ofNat 64 (16 * presorted) - BitVec.ofNat 64 (16 * h') := by
          rw [show (16 * (h' + 1) : Nat) = 16 * h' + 16 by omega, ← ofNat64_add_ofNat]; bv_solve
        have hx0_next : scrR + BitVec.ofNat 64 (16 * (h' + 2)) - BitVec.ofNat 64 (16 * presorted) - 16#64 =
            scrR + BitVec.ofNat 64 (16 * (h' + 1)) - BitVec.ofNat 64 (16 * presorted) := by
          rw [show (16 * (h' + 2) : Nat) = 16 * (h' + 1) + 16 by omega, ← ofNat64_add_ofNat]; bv_solve
        rw [hx1_next, hx0_next]
        cases h' with
        | zero =>
          rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl]
          simp only [BitVec.sub_zero, beq_self_eq_true, ↓reduceIte]
          buf_enter; buf_pure
          have h0s : scrR + BitVec.ofNat 64 (16 * 0) = scrR := by simp
          have hres := fun v0' v1' => h71 v0' v1' 0 bsNext tail16 (by omega) hbsN ht16 hloN hhiN htail (fun _ h => by omega) hltN
          simp only [h0s] at hres
          dsimp only [List.cons_append, List.nil_append]
          exact hres _ _
        | succ h'' =>
          have hne : (BitVec.ofNat 64 (16 * presorted) == BitVec.ofNat 64 (16 * presorted) - BitVec.ofNat 64 (16 * (h'' + 1))) = false := by
            rw [beq_eq_false_iff_ne]; intro heq
            have h0 : BitVec.ofNat 64 (16 * (h'' + 1)) = 0#64 := by
              generalize BitVec.ofNat 64 (16 * presorted) = a at heq
              generalize BitVec.ofNat 64 (16 * (h'' + 1)) = b at heq ⊢
              bv_solve
            exact bv64_ne (by omega) (by omega) (by omega : 16 * (h'' + 1) ≠ 0) h0
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          rw [ptr_sub16 scrR (h'' + 2) (by omega)]
          exact ih bsNext tail16 (by omega) (by omega) hbsN ht16 hloN hhiN htail hltN
      buf_enter; buf_pure
      have haddr32 : scrR + BitVec.ofNat 64 (16 * (h' + 2)) - BitVec.ofNat 64 (16 * presorted) +
          BitVec.ofNat 64 (16 * presorted) + 18446744073709551584#64 = scrR + BitVec.ofNat 64 (16 * h') := by
        rw [hbase_eq, show (18446744073709551584#64 : BitVec 64) = 0xffffffffffffffe0#64 from rfl, ptr_add_neg32 scrR (h' + 2) (by omega)]; congr 2
      buf_load 1; · rw [haddr32]; exact BufCell.read_init_w32 scrR .full bsCur (16 * h') (by omega) (by omega)
      buf_pure
      have hnotlt_exit : ¬ u32UsizeLt v (s0 h') → ∀ k < h' + 1, u32UsizeLe (s0 k) v := fun hnot k hk =>
        u32UsizeLe_trans (hsR k h' (by omega) (by omega)) ((u32UsizeLe_iff_not_lt _ _).mpr hnot)
      buf_branch
      · rename_i heq
        have heq' : v.1 = (s0 h').1 := by simpa [← hs_prev, decodeU32UsizeAt] using heq
        buf_enter; buf_pure
        have haddr24 : scrR + BitVec.ofNat 64 (16 * (h' + 2)) - BitVec.ofNat 64 (16 * presorted) +
            BitVec.ofNat 64 (16 * presorted) + 18446744073709551592#64 = scrR + BitVec.ofNat 64 (16 * h' + 8) := by
          rw [hbase_eq, show (18446744073709551592#64 : BitVec 64) = 0xffffffffffffffe8#64 from rfl, ptr_add_neg24 scrR (h' + 2) (by omega)]; congr 2
        buf_load 1; · rw [haddr24]; exact BufCell.read_init_w64 scrR .full bsCur (16 * h' + 8) (by omega) (by omega)
        buf_pure; rw [haddr32]
        have hcmp : ((Arm64.word64OfBytesLE bsCur (16 * h' + 8)).ule v.2) = !@decide (u32UsizeLt v (s0 h')) (decU32UsizeLt _ _) := by
          simpa [← hs_prev, decodeU32UsizeAt] using ule_u32Usize_eq v (s0 h') heq'
        rw [hcmp]; by_cases h : u32UsizeLt v (s0 h')
        · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact h81 h
        · simp only [h, decide_false, Bool.not_false, ↓reduceIte]; exact h71 _ _ (h' + 1) bsCur tail16 hhi hbsC ht16 hlo hhi_eq htail (hnotlt_exit h) hlt
      · rename_i hne
        have hne' : v.1 ≠ (s0 h').1 := by simpa [← hs_prev, decodeU32UsizeAt] using hne
        buf_enter; buf_pure; rw [haddr32]
        have hcmp : ((Arm64.word32OfBytesLE bsCur (16 * h')).ule v.1) = !@decide (u32UsizeLt v (s0 h')) (decU32UsizeLt _ _) := by
          simpa [← hs_prev, decodeU32UsizeAt] using ule_u32Usize_ne v (s0 h') hne'
        rw [hcmp]; by_cases h : u32UsizeLt v (s0 h')
        · simp only [h, decide_true, Bool.not_true]; exact h81 h
        · simp only [h, decide_false, Bool.not_false, ↓reduceIte]
          buf_enter; buf_pure; rw [hbase_eq, ptr_sub16 scrR (h' + 2) (by omega), show h' + 2 - 1 = h' + 1 by omega]
          exact h71 _ _ (h' + 1) bsCur tail16 hhi hbsC ht16 hlo hhi_eq htail (hnotlt_exit h) hlt
  let elem16 := readSlice bs (16 * (half + j)) 16
  have h16e : elem16.length = 16 := readSlice_length (by omega)
  have h78 : ∀ (v1' : Val), u32UsizeLt v (s0 (j - 1)) →
      BufReaches qsPfn symAddr ab 0#64 Stop 78
        [.int .w64 (scrR + BitVec.ofNat 64 (16 * j)), v1', .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
         .int .w64 (BitVec.ofNat 64 half), .int .w64 (ab 0),
         .int .w64 (BitVec.ofNat 64 (len - half)), .int .w64 (BitVec.ofNat 64 j),
         .int .w64 scrR, .int .w64 (BitVec.ofNat 64 (16 * presorted)),
         .int .w64 (ptr + BitVec.ofNat 64 (16 * half)), .int .w64 x15, .int .w64 x14,
         .int .w64 (v.1.zeroExtend 64), .int .w64 (scrR + BitVec.ofNat 64 (16 * (j - 1))), .int .w64 v.2] []
        [.init ptr .full bs, .init scrR .full bsR, .init (scrR + BitVec.ofNat 64 (16 * j)) .full elem16] := by
    intro v1' hlt_last
    buf_enter
    buf_load 1; · exact BufCell.read_init_w128 scrR .full bsR (16 * (j - 1)) (by omega) (by omega)
    buf_pure
    buf_store 2; · exact buf_write_init_w128_0 (scrR + BitVec.ofNat 64 (16 * j)) elem16 _ (by omega) (by omega)
    buf_pure
    rw [val_encodeLE_w128, updateBytes_eq_writeSlice, leBytes128_word128OfBytesLE_eq_readSlice (by omega)]
    let tail16 := writeSlice elem16 0 (readSlice bsR (16 * (j - 1)) 16)
    have ht16_eq : tail16 = readSlice bsR (16 * (j - 1)) 16 := by
      dsimp only [tail16, writeSlice]; simp [h16e, readSlice_length (by omega : 16 * (j - 1) + 16 ≤ bsR.length)]
    have ht16_len : tail16.length = 16 := by rw [ht16_eq]; exact readSlice_length (by omega)
    have ht16_dec : decodeU32UsizeAt tail16 0 = s0 (j - 1) := by rw [ht16_eq]; exact decodeU32UsizeAt_readSlice (by omega)
    have hlt_all : ∀ k, j - 1 ≤ k → k < j → u32UsizeLt v (s0 k) := fun k hk1 hk2 => by
      have : k = j - 1 := by omega
      subst this; exact hlt_last
    by_cases hj_eq1 : j = 1
    · subst hj_eq1
      have hcmp : (BitVec.ofNat 64 1 == 1#64) = true := by decide
      simp only [hcmp, ↓reduceIte]
      exact h71 _ _ 0 bsR tail16 (by omega) hbsR ht16_len (fun _ h => by omega) (fun _ h1 h2 => by omega) ht16_dec (fun _ h => by omega) hlt_all
    · have hcmp : (BitVec.ofNat 64 j == 1#64) = false := bv64_beq_false (by omega) (by omega) (by omega)
      simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
      buf_enter; buf_pure
      have hx15_eq : x15 = scrR + BitVec.ofNat 64 (16 * (j - 1 + 1)) - BitVec.ofNat 64 (16 * presorted) := by
        dsimp only [x15]; rw [show j - 1 + 1 = j by omega, show 16 * j = 16 * (j - presorted) + 16 * presorted by omega, ← ofNat64_add_ofNat]; bv_solve
      have hx14_eq : x14 = BitVec.ofNat 64 (16 * presorted) - BitVec.ofNat 64 (16 * (j - 1)) := by
        dsimp only [x14]
        have h1 : 16 * (j - 1) + 16 = 16 * presorted + 16 * (j - presorted) := by omega
        have h2 : BitVec.ofNat 64 (16 * (j - 1)) + 16#64 = BitVec.ofNat 64 (16 * presorted) + BitVec.ofNat 64 (16 * (j - presorted)) := by
          rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ofNat64_add_ofNat, ofNat64_add_ofNat, h1]
        generalize BitVec.ofNat 64 (16 * (j - 1)) = a at h2 ⊢
        generalize BitVec.ofNat 64 (16 * presorted) = b at h2 ⊢
        generalize BitVec.ofNat 64 (16 * (j - presorted)) = c at h2 ⊢
        bv_solve
      have hres := h82 (j - 1) bsR tail16 (by omega) (by omega) hbsR ht16_len (fun _ _ => rfl) (fun _ h1 h2 => by omega) ht16_dec hlt_all
      rw [← hx15_eq, ← hx14_eq] at hres
      exact hres
  have hnotlt_72 : ∀ (v0' v1' : Val), ¬ u32UsizeLt v (s0 (j - 1)) →
      BufReaches qsPfn symAddr ab 0#64 Stop 72
        [v0', v1', .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
         .int .w64 (BitVec.ofNat 64 half), .int .w64 (ab 0),
         .int .w64 (BitVec.ofNat 64 (len - half)), .int .w64 (BitVec.ofNat 64 j),
         .int .w64 scrR, .int .w64 (BitVec.ofNat 64 (16 * presorted)),
         .int .w64 (ptr + BitVec.ofNat 64 (16 * half)), .int .w64 x15, .int .w64 x14] []
        [.init ptr .full bs, .init scrR .full bsR, .init (scrR + BitVec.ofNat 64 (16 * j)) .full elem16] := by
    intro v0' v1' hnot
    refine .done _ _ _ _ ?_
    have hins := insertion_sort_insert_fn s0 v j j (Nat.le_refl j) hsR
      (fun k hk => u32UsizeLe_trans (hsR k (j - 1) (by omega) (by omega)) ((u32UsizeLe_iff_not_lt _ _).mpr hnot))
      (fun _ h1 h2 => by omega)
    have hfn : ∀ k < j + 1, decodeU32UsizeAt (bsR ++ elem16) k = if k < j then s0 k else if k = j then v else s0 (k - 1) := fun k hk => by
      rw [hdecApp bsR elem16 k hbsR h16e hk]
      by_cases hkj : k < j
      · simp [hkj, s0]
      · have hke : k = j := by omega
        subst hke; simp only [Nat.lt_irrefl, ↓reduceIte]; exact decodeU32UsizeAt_readSlice (by omega)
    refine ⟨⟨v0', v1', rfl⟩, bsR, elem16, hbsR, h16e, ?_, ?_, rfl⟩
    · have h1 : decodeU32UsizeSlice (bsR ++ elem16) = List.ofFn (fun k : Fin (j + 1) => if k.val < j then s0 k.val else if k.val = j then v else s0 (k.val - 1)) := by
        refine List.ext_getElem (by simp [decodeU32UsizeSlice, hbsR, h16e]) fun k hk _ => ?_
        simp only [decodeU32UsizeSlice, List.getElem_ofFn]; exact hfn k (by simp [decodeU32UsizeSlice, hbsR, h16e] at hk; omega)
      have h2 : decodeU32UsizeSlice bsR = List.ofFn (fun k : Fin j => s0 k.val) := by
        refine List.ext_getElem (by simp [decodeU32UsizeSlice, hbsR]) fun k hk _ => ?_
        simp only [decodeU32UsizeSlice, List.getElem_ofFn, s0]
      rw [h1, h2]; exact hins.1
    · intro a b hab hb; rw [hfn a (by omega), hfn b hb]; exact hins.2 a b hab hb
  buf_enter; buf_pure
  rw [bv64_shl4, show ptr + BitVec.ofNat 64 (16 * half) + BitVec.ofNat 64 (16 * j) = ptr + BitVec.ofNat 64 (16 * (half + j)) by
    rw [ptr_add_add, show 16 * half + 16 * j = 16 * (half + j) by omega]]
  buf_load 0; · exact BufCell.read_init_w128 ptr .full bs (16 * (half + j)) (by omega) (by omega)
  buf_pure
  buf_store 2; · exact BufCell.write_uninit_zero_eq (scrR + BitVec.ofNat 64 (16 * j)) .w128 _
  buf_pure
  rw [val_encodeLE_w128, leBytes128_word128OfBytesLE_eq_readSlice (by omega)]
  have hprev_addr : scrR + BitVec.ofNat 64 (16 * j) + 18446744073709551600#64 = scrR + BitVec.ofNat 64 (16 * (j - 1)) := by
    rw [show (18446744073709551600#64 : BitVec 64) = 0xfffffffffffffff0#64 from rfl, ptr_add_neg16 scrR j (by omega)]
  buf_load 1; · rw [hprev_addr]; exact BufCell.read_init_w32 scrR .full bsR (16 * (j - 1)) (by omega) (by omega)
  buf_load 2; · exact buf_read_init_w32_0 (scrR + BitVec.ofNat 64 (16 * j)) .full elem16 (by omega) (by omega)
  buf_pure
  have he1 : Arm64.word32OfBytesLE elem16 0 = v.1 := by
    simpa [elem16, v, decodeU32UsizeAt] using word32OfBytesLE_readSlice (bs := bs) (off := 16 * (half + j)) (k := 16) (d := 0) (by omega) (by omega)
  rw [he1, hprev_addr]
  buf_branch
  · rename_i hne
    have hne' : v.1 ≠ (s0 (j - 1)).1 := by simpa [s0, decodeU32UsizeAt] using hne
    buf_enter; buf_pure
    have hcmp : ((Arm64.word32OfBytesLE bsR (16 * (j - 1))).ule v.1) = !@decide (u32UsizeLt v (s0 (j - 1))) (decU32UsizeLt _ _) := by
      simpa [s0, decodeU32UsizeAt] using ule_u32Usize_ne v (s0 (j - 1)) hne'
    rw [hcmp]; by_cases h : u32UsizeLt v (s0 (j - 1))
    · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      buf_enter; buf_pure
      buf_load 2; · exact BufCell.read_init_w64 (scrR + BitVec.ofNat 64 (16 * j)) .full elem16 8 (by omega) (by omega)
      buf_pure
      have he2 : Arm64.word64OfBytesLE elem16 8 = v.2 := by
        simpa [elem16, v, decodeU32UsizeAt] using word64OfBytesLE_readSlice (bs := bs) (off := 16 * (half + j)) (k := 16) (d := 8) (by omega) (by omega)
      rw [he2]; exact h78 _ h
    · simp only [h, decide_false, Bool.not_false, ↓reduceIte]; exact hnotlt_72 _ _ h
  · rename_i heq
    have heq' : v.1 = (s0 (j - 1)).1 := by simpa [s0, decodeU32UsizeAt] using heq
    buf_enter; buf_pure
    buf_load 2; · exact BufCell.read_init_w64 (scrR + BitVec.ofNat 64 (16 * j)) .full elem16 8 (by omega) (by omega)
    buf_pure
    have hprev8 : scrR + BitVec.ofNat 64 (16 * j) + 18446744073709551608#64 = scrR + BitVec.ofNat 64 (16 * (j - 1) + 8) := by
      rw [show (18446744073709551608#64 : BitVec 64) = 0xfffffffffffffff8#64 from rfl, ptr_add_neg8 scrR j (by omega)]
    buf_load 1; · rw [hprev8]; exact BufCell.read_init_w64 scrR .full bsR (16 * (j - 1) + 8) (by omega) (by omega)
    buf_pure
    have he2 : Arm64.word64OfBytesLE elem16 8 = v.2 := by
      simpa [elem16, v, decodeU32UsizeAt] using word64OfBytesLE_readSlice (bs := bs) (off := 16 * (half + j)) (k := 16) (d := 8) (by omega) (by omega)
    rw [he2]
    have hcmp : ((Arm64.word64OfBytesLE bsR (16 * (j - 1) + 8)).ule v.2) = !@decide (u32UsizeLt v (s0 (j - 1))) (decU32UsizeLt _ _) := by
      simpa [s0, decodeU32UsizeAt] using ule_u32Usize_eq v (s0 (j - 1)) heq'
    rw [hcmp]; by_cases h : u32UsizeLt v (s0 (j - 1))
    · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      buf_enter; buf_pure; exact h78 _ h
    · simp only [h, decide_false, Bool.not_false, ↓reduceIte]; exact hnotlt_72 _ _ h

/-! ## 4. Top-Level Small-Sort Dispatch (`blk 1 -> return`) -/

public theorem smallsort_ok {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    (ab : AllocaId → BitVec 64)
    (hSort4 : ∀ src dst bsSrc, bsSrc.length = 64 →
      (progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d).hasCall ext 4 3
        { cc := 3
          pre := fun a => ⌜a = [.int .w64 src, .int .w64 dst]⌝ ∗ ptsTo src .full bsSrc ∗ ptsToUninit dst 64
          post := fun _ rs => ptsTo src .full bsSrc ∗ ∃ₛ bsDst : List (BitVec 8),
            ⌜(∃ r, rs = [r]) ∧ bsDst.length = 64 ∧ List.Perm (decodeU32UsizeSlice bsDst) (decodeU32UsizeSlice bsSrc) ∧
             List.Pairwise u32UsizeLe (decodeU32UsizeSlice bsDst)⌝ ∗ ptsTo dst .full bsDst })
    (hSort8 : ∀ src dst scr bsSrc, bsSrc.length = 128 →
      (progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d).hasCall ext 0 1
        { cc := 1
          pre := fun a => ⌜a = [.int .w64 src, .int .w64 dst, .int .w64 scr]⌝ ∗ ptsTo src .full bsSrc ∗ ptsToUninit dst 128 ∗ ptsToUninit scr 128
          post := fun _ rs => ptsTo src .full bsSrc ∗ (∃ₛ bsDst : List (BitVec 8),
            ⌜(∃ r, rs = [r]) ∧ bsDst.length = 128 ∧ List.Perm (decodeU32UsizeSlice bsDst) (decodeU32UsizeSlice bsSrc) ∧
             List.Pairwise u32UsizeLe (decodeU32UsizeSlice bsDst)⌝ ∗ ptsTo dst .full bsDst) ∗ ptsToUninit scr 128 })
    (v0 v1 : Val) (ptr : BitVec 64) (len : Nat) (bs : List (BitVec 8))
    (F : SepProp) (post tailPost : List Val → SepProp)
    (hlen32 : len ≤ 32) (hbs : bs.length = 16 * len)
    (hPost : ∀ (rv : Val) (bs' : List (BitVec 8)), bs'.length = 16 * len →
      List.Perm (decodeU32UsizeSlice bs') (decodeU32UsizeSlice bs) →
      List.Pairwise u32UsizeLe (decodeU32UsizeSlice bs') →
      ptsTo ptr .full bs' ∗ F ⊢ post [rv]) :
    ptsTo ptr .full bs ∗ ab16Own ab ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F ⊢
      wpPromotedBlock (progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d)
        ext { tlsBase := 0#64 } ab (fun o _ => onExit o) quicksortU32Usize_l2 qsPlan post tailPost
        1 [v0, v1, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len)] [] := by
  let A := progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d
  haveI : BufRawSound BufRawSem.empty A { tlsBase := 0#64 } := instBufRawSoundEmptyProgArchN
  haveI : V4ArchSysFrame A := instV4ArchSysFrameProgArchN arm64V4Arch P ext { tlsBase := 0#64 } (fun o _ => onExit o) d
  have hKeptEq : planKeptRes arm64V4Arch.logic quicksortU32Usize_l2.allocas qsPlan ab =
      (ptsToUninit (ab 0 + BitVec.ofNat 64 0) 784 ∗ emp) ∗ emp := rfl
  have hKeptBack : ptsToUninit (ab 0) 784 ⊢ planKeptRes arm64V4Arch.logic quicksortU32Usize_l2.allocas qsPlan ab := by
    rw [hKeptEq, show ab 0 + BitVec.ofNat 64 0 = ab 0 by simp]; sep_frame
  have hsplitAb16 : ptsToUninit (ab 0) 784 = ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 768 :=
    AtomSep.ptsToUninit_split (ab 0) 16 768 (by omega)
  funcm_enter <;> try exact arm64WpSyscall_frame_l .erased _ _
  funcm_steps
  by_cases hlt2 : len < 2
  · funcm_branch
    · funcm_enter <;> try exact arm64WpSyscall_frame_l .erased _ _
      funcm_steps
      have hpw : List.Pairwise u32UsizeLe (decodeU32UsizeSlice bs) := by
        have hl : (decodeU32UsizeSlice bs).length = len := decodeU32UsizeSlice_length hbs
        rcases hdec : decodeU32UsizeSlice bs with _ | ⟨x, _ | ⟨y, tl⟩⟩
        · exact List.Pairwise.nil
        · exact List.pairwise_singleton _ _
        · rw [hdec] at hl; simp at hl; omega
      refine Entails.trans (by sep_perm : ptsTo ptr .full bs ∗ ab16Own ab ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F ⊢
          ab16Own ab ∗ (ptsToUninit (ab 0 + 16#64) 768 ∗ ptsTo ptr .full bs ∗ F))
        (Entails.trans (sepConj_mono (ab16Own_reclaim ab) (.refl _))
          (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
      have hre : ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 768 ⊢ planKeptRes arm64V4Arch.logic quicksortU32Usize_l2.allocas qsPlan ab := by
        rw [← hsplitAb16]; exact hKeptBack
      exact Entails.trans (by sep_perm) (sepConj_mono hre (hPost v0 bs hbs (List.Perm.refl _) hpw))
    · exfalso; simp only [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)] at *; omega
  · funcm_branch
    · exfalso; simp only [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)] at *; omega
    · have hge2 : 2 ≤ len := by omega
      let half := len / 2
      have hhalf_ge1 : 1 ≤ half := by omega
      have hhalf_lt : half < len := by omega
      refine Entails.trans (sepConj_mono (ptsTo_extract_va (by intro h; simp [h] at hbs; omega))
        (sepConj_mono (ab16Own_extract_va ab)
          (sepConj_mono (ptsToUninit_extract_va (addr := ab 0 + 16#64) (len := 768) (by omega)) (.refl _)))) ?_
      refine Entails.trans (by sep_perm : (⌜ptr.toNat + bs.length ≤ USER_VA_LIMIT⌝ ∗ ptsTo ptr .full bs) ∗
          (⌜(ab 0).toNat + 16 ≤ USER_VA_LIMIT⌝ ∗ ab16Own ab) ∗
          (⌜(ab 0 + 16#64).toNat + 768 ≤ USER_VA_LIMIT⌝ ∗ ptsToUninit (ab 0 + 16#64) 768) ∗ F ⊢
          ⌜ptr.toNat + bs.length ≤ USER_VA_LIMIT⌝ ∗ ⌜(ab 0).toNat + 16 ≤ USER_VA_LIMIT⌝ ∗ ⌜(ab 0 + 16#64).toNat + 768 ≤ USER_VA_LIMIT⌝ ∗
          (ptsTo ptr .full bs ∗ ab16Own ab ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F))
        (pure_sepConj_elim_left fun hvaPtr => pure_sepConj_elim_left fun hvaAb16 => pure_sepConj_elim_left fun hvaAb768 => ?_)
      have hvaAb : (ab 0).toNat + 784 ≤ USER_VA_LIMIT := by
        have hlimU : USER_VA_LIMIT = 281474976710656 := rfl
        have h16 : (ab 0 + 16#64).toNat = (ab 0).toNat + 16 := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : (ab 0).toNat + 16 < 2 ^ 64)]
        omega
      have h51_body : ∀ (va vb : Val) (presorted : Nat) (bsL0 bsR0 : List (BitVec 8)),
          1 ≤ presorted → presorted ≤ half →
          bsL0.length = 16 * presorted → bsR0.length = 16 * presorted →
          List.Perm (decodeU32UsizeSlice bsL0) ((decodeU32UsizeSlice bs).take presorted) →
          List.Perm (decodeU32UsizeSlice bsR0) (((decodeU32UsizeSlice bs).drop half).take presorted) →
          (∀ a b, a ≤ b → b < presorted → u32UsizeLe (decodeU32UsizeAt bsL0 a) (decodeU32UsizeAt bsL0 b)) →
          (∀ a b, a ≤ b → b < presorted → u32UsizeLe (decodeU32UsizeAt bsR0 a) (decodeU32UsizeAt bsR0 b)) →
          ptsTo ptr .full bs ∗
          ptsTo (ab 0) .full bsL0 ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * presorted)) (16 * (half - presorted)) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (16 * half)) .full bsR0 ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half) + BitVec.ofNat 64 (16 * presorted)) (16 * (len - half - presorted)) ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) ∗ F ⊢
            if (BitVec.ofNat 64 half).ule (BitVec.ofNat 64 presorted) = true then
              wpPromotedBlock A ext { tlsBase := 0#64 } ab (fun o _ => onExit o) quicksortU32Usize_l2 qsPlan post tailPost
                68 [va, vb, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 (BitVec.ofNat 64 half),
                    .int .w64 (BitVec.ofNat 64 (16 * half)), .int .w64 (BitVec.ofNat 64 len - BitVec.ofNat 64 half),
                    .int .w64 (BitVec.ofNat 64 presorted)] []
            else
              wpPromotedBlock A ext { tlsBase := 0#64 } ab (fun o _ => onExit o) quicksortU32Usize_l2 qsPlan post tailPost
                52 [va, vb, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 (BitVec.ofNat 64 half),
                    .int .w64 (BitVec.ofNat 64 (16 * half)), .int .w64 (BitVec.ofNat 64 len - BitVec.ofNat 64 half),
                    .int .w64 (BitVec.ofNat 64 presorted)] [] := by
        intro va vb presorted bsL0 bsR0 hpre1 hpre_le hbsL0 hbsR0 hpL0 hpR0 hsL0 hsR0
        have h85 : ∀ (vc vd : Val) (bsL bsR : List (BitVec 8)),
            bsL.length = 16 * half → bsR.length = 16 * (len - half) →
            List.Perm (decodeU32UsizeSlice bsL) ((decodeU32UsizeSlice bs).take half) →
            List.Perm (decodeU32UsizeSlice bsR) ((decodeU32UsizeSlice bs).drop half) →
            (∀ a b, a ≤ b → b < half → u32UsizeLe (decodeU32UsizeAt bsL a) (decodeU32UsizeAt bsL b)) →
            (∀ a b, a ≤ b → b < len - half → u32UsizeLe (decodeU32UsizeAt bsR a) (decodeU32UsizeAt bsR b)) →
            ptsTo ptr .full bs ∗ ptsTo (ab 0) .full bsL ∗ ptsTo (ab 0 + BitVec.ofNat 64 (16 * half)) .full bsR ∗
            ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) ∗ F ⊢
              wpPromotedBlock A ext { tlsBase := 0#64 } ab (fun o _ => onExit o) quicksortU32Usize_l2 qsPlan post tailPost
                85 [vc, vd, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 (BitVec.ofNat 64 half),
                    .int .w64 (ab 0), .int .w64 (ab 0 + BitVec.ofNat 64 (16 * half))] [] := by
          intro vc vd bsL bsR hbsL hbsR hpL hpR hsL hsR
          have hscrLen : (bsL ++ bsR).length = 16 * len := by simp [hbsL, hbsR]; omega
          have hscrMerge : ptsTo (ab 0) .full bsL ∗ ptsTo (ab 0 + BitVec.ofNat 64 (16 * half)) .full bsR ⊢ ptsTo (ab 0) .full (bsL ++ bsR) := by
            rw [ptsTo_append (by omega : bsL.length + bsR.length ≤ 2 ^ 64), hbsL]; exact .refl _
          have hdecScr : ∀ k < len, decodeU32UsizeAt (bsL ++ bsR) k =
              if k < half then decodeU32UsizeAt bsL k else decodeU32UsizeAt bsR (k - half) := fun k hk => by
            by_cases hkh : k < half
            · simp only [hkh, ↓reduceIte]; apply Prod.ext
              · exact word32OfBytesLE_append_left (by omega)
              · exact word64OfBytesLE_append_left (by omega)
            · simp only [hkh, ↓reduceIte]; apply Prod.ext
              · unfold decodeU32UsizeAt; dsimp only
                simpa [hbsL, show 16 * half + 16 * (k - half) = 16 * k by omega] using word32OfBytesLE_append_right (a := bsL) (b := bsR) (off := 16 * (k - half))
              · unfold decodeU32UsizeAt; dsimp only
                simpa [hbsL, show 16 * half + (16 * (k - half) + 8) = 16 * k + 8 by omega] using word64OfBytesLE_append_right (a := bsL) (b := bsR) (off := 16 * (k - half) + 8)
          have hsScrL : ∀ a b, a ≤ b → b < half → u32UsizeLe (decodeU32UsizeAt (bsL ++ bsR) a) (decodeU32UsizeAt (bsL ++ bsR) b) := fun a b hab hb => by
            rw [hdecScr a (by omega), hdecScr b (by omega), ite_eq_left (by omega), ite_eq_left hb]; exact hsL a b hab hb
          have hsScrR : ∀ a b, half ≤ a → a ≤ b → b < len → u32UsizeLe (decodeU32UsizeAt (bsL ++ bsR) a) (decodeU32UsizeAt (bsL ++ bsR) b) := fun a b ha hab hb => by
            rw [hdecScr a (by omega), hdecScr b hb, ite_eq_right (by omega), ite_eq_right (by omega)]; exact hsR (a - half) (b - half) (by omega) (by omega)
          have hpScr : List.Perm (decodeU32UsizeSlice (bsL ++ bsR)) (decodeU32UsizeSlice bs) := by
            rw [decodeU32UsizeSlice_append (by rw [hbsL]; omega)]
            have htd := List.take_append_drop half (decodeU32UsizeSlice bs)
            rw [← htd]; exact hpL.append hpR
          have hreach := smallsort_scc0_buf_ok ext.symAddr ab vc vd ptr len half bs (bsL ++ bsR)
            hge2 hlen32 rfl hbs hscrLen (by omega) hsScrL hsScrR
          have hwp := wpPromotedBlock_of_bufReaches (A := A) (envCtx := ext) (cfg := { tlsBase := 0#64 }) (ab := ab)
            (onExit := fun o _ => onExit o) (hSysFrame := arm64WpSyscall_frame_l .erased _ _) (raw := BufRawSem.empty)
            quicksortU32Usize_l2 qsPlan qsPlan_ok post tailPost _ (ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) ∗ F) hreach
            (fun _ _ _ _ h => by rcases h with ⟨⟨_, h⟩, _⟩; cases h)
            (fun vals _ m' ⟨⟨_, hret⟩, bsOut, hbsOut, hpOut, hpwOut, hm'⟩ => by
              cases hret; subst hm'
              change (ptsTo ptr .full bsOut ∗ ptsTo (ab 0) .full (bsL ++ bsR) ∗ emp) ∗ (ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) ∗ F) ⊢
                |==> (planKeptRes arm64V4Arch.logic quicksortU32Usize_l2.allocas qsPlan ab ∗ post [vc])
              have hrec : ptsTo (ab 0) .full (bsL ++ bsR) ⊢ |==> ptsToUninit (ab 0) (16 * len) :=
                bupd_reclaim_ptsTo_len (ab 0) (bsL ++ bsR) (16 * len) hscrLen
              refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hrec (.refl _)) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
              have hmerge : ptsToUninit (ab 0) (16 * len) ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) ⊢ ptsToUninit (ab 0) 784 := by
                have hsp := AtomSep.ptsToUninit_split (ab 0) (16 * len) (784 - 16 * len) (by omega)
                rw [show 16 * len + (784 - 16 * len) = 784 by omega] at hsp
                rw [hsp]; exact .refl _
              refine Entails.trans (by sep_perm) (sepConj_mono (Entails.trans hmerge hKeptBack) (hPost vc bsOut hbsOut (hpOut.trans hpScr) hpwOut)))
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo (ab 0) .full bsL ∗ ptsTo (ab 0 + BitVec.ofNat 64 (16 * half)) .full bsR) ∗
            (ptsTo ptr .full bs ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) ∗ F)) ?_
          refine Entails.trans (sepConj_mono hscrMerge (.refl _)) ?_
          refine Entails.trans (by change _ ⊢ (ptsTo ptr .full bs ∗ ptsTo (ab 0) .full (bsL ++ bsR) ∗ emp) ∗ _; sep_perm) hwp
        have h68 : ∀ (vc vd : Val) (bsL : List (BitVec 8)),
            bsL.length = 16 * half →
            List.Perm (decodeU32UsizeSlice bsL) ((decodeU32UsizeSlice bs).take half) →
            (∀ a b, a ≤ b → b < half → u32UsizeLe (decodeU32UsizeAt bsL a) (decodeU32UsizeAt bsL b)) →
            ptsTo ptr .full bs ∗ ptsTo (ab 0) .full bsL ∗
            ptsTo (ab 0 + BitVec.ofNat 64 (16 * half)) .full bsR0 ∗
            ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half) + BitVec.ofNat 64 (16 * presorted)) (16 * (len - half - presorted)) ∗
            ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) ∗ F ⊢
              wpPromotedBlock A ext { tlsBase := 0#64 } ab (fun o _ => onExit o) quicksortU32Usize_l2 qsPlan post tailPost
                68 [vc, vd, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 (BitVec.ofNat 64 half),
                    .int .w64 (BitVec.ofNat 64 (16 * half)), .int .w64 (BitVec.ofNat 64 (len - half)),
                    .int .w64 (BitVec.ofNat 64 presorted)] [] := by
          intro vc vd bsL hbsL hpL hsL
          funcm_enter <;> try exact arm64WpSyscall_frame_l .erased _ _
          funcm_steps
          by_cases hdoneR : presorted = len - half
          · funcm_branch
            · have hdrop_take : ((decodeU32UsizeSlice bs).drop half).take presorted = (decodeU32UsizeSlice bs).drop half := by
                rw [List.take_of_length_le]; simp [decodeU32UsizeSlice_length hbs]; omega
              rw [hdrop_take] at hpR0
              have hrem0 : 16 * (len - half - presorted) = 0 := by omega
              rw [hrem0, ptsToUninit_zero]
              refine Entails.trans (by sep_perm) (h85 vc vd bsL bsR0 hbsL (by omega) hpL hpR0 hsL (by simpa [hdoneR] using hsR0))
            · exfalso; simp only [hdoneR, BitVec.ule_eq_decide, decide_eq_true_eq] at *; omega
          · funcm_branch
            · exfalso; simp only [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : presorted < 2 ^ 64), Nat.mod_eq_of_lt (by omega : len - half < 2 ^ 64)] at *; omega
            · let scrR := ab 0 + BitVec.ofNat 64 (16 * half)
              have hloopR : ∀ (rem j : Nat) (vdCur : Val) (bsR : List (BitVec 8)),
                  j + rem = len - half → presorted ≤ j → 1 ≤ rem →
                  bsR.length = 16 * j →
                  List.Perm (decodeU32UsizeSlice bsR) (((decodeU32UsizeSlice bs).drop half).take j) →
                  (∀ a b, a ≤ b → b < j → u32UsizeLe (decodeU32UsizeAt bsR a) (decodeU32UsizeAt bsR b)) →
                  ptsTo ptr .full bs ∗ ptsTo (ab 0) .full bsL ∗ ptsTo scrR .full bsR ∗
                  ptsToUninit (scrR + BitVec.ofNat 64 (16 * j)) (16 * rem) ∗
                  ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) ∗ F ⊢
                    wpPromotedBlock A ext { tlsBase := 0#64 } ab (fun o _ => onExit o) quicksortU32Usize_l2 qsPlan post tailPost
                      73 [vdCur, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 (BitVec.ofNat 64 half),
                          .int .w64 (ab 0), .int .w64 (BitVec.ofNat 64 (len - half)), .int .w64 (BitVec.ofNat 64 j),
                          .int .w64 scrR, .int .w64 (BitVec.ofNat 64 (16 * presorted)),
                          .int .w64 (ptr + BitVec.ofNat 64 (16 * half)),
                          .int .w64 (scrR + BitVec.ofNat 64 (16 * (j - presorted))),
                          .int .w64 (16#64 - BitVec.ofNat 64 (16 * (j - presorted)))] [] := by
                intro rem; induction rem with
                | zero => intro _ _ _ _ _ h; omega
                | succ rem' ih =>
                  intro j vdCur bsR hrem hj_ge _ hbsR hpR hsR
                  have hsplitU : ptsToUninit (scrR + BitVec.ofNat 64 (16 * j)) (16 * (rem' + 1)) =
                      ptsToUninit (scrR + BitVec.ofNat 64 (16 * j)) 16 ∗ ptsToUninit (scrR + BitVec.ofNat 64 (16 * (j + 1))) (16 * rem') := by
                    have h1 := AtomSep.ptsToUninit_split (scrR + BitVec.ofNat 64 (16 * j)) 16 (16 * rem') (by omega)
                    rw [show 16 + 16 * rem' = 16 * (rem' + 1) by omega,
                        show (scrR + BitVec.ofNat 64 (16 * j)) + BitVec.ofNat 64 16 = scrR + BitVec.ofNat 64 (16 * (j + 1)) by
                          rw [ptr_add_add, show 16 * j + 16 = 16 * (j + 1) by omega]] at h1
                    exact h1
                  have hstep := smallsort_scc1_step_buf_ok ext.symAddr ab vdCur ptr len half presorted j bs bsR
                    hlen32 rfl hpre1 hj_ge (by omega) hbs hbsR hsR
                  have hwp := wpPromotedBlock_of_bufReaches (A := A) (envCtx := ext) (cfg := { tlsBase := 0#64 }) (ab := ab)
                    (onExit := fun o _ => onExit o) (hSysFrame := arm64WpSyscall_frame_l .erased _ _) (raw := BufRawSem.empty)
                    quicksortU32Usize_l2 qsPlan qsPlan_ok post tailPost _
                    (ptsTo (ab 0) .full bsL ∗ ptsToUninit (scrR + BitVec.ofNat 64 (16 * (j + 1))) (16 * rem') ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) ∗ F)
                    hstep
                    (fun nb nvs nrs m' ⟨⟨v0', v1', hJ⟩, bsR', tail16, hbsR', ht16, hpNext, hsNext, hm'⟩ => by
                      cases hJ; subst hm'
                      have hmergeR : ptsTo scrR .full bsR' ∗ ptsTo (scrR + BitVec.ofNat 64 (16 * j)) .full tail16 ⊢ ptsTo scrR .full (bsR' ++ tail16) := by
                        rw [ptsTo_append (by omega : bsR'.length + tail16.length ≤ 2 ^ 64), hbsR']; exact .refl _
                      have hpTake : List.Perm (decodeU32UsizeSlice (bsR' ++ tail16)) (((decodeU32UsizeSlice bs).drop half).take (j + 1)) := by
                        have hsnoc : ((decodeU32UsizeSlice bs).drop half).take (j + 1) =
                            ((decodeU32UsizeSlice bs).drop half).take j ++ [decodeU32UsizeAt bs (half + j)] := by
                          rw [List.take_succ_eq_append_getElem (by simp [decodeU32UsizeSlice_length hbs]; omega),
                              List.getElem_drop, decodeU32UsizeSlice_getElem hbs (by omega)]
                        rw [hsnoc]; exact hpNext.trans (hpR.append (List.Perm.refl _))
                      funcm_enter <;> try exact arm64WpSyscall_frame_l .erased _ _
                      funcm_steps
                      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ofNat64_add_ofNat]
                      cases rem' with
                      | zero =>
                        have hj1 : j + 1 = len - half := by omega
                        funcm_branch
                        · have hdrop_take : ((decodeU32UsizeSlice bs).drop half).take (j + 1) = (decodeU32UsizeSlice bs).drop half := by
                            rw [hj1, List.take_of_length_le]; simp [decodeU32UsizeSlice_length hbs]
                          rw [hdrop_take] at hpTake
                          rw [show 16 * 0 = 0 from rfl, ptsToUninit_zero]
                          change (ptsTo ptr .full bs ∗ ptsTo scrR .full bsR' ∗ ptsTo (scrR + BitVec.ofNat 64 (16 * j)) .full tail16 ∗ emp) ∗ _ ⊢ _
                          refine Entails.trans (by sep_perm : (ptsTo ptr .full bs ∗ ptsTo scrR .full bsR' ∗ ptsTo (scrR + BitVec.ofNat 64 (16 * j)) .full tail16 ∗ emp) ∗
                              (ptsTo (ab 0) .full bsL ∗ emp ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) ∗ F) ⊢
                              (ptsTo scrR .full bsR' ∗ ptsTo (scrR + BitVec.ofNat 64 (16 * j)) .full tail16) ∗
                              (ptsTo ptr .full bs ∗ ptsTo (ab 0) .full bsL ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) ∗ F)) ?_
                          refine Entails.trans (sepConj_mono hmergeR (.refl _)) ?_
                          exact Entails.trans (by sep_perm)
                            (h85 v0' v1' bsL (bsR' ++ tail16) hbsL (by simp [hbsR', ht16]; omega) hpL hpTake hsL (by simpa [hj1] using hsNext))
                        · exfalso; rename_i hcond
                          simp only [hj1, beq_self_eq_true, not_true_eq_false] at hcond
                      | succ rem'' =>
                        funcm_branch
                        · exfalso; rename_i hcond
                          simp only [beq_iff_eq] at hcond
                          try (have := congrArg BitVec.toNat hcond; simp only [BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64),
                            Nat.mod_eq_of_lt (by omega : len - half < 2 ^ 64)] at this)
                          omega
                        · have hx15_n : scrR + BitVec.ofNat 64 (16 * (j - presorted)) + 16#64 = scrR + BitVec.ofNat 64 (16 * (j + 1 - presorted)) := by
                            rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc, ofNat64_add_ofNat]; congr 2; omega
                          have hx14_n : 16#64 - BitVec.ofNat 64 (16 * (j - presorted)) - 16#64 = 16#64 - BitVec.ofNat 64 (16 * (j + 1 - presorted)) := by
                            rw [show 16 * (j + 1 - presorted) = 16 * (j - presorted) + 16 by omega, ← ofNat64_add_ofNat]; bv_solve
                          rw [hx15_n, hx14_n]
                          change (ptsTo ptr .full bs ∗ ptsTo scrR .full bsR' ∗ ptsTo (scrR + BitVec.ofNat 64 (16 * j)) .full tail16 ∗ emp) ∗ _ ⊢ _
                          refine Entails.trans (by sep_perm : (ptsTo ptr .full bs ∗ ptsTo scrR .full bsR' ∗ ptsTo (scrR + BitVec.ofNat 64 (16 * j)) .full tail16 ∗ emp) ∗
                              (ptsTo (ab 0) .full bsL ∗ ptsToUninit (scrR + BitVec.ofNat 64 (16 * (j + 1))) (16 * (rem'' + 1)) ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) ∗ F) ⊢
                              (ptsTo scrR .full bsR' ∗ ptsTo (scrR + BitVec.ofNat 64 (16 * j)) .full tail16) ∗
                              (ptsTo ptr .full bs ∗ ptsTo (ab 0) .full bsL ∗ ptsToUninit (scrR + BitVec.ofNat 64 (16 * (j + 1))) (16 * (rem'' + 1)) ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) ∗ F)) ?_
                          refine Entails.trans (sepConj_mono hmergeR (.refl _)) ?_
                          exact Entails.trans (by sep_perm) (ih (j + 1) v1' (bsR' ++ tail16) (by omega) (by omega) (by omega) (by simp [hbsR', ht16]; omega) hpTake hsNext))
                    (fun _ _ _ h => by rcases h with ⟨⟨_, _, h⟩, _⟩; cases h)
                  rw [hsplitU]
                  exact Entails.trans (by change _ ⊢ (ptsTo ptr .full bs ∗ ptsTo scrR .full bsR ∗ ptsToUninit (scrR + BitVec.ofNat 64 (16 * j)) 16 ∗ emp) ∗ _; sep_perm) hwp
              have h69_73 : BufReaches qsPfn ext.symAddr ab 0#64
                  (fun out m' => out = .jump 73 [vd, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 (BitVec.ofNat 64 half),
                    .int .w64 (ab 0), .int .w64 (BitVec.ofNat 64 (len - half)), .int .w64 (BitVec.ofNat 64 presorted),
                    .int .w64 scrR, .int .w64 (BitVec.ofNat 64 (16 * presorted)),
                    .int .w64 (ptr + BitVec.ofNat 64 (16 * half)), .int .w64 scrR, .int .w64 16#64] [] ∧ m' = [])
                  69 [vd, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 (BitVec.ofNat 64 half),
                    .int .w64 (BitVec.ofNat 64 (16 * half)), .int .w64 (ab 0),
                    .int .w64 (BitVec.ofNat 64 (len - half)), .int .w64 (BitVec.ofNat 64 presorted), .int .w64 scrR] [] [] := by
                buf_enter; buf_pure; rw [bv64_shl4]; refine .done _ _ _ _ ⟨rfl, rfl⟩
              have hstep69 := wpPromotedBlock_of_bufReaches (A := A) (envCtx := ext) (cfg := { tlsBase := 0#64 }) (ab := ab)
                (onExit := fun o _ => onExit o) (hSysFrame := arm64WpSyscall_frame_l .erased _ _) (raw := BufRawSem.empty)
                quicksortU32Usize_l2 qsPlan qsPlan_ok post tailPost _
                (ptsTo ptr .full bs ∗ ptsTo (ab 0) .full bsL ∗ ptsTo scrR .full bsR0 ∗
                  ptsToUninit (scrR + BitVec.ofNat 64 (16 * presorted)) (16 * (len - half - presorted)) ∗
                  ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) ∗ F) h69_73
                (fun nb nvs nrs m' ⟨hJ, hm'⟩ => by
                  cases hJ; subst hm'
                  have h0x15 : scrR + BitVec.ofNat 64 (16 * (presorted - presorted)) = scrR := by simp
                  have h0x14 : 16#64 - BitVec.ofNat 64 (16 * (presorted - presorted)) = 16#64 := by simp
                  have hinst := hloopR (len - half - presorted) presorted vd bsR0 (by omega) (Nat.le_refl _) (by omega) hbsR0 hpR0 hsR0
                  rw [h0x15, h0x14] at hinst
                  exact Entails.trans (by change emp ∗ _ ⊢ _; sep_perm) hinst)
                (fun _ _ _ h => by cases h.1)
              exact Entails.trans (by change _ ⊢ interpBufMem A.logic [] ∗ _; change _ ⊢ emp ∗ _; sep_perm) hstep69
        rw [show (BitVec.ofNat 64 len - BitVec.ofNat 64 half) = BitVec.ofNat 64 (len - half) from ofNat64_sub_ofNat (by omega)]
        by_cases hdoneL : presorted = half
        · funcm_branch
          · have hrem0 : 16 * (half - presorted) = 0 := by omega
            rw [hrem0, ptsToUninit_zero]
            exact Entails.trans (by sep_perm)
              (h68 va vb bsL0 (by omega) (by simpa [hdoneL] using hpL0) (by simpa [hdoneL] using hsL0))
          · exfalso; simp only [hdoneL, BitVec.ule_eq_decide, decide_eq_true_eq] at *; omega
        · funcm_branch
          · exfalso; simp only [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : presorted < 2 ^ 64), Nat.mod_eq_of_lt (by omega : half < 2 ^ 64)] at *; omega
          · have hloopL : ∀ (rem i : Nat) (bsL : List (BitVec 8)),
                i + rem = half → presorted ≤ i → 1 ≤ rem →
                bsL.length = 16 * i →
                List.Perm (decodeU32UsizeSlice bsL) ((decodeU32UsizeSlice bs).take i) →
                (∀ a b, a ≤ b → b < i → u32UsizeLe (decodeU32UsizeAt bsL a) (decodeU32UsizeAt bsL b)) →
                ptsTo ptr .full bs ∗ ptsTo (ab 0) .full bsL ∗
                ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * i)) (16 * rem) ∗
                ptsTo (ab 0 + BitVec.ofNat 64 (16 * half)) .full bsR0 ∗
                ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half) + BitVec.ofNat 64 (16 * presorted)) (16 * (len - half - presorted)) ∗
                ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) ∗ F ⊢
                  wpPromotedBlock A ext { tlsBase := 0#64 } ab (fun o _ => onExit o) quicksortU32Usize_l2 qsPlan post tailPost
                    56 [va, vb, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 (BitVec.ofNat 64 half),
                        .int .w64 (BitVec.ofNat 64 (16 * half)), .int .w64 (ab 0),
                        .int .w64 (BitVec.ofNat 64 (len - half)), .int .w64 (BitVec.ofNat 64 presorted),
                        .int .w64 (BitVec.ofNat 64 (16 * i)), .int .w64 (BitVec.ofNat 64 i)] [] := by
              intro rem; induction rem with
              | zero => intro _ _ _ _ h; omega
              | succ rem' ih =>
                intro i bsL hrem hi_ge _ hbsL hpL hsL
                have hsplitU : ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * i)) (16 * (rem' + 1)) =
                    ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * i)) 16 ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * (i + 1))) (16 * rem') := by
                  have h1 := AtomSep.ptsToUninit_split (ab 0 + BitVec.ofNat 64 (16 * i)) 16 (16 * rem') (by omega)
                  rw [show 16 + 16 * rem' = 16 * (rem' + 1) by omega,
                      show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_add,
                      show 16 * i + 16 = 16 * (i + 1) by omega] at h1
                  exact h1
                have hstep := smallsort_scc2_step_buf_ok ext.symAddr ab va vb ptr len half presorted i bs bsL
                  hlen32 rfl (by omega) (by omega) hbs hbsL hsL
                have hwp := wpPromotedBlock_of_bufReaches (A := A) (envCtx := ext) (cfg := { tlsBase := 0#64 }) (ab := ab)
                  (onExit := fun o _ => onExit o) (hSysFrame := arm64WpSyscall_frame_l .erased _ _) (raw := BufRawSem.empty)
                  quicksortU32Usize_l2 qsPlan qsPlan_ok post tailPost _
                  (ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * (i + 1))) (16 * rem') ∗
                   ptsTo (ab 0 + BitVec.ofNat 64 (16 * half)) .full bsR0 ∗
                   ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half) + BitVec.ofNat 64 (16 * presorted)) (16 * (len - half - presorted)) ∗
                   ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) ∗ F)
                  hstep
                  (fun nb nvs nrs m' ⟨hJ, bsL', tail16, hbsL', ht16, hpNext, hsNext, hm'⟩ => by
                    cases hJ; subst hm'
                    have hmergeL : ptsTo (ab 0) .full bsL' ∗ ptsTo (ab 0 + BitVec.ofNat 64 (16 * i)) .full tail16 ⊢ ptsTo (ab 0) .full (bsL' ++ tail16) := by
                      rw [ptsTo_append (by omega : bsL'.length + tail16.length ≤ 2 ^ 64), hbsL']; exact .refl _
                    have hpTake : List.Perm (decodeU32UsizeSlice (bsL' ++ tail16)) ((decodeU32UsizeSlice bs).take (i + 1)) := by
                      have hsnoc : (decodeU32UsizeSlice bs).take (i + 1) = (decodeU32UsizeSlice bs).take i ++ [decodeU32UsizeAt bs i] := by
                        rw [List.take_succ_eq_append_getElem (by simp [decodeU32UsizeSlice_length hbs]; omega), decodeU32UsizeSlice_getElem hbs (by omega)]
                      rw [hsnoc]; exact hpNext.trans (hpL.append (List.Perm.refl _))
                    funcm_enter <;> try exact arm64WpSyscall_frame_l .erased _ _
                    funcm_steps
                    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ofNat64_add_ofNat,
                        show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ofNat64_add_ofNat, show 16 * i + 16 = 16 * (i + 1) by omega]
                    cases rem' with
                    | zero =>
                      have hi1 : i + 1 = half := by omega
                      funcm_branch
                      · rw [show 16 * 0 = 0 from rfl, ptsToUninit_zero]
                        change (ptsTo ptr .full bs ∗ ptsTo (ab 0) .full bsL' ∗ ptsTo (ab 0 + BitVec.ofNat 64 (16 * i)) .full tail16 ∗ emp) ∗ _ ⊢ _
                        refine Entails.trans (by sep_perm : (ptsTo ptr .full bs ∗ ptsTo (ab 0) .full bsL' ∗ ptsTo (ab 0 + BitVec.ofNat 64 (16 * i)) .full tail16 ∗ emp) ∗
                            (emp ∗ ptsTo (ab 0 + BitVec.ofNat 64 (16 * half)) .full bsR0 ∗
                              ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half) + BitVec.ofNat 64 (16 * presorted)) (16 * (len - half - presorted)) ∗
                              ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) ∗ F) ⊢
                            (ptsTo (ab 0) .full bsL' ∗ ptsTo (ab 0 + BitVec.ofNat 64 (16 * i)) .full tail16) ∗
                            (ptsTo ptr .full bs ∗ ptsTo (ab 0 + BitVec.ofNat 64 (16 * half)) .full bsR0 ∗
                              ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half) + BitVec.ofNat 64 (16 * presorted)) (16 * (len - half - presorted)) ∗
                              ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) ∗ F)) ?_
                        refine Entails.trans (sepConj_mono hmergeL (.refl _)) ?_
                        exact Entails.trans (by sep_perm)
                          (h68 va vb (bsL' ++ tail16) (by simp [hbsL', ht16]; omega) (by simpa [hi1] using hpTake) (by simpa [hi1] using hsNext))
                      · exfalso; rename_i hcond
                        simp only [hi1, beq_self_eq_true, not_true_eq_false] at hcond
                    | succ rem'' =>
                      funcm_branch
                      · exfalso; rename_i hcond
                        simp only [beq_iff_eq] at hcond
                        try (have := congrArg BitVec.toNat hcond; simp only [BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64),
                          Nat.mod_eq_of_lt (by omega : half < 2 ^ 64)] at this)
                        omega
                      · change (ptsTo ptr .full bs ∗ ptsTo (ab 0) .full bsL' ∗ ptsTo (ab 0 + BitVec.ofNat 64 (16 * i)) .full tail16 ∗ emp) ∗ _ ⊢ _
                        refine Entails.trans (by sep_perm : (ptsTo ptr .full bs ∗ ptsTo (ab 0) .full bsL' ∗ ptsTo (ab 0 + BitVec.ofNat 64 (16 * i)) .full tail16 ∗ emp) ∗
                            (ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * (i + 1))) (16 * (rem'' + 1)) ∗
                              ptsTo (ab 0 + BitVec.ofNat 64 (16 * half)) .full bsR0 ∗
                              ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half) + BitVec.ofNat 64 (16 * presorted)) (16 * (len - half - presorted)) ∗
                              ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) ∗ F) ⊢
                            (ptsTo (ab 0) .full bsL' ∗ ptsTo (ab 0 + BitVec.ofNat 64 (16 * i)) .full tail16) ∗
                            (ptsTo ptr .full bs ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * (i + 1))) (16 * (rem'' + 1)) ∗
                              ptsTo (ab 0 + BitVec.ofNat 64 (16 * half)) .full bsR0 ∗
                              ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half) + BitVec.ofNat 64 (16 * presorted)) (16 * (len - half - presorted)) ∗
                              ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) ∗ F)) ?_
                        refine Entails.trans (sepConj_mono hmergeL (.refl _)) ?_
                        exact Entails.trans (by sep_perm) (ih (i + 1) (bsL' ++ tail16) (by omega) (by omega) (by omega) (by simp [hbsL', ht16]; omega) hpTake hsNext))
                  (fun _ _ _ h => by cases h.1)
                rw [hsplitU]
                exact Entails.trans (by change _ ⊢ (ptsTo ptr .full bs ∗ ptsTo (ab 0) .full bsL ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * i)) 16 ∗ emp) ∗ _; sep_perm) hwp
            have h52_56 : BufReaches qsPfn ext.symAddr ab 0#64
                (fun out m' => out = .jump 56 [va, vb, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 (BitVec.ofNat 64 half),
                  .int .w64 (BitVec.ofNat 64 (16 * half)), .int .w64 (ab 0),
                  .int .w64 (BitVec.ofNat 64 (len - half)), .int .w64 (BitVec.ofNat 64 presorted),
                  .int .w64 (BitVec.ofNat 64 (16 * presorted)), .int .w64 (BitVec.ofNat 64 presorted)] [] ∧ m' = [])
                52 [va, vb, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 (BitVec.ofNat 64 half),
                  .int .w64 (BitVec.ofNat 64 (16 * half)),
                  .int .w64 (BitVec.ofNat 64 (len - half)), .int .w64 (BitVec.ofNat 64 presorted)] [] [] := by
              buf_enter; buf_pure; rw [bv64_shl4]; refine .done _ _ _ _ ⟨rfl, rfl⟩
            have hstep52 := wpPromotedBlock_of_bufReaches (A := A) (envCtx := ext) (cfg := { tlsBase := 0#64 }) (ab := ab)
              (onExit := fun o _ => onExit o) (hSysFrame := arm64WpSyscall_frame_l .erased _ _) (raw := BufRawSem.empty)
              quicksortU32Usize_l2 qsPlan qsPlan_ok post tailPost _
              (ptsTo ptr .full bs ∗ ptsTo (ab 0) .full bsL0 ∗
                ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * presorted)) (16 * (half - presorted)) ∗
                ptsTo (ab 0 + BitVec.ofNat 64 (16 * half)) .full bsR0 ∗
                ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half) + BitVec.ofNat 64 (16 * presorted)) (16 * (len - half - presorted)) ∗
                ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) ∗ F) h52_56
              (fun nb nvs nrs m' ⟨hJ, hm'⟩ => by
                cases hJ; subst hm'
                exact Entails.trans (by change emp ∗ _ ⊢ _; sep_perm)
                  (hloopL (half - presorted) presorted bsL0 (by omega) (Nat.le_refl _) (by omega) hbsL0 hpL0 hsL0))
              (fun _ _ _ h => by cases h.1)
            exact Entails.trans (by change _ ⊢ interpBufMem A.logic [] ∗ _; change _ ⊢ emp ∗ _; sep_perm) hstep52
      have h51 : ∀ (va vb : Val) (presorted : Nat) (bsL0 bsR0 : List (BitVec 8)),
          1 ≤ presorted → presorted ≤ half →
          bsL0.length = 16 * presorted → bsR0.length = 16 * presorted →
          List.Perm (decodeU32UsizeSlice bsL0) ((decodeU32UsizeSlice bs).take presorted) →
          List.Perm (decodeU32UsizeSlice bsR0) (((decodeU32UsizeSlice bs).drop half).take presorted) →
          (∀ a b, a ≤ b → b < presorted → u32UsizeLe (decodeU32UsizeAt bsL0 a) (decodeU32UsizeAt bsL0 b)) →
          (∀ a b, a ≤ b → b < presorted → u32UsizeLe (decodeU32UsizeAt bsR0 a) (decodeU32UsizeAt bsR0 b)) →
          ptsTo ptr .full bs ∗
          ptsTo (ab 0) .full bsL0 ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * presorted)) (16 * (half - presorted)) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (16 * half)) .full bsR0 ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half) + BitVec.ofNat 64 (16 * presorted)) (16 * (len - half - presorted)) ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) ∗ F ⊢
            wpPromotedBlock A ext { tlsBase := 0#64 } ab (fun o _ => onExit o) quicksortU32Usize_l2 qsPlan post tailPost
              51 [va, vb, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 (BitVec.ofNat 64 half),
                  .int .w64 (BitVec.ofNat 64 (16 * half)), .int .w64 (BitVec.ofNat 64 presorted)] [] :=
        fun va vb presorted bsL0 bsR0 h1 h2 h3 h4 h5 h6 h7 h8 => by
          funcm_enter <;> try exact arm64WpSyscall_frame_l .erased _ _
          funcm_steps
          exact h51_body va vb presorted bsL0 bsR0 h1 h2 h3 h4 h5 h6 h7 h8
      funcm_enter <;> try exact arm64WpSyscall_frame_l .erased _ _
      funcm_steps
      rw [bv64_shr1 (by omega : len < 2 ^ 64), bv64_shl4]
      by_cases h16 : 16 ≤ len
      · funcm_branch
        · exfalso; simp only [BitVec.ule_eq_decide, BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)] at *; omega
        · funcm_enter <;> try exact arm64WpSyscall_frame_l .erased _ _
          funcm_steps
          rw [bv64_shl4]
          have hsplitAb : ptsToUninit (ab 0) 784 ⊢
              ptsToUninit (ab 0) 128 ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 128) (16 * (half - 8)) ∗
              ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half)) 128 ∗
              ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half) + BitVec.ofNat 64 128) (16 * (len - half - 8)) ∗
              ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) 128 ∗
              ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len) + 128#64) 128 ∗
              ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len + 256)) (784 - 16 * len - 256) := by
            have h1 := AtomSep.ptsToUninit_split (ab 0) 128 (784 - 128) (by omega)
            have h2 := AtomSep.ptsToUninit_split (ab 0 + BitVec.ofNat 64 128) (16 * (half - 8)) (784 - 128 - 16 * (half - 8)) (by omega)
            have h3 := AtomSep.ptsToUninit_split (ab 0 + BitVec.ofNat 64 (16 * half)) 128 (784 - 16 * half - 128) (by omega)
            have h4 := AtomSep.ptsToUninit_split (ab 0 + BitVec.ofNat 64 (16 * half) + BitVec.ofNat 64 128) (16 * (len - half - 8)) (784 - 16 * len) (by omega)
            have h5 := AtomSep.ptsToUninit_split (ab 0 + BitVec.ofNat 64 (16 * len)) 128 (784 - 16 * len - 128) (by omega)
            have h6 := AtomSep.ptsToUninit_split (ab 0 + BitVec.ofNat 64 (16 * len) + 128#64) 128 (784 - 16 * len - 256) (by omega)
            rw [show 128 + (784 - 128) = 784 by omega] at h1
            rw [show 16 * (half - 8) + (784 - 128 - 16 * (half - 8)) = 784 - 128 by omega,
                ptr_add_add, show 128 + 16 * (half - 8) = 16 * half by omega,
                show 784 - 128 - 16 * (half - 8) = 784 - 16 * half by omega] at h2
            rw [show 128 + (784 - 16 * half - 128) = 784 - 16 * half by omega] at h3
            rw [show 16 * (len - half - 8) + (784 - 16 * len) = 784 - 16 * half - 128 by omega,
                show (ab 0 + BitVec.ofNat 64 (16 * half) + BitVec.ofNat 64 128) + BitVec.ofNat 64 (16 * (len - half - 8)) =
                  ab 0 + BitVec.ofNat 64 (16 * len) by rw [ptr_add_add, ptr_add_add]; congr 2; omega] at h4
            rw [show 128 + (784 - 16 * len - 128) = 784 - 16 * len by omega] at h5
            rw [show 128 + (784 - 16 * len - 256) = 784 - 16 * len - 128 by omega,
                show (ab 0 + BitVec.ofNat 64 (16 * len) + 128#64) + BitVec.ofNat 64 128 =
                  ab 0 + BitVec.ofNat 64 (16 * len + 256) by
                  rw [show (128#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl, ptr_add_add, ptr_add_add]] at h6
            rw [h1, h2, h3, h4, h5, h6]; sep_perm
          have hmergeTail : ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) 128 ∗
              ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len) + 128#64) 128 ∗
              ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len + 256)) (784 - 16 * len - 256) ⊢
              ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) := by
            have h5 := AtomSep.ptsToUninit_split (ab 0 + BitVec.ofNat 64 (16 * len)) 128 (784 - 16 * len - 128) (by omega)
            have h6 := AtomSep.ptsToUninit_split (ab 0 + BitVec.ofNat 64 (16 * len) + 128#64) 128 (784 - 16 * len - 256) (by omega)
            rw [show 128 + (784 - 16 * len - 128) = 784 - 16 * len by omega] at h5
            rw [show 128 + (784 - 16 * len - 256) = 784 - 16 * len - 128 by omega,
                show (ab 0 + BitVec.ofNat 64 (16 * len) + 128#64) + BitVec.ofNat 64 128 =
                  ab 0 + BitVec.ofNat 64 (16 * len + 256) by
                  rw [show (128#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl, ptr_add_add, ptr_add_add]] at h6
            rw [h5, h6]; sep_perm
          have hsp1 : ptsTo ptr .full bs = ptsTo ptr .full (bs.take 128) ∗ ptsTo (ptr + BitVec.ofNat 64 128) .full (bs.drop 128) :=
            ptsTo_split_at (by omega) (by omega)
          have h128a : (bs.take 128).length = 128 := by simp [hbs]; omega
          have hpull3 : ∀ {X Y Z W : SepProp} {p : Prop}, X ∗ (Y ∗ ((⌜p⌝ ∗ Z) ∗ W)) ⊢ ⌜p⌝ ∗ (X ∗ Y ∗ Z ∗ W) :=
            fun {_ _ _ _ _} => by sep_perm
          let F1 : SepProp :=
            ptsTo (ptr + BitVec.ofNat 64 128) .full (bs.drop 128) ∗
            ptsToUninit (ab 0 + BitVec.ofNat 64 128) (16 * (half - 8)) ∗
            ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half)) 128 ∗
            ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half) + BitVec.ofNat 64 128) (16 * (len - half - 8)) ∗
            ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len) + 128#64) 128 ∗
            ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len + 256)) (784 - 16 * len - 256) ∗ F
          refine wpFuncM_call_bupd_progN (F := F1)
            (hSort8 ptr (ab 0) (ab 0 + BitVec.ofNat 64 (16 * len)) (bs.take 128) h128a) ?_ fun rs => ?_
          · refine Entails.trans (by sep_perm : ptsTo ptr .full bs ∗ ab16Own ab ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F ⊢
                ab16Own ab ∗ (ptsTo ptr .full bs ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F))
              (Entails.trans (sepConj_mono (ab16Own_reclaim ab) (.refl _))
                (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
            have hre784 : ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 768 ⊢ ptsToUninit (ab 0) 784 := by
              rw [← hsplitAb16]; exact .refl _
            refine Entails.trans (by sep_perm : ptsToUninit (ab 0) 16 ∗ (ptsTo ptr .full bs ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F) ⊢
                (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 768) ∗ (ptsTo ptr .full bs ∗ F))
              (Entails.trans (sepConj_mono (Entails.trans hre784 hsplitAb) (.refl _)) ?_)
            rw [hsp1]
            refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left rfl (.refl _)) (.refl _))
            dsimp only [F1]; sep_perm
          change F1 ∗ (_ ∗ ((∃ₛ _, _) ∗ _)) ⊢ _
          rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right]; refine sepExists_elim fun bsL0 => ?_
          refine Entails.trans hpull3 (pure_sepConj_elim_left fun ⟨⟨r0, hrs⟩, hbsL0, hpL0, hpwL0⟩ => ?_); subst hrs
          have hre1 : ptsTo ptr .full (bs.take 128) ∗ ptsTo (ptr + BitVec.ofNat 64 128) .full (bs.drop 128) ⊢ ptsTo ptr .full bs := by
            rw [← hsp1]; exact .refl _
          refine Entails.trans (by dsimp only [F1]; sep_perm : F1 ∗ ptsTo ptr .full (bs.take 128) ∗ ptsTo (ab 0) .full bsL0 ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) 128 ⊢
              (ptsTo ptr .full (bs.take 128) ∗ ptsTo (ptr + BitVec.ofNat 64 128) .full (bs.drop 128)) ∗
              (ptsTo (ab 0) .full bsL0 ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 128) (16 * (half - 8)) ∗
               ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half)) 128 ∗
               ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half) + BitVec.ofNat 64 128) (16 * (len - half - 8)) ∗
               ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) 128 ∗
               ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len) + 128#64) 128 ∗
               ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len + 256)) (784 - 16 * len - 256) ∗ F))
            (Entails.trans (sepConj_mono hre1 (.refl _)) ?_)
          funcm_steps
          have hsp2 : ptsTo ptr .full bs =
              ptsTo ptr .full (bs.take (16 * half)) ∗
              ptsTo (ptr + BitVec.ofNat 64 (16 * half)) .full (readSlice bs (16 * half) 128) ∗
              ptsTo (ptr + BitVec.ofNat 64 (16 * half + 128)) .full (bs.drop (16 * half + 128)) := by
            rw [ptsTo_split_at (k := 16 * half) (by omega) (by omega),
                ptsTo_split_at (bs := bs.drop (16 * half)) (k := 128) (by simp; omega) (by simp; omega),
                ptr_add_add, List.drop_drop]; rfl
          have h128b : (readSlice bs (16 * half) 128).length = 128 := readSlice_length (by omega)
          rw [hsp2]
          let F2 : SepProp :=
            ptsTo ptr .full (bs.take (16 * half)) ∗
            ptsTo (ptr + BitVec.ofNat 64 (16 * half + 128)) .full (bs.drop (16 * half + 128)) ∗
            ptsTo (ab 0) .full bsL0 ∗
            ptsToUninit (ab 0 + BitVec.ofNat 64 128) (16 * (half - 8)) ∗
            ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half) + BitVec.ofNat 64 128) (16 * (len - half - 8)) ∗
            ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) 128 ∗
            ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len + 256)) (784 - 16 * len - 256) ∗ F
          refine Entails.trans (by
            refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left rfl (.refl _)) (.refl _))
            dsimp only [F2]; sep_perm)
            (wpFuncM_call_intro (A := A) (envCtx := ext) (cfg := { tlsBase := 0#64 }) (onExit := fun o _ => onExit o)
            (P := F2) _ (hSort8 (ptr + BitVec.ofNat 64 (16 * half)) (ab 0 + BitVec.ofNat 64 (16 * half)) (ab 0 + BitVec.ofNat 64 (16 * len) + 128#64) (readSlice bs (16 * half) 128) h128b) fun rs => ?_)
          change F2 ∗ (_ ∗ ((∃ₛ _, _) ∗ _)) ⊢ _
          rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right]; refine sepExists_elim fun bsR0 => ?_
          refine Entails.trans hpull3 (pure_sepConj_elim_left fun ⟨⟨r1, hrs⟩, hbsR0, hpR0, hpwR0⟩ => ?_); subst hrs
          have hre2 : ptsTo ptr .full (bs.take (16 * half)) ∗ ptsTo (ptr + BitVec.ofNat 64 (16 * half)) .full (readSlice bs (16 * half) 128) ∗
              ptsTo (ptr + BitVec.ofNat 64 (16 * half + 128)) .full (bs.drop (16 * half + 128)) ⊢ ptsTo ptr .full bs := by
            rw [← hsp2]; exact .refl _
          refine Entails.trans (by dsimp only [F2]; sep_perm : F2 ∗ ptsTo (ptr + BitVec.ofNat 64 (16 * half)) .full (readSlice bs (16 * half) 128) ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (16 * half)) .full bsR0 ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len) + 128#64) 128 ⊢
              (ptsTo ptr .full (bs.take (16 * half)) ∗ ptsTo (ptr + BitVec.ofNat 64 (16 * half)) .full (readSlice bs (16 * half) 128) ∗
               ptsTo (ptr + BitVec.ofNat 64 (16 * half + 128)) .full (bs.drop (16 * half + 128))) ∗
              ((ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) 128 ∗
                ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len) + 128#64) 128 ∗
                ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len + 256)) (784 - 16 * len - 256)) ∗
               (ptsTo (ab 0) .full bsL0 ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 128) (16 * (half - 8)) ∗
                ptsTo (ab 0 + BitVec.ofNat 64 (16 * half)) .full bsR0 ∗
                ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half) + BitVec.ofNat 64 128) (16 * (len - half - 8)) ∗ F)))
            (Entails.trans (sepConj_mono hre2 (sepConj_mono hmergeTail (.refl _))) ?_)
          funcm_steps
          refine wpFuncM_undef_intro fun vb _ => ?_
          funcm_steps
          have hdecL : decodeU32UsizeSlice (bs.take 128) = (decodeU32UsizeSlice bs).take 8 := by
            have := decodeU32UsizeSlice_take (bs := bs) (k := 8) (by omega)
            simpa using this
          have hdecR : decodeU32UsizeSlice (readSlice bs (16 * half) 128) = ((decodeU32UsizeSlice bs).drop half).take 8 := by
            simp only [readSlice]
            rw [show (128 : Nat) = 16 * 8 from rfl, decodeU32UsizeSlice_take (by simp; omega), decodeU32UsizeSlice_drop (by omega)]
          have hbsL0' : bsL0.length = 16 * 8 := hbsL0
          have hbsR0' : bsR0.length = 16 * 8 := hbsR0
          have hsL8 : ∀ a b, a ≤ b → b < 8 → u32UsizeLe (decodeU32UsizeAt bsL0 a) (decodeU32UsizeAt bsL0 b) := fun a b hab hb => by
            by_cases he : a = b
            · subst he; exact u32UsizeLe_refl _
            · have := List.pairwise_iff_getElem.mp hpwL0 a b (by simp [decodeU32UsizeSlice_length hbsL0']; omega) (by simp [decodeU32UsizeSlice_length hbsL0']; omega) (by omega)
              rw [decodeU32UsizeSlice_getElem hbsL0' (by omega), decodeU32UsizeSlice_getElem hbsL0' (by omega)] at this
              exact this
          have hsR8 : ∀ a b, a ≤ b → b < 8 → u32UsizeLe (decodeU32UsizeAt bsR0 a) (decodeU32UsizeAt bsR0 b) := fun a b hab hb => by
            by_cases he : a = b
            · subst he; exact u32UsizeLe_refl _
            · have := List.pairwise_iff_getElem.mp hpwR0 a b (by simp [decodeU32UsizeSlice_length hbsR0']; omega) (by simp [decodeU32UsizeSlice_length hbsR0']; omega) (by omega)
              rw [decodeU32UsizeSlice_getElem hbsR0' (by omega), decodeU32UsizeSlice_getElem hbsR0' (by omega)] at this
              exact this
          refine Entails.trans (by sep_perm) (h51_body r1 vb 8 bsL0 bsR0 (by omega) (by omega) hbsL0 hbsR0 (hdecL ▸ hpL0) (hdecR ▸ hpR0) hsL8 hsR8)
      · funcm_branch
        · funcm_enter <;> try exact arm64WpSyscall_frame_l .erased _ _
          funcm_steps
          by_cases h8 : 8 ≤ len
          · funcm_branch
            · exfalso; simp only [BitVec.ule_eq_decide, BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)] at *; omega
            · funcm_enter <;> try exact arm64WpSyscall_frame_l .erased _ _
              funcm_steps
              have hsplitAb : ptsToUninit (ab 0) 784 ⊢
                  ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 64) (16 * (half - 4)) ∗
                  ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half)) 64 ∗
                  ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half) + BitVec.ofNat 64 64) (16 * (len - half - 4)) ∗
                  ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) := by
                have h1 := AtomSep.ptsToUninit_split (ab 0) 64 (784 - 64) (by omega)
                have h2 := AtomSep.ptsToUninit_split (ab 0 + BitVec.ofNat 64 64) (16 * (half - 4)) (784 - 64 - 16 * (half - 4)) (by omega)
                have h3 := AtomSep.ptsToUninit_split (ab 0 + BitVec.ofNat 64 (16 * half)) 64 (784 - 16 * half - 64) (by omega)
                have h4 := AtomSep.ptsToUninit_split (ab 0 + BitVec.ofNat 64 (16 * half) + BitVec.ofNat 64 64) (16 * (len - half - 4)) (784 - 16 * len) (by omega)
                rw [show 64 + (784 - 64) = 784 by omega] at h1
                rw [show 16 * (half - 4) + (784 - 64 - 16 * (half - 4)) = 784 - 64 by omega,
                    ptr_add_add, show 64 + 16 * (half - 4) = 16 * half by omega,
                    show 784 - 64 - 16 * (half - 4) = 784 - 16 * half by omega] at h2
                rw [show 64 + (784 - 16 * half - 64) = 784 - 16 * half by omega] at h3
                rw [show 16 * (len - half - 4) + (784 - 16 * len) = 784 - 16 * half - 64 by omega,
                    show (ab 0 + BitVec.ofNat 64 (16 * half) + BitVec.ofNat 64 64) + BitVec.ofNat 64 (16 * (len - half - 4)) =
                      ab 0 + BitVec.ofNat 64 (16 * len) by rw [ptr_add_add, ptr_add_add]; congr 2; omega] at h4
                rw [h1, h2, h3, h4]; sep_perm
              have hsp1 : ptsTo ptr .full bs = ptsTo ptr .full (bs.take 64) ∗ ptsTo (ptr + BitVec.ofNat 64 64) .full (bs.drop 64) :=
                ptsTo_split_at (by omega) (by omega)
              have h64a : (bs.take 64).length = 64 := by simp [hbs]; omega
              have hpull2 : ∀ {X Y Z : SepProp} {p : Prop}, X ∗ (Y ∗ (⌜p⌝ ∗ Z)) ⊢ ⌜p⌝ ∗ (X ∗ Y ∗ Z) :=
                fun {_ _ _ _} => by sep_perm
              let F1 : SepProp :=
                ptsTo (ptr + BitVec.ofNat 64 64) .full (bs.drop 64) ∗
                ptsToUninit (ab 0 + BitVec.ofNat 64 64) (16 * (half - 4)) ∗
                ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half)) 64 ∗
                ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half) + BitVec.ofNat 64 64) (16 * (len - half - 4)) ∗
                ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) ∗ F
              refine wpFuncM_call_bupd_progN (F := F1)
                (hSort4 ptr (ab 0) (bs.take 64) h64a) ?_ fun rs => ?_
              · refine Entails.trans (by sep_perm : ptsTo ptr .full bs ∗ ab16Own ab ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F ⊢
                    ab16Own ab ∗ (ptsTo ptr .full bs ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F))
                  (Entails.trans (sepConj_mono (ab16Own_reclaim ab) (.refl _))
                    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
                have hre784 : ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 768 ⊢ ptsToUninit (ab 0) 784 := by
                  rw [← hsplitAb16]; exact .refl _
                refine Entails.trans (by sep_perm : ptsToUninit (ab 0) 16 ∗ (ptsTo ptr .full bs ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F) ⊢
                    (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 768) ∗ (ptsTo ptr .full bs ∗ F))
                  (Entails.trans (sepConj_mono (Entails.trans hre784 hsplitAb) (.refl _)) ?_)
                rw [hsp1]
                refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left rfl (.refl _)) (.refl _))
                dsimp only [F1]; sep_perm
              change F1 ∗ (_ ∗ (∃ₛ _, _)) ⊢ _
              rw [sepExists_sepConj_right, sepExists_sepConj_right]; refine sepExists_elim fun bsL0 => ?_
              refine Entails.trans hpull2 (pure_sepConj_elim_left fun ⟨⟨r0, hrs⟩, hbsL0, hpL0, hpwL0⟩ => ?_); subst hrs
              have hre1 : ptsTo ptr .full (bs.take 64) ∗ ptsTo (ptr + BitVec.ofNat 64 64) .full (bs.drop 64) ⊢ ptsTo ptr .full bs := by
                rw [← hsp1]; exact .refl _
              refine Entails.trans (by dsimp only [F1]; sep_perm : F1 ∗ ptsTo ptr .full (bs.take 64) ∗ ptsTo (ab 0) .full bsL0 ⊢
                  (ptsTo ptr .full (bs.take 64) ∗ ptsTo (ptr + BitVec.ofNat 64 64) .full (bs.drop 64)) ∗
                  (ptsTo (ab 0) .full bsL0 ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 64) (16 * (half - 4)) ∗
                   ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half)) 64 ∗
                   ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half) + BitVec.ofNat 64 64) (16 * (len - half - 4)) ∗
                   ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) ∗ F))
                (Entails.trans (sepConj_mono hre1 (.refl _)) ?_)
              funcm_steps
              have hsp2 : ptsTo ptr .full bs =
                  ptsTo ptr .full (bs.take (16 * half)) ∗
                  ptsTo (ptr + BitVec.ofNat 64 (16 * half)) .full (readSlice bs (16 * half) 64) ∗
                  ptsTo (ptr + BitVec.ofNat 64 (16 * half + 64)) .full (bs.drop (16 * half + 64)) := by
                rw [ptsTo_split_at (k := 16 * half) (by omega) (by omega),
                    ptsTo_split_at (bs := bs.drop (16 * half)) (k := 64) (by simp; omega) (by simp; omega),
                    ptr_add_add, List.drop_drop]; rfl
              have h64b : (readSlice bs (16 * half) 64).length = 64 := readSlice_length (by omega)
              rw [hsp2]
              let F2 : SepProp :=
                ptsTo ptr .full (bs.take (16 * half)) ∗
                ptsTo (ptr + BitVec.ofNat 64 (16 * half + 64)) .full (bs.drop (16 * half + 64)) ∗
                ptsTo (ab 0) .full bsL0 ∗
                ptsToUninit (ab 0 + BitVec.ofNat 64 64) (16 * (half - 4)) ∗
                ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half) + BitVec.ofNat 64 64) (16 * (len - half - 4)) ∗
                ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) ∗ F
              refine Entails.trans (by
                refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left rfl (.refl _)) (.refl _))
                dsimp only [F2]; sep_perm)
                (wpFuncM_call_intro (A := A) (envCtx := ext) (cfg := { tlsBase := 0#64 }) (onExit := fun o _ => onExit o)
                (P := F2) _ (hSort4 (ptr + BitVec.ofNat 64 (16 * half)) (ab 0 + BitVec.ofNat 64 (16 * half)) (readSlice bs (16 * half) 64) h64b) fun rs => ?_)
              change F2 ∗ (_ ∗ (∃ₛ _, _)) ⊢ _
              rw [sepExists_sepConj_right, sepExists_sepConj_right]; refine sepExists_elim fun bsR0 => ?_
              refine Entails.trans hpull2 (pure_sepConj_elim_left fun ⟨⟨r1, hrs⟩, hbsR0, hpR0, hpwR0⟩ => ?_); subst hrs
              have hre2 : ptsTo ptr .full (bs.take (16 * half)) ∗ ptsTo (ptr + BitVec.ofNat 64 (16 * half)) .full (readSlice bs (16 * half) 64) ∗
                  ptsTo (ptr + BitVec.ofNat 64 (16 * half + 64)) .full (bs.drop (16 * half + 64)) ⊢ ptsTo ptr .full bs := by
                rw [← hsp2]; exact .refl _
              refine Entails.trans (by dsimp only [F2]; sep_perm : F2 ∗ ptsTo (ptr + BitVec.ofNat 64 (16 * half)) .full (readSlice bs (16 * half) 64) ∗
                  ptsTo (ab 0 + BitVec.ofNat 64 (16 * half)) .full bsR0 ⊢
                  (ptsTo ptr .full (bs.take (16 * half)) ∗ ptsTo (ptr + BitVec.ofNat 64 (16 * half)) .full (readSlice bs (16 * half) 64) ∗
                   ptsTo (ptr + BitVec.ofNat 64 (16 * half + 64)) .full (bs.drop (16 * half + 64))) ∗
                  (ptsTo (ab 0) .full bsL0 ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 64) (16 * (half - 4)) ∗
                   ptsTo (ab 0 + BitVec.ofNat 64 (16 * half)) .full bsR0 ∗
                   ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half) + BitVec.ofNat 64 64) (16 * (len - half - 4)) ∗
                   ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) ∗ F))
                (Entails.trans (sepConj_mono hre2 (.refl _)) ?_)
              funcm_steps
              refine wpFuncM_undef_intro fun vb _ => ?_
              funcm_steps
              have hdecL : decodeU32UsizeSlice (bs.take 64) = (decodeU32UsizeSlice bs).take 4 := by
                have := decodeU32UsizeSlice_take (bs := bs) (k := 4) (by omega); simpa using this
              have hdecR : decodeU32UsizeSlice (readSlice bs (16 * half) 64) = ((decodeU32UsizeSlice bs).drop half).take 4 := by
                simp only [readSlice]; rw [show (64 : Nat) = 16 * 4 from rfl, decodeU32UsizeSlice_take (by simp; omega), decodeU32UsizeSlice_drop (by omega)]
              have hbsL0' : bsL0.length = 16 * 4 := hbsL0
              have hbsR0' : bsR0.length = 16 * 4 := hbsR0
              have hsL4 : ∀ a b, a ≤ b → b < 4 → u32UsizeLe (decodeU32UsizeAt bsL0 a) (decodeU32UsizeAt bsL0 b) := fun a b hab hb => by
                by_cases he : a = b
                · subst he; exact u32UsizeLe_refl _
                · have := List.pairwise_iff_getElem.mp hpwL0 a b (by simp [decodeU32UsizeSlice_length hbsL0']; omega) (by simp [decodeU32UsizeSlice_length hbsL0']; omega) (by omega)
                  rw [decodeU32UsizeSlice_getElem hbsL0' (by omega), decodeU32UsizeSlice_getElem hbsL0' (by omega)] at this
                  exact this
              have hsR4 : ∀ a b, a ≤ b → b < 4 → u32UsizeLe (decodeU32UsizeAt bsR0 a) (decodeU32UsizeAt bsR0 b) := fun a b hab hb => by
                by_cases he : a = b
                · subst he; exact u32UsizeLe_refl _
                · have := List.pairwise_iff_getElem.mp hpwR0 a b (by simp [decodeU32UsizeSlice_length hbsR0']; omega) (by simp [decodeU32UsizeSlice_length hbsR0']; omega) (by omega)
                  rw [decodeU32UsizeSlice_getElem hbsR0' (by omega), decodeU32UsizeSlice_getElem hbsR0' (by omega)] at this
                  exact this
              refine Entails.trans (by sep_perm) (h51_body r1 vb 4 bsL0 bsR0 (by omega) (by omega) hbsL0 hbsR0 (hdecL ▸ hpL0) (hdecR ▸ hpR0) hsL4 hsR4)
          · funcm_branch
            · have hsplit768 : ptsToUninit (ab 0 + 16#64) 768 ⊢
                  ptsToUninit (ab 0 + BitVec.ofNat 64 16) (16 * (half - 1)) ∗
                  ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half)) 16 ∗
                  ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half) + BitVec.ofNat 64 16) (16 * (len - half - 1)) ∗
                  ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) := by
                have h2 := AtomSep.ptsToUninit_split (ab 0 + BitVec.ofNat 64 16) (16 * (half - 1)) (768 - 16 * (half - 1)) (by omega)
                have h3 := AtomSep.ptsToUninit_split (ab 0 + BitVec.ofNat 64 (16 * half)) 16 (784 - 16 * half - 16) (by omega)
                have h4 := AtomSep.ptsToUninit_split (ab 0 + BitVec.ofNat 64 (16 * half) + BitVec.ofNat 64 16) (16 * (len - half - 1)) (784 - 16 * len) (by omega)
                rw [show 16 * (half - 1) + (768 - 16 * (half - 1)) = 768 by omega,
                    ptr_add_add, show 16 + 16 * (half - 1) = 16 * half by omega,
                    show 768 - 16 * (half - 1) = 784 - 16 * half by omega] at h2
                rw [show 16 + (784 - 16 * half - 16) = 784 - 16 * half by omega] at h3
                rw [show 16 * (len - half - 1) + (784 - 16 * len) = 784 - 16 * half - 16 by omega,
                    show (ab 0 + BitVec.ofNat 64 (16 * half) + BitVec.ofNat 64 16) + BitVec.ofNat 64 (16 * (len - half - 1)) =
                      ab 0 + BitVec.ofNat 64 (16 * len) by rw [ptr_add_add, ptr_add_add]; congr 2; omega] at h4
                rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, h2, h3, h4]; sep_perm
              have hblk50_cell : ∀ (abCell : BufCell),
                  (abCell = .uninit (ab 0) 16 ∨ ∃ scr : List (BitVec 8), scr.length = 16 ∧ abCell = .init (ab 0) .full scr) →
                  BufReaches qsPfn ext.symAddr ab 0#64
                  (fun out m' =>
                    out = .jump 51 [v0, v1, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
                      .int .w64 (BitVec.ofNat 64 half), .int .w64 (BitVec.ofNat 64 (16 * half)), .int .w64 1#64] [] ∧
                    m' = [.init ptr .full bs, .init (ab 0) .full (readSlice bs 0 16),
                          .init (ab 0 + BitVec.ofNat 64 (16 * half)) .full (readSlice bs (16 * half) 16)])
                  50 [v0, v1, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 (ab 0),
                      .int .w64 (BitVec.ofNat 64 half), .int .w64 (BitVec.ofNat 64 (16 * half))] []
                  [.init ptr .full bs, abCell, .uninit (ab 0 + BitVec.ofNat 64 (16 * half)) 16] := by
                intro abCell habCell
                buf_enter
                buf_load 0; · exact buf_read_init_w128_0 ptr .full bs (by omega) (by omega)
                buf_pure
                buf_load 0; · exact BufCell.read_init_w128 ptr .full bs (16 * half) (by omega) (by omega)
                buf_pure
                buf_store 1; · exact buf_write_ab16_w128 (ab 0) abCell _ habCell
                buf_pure
                buf_store 2; · exact BufCell.write_uninit_zero_eq (ab 0 + BitVec.ofNat 64 (16 * half)) .w128 _
                buf_pure; refine .done _ _ _ _ ?_
                rw [val_encodeLE_w128, val_encodeLE_w128, leBytes128_word128OfBytesLE_eq_readSlice (by omega),
                    leBytes128_word128OfBytesLE_eq_readSlice (by omega)]
                exact ⟨rfl, rfl⟩
              have hcont50 : ∀ nb nvs nrs m',
                  (StepOutcome.jump nb nvs nrs = .jump 51 [v0, v1, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
                    .int .w64 (BitVec.ofNat 64 half), .int .w64 (BitVec.ofNat 64 (16 * half)), .int .w64 1#64] [] ∧
                   m' = [.init ptr .full bs, .init (ab 0) .full (readSlice bs 0 16),
                         .init (ab 0 + BitVec.ofNat 64 (16 * half)) .full (readSlice bs (16 * half) 16)]) →
                  interpBufMem A.logic m' ∗
                    (ptsToUninit (ab 0 + BitVec.ofNat 64 16) (16 * (half - 1)) ∗
                     ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half) + BitVec.ofNat 64 16) (16 * (len - half - 1)) ∗
                     ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * len)) (784 - 16 * len) ∗ F) ⊢
                    wpPromotedBlock A ext { tlsBase := 0#64 } ab (fun o _ => onExit o) quicksortU32Usize_l2 qsPlan post tailPost nb nvs nrs := by
                intro nb nvs nrs m' ⟨hJ, hm'⟩
                cases hJ; subst hm'
                have h16a : (readSlice bs 0 16).length = 16 := readSlice_length (by omega)
                have h16b : (readSlice bs (16 * half) 16).length = 16 := readSlice_length (by omega)
                have hpL1 : List.Perm (decodeU32UsizeSlice (readSlice bs 0 16)) ((decodeU32UsizeSlice bs).take 1) := by
                  rw [readSlice, List.drop_zero, show (16 : Nat) = 16 * 1 from rfl, decodeU32UsizeSlice_take (by omega)]
                have hpR1 : List.Perm (decodeU32UsizeSlice (readSlice bs (16 * half) 16)) (((decodeU32UsizeSlice bs).drop half).take 1) := by
                  rw [readSlice, show (16 : Nat) = 16 * 1 from rfl, decodeU32UsizeSlice_take (by simp; omega), decodeU32UsizeSlice_drop (by omega)]
                refine Entails.trans (by change (ptsTo ptr .full bs ∗ ptsTo (ab 0) .full (readSlice bs 0 16) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (16 * half)) .full (readSlice bs (16 * half) 16) ∗ emp) ∗ _ ⊢ _; sep_perm)
                  (h51 v0 v1 1 (readSlice bs 0 16) (readSlice bs (16 * half) 16) (by omega) (by omega) h16a h16b hpL1 hpR1
                    (fun a b hab hb => by have hab' : a = b := (by omega); subst hab'; exact u32UsizeLe_refl _)
                    (fun a b hab hb => by have hab' : a = b := (by omega); subst hab'; exact u32UsizeLe_refl _))
              refine Entails.trans (sepConj_mono (.refl _) (sepConj_mono (.refl _) (sepConj_mono hsplit768 (.refl _)))) ?_
              refine Entails.trans (by sep_perm : ptsTo ptr .full bs ∗ ab16Own ab ∗ _ ⊢ ab16Own ab ∗ _) ?_
              refine Entails.trans (sepConj_mono (.refl _) (.refl _)) ?_
              rw [ab16Own, sepOr_sepConj_left]
              refine sepOr_elim ?_ ?_
              · have hwp := wpPromotedBlock_of_bufReaches (A := A) (envCtx := ext) (cfg := { tlsBase := 0#64 }) (ab := ab)
                  (onExit := fun o _ => onExit o) (hSysFrame := arm64WpSyscall_frame_l .erased _ _) (raw := BufRawSem.empty)
                  quicksortU32Usize_l2 qsPlan qsPlan_ok post tailPost _ _ (hblk50_cell _ (Or.inl rfl))
                  hcont50 (fun _ _ _ h => by cases h.1)
                exact Entails.trans (by change _ ⊢ (ptsTo ptr .full bs ∗ ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half)) 16 ∗ emp) ∗ _; sep_perm) hwp
              · rw [sepExists_sepConj_left]; refine sepExists_elim fun scr => ?_
                rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hscr => ?_
                have hwp := wpPromotedBlock_of_bufReaches (A := A) (envCtx := ext) (cfg := { tlsBase := 0#64 }) (ab := ab)
                  (onExit := fun o _ => onExit o) (hSysFrame := arm64WpSyscall_frame_l .erased _ _) (raw := BufRawSem.empty)
                  quicksortU32Usize_l2 qsPlan qsPlan_ok post tailPost _ _ (hblk50_cell _ (Or.inr ⟨scr, hscr, rfl⟩))
                  hcont50 (fun _ _ _ h => by cases h.1)
                exact Entails.trans (by change _ ⊢ (ptsTo ptr .full bs ∗ ptsTo (ab 0) .full scr ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (16 * half)) 16 ∗ emp) ∗ _; sep_perm) hwp
            · exfalso; simp only [BitVec.ule_eq_decide, BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)] at *; omega
        · exfalso; simp only [BitVec.ule_eq_decide, BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)] at *; omega

end VerifiedLibraries.RustStd.Sort.QuicksortU32Usize
