/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineFixedLitOps  -- proof-setup: allow-public-import

/-! # Inline 512-bit literal entries (`bv512Lit`, lane L1e) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineBv512Lit

open _root_.MainSecurity (BitCodec wordsFor packBits packBitsAux bitsToNat)
open _root_.ReductionDsl (AtomicPureOp atomicSig atomicPureOps bits)
open CodeSizeCompile (genW_un)
open InlineOps (InlineOp InlineTbl)
open InlineTblBnd (TblBnd)
open MacroWord.Ser (sEnc)
open InlineLitOps (LitSpec litOp litOp_OK litOp_OKT litWords litWords_length litW litW_cons
  finW_lit bits_le_of_lt_pow)
open InlineWordOps2 (encode_bitVec_length)
open Touched.Basic (InlineTbl.OKT)

private theorem litW_packBitsAux_tight {W : Nat} (hW : 0 < W) :
    ∀ (fuel : Nat) (bs : List Bool), litW (packBitsAux W fuel bs) ≤ 2 * bs.length + 2 * fuel
  | 0, _ | _ + 1, [] => by simp [packBitsAux, litW]
  | fuel + 1, b :: bs => by
    change litW (bitsToNat ((b :: bs).take W) :: packBitsAux W fuel ((b :: bs).drop W)) ≤ _
    have := litW_packBitsAux_tight hW fuel ((b :: bs).drop W)
    have := bits_le_of_lt_pow (MainSecurity.BitCodecProofs.bitsToNat_lt_two_pow ((b :: bs).take W))
      (by simp; omega)
    have : ((b :: bs).take W).length + ((b :: bs).drop W).length = (b :: bs).length := by
      simp only [List.length_take, List.length_drop]; omega
    rw [litW_cons]; omega

theorem wordsFor_512_le {w : Nat} (hw : 64 ≤ w) : wordsFor w 512 ≤ 8 := by
  unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]
  rw [show 512 + w - 1 = 511 + w by omega, Nat.add_div_right 511 (by omega)]
  have := Nat.div_le_div_left (a := 511) hw (by norm_num : 0 < 64); omega

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]
local notation "sE" => @sEnc (atomicSig ℓ Pt) _

@[expose] def atomicBv512LitTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .bv512Lit v => if 512 < 2 ^ w then
      some (litOp (O := atomicPureOps ℓ Pt) w (sE .bv512 v) (.bv512Lit v)) else none
  | _ => none

private theorem atomicBv512LitTbl_cases (w : Nat) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicBv512LitTbl ℓ Pt w o = some io) :
    ∃ bs : List Bool, bs.length = 512 ∧ (atomicPureOps ℓ Pt).cost o = 3 ∧
      io = litOp (O := atomicPureOps ℓ Pt) w bs o ∧ LitSpec (O := atomicPureOps ℓ Pt) w sE o bs := by
  cases o with
  | bv512Lit v =>
    dsimp only [atomicBv512LitTbl] at h; split at h <;> cases h; rename_i hc
    have hl : (sE .bv512 v).length = 512 := encode_bitVec_length v
    exact ⟨_, hl, rfl, rfl, ⟨hl ▸ hc, fun _ _ _ _ _ hp0 hbl => ⟨hp0, hl ▸ hc, hbl⟩⟩⟩
  | _ => cases h

theorem atomicBv512LitTbl_OK (w B : Nat) (hw : 64 ≤ w) : (atomicBv512LitTbl ℓ Pt w).OK w sE B :=
  fun o io h => let ⟨_, _, _, hio, sp⟩ := atomicBv512LitTbl_cases ℓ Pt w o io h
    hio ▸ litOp_OK w B (by omega) sp

theorem atomicBv512LitTbl_OKT_pos (w B : Nat) (hw : 0 < w) :
    InlineTbl.OKT w sE B (atomicBv512LitTbl ℓ Pt w) :=
  fun o io h => let ⟨_, _, _, hio, sp⟩ := atomicBv512LitTbl_cases ℓ Pt w o io h; hio ▸ litOp_OKT w B hw sp

theorem atomicBv512LitTbl_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w sE B (atomicBv512LitTbl ℓ Pt w) :=
  atomicBv512LitTbl_OKT_pos ℓ Pt w B (by omega)

theorem atomicBv512LitTbl_covers_bv512Lit (w : Nat) (hw : 64 ≤ w) (v : BitVec 512) :
    (atomicBv512LitTbl ℓ Pt w).Covers (.bv512Lit v) := by
  have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hw; have : (512 : Nat) < 2 ^ 64 := by norm_num
  show (if _ then some _ else none) ≠ none; rw [ite_eq_left (by omega)]; exact Option.some_ne_none _

private theorem atomicBv512LitTbl_bnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicBv512LitTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 42 N (fun _ => 1100) :=
  TblBnd.of_entry fun o io h => by
    obtain ⟨bs, hl, hc, rfl, -⟩ := atomicBv512LitTbl_cases ℓ Pt w o io h
    have hwf : wordsFor w bs.length ≤ 8 := hl ▸ wordsFor_512_le hw
    have hll := litWords_length (w := w) (by omega) bs
    have hlw := litW_packBitsAux_tight (W := w) (by omega) (wordsFor w bs.length) bs
    have hbt : bits bs.length ≤ 10 := hl ▸ bits_le_of_lt_pow (by norm_num) (by norm_num)
    have heq : litW (litWords w bs) =
        2 * bits bs.length + 2 + litW (packBitsAux w (wordsFor w bs.length) bs) := by
      simp [litWords, packBits]
    refine ⟨fun _ => by show 4 * (litWords w bs).length + 6 ≤ _; omega,
      fun ra => by show max 2 (ra + 1) ≤ _; omega,
      fun la => by show la + (4 * (litWords w bs).length + 6) ≤ _; omega,
      fun _ _ _ _ hA => by rw [Nat.add_comm]; exact genW_un hA (finW_lit hN (litWords w bs)) (by omega)⟩

theorem atomicBv512LitTbl_bnd1540 (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicBv512LitTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 42 N (fun _ => 1540) :=
  (atomicBv512LitTbl_bnd ℓ Pt w hw hN s).mono (fun _ _ => le_rfl) le_rfl le_rfl (fun _ => by decide)

theorem atomicBv512LitTbl_bnd_cost (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicBv512LitTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 42 N
      (fun o => 770 * (atomicPureOps ℓ Pt).cost o) :=
  let b := atomicBv512LitTbl_bnd ℓ Pt w hw hN s
  ⟨b.x_le, b.req_le, b.len_le, fun o io h ga la ra La hA =>
    let ⟨_, _, hc, _, _⟩ := atomicBv512LitTbl_cases ℓ Pt w o io h
    CodeSizeDepth.genW_mono_L (b.genW o io h ga la ra La hA) (by rw [hc]; omega)⟩

end Computational.Proofs.WordRAM.Compile.InlineBv512Lit
