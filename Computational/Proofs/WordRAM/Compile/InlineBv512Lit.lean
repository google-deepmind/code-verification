/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineFixedLitOps  -- proof-setup: allow-public-import

/-!
# Inline 512-bit literal entries (`bv512Lit`, lane L1e)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineBv512Lit

open _root_.MainSecurity (BitCodec Fits wordsFor packBits packBitsAux bitsToNat)
open _root_.ReductionDsl (Ty AtomicPureOp AtomicSort atomicSig atomicPureOps bits)
open Computational.Proofs.WordRAM.Compile.Interface (Repr)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW genW_un)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (LitSpec litOp litOp_OK litWords
  litWords_length litW litW_cons finW_lit bits_le_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (encode_bitVec_length)

theorem litW_packBitsAux_tight {W : Nat} (hW : 0 < W) :
    ∀ (fuel : Nat) (bs : List Bool), litW (packBitsAux W fuel bs) ≤ 2 * bs.length + 2 * fuel
  | 0, _ | _ + 1, [] => by simp [packBitsAux]
  | fuel + 1, b :: bs => by
      change litW (bitsToNat ((b :: bs).take W) :: packBitsAux W fuel ((b :: bs).drop W)) ≤ _
      have := litW_packBitsAux_tight hW fuel ((b :: bs).drop W)
      have := bits_le_of_lt_pow (Computational.Proofs.MainSecurity.BitCodecProofs.bitsToNat_lt_two_pow ((b :: bs).take W)) (by simp; omega)
      have : ((b :: bs).take W).length + ((b :: bs).drop W).length = (b :: bs).length := by simp only [List.length_take, List.length_drop]; omega
      rw [litW_cons]; omega

theorem wordsFor_512_le {w : Nat} (hw : 64 ≤ w) : wordsFor w 512 ≤ 8 := by
  unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]
  rw [show 512 + w - 1 = 511 + w by omega, Nat.add_div_right 511 (by omega)]
  have := Nat.div_le_div_left (a := 511) hw (by norm_num : 0 < 64); omega

theorem pow_bound512 {w : Nat} (hw : 64 ≤ w) : 512 < 2 ^ w := by
  have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hw
  have : (512 : Nat) < 2 ^ 64 := by norm_num
  omega

theorem litW_bv512_le {w : Nat} (hw : 64 ≤ w) {bs : List Bool} (hl : bs.length = 512) :
    litW (litWords w bs) ≤ 1062 := by
  have := litW_packBitsAux_tight (W := w) (by omega) (wordsFor w bs.length) bs
  have : wordsFor w bs.length ≤ 8 := hl ▸ wordsFor_512_le hw
  have : bits bs.length ≤ 10 := hl ▸ bits_le_of_lt_pow (by norm_num) (by norm_num)
  rw [show litW (litWords w bs) = 2 * bits bs.length + 2 + litW (packBitsAux w (wordsFor w bs.length) bs) by simp [litWords, packBits]]
  omega

section Table

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

theorem sEnc_bv512_length (v : BitVec 512) : (@sEnc (atomicSig ℓ Pt) _ .bv512 v).length = 512 := encode_bitVec_length v

theorem litSpec_bv512Lit (w : Nat) (v : BitVec 512) (hf : 512 < 2 ^ w) :
    LitSpec (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (.bv512Lit v) (@sEnc (atomicSig ℓ Pt) _ .bv512 v) := by
  have hfits : Fits w (@sEnc (atomicSig ℓ Pt) _ .bv512 v).length := (sEnc_bv512_length ℓ Pt v) ▸ hf
  exact ⟨hfits, fun _ _ _ _ _ hp0 hbl => ⟨hp0, hfits, hbl⟩⟩

@[expose] def atomicBv512LitTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .bv512Lit v => if 512 < 2 ^ w then some (litOp (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _ .bv512 v) (.bv512Lit v)) else none
  | _ => none

theorem atomicBv512LitTbl_cases (w : Nat) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicBv512LitTbl ℓ Pt w o = some io) :
    ∃ bs : List Bool, bs.length = 512 ∧ (atomicPureOps ℓ Pt).cost o = 3 ∧
      io = litOp (O := atomicPureOps ℓ Pt) w bs o ∧
      LitSpec (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) o bs := by
  cases o <;> simp only [atomicBv512LitTbl, reduceCtorEq] at h
  split at h <;> cases h
  exact ⟨_, sEnc_bv512_length ℓ Pt _, rfl, rfl, litSpec_bv512Lit ℓ Pt w _ ‹_›⟩

theorem atomicBv512LitTbl_OK_pos (w B : Nat) (hw : 0 < w) :
    (atomicBv512LitTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B := fun o io h =>
  let ⟨_, _, _, hio, sp⟩ := atomicBv512LitTbl_cases ℓ Pt w o io h; hio ▸ litOp_OK w B hw sp

theorem atomicBv512LitTbl_OK (w B : Nat) (hw : 64 ≤ w) :
    (atomicBv512LitTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B := atomicBv512LitTbl_OK_pos ℓ Pt w B (by omega)

theorem atomicBv512LitTbl_covers_bv512Lit (w : Nat) (hw : 64 ≤ w) (v : BitVec 512) :
    (atomicBv512LitTbl ℓ Pt w).Covers (.bv512Lit v) := by simp [InlineTbl.Covers, atomicBv512LitTbl, pow_bound512 hw]

theorem atomicBv512LitTbl_x_le (w : Nat) (hw : 64 ≤ w) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicBv512LitTbl ℓ Pt w o = some io)
    (v : ((atomicPureOps ℓ Pt).dom o).denote) (s : Nat) :
    io.x v ≤ 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s := by
  obtain ⟨bs, hl, hc, rfl, -⟩ := atomicBv512LitTbl_cases ℓ Pt w o io h
  show 4 * (litWords w bs).length + 6 ≤ _; rw [litWords_length (by omega), hl, hc]
  have := wordsFor_512_le hw; omega

theorem atomicBv512LitTbl_req_le (w : Nat) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicBv512LitTbl ℓ Pt w o = some io) (ra : Nat) :
    io.req ra ≤ ra + 7 := by
  obtain ⟨_, -, -, rfl, -⟩ := atomicBv512LitTbl_cases ℓ Pt w o io h; show max 2 (ra + 1) ≤ _; omega

theorem atomicBv512LitTbl_len_le (w : Nat) (hw : 64 ≤ w) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicBv512LitTbl ℓ Pt w o = some io) (la : Nat) :
    io.len la ≤ la + 42 := by
  obtain ⟨bs, hl, -, rfl, -⟩ := atomicBv512LitTbl_cases ℓ Pt w o io h
  show la + (4 * (litWords w bs).length + 6) ≤ _; rw [litWords_length (by omega), hl]
  have := wordsFor_512_le hw; omega

theorem atomicBv512LitTbl_genW (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicBv512LitTbl ℓ Pt w o = some io)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (io.code ga la) (io.len la) (io.req ra) (1100 + La) := by
  obtain ⟨bs, hl, -, rfl, -⟩ := atomicBv512LitTbl_cases ℓ Pt w o io h
  have := litW_bv512_le hw hl; rw [Nat.add_comm]; exact genW_un hA (finW_lit hN (litWords w bs)) (by omega)

theorem atomicBv512LitTbl_bnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicBv512LitTbl ℓ Pt w) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 42 N (fun _ => 1100) :=
  ⟨fun o io h v => atomicBv512LitTbl_x_le ℓ Pt w hw o io h v (s o v),
   fun o io h ra => atomicBv512LitTbl_req_le ℓ Pt w o io h ra,
   fun o io h la => atomicBv512LitTbl_len_le ℓ Pt w hw o io h la,
   fun o io h ga la ra La hA => atomicBv512LitTbl_genW ℓ Pt w hw hN o io h ga la ra La hA⟩

theorem atomicBv512LitTbl_bnd1540 (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicBv512LitTbl ℓ Pt w) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 42 N (fun _ => 1540) :=
  (atomicBv512LitTbl_bnd ℓ Pt w hw hN s).mono (fun _ _ => le_rfl) le_rfl le_rfl (fun _ => by decide)

theorem atomicBv512LitTbl_bnd_cost (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicBv512LitTbl ℓ Pt w) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 42 N (fun o => 770 * (atomicPureOps ℓ Pt).cost o) :=
  ⟨fun o io h v => atomicBv512LitTbl_x_le ℓ Pt w hw o io h v (s o v),
   fun o io h ra => atomicBv512LitTbl_req_le ℓ Pt w o io h ra,
   fun o io h la => atomicBv512LitTbl_len_le ℓ Pt w hw o io h la,
   fun o io h ga la ra La hA =>
     let ⟨_, _, hc, _, _⟩ := atomicBv512LitTbl_cases ℓ Pt w o io h
     Computational.Proofs.WordRAM.Compile.CodeSizeDepth.genW_mono_L
       (atomicBv512LitTbl_genW ℓ Pt w hw hN o io h ga la ra La hA) (by rw [hc]; omega)⟩

end Table

end Computational.Proofs.WordRAM.Compile.InlineBv512Lit
