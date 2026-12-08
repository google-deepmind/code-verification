/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineLitOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineTblBnd  -- proof-setup: allow-public-import

/-! # Inline fixed-width literal entries (lane L1e) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineFixedLitOps

open _root_.MainSecurity (BitCodec Fits)
open _root_.ReductionDsl (AtomicPureOp atomicSig atomicPureOps)
open CodeSizeCompile (genW_un)
open InlineOps (InlineOp InlineTbl)
open InlineTblBnd (TblBnd)
open MacroWord.Ser (sEnc)
open InlineLitOps (LitSpec litOp litOp_OK litOp_OKT litWords litWords_length wordsFor_le64
  litW_litWords_le finW_lit)
open InlineWordOps2 (encode_bitVec_length sEnc_pu32_length)
open Touched.Basic (InlineTbl.OKT)

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]
local notation "sE" => @sEnc (atomicSig ℓ Pt) _

theorem sEnc_u8_length (v : BitVec 8) : (@sEnc (atomicSig ℓ Pt) _ .u8 v).length = 8 := encode_bitVec_length v
theorem sEnc_u32_length (v : BitVec 32) : (@sEnc (atomicSig ℓ Pt) _ .u32 v).length = 32 := encode_bitVec_length v
theorem sEnc_u64_length (v : BitVec 64) : (@sEnc (atomicSig ℓ Pt) _ .u64 v).length = 64 := encode_bitVec_length v
theorem sEnc_bv128_length (v : BitVec 128) : (@sEnc (atomicSig ℓ Pt) _ .bv128 v).length = 128 := encode_bitVec_length v
theorem sEnc_bv256_length (v : BitVec 256) : (@sEnc (atomicSig ℓ Pt) _ .bv256 v).length = 256 := encode_bitVec_length v

@[expose] def atomicFixedLitTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .pu32Lit k => if 32 < 2 ^ w then some (litOp (O := atomicPureOps ℓ Pt) w (sE .pu32 k) (.pu32Lit k)) else none
  | .u8Lit v => if 8 < 2 ^ w then some (litOp (O := atomicPureOps ℓ Pt) w (sE .u8 v) (.u8Lit v)) else none
  | .u32Lit v => if 32 < 2 ^ w then some (litOp (O := atomicPureOps ℓ Pt) w (sE .u32 v) (.u32Lit v)) else none
  | .u64Lit v => if 64 < 2 ^ w then some (litOp (O := atomicPureOps ℓ Pt) w (sE .u64 v) (.u64Lit v)) else none
  | .bv128Lit v => if 128 < 2 ^ w then some (litOp (O := atomicPureOps ℓ Pt) w (sE .bv128 v) (.bv128Lit v)) else none
  | .bv256Lit v => if 256 < 2 ^ w then some (litOp (O := atomicPureOps ℓ Pt) w (sE .bv256 v) (.bv256Lit v)) else none
  | _ => none

private theorem atomicFixedLitTbl_cases (w : Nat) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicFixedLitTbl ℓ Pt w o = some io) :
    ∃ bs : List Bool, bs.length ≤ 256 ∧ 6 * bs.length + 4 ≤ 770 * (atomicPureOps ℓ Pt).cost o ∧
      1 ≤ (atomicPureOps ℓ Pt).cost o ∧ io = litOp (O := atomicPureOps ℓ Pt) w bs o ∧
      LitSpec (O := atomicPureOps ℓ Pt) w sE o bs := by
  cases o with
  | pu32Lit k =>
    dsimp only [atomicFixedLitTbl] at h; split at h <;> cases h; rename_i hc
    have hl := sEnc_pu32_length ℓ Pt k
    exact ⟨_, by omega, by show 6 * _ + 4 ≤ 770 * 1; omega, le_rfl, rfl,
      ⟨hl ▸ hc, fun _ _ _ _ _ hp0 hbl => ⟨hp0, hl ▸ hc, hbl⟩⟩⟩
  | u8Lit v | u32Lit v | u64Lit v | bv128Lit v | bv256Lit v =>
    dsimp only [atomicFixedLitTbl] at h; split at h <;> cases h; rename_i hc
    have hl := encode_bitVec_length v
    exact ⟨_, by change (BitCodec.encode v).length ≤ 256; omega,
      by change 6 * (BitCodec.encode v).length + 4 ≤ 770 * _; simp only [AtomicPureOp.cost]; omega,
      by simp only [AtomicPureOp.cost]; omega, rfl,
      ⟨by change Fits w (BitCodec.encode v).length; rw [hl]; exact hc,
       fun _ _ _ _ _ hp0 hbl => ⟨hp0, by change Fits w (BitCodec.encode v).length; rw [hl]; exact hc, hbl⟩⟩⟩
  | _ => cases h

theorem atomicFixedLitTbl_OK (w B : Nat) (hw : 0 < w) : (atomicFixedLitTbl ℓ Pt w).OK w sE B :=
  fun o io h => let ⟨_, _, _, _, hio, sp⟩ := atomicFixedLitTbl_cases ℓ Pt w o io h; hio ▸ litOp_OK w B hw sp

theorem atomicFixedLitTbl_OKT (w B : Nat) (hw : 0 < w) : InlineTbl.OKT w sE B (atomicFixedLitTbl ℓ Pt w) :=
  fun o io h => let ⟨_, _, _, _, hio, sp⟩ := atomicFixedLitTbl_cases ℓ Pt w o io h; hio ▸ litOp_OKT w B hw sp

omit [BitCodec Pt] in
private theorem pow_bound256 {w : Nat} (hw : 64 ≤ w) : 256 < 2 ^ w :=
  lt_of_lt_of_le (by norm_num : (256 : Nat) < 2 ^ 64) (Nat.pow_le_pow_right (by norm_num) hw)

private theorem cov_lt {w n : Nat} (hw : 64 ≤ w) (hn : n ≤ 256) {α : Type} {a : α} :
    (if n < 2 ^ w then some a else none) ≠ none := by
  have := pow_bound256 hw; rw [ite_eq_left (by omega)]; exact Option.some_ne_none _

theorem atomicFixedLitTbl_covers_pu32Lit (w : Nat) (hw : 64 ≤ w) (k : UInt32) :
    (atomicFixedLitTbl ℓ Pt w).Covers (.pu32Lit k) := cov_lt hw (by decide)
theorem atomicFixedLitTbl_covers_u8Lit (w : Nat) (hw : 64 ≤ w) (v : BitVec 8) :
    (atomicFixedLitTbl ℓ Pt w).Covers (.u8Lit v) := cov_lt hw (by decide)
theorem atomicFixedLitTbl_covers_u32Lit (w : Nat) (hw : 64 ≤ w) (v : BitVec 32) :
    (atomicFixedLitTbl ℓ Pt w).Covers (.u32Lit v) := cov_lt hw (by decide)
theorem atomicFixedLitTbl_covers_u64Lit (w : Nat) (hw : 64 ≤ w) (v : BitVec 64) :
    (atomicFixedLitTbl ℓ Pt w).Covers (.u64Lit v) := cov_lt hw (by decide)
theorem atomicFixedLitTbl_covers_bv128Lit (w : Nat) (hw : 64 ≤ w) (v : BitVec 128) :
    (atomicFixedLitTbl ℓ Pt w).Covers (.bv128Lit v) := cov_lt hw (by decide)
theorem atomicFixedLitTbl_covers_bv256Lit (w : Nat) (hw : 64 ≤ w) (v : BitVec 256) :
    (atomicFixedLitTbl ℓ Pt w).Covers (.bv256Lit v) := cov_lt hw (by decide)

private theorem fixed_bnd_core (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (W : AtomicPureOp → Nat)
    (hW : ∀ o (bs : List Bool), bs.length ≤ 256 →
      6 * bs.length + 4 ≤ 770 * (atomicPureOps ℓ Pt).cost o → 6 * bs.length + 4 ≤ W o)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicFixedLitTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 30 N W :=
  TblBnd.of_entry fun o io h => by
    obtain ⟨bs, hl, hlc, hc, rfl, -⟩ := atomicFixedLitTbl_cases ℓ Pt w o io h
    have hwf := wordsFor_le64 (L := bs.length) hw
    have hll := litWords_length (w := w) (by omega) bs
    have hlw := litW_litWords_le (by omega : 0 < w) bs
    have hwo := hW o bs hl hlc
    refine ⟨fun _ => by show 4 * (litWords w bs).length + 6 ≤ _; omega,
      fun ra => by show max 2 (ra + 1) ≤ _; omega,
      fun la => by show la + (4 * (litWords w bs).length + 6) ≤ _; omega,
      fun _ _ _ _ hA => by rw [Nat.add_comm]; exact genW_un hA (finW_lit hN (litWords w bs)) (by omega)⟩

theorem atomicFixedLitTbl_bnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicFixedLitTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 30 N (fun _ => 1540) :=
  fixed_bnd_core ℓ Pt w hw hN _ (fun _ _ hl _ => by omega) s

theorem atomicFixedLitTbl_bnd_cost (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicFixedLitTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 30 N
      (fun o => 770 * (atomicPureOps ℓ Pt).cost o) :=
  fixed_bnd_core ℓ Pt w hw hN _ (fun _ _ _ hlc => hlc) s

end Computational.Proofs.WordRAM.Compile.InlineFixedLitOps
