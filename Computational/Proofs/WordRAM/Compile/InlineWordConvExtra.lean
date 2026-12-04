/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineDeconvOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineLitOps  -- proof-setup: allow-public-import

/-!
# Extra inline word/byte conversions (lane L1e)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineWordConvExtra

open _root_.MainSecurity (BitCodec Fits wordsFor packBitsAux bitsToNat)
open _root_.ReductionDsl (Ty AtomicPureOp atomicSig atomicPureOps bits)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW genW_un)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineConvOps (ConvSpec convOp convOp_OK genW_conv encode_ofFn_extract)
open Computational.Proofs.WordRAM.Compile.InlineDeconvOps (DeconvSpec deconvOp deconvOp_OK genW_deconv encode_bv_deframe foldr_pack_getLsbD)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (LitSpec litOp litOp_OK litWords
  litWords_length wordsFor_le64 litW litW_cons finW_lit bits_le_of_lt_pow)

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

@[expose] def u64LeBytesSpec :
    ConvSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) AtomicPureOp.u64LeBytes :=
  ⟨.u64, .bytes 8, 8, rfl, rfl, fun x => encode_bv_length (k := 64) x, fun x => encode_ofFn_extract (k := 64) x 8⟩

@[expose] def bytesToU64LeSpec :
    DeconvSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) AtomicPureOp.bytesToU64Le :=
  ⟨.bytes 8, .u64, 8, rfl, rfl, id, fun _ => rfl, fun x => encode_bv_deframe (W := 64) 8 rfl _ x (fun t ht => foldr_pack_getLsbD 64 x t ht)⟩

theorem sEnc_bv512_length (v : BitVec 512) : (@sEnc (atomicSig ℓ Pt) _ .bv512 v).length = 512 := encode_bv_length (k := 512) v

theorem litSpec_bv512Lit (w : Nat) (v : BitVec 512) (hf : 512 < 2 ^ w) :
    LitSpec (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (.bv512Lit v) (@sEnc (atomicSig ℓ Pt) _ .bv512 v) := by
  have hfits : Fits w (@sEnc (atomicSig ℓ Pt) _ .bv512 v).length := (sEnc_bv512_length ℓ Pt v) ▸ hf
  exact ⟨hfits, fun _ _ _ _ _ hp0 hbl => ⟨hp0, hfits, hbl⟩⟩

omit [BitCodec Pt] in
theorem bitsToNat_allFalse : ∀ (l : List Bool), (∀ b ∈ l, b = false) → bitsToNat l = 0
  | [], _ => rfl
  | b :: l, h => by simp [bitsToNat, h b (by simp), bitsToNat_allFalse l (fun x hx => h x (by simp [hx]))]

omit [BitCodec Pt] in
theorem litW_packBitsAux_false {W : Nat} :
    ∀ (fuel : Nat) (bs : List Bool), (∀ b ∈ bs, b = false) → litW (packBitsAux W fuel bs) ≤ 4 * fuel
  | 0, _, _ | _ + 1, [], _ => by simp [packBitsAux]
  | fuel + 1, b :: bs, h => by
      change litW (bitsToNat ((b :: bs).take W) :: packBitsAux W fuel ((b :: bs).drop W)) ≤ _
      have h0 : bitsToNat ((b :: bs).take W) = 0 := bitsToNat_allFalse _ (fun x hx => h x (List.mem_of_mem_take hx))
      have := litW_packBitsAux_false (W := W) fuel ((b :: bs).drop W) (fun x hx => h x (List.mem_of_mem_drop hx))
      rw [litW_cons, h0, show bits 0 = 1 by decide]; omega

omit [BitCodec Pt] in
theorem encode_zero_false (k : Nat) : ∀ b ∈ BitCodec.encode (0#k), b = false := fun b hb => by
  change b ∈ List.ofFn (fun (i : Fin k) => (0#k : BitVec k).getLsbD i.val) at hb
  simp only [List.mem_ofFn, BitVec.getLsbD_zero] at hb; exact hb.choose_spec.symm

theorem sEnc_bv512_zero_false : ∀ b ∈ @sEnc (atomicSig ℓ Pt) _ .bv512 (0#512), b = false := encode_zero_false 512

theorem litW_zero512 {w : Nat} (hw : 64 ≤ w) :
    litW (litWords w (@sEnc (atomicSig ℓ Pt) _ .bv512 (0#512))) ≤ 58 := by
  have e : litW (litWords w (@sEnc (atomicSig ℓ Pt) _ .bv512 (0#512))) =
      2 * bits (@sEnc (atomicSig ℓ Pt) _ .bv512 (0#512)).length + 2 +
        litW (packBitsAux w (wordsFor w (@sEnc (atomicSig ℓ Pt) _ .bv512 (0#512)).length)
          (@sEnc (atomicSig ℓ Pt) _ .bv512 (0#512))) := by simp [litWords]; rfl
  rw [e, sEnc_bv512_length]
  have := litW_packBitsAux_false (W := w) (wordsFor w 512) _ (sEnc_bv512_zero_false ℓ Pt)
  have : bits 512 ≤ 10 := bits_le_of_lt_pow (by norm_num) (by norm_num)
  have := wordsFor_le64 (L := 512) hw; omega

@[expose] def atomicWordConvExtraTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .u64LeBytes => some (convOp w (u64LeBytesSpec ℓ Pt))
  | .bytesToU64Le => some (deconvOp w (bytesToU64LeSpec ℓ Pt))
  | .bv512Lit v => if v = 0#512 ∧ 512 < 2 ^ w then some (litOp (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _ .bv512 v) (.bv512Lit v)) else none
  | _ => none

theorem atomicWordConvExtraTbl_OK (w B : Nat) (hw : 16 ≤ w) :
    (atomicWordConvExtraTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B := by
  intro o io h
  cases o <;> simp only [atomicWordConvExtraTbl, reduceCtorEq, Option.some.injEq] at h
  · subst h; exact convOp_OK w B hw _
  · subst h; exact deconvOp_OK w B hw _
  · split at h
    · rename_i hc; cases h; exact litOp_OK w B (by omega) (litSpec_bv512Lit ℓ Pt w _ hc.2)
    · cases h

omit [BitCodec Pt] in
private theorem pow_bound512 {w : Nat} (hw : 64 ≤ w) : 512 < 2 ^ w := by
  have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hw
  have : (512 : Nat) < 2 ^ 64 := by norm_num
  omega

theorem atomicWordConvExtraTbl_covers_u64LeBytes (w : Nat) : (atomicWordConvExtraTbl ℓ Pt w).Covers .u64LeBytes := by simp [InlineTbl.Covers, atomicWordConvExtraTbl]
theorem atomicWordConvExtraTbl_covers_bytesToU64Le (w : Nat) : (atomicWordConvExtraTbl ℓ Pt w).Covers .bytesToU64Le := by simp [InlineTbl.Covers, atomicWordConvExtraTbl]
theorem atomicWordConvExtraTbl_covers_bv512Lit_zero (w : Nat) (hw : 64 ≤ w) : (atomicWordConvExtraTbl ℓ Pt w).Covers (.bv512Lit 0#512) := by
  simp [InlineTbl.Covers, atomicWordConvExtraTbl, pow_bound512 hw]

theorem zeroLit_x_le {w : Nat} (hw : 64 ≤ w) (v : Unit) :
    (litOp (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _ .bv512 (0#512)) (.bv512Lit 0#512)).x v ≤ 46 := by
  show 4 * (litWords w _).length + 6 ≤ _; rw [litWords_length (by omega), sEnc_bv512_length]; have := wordsFor_le64 (L := 512) hw; omega

theorem zeroLit_len_le {w : Nat} (hw : 64 ≤ w) (la : Nat) :
    (litOp (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _ .bv512 (0#512)) (.bv512Lit 0#512)).len la ≤ la + 46 := by
  show la + (4 * (litWords w _).length + 6) ≤ _; rw [litWords_length (by omega), sEnc_bv512_length]; have := wordsFor_le64 (L := 512) hw; omega

theorem atomicWordConvExtraTbl_bnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicWordConvExtraTbl ℓ Pt w) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 71 N (fun _ => 88) where
  x_le o io h v := by
    cases o <;> simp only [atomicWordConvExtraTbl, reduceCtorEq, Option.some.injEq] at h
    · subst h; simp only [convOp, Templates.ConvFin.convExtra, u64LeBytesSpec, atomicPureOps, AtomicPureOp.cost]; omega
    · subst h; simp only [deconvOp, Templates.ConvFin.convExtra, bytesToU64LeSpec, atomicPureOps, AtomicPureOp.cost]; omega
    · split at h
      · rename_i hc; cases h; obtain ⟨rfl, -⟩ := hc
        have := zeroLit_x_le ℓ Pt hw v; simp only [atomicPureOps, AtomicPureOp.cost]; omega
      · cases h
  req_le o io h ra := by
    cases o <;> simp only [atomicWordConvExtraTbl, reduceCtorEq, Option.some.injEq] at h
    · subst h; show max 2 (ra + 1) ≤ ra + 7; omega
    · subst h; show max 2 (ra + 1) ≤ ra + 7; omega
    · split at h
      · cases h; show max 2 (ra + 1) ≤ ra + 7; omega
      · cases h
  len_le o io h la := by
    cases o <;> simp only [atomicWordConvExtraTbl, reduceCtorEq, Option.some.injEq] at h
    · subst h; exact le_rfl
    · subst h; exact le_rfl
    · split at h
      · rename_i hc; cases h; obtain ⟨rfl, -⟩ := hc; have := zeroLit_len_le ℓ Pt hw la; omega
      · cases h
  genW o io h ga la ra La hA := by
    cases o <;> simp only [atomicWordConvExtraTbl, reduceCtorEq, Option.some.injEq] at h
    · subst h; rw [Nat.add_comm]; exact genW_conv hN hwN (by omega) (by simp [u64LeBytesSpec]) ga la ra La hA
    · subst h; rw [Nat.add_comm]; exact genW_deconv hN hwN (by omega) (by simp [bytesToU64LeSpec]) ga la ra La hA
    · split at h
      · rename_i hc; cases h; obtain ⟨rfl, -⟩ := hc; have := litW_zero512 ℓ Pt hw; rw [Nat.add_comm]; exact genW_un hA (finW_lit hN (litWords w _)) (by omega)
      · cases h

end Computational.Proofs.WordRAM.Compile.InlineWordConvExtra
