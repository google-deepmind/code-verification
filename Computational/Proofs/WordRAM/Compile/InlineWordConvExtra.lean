/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineDeconvOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineLitOps  -- proof-setup: allow-public-import

/-! # Extra inline word/byte conversions (lane L1e) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineWordConvExtra

open _root_.MainSecurity (BitCodec wordsFor packBits packBitsAux bitsToNat)
open _root_.ReductionDsl (AtomicPureOp atomicSig atomicPureOps bits)
open CodeSizeCompile (genW_un)
open InlineOps (InlineOp InlineTbl)
open InlineTblBnd (TblBnd)
open MacroWord.Ser (sEnc)
open InlineConvOps (ConvSpec convOp convOp_OK convOp_OKT genW_conv encode_ofFn_extract)
open InlineDeconvOps (DeconvSpec deconvOp deconvOp_OK deconvOp_OKT genW_deconv encode_bv_deframe
  foldr_pack_getLsbD)
open Templates.ConvFin (encode_bv_length)
open InlineLitOps (LitSpec litOp litOp_OK litOp_OKT litWords litWords_length wordsFor_le64
  litW litW_cons finW_lit bits_le_of_lt_pow)
open Touched.Basic (InlineOp.OKT InlineTbl.OKT)

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]
local notation "sE" => @sEnc (atomicSig ℓ Pt) _

theorem sEnc_bv512_length (v : BitVec 512) : (@sEnc (atomicSig ℓ Pt) _ .bv512 v).length = 512 := encode_bv_length (k := 512) v

@[expose] def u64LeBytesSpec : ConvSpec (O := atomicPureOps ℓ Pt) sE .u64LeBytes :=
  ⟨.u64, .bytes 8, 8, rfl, rfl, fun x => encode_bv_length (k := 64) x,
   fun x => encode_ofFn_extract (k := 64) x 8⟩

@[expose] def bytesToU64LeSpec : DeconvSpec (O := atomicPureOps ℓ Pt) sE .bytesToU64Le :=
  ⟨.bytes 8, .u64, 8, rfl, rfl, id, fun _ => rfl,
   fun x => encode_bv_deframe (W := 64) 8 rfl _ x (fun t ht => foldr_pack_getLsbD 64 x t ht)⟩

omit [BitCodec Pt] in
private theorem bitsToNat_allFalse : ∀ (l : List Bool), (∀ b ∈ l, b = false) → bitsToNat l = 0
  | [], _ => rfl
  | b :: l, h => by
    simp [bitsToNat, h b (by simp), bitsToNat_allFalse l (fun x hx => h x (by simp [hx]))]

omit [BitCodec Pt] in
private theorem litW_packBitsAux_false {W : Nat} :
    ∀ (fuel : Nat) (bs : List Bool), (∀ b ∈ bs, b = false) → litW (packBitsAux W fuel bs) ≤ 4 * fuel
  | 0, _, _ | _ + 1, [], _ => by simp [packBitsAux, litW]
  | fuel + 1, b :: bs, h => by
    change litW (bitsToNat ((b :: bs).take W) :: packBitsAux W fuel ((b :: bs).drop W)) ≤ _
    have h0 := bitsToNat_allFalse ((b :: bs).take W) (fun x hx => h x (List.mem_of_mem_take hx))
    have := litW_packBitsAux_false (W := W) fuel ((b :: bs).drop W)
      (fun x hx => h x (List.mem_of_mem_drop hx))
    rw [litW_cons, h0, show bits 0 = 1 by decide]; omega

@[expose] def atomicWordConvExtraTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .u64LeBytes => some (convOp w (u64LeBytesSpec ℓ Pt))
  | .bytesToU64Le => some (deconvOp w (bytesToU64LeSpec ℓ Pt))
  | .bv512Lit v => if v = 0#512 ∧ 512 < 2 ^ w then
      some (litOp (O := atomicPureOps ℓ Pt) w (sE .bv512 v) (.bv512Lit v)) else none
  | _ => none

private theorem atomicWordConvExtraTbl_both (w B : Nat) (hw : 16 ≤ w) {o : AtomicPureOp}
    {io : InlineOp (atomicPureOps ℓ Pt) o} (h : atomicWordConvExtraTbl ℓ Pt w o = some io) :
    io.OK w sE B ∧ InlineOp.OKT w sE B io := by
  cases o with
  | u64LeBytes => cases h; exact ⟨convOp_OK w B hw _, convOp_OKT w B hw _⟩
  | bytesToU64Le => cases h; exact ⟨deconvOp_OK w B hw _, deconvOp_OKT w B hw _⟩
  | bv512Lit v =>
    dsimp only [atomicWordConvExtraTbl] at h; split at h <;> cases h; rename_i hc
    have sp : LitSpec (O := atomicPureOps ℓ Pt) w sE (.bv512Lit v) (sE .bv512 v) :=
      ⟨encode_bv_length (k := 512) v ▸ hc.2,
       fun _ _ _ _ _ hp0 hbl => ⟨hp0, encode_bv_length (k := 512) v ▸ hc.2, hbl⟩⟩
    exact ⟨litOp_OK w B (by omega) sp, litOp_OKT w B (by omega) sp⟩
  | _ => cases h

theorem atomicWordConvExtraTbl_OK (w B : Nat) (hw : 16 ≤ w) :
    (atomicWordConvExtraTbl ℓ Pt w).OK w sE B :=
  fun _ _ h => (atomicWordConvExtraTbl_both ℓ Pt w B hw h).1

theorem atomicWordConvExtraTbl_OKT (w B : Nat) (hw : 16 ≤ w) :
    InlineTbl.OKT w sE B (atomicWordConvExtraTbl ℓ Pt w) :=
  fun _ _ h => (atomicWordConvExtraTbl_both ℓ Pt w B hw h).2

theorem atomicWordConvExtraTbl_covers_u64LeBytes (w : Nat) :
    (atomicWordConvExtraTbl ℓ Pt w).Covers .u64LeBytes := Option.some_ne_none _
theorem atomicWordConvExtraTbl_covers_bytesToU64Le (w : Nat) :
    (atomicWordConvExtraTbl ℓ Pt w).Covers .bytesToU64Le := Option.some_ne_none _

theorem atomicWordConvExtraTbl_bnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicWordConvExtraTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 71 N (fun _ => 88) :=
  TblBnd.of_entry fun o _ h => by
    have hreq : ∀ ra, max 2 (ra + 1) ≤ ra + 7 := fun _ => by omega
    cases o with
    | u64LeBytes =>
      cases h
      exact ⟨fun _ => by simp only [convOp, Templates.ConvFin.convExtra, u64LeBytesSpec, atomicPureOps, AtomicPureOp.cost]; omega,
        hreq, fun _ => le_rfl,
        fun ga la ra La hA => by rw [Nat.add_comm]; exact genW_conv hN hwN (by omega) (by simp [u64LeBytesSpec]) ga la ra La hA⟩
    | bytesToU64Le =>
      cases h
      exact ⟨fun _ => by simp only [deconvOp, Templates.ConvFin.convExtra, bytesToU64LeSpec, atomicPureOps, AtomicPureOp.cost]; omega,
        hreq, fun _ => le_rfl,
        fun ga la ra La hA => by rw [Nat.add_comm]; exact genW_deconv hN hwN (by omega) (by simp [bytesToU64LeSpec]) ga la ra La hA⟩
    | bv512Lit v =>
      dsimp only [atomicWordConvExtraTbl] at h; split at h <;> cases h; rename_i hc; obtain ⟨rfl, -⟩ := hc
      have hl : (sE .bv512 (0#512)).length = 512 := encode_bv_length (k := 512) (0#512)
      have hll : (litWords w (sE .bv512 (0#512))).length = 1 + wordsFor w 512 := by rw [litWords_length (by omega), hl]
      have hwf := wordsFor_le64 (L := 512) hw
      refine ⟨fun _ => by show 4 * (litWords w _).length + 6 ≤ _; simp only [AtomicPureOp.cost]; omega,
        hreq, fun la => by show la + (4 * (litWords w _).length + 6) ≤ _; omega, fun _ _ _ _ hA => ?_⟩
      have hfz : ∀ b ∈ BitCodec.encode (0#512), b = false := fun b hb => by
        change b ∈ List.ofFn (fun (i : Fin 512) => (0#512 : BitVec 512).getLsbD i.val) at hb
        simp only [List.mem_ofFn, BitVec.getLsbD_zero] at hb; exact hb.choose_spec.symm
      have e : litW (litWords w (sE .bv512 (0#512))) =
          2 * bits 512 + 2 + litW (packBitsAux w (wordsFor w 512) (sE .bv512 (0#512))) := by
        simp [litWords, packBits, hl]
      have : litW (packBitsAux w (wordsFor w 512) (sE .bv512 (0#512))) ≤ 4 * wordsFor w 512 :=
        litW_packBitsAux_false (W := w) (wordsFor w 512) _ hfz
      have : bits 512 ≤ 10 := bits_le_of_lt_pow (by norm_num) (by norm_num)
      rw [Nat.add_comm]; exact genW_un hA (finW_lit hN (litWords w _)) (by omega)
    | _ => cases h

end Computational.Proofs.WordRAM.Compile.InlineWordConvExtra
