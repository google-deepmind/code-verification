/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineWordOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.DslBitCodecProofs  -- proof-setup: allow-public-import

/-!
# Inline word-level entries, part 2 (lane L1b): fixed-width scalars
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineWordOps2

open _root_.MainSecurity (BitCodec Fits wordsFor wordBits unpackWords RAMInstr)
open _root_.ReductionDsl (Sig Ops Ty AtomicPureOp AtomicSort atomicSig atomicPureOps bits)
open Computational.Proofs.WordRAM.Compile.Interface (Repr BlobAt regHp regFp)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.Templates.UnaryWord (SameReprSpec WordBlobSpec wordBlobCode gen_wordBlob)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (copyOp copyOp_OK atomicWordTbl
  atomicWordTbl_OK atomicWordTbl_x_le atomicWordTbl_req_le atomicWordTbl_len_le finW_copy)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (blobEqTbl blobEqTbl_OK)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (BlobEqSpec blobEqExtra_le_min
  beq_eq_decide_encode castDomProd genW_blobEq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF GenW FinW genW_un wideSum_lit)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (boxFin r2 r4 r5)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen)

variable {S : Sig} {O : Ops S}

@[expose] def wordBlobOp (L : Nat) (o : O.Op) : InlineOp O o where
  code := wordBlobCode L; len := fun la => la + 16; req := fun ra => max 2 (ra + 1); x := fun _ => 16

theorem wordBlobOp_OK (w B : Nat) {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op} {L : Nat}
    (sp : WordBlobSpec w enc o L) : (wordBlobOp L o).OK w enc B :=
  fun _ _ => gen_wordBlob o sp

theorem fits_of_le64 {w L : Nat} (hw : 64 ≤ w) (hL : L ≤ 64) : Fits w L := by
  unfold Fits
  have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hw
  have : (64 : Nat) < 2 ^ 64 := by norm_num
  omega

theorem wordsFor_one {w L : Nat} (h0 : 0 < L) (h : L ≤ w) : wordsFor w L = 1 := by
  unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]; exact Nat.div_eq_of_lt_le (by omega) (by omega)

theorem unpackWords_one {w L : Nat} (mem : Nat → Nat) (a : Nat) (h0 : 0 < L) (h : L ≤ w) :
    unpackWords w mem a L = (wordBits w (mem a)).take L := by
  unfold unpackWords; rw [wordsFor_one h0 h]; simp

theorem wordBits_take_encode {w L : Nat} (h : L ≤ w) (n : Nat) :
    (wordBits w n).take L = BitCodec.encode (BitVec.ofNat L n) := by
  apply List.ext_getElem
  · simp [wordBits, BitCodec.encode]; omega
  · intro i h1 _; simp only [List.length_take, wordBits, List.length_ofFn] at h1
    simp [wordBits, BitCodec.encode]; rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat]; simp; omega

theorem wordBlob_repr {w L n hb hp p : Nat} {mem : Nat → Nat} {bs : List Bool}
    (hbs : bs = BitCodec.encode (BitVec.ofNat L n)) (h0 : 0 < L) (hLw : L ≤ w) (hfL : Fits w L)
    (hp0 : 0 < p) (hbp : hb ≤ p) (hp2 : p + 2 ≤ hp) (hL : mem p = L) (hx : mem (p + 1) = n) :
    0 < p ∧ Fits w bs.length ∧ BlobAt w mem hb hp p bs := by
  have hlen : bs.length = L := by subst hbs; simp [BitCodec.encode]
  refine ⟨hp0, hlen ▸ hfL, by rw [hlen]; exact hL, hbp, by rw [hlen, wordsFor_one h0 hLw]; omega, ?_⟩
  rw [hlen, unpackWords_one mem (p + 1) h0 hLw, hx, hbs]; exact wordBits_take_encode hLw n

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

private theorem wordBlobSpec_core (w : Nat) (hw : 64 ≤ w) (L : Nat) (h0 : 0 < L) (hL : L ≤ 64)
    (b : AtomicSort) (f : Nat → (atomicSig ℓ Pt).den b)
    (hf : ∀ n, @sEnc (atomicSig ℓ Pt) _ b (f n) = BitCodec.encode (BitVec.ofNat L n))
    (hb hp : Nat) (mem : Nat → Nat) (v x : Nat)
    (hx : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb hp mem Ty.nat v x)
    (hb' hp' : Nat) (mem' : Nat → Nat) (p : Nat) (hp0 : 0 < p) (hbp : hb' ≤ p) (hp2 : p + 2 ≤ hp')
    (hm : mem' p = L) (hm1 : mem' (p + 1) = x) :
    Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb' hp' mem' (Ty.base b) (f v) p := by
  simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr] at hx ⊢; obtain ⟨rfl, -⟩ := hx
  exact wordBlob_repr (hf _) h0 (by omega) (fits_of_le64 hw hL) hp0 hbp hp2 hm hm1

theorem wordBlob_pu32OfNat (w : Nat) (hw : 64 ≤ w) :
    WordBlobSpec (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) .pu32OfNat 32 :=
  ⟨fits_of_le64 hw (by decide), fun _ _ _ _ _ hx => wordBlobSpec_core ℓ Pt w hw 32 (by decide) (by decide) .pu32 UInt32.ofNat (fun _ => rfl) _ _ _ _ _ hx⟩
theorem wordBlob_u8OfNat (w : Nat) (hw : 64 ≤ w) :
    WordBlobSpec (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) .u8OfNat 8 :=
  ⟨fits_of_le64 hw (by decide), fun _ _ _ _ _ hx => wordBlobSpec_core ℓ Pt w hw 8 (by decide) (by decide) .u8 (BitVec.ofNat 8) (fun _ => rfl) _ _ _ _ _ hx⟩
theorem wordBlob_u32OfNat (w : Nat) (hw : 64 ≤ w) :
    WordBlobSpec (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) .u32OfNat 32 :=
  ⟨fits_of_le64 hw (by decide), fun _ _ _ _ _ hx => wordBlobSpec_core ℓ Pt w hw 32 (by decide) (by decide) .u32 (BitVec.ofNat 32) (fun _ => rfl) _ _ _ _ _ hx⟩
theorem wordBlob_u64OfNat (w : Nat) (hw : 64 ≤ w) :
    WordBlobSpec (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) .u64OfNat 64 :=
  ⟨fits_of_le64 hw (by decide), fun _ _ _ _ _ hx => wordBlobSpec_core ℓ Pt w hw 64 (by decide) (by decide) .u64 (BitVec.ofNat 64) (fun _ => rfl) _ _ _ _ _ hx⟩

theorem sameRepr_pu32ToU32 : SameReprSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) .pu32ToU32 :=
  ⟨fun _ _ _ _ _ _ h => h⟩
theorem sameRepr_u32ToPu32 : SameReprSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) .u32ToPu32 :=
  ⟨fun _ _ _ _ _ _ h => h⟩

@[expose] def atomicScalarTbl : InlineTbl (atomicPureOps ℓ Pt)
  | .pu32OfNat => some (wordBlobOp (O := atomicPureOps ℓ Pt) 32 .pu32OfNat)
  | .u8OfNat => some (wordBlobOp (O := atomicPureOps ℓ Pt) 8 .u8OfNat)
  | .u32OfNat => some (wordBlobOp (O := atomicPureOps ℓ Pt) 32 .u32OfNat)
  | .u64OfNat => some (wordBlobOp (O := atomicPureOps ℓ Pt) 64 .u64OfNat)
  | .pu32ToU32 => some (copyOp (O := atomicPureOps ℓ Pt) .pu32ToU32)
  | .u32ToPu32 => some (copyOp (O := atomicPureOps ℓ Pt) .u32ToPu32)
  | _ => none

theorem atomicScalarTbl_OK (w B : Nat) (hw : 64 ≤ w) :
    (atomicScalarTbl ℓ Pt).OK w (@sEnc (atomicSig ℓ Pt) _) B := by
  intro o io h
  cases o <;> simp only [atomicScalarTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · exact wordBlobOp_OK w B (wordBlob_pu32OfNat ℓ Pt w hw)
  · exact copyOp_OK w B (sameRepr_pu32ToU32 ℓ Pt)
  · exact copyOp_OK w B (sameRepr_u32ToPu32 ℓ Pt)
  · exact wordBlobOp_OK w B (wordBlob_u8OfNat ℓ Pt w hw)
  · exact wordBlobOp_OK w B (wordBlob_u32OfNat ℓ Pt w hw)
  · exact wordBlobOp_OK w B (wordBlob_u64OfNat ℓ Pt w hw)

omit [BitCodec Pt] in
theorem atomicScalarTbl_covers {o : AtomicPureOp}
    (h : o = .pu32OfNat ∨ o = .u8OfNat ∨ o = .u32OfNat ∨ o = .u64OfNat ∨ o = .pu32ToU32 ∨ o = .u32ToPu32) :
    (atomicScalarTbl ℓ Pt).Covers o := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [InlineTbl.Covers, atomicScalarTbl]

omit [BitCodec Pt] in
theorem atomicScalarTbl_entry (o : AtomicPureOp) (io : InlineOp (atomicPureOps ℓ Pt) o)
    (h : atomicScalarTbl ℓ Pt o = some io) :
    (∀ v, io.x v ≤ 16) ∧ (∀ ra, io.req ra = max 2 (ra + 1)) ∧ (∀ la, io.len la ≤ la + 16) ∧
      1 ≤ (atomicPureOps ℓ Pt).cost o := by
  cases o <;> simp only [atomicScalarTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    refine ⟨fun _ => ?_, fun _ => rfl, fun _ => ?_, ?_⟩ <;> simp [copyOp, wordBlobOp, atomicPureOps, AtomicPureOp.cost]

omit [BitCodec Pt] in
theorem atomicScalarTbl_req_le (o : AtomicPureOp) (io : InlineOp (atomicPureOps ℓ Pt) o)
    (h : atomicScalarTbl ℓ Pt o = some io) (ra : Nat) : io.req ra ≤ ra + 7 := by
  rw [(atomicScalarTbl_entry ℓ Pt o io h).2.1 ra]; omega
omit [BitCodec Pt] in
theorem atomicScalarTbl_len_le (o : AtomicPureOp) (io : InlineOp (atomicPureOps ℓ Pt) o)
    (h : atomicScalarTbl ℓ Pt o = some io) (la : Nat) : io.len la ≤ la + 16 :=
  (atomicScalarTbl_entry ℓ Pt o io h).2.2.1 la
omit [BitCodec Pt] in
theorem atomicScalarTbl_x_le (o : AtomicPureOp) (io : InlineOp (atomicPureOps ℓ Pt) o)
    (h : atomicScalarTbl ℓ Pt o = some io) (v : ((atomicPureOps ℓ Pt).dom o).denote) (s : Nat) :
    io.x v ≤ 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s := by
  obtain ⟨hx, -, -, hc⟩ := atomicScalarTbl_entry ℓ Pt o io h; have := hx v; have := Nat.mul_le_mul_left 1377 hc; omega

omit [BitCodec Pt] in
theorem encode_bitVec_length {n : Nat} (x : BitVec n) : (BitCodec.encode x).length = n := List.length_ofFn
theorem sEnc_pu32_length (x : UInt32) : (@sEnc (atomicSig ℓ Pt) _ .pu32 x).length = 32 := by
  show (BitCodec.encode x.toBitVec).length = 32; simp [BitCodec.encode]

@[expose] def atomicScalarEq? :
    (o : AtomicPureOp) → Option (BlobEqSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) o)
  | .pu32Eq => some ⟨.pu32, .pu32, rfl, rfl, fun x y => beq_eq_decide_encode Computational.Proofs.WordRAM.DslBitCodecProofs.lawfulBitCodec_uint32 x y⟩
  | .u8Eq => some ⟨.u8, .u8, rfl, rfl, fun x y => beq_eq_decide_encode (Computational.Proofs.MainSecurity.BitCodecProofs.lawfulBitCodec_bitVec 8) x y⟩
  | .u32Eq => some ⟨.u32, .u32, rfl, rfl, fun x y => beq_eq_decide_encode (Computational.Proofs.MainSecurity.BitCodecProofs.lawfulBitCodec_bitVec 32) x y⟩
  | .u64Eq => some ⟨.u64, .u64, rfl, rfl, fun x y => beq_eq_decide_encode (Computational.Proofs.MainSecurity.BitCodecProofs.lawfulBitCodec_bitVec 64) x y⟩
  | .bv128Eq => some ⟨.bv128, .bv128, rfl, rfl, fun x y => beq_eq_decide_encode (Computational.Proofs.MainSecurity.BitCodecProofs.lawfulBitCodec_bitVec 128) x y⟩
  | .bv256Eq => some ⟨.bv256, .bv256, rfl, rfl, fun x y => beq_eq_decide_encode (Computational.Proofs.MainSecurity.BitCodecProofs.lawfulBitCodec_bitVec 256) x y⟩
  | _ => none

@[expose] def atomicScalarEqTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt) := blobEqTbl w (atomicScalarEq? ℓ Pt)
theorem atomicScalarEqTbl_OK (w B : Nat) : (atomicScalarEqTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B := blobEqTbl_OK w B _
theorem atomicScalarEqTbl_covers (w : Nat) {o : AtomicPureOp}
    (h : o = .pu32Eq ∨ o = .u8Eq ∨ o = .u32Eq ∨ o = .u64Eq ∨ o = .bv128Eq ∨ o = .bv256Eq) :
    (atomicScalarEqTbl ℓ Pt w).Covers o := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [InlineTbl.Covers, atomicScalarEqTbl, blobEqTbl, atomicScalarEq?]

theorem extra_le_of_len {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op}
    (sp : BlobEqSpec enc o) (w K : Nat) (hK : ∀ x, (enc sp.b₁ x).length ≤ K) (v : (O.dom o).denote) :
    sp.extra w v ≤ 35 + 13 * (K / w) := by
  unfold BlobEqSpec.extra
  have := Nat.div_le_div_right (c := w) (le_trans (min_le_left _ (enc sp.b₂ (castDomProd sp.hdom v).2).length) (hK (castDomProd sp.hdom v).1))
  exact le_trans (blobEqExtra_le_min _ _ _) (by omega)

theorem atomicScalarEq_spec (o : AtomicPureOp)
    (sp : BlobEqSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) o)
    (h : atomicScalarEq? ℓ Pt o = some sp) :
    (∀ x, (@sEnc (atomicSig ℓ Pt) _ sp.b₁ x).length ≤ 256) ∧ 1 ≤ (atomicPureOps ℓ Pt).cost o := by
  cases o <;> simp only [atomicScalarEq?, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    refine ⟨fun x => ?_, by simp [AtomicPureOp.cost]⟩ <;> first
      | exact le_trans (sEnc_pu32_length ℓ Pt x).le (by decide)
      | exact le_trans (encode_bitVec_length x).le (by decide)

theorem atomicScalarEqTbl_entry (w : Nat) (hw : 64 ≤ w) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicScalarEqTbl ℓ Pt w o = some io) :
    (∀ v, io.x v ≤ 87) ∧ (∀ ra, io.req ra = max 2 (ra + 1)) ∧ (∀ la, io.len la = la + 48) ∧
      1 ≤ (atomicPureOps ℓ Pt).cost o := by
  unfold atomicScalarEqTbl blobEqTbl at h
  cases hs : atomicScalarEq? ℓ Pt o with
  | none => rw [hs] at h; cases h
  | some sp =>
    rw [hs] at h; cases h; obtain ⟨hK, hc⟩ := atomicScalarEq_spec ℓ Pt o sp hs
    refine ⟨fun v => ?_, fun _ => rfl, fun _ => rfl, hc⟩
    have := extra_le_of_len sp w 256 hK v; have : 256 / w ≤ 4 := Nat.div_le_of_le_mul (by omega)
    show sp.extra w v ≤ 87; omega

theorem atomicScalarEqTbl_req_le (w : Nat) (hw : 64 ≤ w) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicScalarEqTbl ℓ Pt w o = some io) (ra : Nat) :
    io.req ra ≤ ra + 7 := by rw [(atomicScalarEqTbl_entry ℓ Pt w hw o io h).2.1 ra]; omega
theorem atomicScalarEqTbl_len_le (w : Nat) (hw : 64 ≤ w) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicScalarEqTbl ℓ Pt w o = some io) (la : Nat) :
    io.len la ≤ la + 48 := ((atomicScalarEqTbl_entry ℓ Pt w hw o io h).2.2.1 la).le
theorem atomicScalarEqTbl_x_le (w : Nat) (hw : 64 ≤ w) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicScalarEqTbl ℓ Pt w o = some io)
    (v : ((atomicPureOps ℓ Pt).dom o).denote) (s : Nat) :
    io.x v ≤ 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s := by
  obtain ⟨hx, -, -, hc⟩ := atomicScalarEqTbl_entry ℓ Pt w hw o io h; have := hx v; have := Nat.mul_le_mul_left 1377 hc; omega

@[expose] def atomicL1bTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt) :=
  (atomicWordTbl ℓ Pt w).orElse ((atomicScalarTbl ℓ Pt).orElse (atomicScalarEqTbl ℓ Pt w))

theorem atomicL1bTbl_OK (w B : Nat) (hw : 64 ≤ w) : (atomicL1bTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  InlineTbl.orElse_OK (atomicWordTbl_OK ℓ Pt w B (by omega))
    (InlineTbl.orElse_OK (atomicScalarTbl_OK ℓ Pt w B hw) (atomicScalarEqTbl_OK ℓ Pt w B))

theorem atomicL1bTbl_cases (w : Nat) (o : AtomicPureOp) (io : InlineOp (atomicPureOps ℓ Pt) o)
    (h : atomicL1bTbl ℓ Pt w o = some io) :
    atomicWordTbl ℓ Pt w o = some io ∨ atomicScalarTbl ℓ Pt o = some io ∨ atomicScalarEqTbl ℓ Pt w o = some io := by
  unfold atomicL1bTbl InlineTbl.orElse at h
  cases h1 : atomicWordTbl ℓ Pt w o with
  | some _ => rw [h1] at h; cases h; exact Or.inl rfl
  | none =>
    rw [h1] at h; cases h2 : atomicScalarTbl ℓ Pt o with
    | some _ => rw [h2] at h; cases h; exact Or.inr (Or.inl rfl)
    | none => rw [h2] at h; exact Or.inr (Or.inr h)

theorem atomicL1bTbl_x_le (w : Nat) (hw : 64 ≤ w) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicL1bTbl ℓ Pt w o = some io)
    (v : ((atomicPureOps ℓ Pt).dom o).denote) (s : Nat) :
    io.x v ≤ 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s := by
  rcases atomicL1bTbl_cases ℓ Pt w o io h with h | h | h
  · exact atomicWordTbl_x_le ℓ Pt w o io h v s
  · exact atomicScalarTbl_x_le ℓ Pt o io h v s
  · exact atomicScalarEqTbl_x_le ℓ Pt w hw o io h v s

theorem atomicL1bTbl_req_le (w : Nat) (hw : 64 ≤ w) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicL1bTbl ℓ Pt w o = some io) (ra : Nat) :
    io.req ra ≤ ra + 7 := by
  rcases atomicL1bTbl_cases ℓ Pt w o io h with h | h | h
  · exact atomicWordTbl_req_le ℓ Pt w o io h ra
  · exact atomicScalarTbl_req_le ℓ Pt o io h ra
  · exact atomicScalarEqTbl_req_le ℓ Pt w hw o io h ra

theorem atomicL1bTbl_len_le (w : Nat) (hw : 64 ≤ w) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicL1bTbl ℓ Pt w o = some io) (la : Nat) :
    io.len la ≤ la + 48 := by
  rcases atomicL1bTbl_cases ℓ Pt w o io h with h | h | h
  · have := atomicWordTbl_len_le ℓ Pt w o io h la; omega
  · have := atomicScalarTbl_len_le ℓ Pt o io h la; omega
  · exact atomicScalarEqTbl_len_le ℓ Pt w hw o io h la

theorem finW_wordBlob {N : Nat} (hN : 15 ≤ N) (L : Nat) :
    FinW N (fun _ dst _ => boxFin (.const L) (.slot (dst + 1)) dst) 16 2 (2 * bits L + 2) := by
  intro _ dst _ hd _
  have e : boxFin (.const L) (.slot (dst + 1)) dst =
      [RAMInstr.copy r5 regHp, .const r4 2, .bin .add regHp regHp r4] ++ [RAMInstr.const r2 L, .const r4 0] ++
        [RAMInstr.bin .add r4 r5 r4, .store r4 r2, .const r4 (dst + 1), .bin .add r4 regFp r4,
          .load r2 r4, .const r4 1, .bin .add r4 r5 r4, .store r4 r2, .const r4 dst,
          .bin .add r4 regFp r4, .store r4 r5] := rfl
  refine ⟨rfl, ?_⟩; beta_reduce; rw [e]
  exact wideSum_lit hN r2 L (by sp_tac) (by simp only [SmallF]; omega) (by sp_tac)

theorem bits_8 : bits 8 = 4 := by decide
theorem bits_32 : bits 32 = 6 := by decide
theorem bits_64 : bits 64 = 7 := by decide

omit [BitCodec Pt] in
theorem atomicScalarTbl_genW {N : Nat} (hN : 15 ≤ N) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicScalarTbl ℓ Pt o = some io)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (io.code ga la) (io.len la) (io.req ra) (La + 16) := by
  cases o <;> simp only [atomicScalarTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · exact genW_un hA (finW_wordBlob hN 32) (by rw [bits_32]; omega)
  · exact genW_un hA (finW_copy hN) (by omega)
  · exact genW_un hA (finW_copy hN) (by omega)
  · exact genW_un hA (finW_wordBlob hN 8) (by rw [bits_8]; omega)
  · exact genW_un hA (finW_wordBlob hN 32) (by rw [bits_32]; omega)
  · exact genW_un hA (finW_wordBlob hN 64) (by rw [bits_64])

theorem atomicScalarEqTbl_genW (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicScalarEqTbl ℓ Pt w o = some io)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (io.code ga la) (io.len la) (io.req ra) La := by
  unfold atomicScalarEqTbl blobEqTbl at h
  cases hs : atomicScalarEq? ℓ Pt o with
  | none => rw [hs] at h; cases h
  | some _ => rw [hs] at h; cases h; exact genW_blobEq hN hwN ga la ra La hA

end Computational.Proofs.WordRAM.Compile.InlineWordOps2
