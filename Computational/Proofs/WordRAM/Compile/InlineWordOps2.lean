/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineWordOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.DslBitCodecProofs  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-! # Inline word-level entries, part 2 (lane L1b): fixed-width scalars -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineWordOps2

open _root_.MainSecurity (BitCodec Fits wordsFor wordBits unpackWords)
open _root_.ReductionDsl (Sig Ops AtomicPureOp atomicSig atomicPureOps bits)
open Interface (BlobAt)
open InlineOps (InlineOp InlineTbl)
open Templates.UnaryWord (WordBlobSpec wordBlobCode gen_wordBlob_both)
open InlineWordOps (copyOp copyOp_both atomicWordTbl atomicWordTbl_both atomicWordTbl_entry atomicWordTbl_len_le finW_copy)
open InlineBlobEq (blobEqTbl blobEqTbl_OK blobEqTbl_OKT)
open Templates.BlobEqW (BlobEqSpec blobEqExtra_le_min beq_eq_decide_encode castDomProd genW_blobEq)
open MacroWord.Ser (sEnc)
open CodeSizeCompile (GenW FinW genW_un)
open Templates.Scalar (boxFin)
open ExprCompile (Gen)
open Touched.Basic (InlineOp.OKT InlineTbl.OKT InlineTbl.orElse_OKT)

variable {S : Sig} {O : Ops S}

@[expose] def wordBlobOp (L : Nat) (o : O.Op) : InlineOp O o :=
  ⟨wordBlobCode L, (· + 16), fun ra => max 2 (ra + 1), fun _ => 16⟩

theorem fits_of_le64 {w L : Nat} (hw : 64 ≤ w) (hL : L ≤ 64) : Fits w L := by
  have := Nat.pow_le_pow_right (by omega : 0 < 2) hw; have : (64 : Nat) < 2 ^ 64 := by decide
  unfold Fits; omega

theorem wordsFor_one {w L : Nat} (h0 : 0 < L) (h : L ≤ w) : wordsFor w L = 1 := by
  unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]; exact Nat.div_eq_of_lt_le (by omega) (by omega)

theorem unpackWords_one {w L : Nat} (mem : Nat → Nat) (a : Nat) (h0 : 0 < L) (h : L ≤ w) :
    unpackWords w mem a L = (wordBits w (mem a)).take L := by
  unfold unpackWords; rw [wordsFor_one h0 h]; simp

theorem wordBits_take_encode {w L : Nat} (h : L ≤ w) (n : Nat) :
    (wordBits w n).take L = BitCodec.encode (BitVec.ofNat L n) :=
  List.ext_getElem (by simp [wordBits, BitCodec.encode]; omega) fun i h1 _ => by
    simp only [List.length_take, wordBits, List.length_ofFn] at h1
    simp only [List.getElem_take, wordBits, BitCodec.encode, List.getElem_ofFn,
      BitVec.getLsbD_ofNat, show i < L by omega, decide_true, Bool.true_and]

theorem wordBlob_repr {w L n hb hp p : Nat} {mem : Nat → Nat} {bs : List Bool}
    (hbs : bs = BitCodec.encode (BitVec.ofNat L n)) (h0 : 0 < L) (hLw : L ≤ w) (hfL : Fits w L)
    (hp0 : 0 < p) (hbp : hb ≤ p) (hp2 : p + 2 ≤ hp) (hL : mem p = L) (hx : mem (p + 1) = n) :
    0 < p ∧ Fits w bs.length ∧ BlobAt w mem hb hp p bs := by
  have hlen : bs.length = L := by subst hbs; simp [BitCodec.encode]
  refine ⟨hp0, hlen ▸ hfL, by rw [hlen]; exact hL, hbp, by rw [hlen, wordsFor_one h0 hLw]; omega, ?_⟩
  rw [hlen, unpackWords_one mem (p + 1) h0 hLw, hx, hbs]; exact wordBits_take_encode hLw n

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]
local notation "sE" => @sEnc (atomicSig ℓ Pt) _

@[expose] def atomicScalarTbl : InlineTbl (atomicPureOps ℓ Pt)
  | .pu32OfNat => some (wordBlobOp (O := atomicPureOps ℓ Pt) 32 .pu32OfNat)
  | .u8OfNat => some (wordBlobOp (O := atomicPureOps ℓ Pt) 8 .u8OfNat)
  | .u32OfNat => some (wordBlobOp (O := atomicPureOps ℓ Pt) 32 .u32OfNat)
  | .u64OfNat => some (wordBlobOp (O := atomicPureOps ℓ Pt) 64 .u64OfNat)
  | .pu32ToU32 => some (copyOp (O := atomicPureOps ℓ Pt) .pu32ToU32)
  | .u32ToPu32 => some (copyOp (O := atomicPureOps ℓ Pt) .u32ToPu32)
  | _ => none

private theorem atomicScalarTbl_entry_both (w B : Nat) (hw : 64 ≤ w) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicScalarTbl ℓ Pt o = some io) :
    io.OK w sE B ∧ InlineOp.OKT w sE B io := by
  have wb : ∀ {o L}, WordBlobSpec (O := atomicPureOps ℓ Pt) w sE o L →
      (wordBlobOp (O := atomicPureOps ℓ Pt) L o).OK w sE B ∧ InlineOp.OKT w sE B (wordBlobOp (O := atomicPureOps ℓ Pt) L o) :=
    fun hsp => ⟨fun _ _ a => (gen_wordBlob_both (O := atomicPureOps ℓ Pt) _ hsp a).1,
      fun _ _ a => (gen_wordBlob_both (O := atomicPureOps ℓ Pt) _ hsp a).2⟩
  cases o with
  | pu32ToU32 | u32ToPu32 => cases h; exact copyOp_both w B ⟨fun _ _ _ _ _ _ h => h⟩
  | pu32OfNat | u8OfNat | u32OfNat | u64OfNat =>
    cases h; exact wb ⟨fits_of_le64 hw (by decide), fun _ _ _ _ _ ⟨rfl, _⟩ _ _ _ _ h1 h2 h3 h4 h5 =>
      wordBlob_repr rfl (by decide) (by omega) (fits_of_le64 hw (by decide)) h1 h2 h3 h4 h5⟩
  | _ => cases h

omit [BitCodec Pt] in
theorem atomicScalarTbl_covers {o : AtomicPureOp}
    (h : o = .pu32OfNat ∨ o = .u8OfNat ∨ o = .u32OfNat ∨ o = .u64OfNat ∨ o = .pu32ToU32 ∨ o = .u32ToPu32) :
    (atomicScalarTbl ℓ Pt).Covers o := by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Option.some_ne_none _

omit [BitCodec Pt] in
theorem atomicScalarTbl_len_le (o : AtomicPureOp) (io : InlineOp (atomicPureOps ℓ Pt) o)
    (h : atomicScalarTbl ℓ Pt o = some io) (la : Nat) : io.len la ≤ la + 16 := by
  cases o with
  | pu32OfNat | u8OfNat | u32OfNat | u64OfNat | pu32ToU32 | u32ToPu32 => cases h; simp only [copyOp, wordBlobOp]; omega
  | _ => cases h

omit [BitCodec Pt] in theorem encode_bitVec_length {n : Nat} (x : BitVec n) : (BitCodec.encode x).length = n := List.length_ofFn
theorem sEnc_pu32_length (x : UInt32) : (sE .pu32 x).length = 32 := encode_bitVec_length x.toBitVec

@[expose] def atomicScalarEq? : (o : AtomicPureOp) → Option (BlobEqSpec (O := atomicPureOps ℓ Pt) sE o)
  | .pu32Eq => some ⟨.pu32, .pu32, rfl, rfl, beq_eq_decide_encode DslBitCodecProofs.lawfulBitCodec_uint32⟩
  | .u8Eq => some ⟨.u8, .u8, rfl, rfl, beq_eq_decide_encode (MainSecurity.BitCodecProofs.lawfulBitCodec_bitVec 8)⟩
  | .u32Eq => some ⟨.u32, .u32, rfl, rfl, beq_eq_decide_encode (MainSecurity.BitCodecProofs.lawfulBitCodec_bitVec 32)⟩
  | .u64Eq => some ⟨.u64, .u64, rfl, rfl, beq_eq_decide_encode (MainSecurity.BitCodecProofs.lawfulBitCodec_bitVec 64)⟩
  | .bv128Eq => some ⟨.bv128, .bv128, rfl, rfl, beq_eq_decide_encode (MainSecurity.BitCodecProofs.lawfulBitCodec_bitVec 128)⟩
  | .bv256Eq => some ⟨.bv256, .bv256, rfl, rfl, beq_eq_decide_encode (MainSecurity.BitCodecProofs.lawfulBitCodec_bitVec 256)⟩
  | _ => none

@[expose] def atomicScalarEqTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt) := blobEqTbl w (atomicScalarEq? ℓ Pt)

theorem atomicScalarEqTbl_covers (w : Nat) {o : AtomicPureOp}
    (h : o = .pu32Eq ∨ o = .u8Eq ∨ o = .u32Eq ∨ o = .u64Eq ∨ o = .bv128Eq ∨ o = .bv256Eq) :
    (atomicScalarEqTbl ℓ Pt w).Covers o := by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Option.some_ne_none _

@[expose] def atomicL1bTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt) :=
  (atomicWordTbl ℓ Pt w).orElse ((atomicScalarTbl ℓ Pt).orElse (atomicScalarEqTbl ℓ Pt w))

theorem atomicL1bTbl_OK (w B : Nat) (hw : 64 ≤ w) : (atomicL1bTbl ℓ Pt w).OK w sE B :=
  InlineTbl.orElse_OK (atomicWordTbl_both ℓ Pt w B (by omega)).1
    (InlineTbl.orElse_OK (fun o io h => (atomicScalarTbl_entry_both ℓ Pt w B hw o io h).1) (blobEqTbl_OK w B _))

theorem atomicL1bTbl_OKT (w B : Nat) (hw : 64 ≤ w) : InlineTbl.OKT w sE B (atomicL1bTbl ℓ Pt w) :=
  InlineTbl.orElse_OKT (atomicWordTbl_both ℓ Pt w B (by omega)).2
    (InlineTbl.orElse_OKT (fun o io h => (atomicScalarTbl_entry_both ℓ Pt w B hw o io h).2) (blobEqTbl_OKT w B _))

theorem atomicL1bTbl_cases (w : Nat) (o : AtomicPureOp) (io : InlineOp (atomicPureOps ℓ Pt) o)
    (h : atomicL1bTbl ℓ Pt w o = some io) :
    atomicWordTbl ℓ Pt w o = some io ∨ atomicScalarTbl ℓ Pt o = some io ∨ atomicScalarEqTbl ℓ Pt w o = some io := by
  unfold atomicL1bTbl InlineTbl.orElse at h
  cases h1 : atomicWordTbl ℓ Pt w o <;> rw [h1] at h
  · cases h2 : atomicScalarTbl ℓ Pt o <;> rw [h2] at h; exact Or.inr (Or.inr h); cases h; exact Or.inr (Or.inl rfl)
  · cases h; exact Or.inl rfl

private theorem l1b_entry (w : Nat) (hw : 64 ≤ w) (o : AtomicPureOp) (io : InlineOp (atomicPureOps ℓ Pt) o)
    (h : atomicL1bTbl ℓ Pt w o = some io) :
    (∀ v, io.x v ≤ 87) ∧ (∀ ra, io.req ra ≤ ra + 7) ∧ (∀ la, io.len la ≤ la + 48) ∧ 1 ≤ (atomicPureOps ℓ Pt).cost o := by
  rcases atomicL1bTbl_cases ℓ Pt w o io h with h | h | h
  · obtain ⟨hx, hr, hl, hc⟩ := atomicWordTbl_entry ℓ Pt w o io h
    exact ⟨fun v => (hx v).trans (by decide), fun ra => by rw [hr ra]; omega, fun la => (hl la).trans (by omega), hc⟩
  · cases o with
    | pu32OfNat | u8OfNat | u32OfNat | u64OfNat | pu32ToU32 | u32ToPu32 =>
      cases h; exact ⟨fun _ => by dsimp [copyOp, wordBlobOp]; omega, fun _ => by dsimp [copyOp, wordBlobOp]; omega,
        fun _ => by dsimp [copyOp, wordBlobOp]; omega, by simp [AtomicPureOp.cost]⟩
    | _ => cases h
  · unfold atomicScalarEqTbl blobEqTbl at h
    cases hs : atomicScalarEq? ℓ Pt o with
    | none => rw [hs] at h; cases h
    | some sp =>
      rw [hs] at h; cases h
      have hspec : (∀ x, (sE sp.b₁ x).length ≤ 256) ∧ 1 ≤ (atomicPureOps ℓ Pt).cost o := by
        cases o with
        | pu32Eq => cases hs; exact ⟨fun x => (sEnc_pu32_length ℓ Pt x).le.trans (by decide), le_rfl⟩
        | u8Eq | u32Eq | u64Eq | bv128Eq | bv256Eq =>
          cases hs; exact ⟨fun x => (encode_bitVec_length x).le.trans (by decide), by simp [AtomicPureOp.cost]⟩
        | _ => cases hs
      refine ⟨fun v => ?_, fun _ => by show max 2 (_ + 1) ≤ _; omega, fun _ => le_rfl, hspec.2⟩
      have := Nat.div_le_div_right (c := w) (le_trans (min_le_left _ (sE sp.b₂ (castDomProd sp.hdom v).2).length) (hspec.1 (castDomProd sp.hdom v).1))
      have : 256 / w ≤ 4 := Nat.div_le_of_le_mul (by omega)
      have := blobEqExtra_le_min w (sE sp.b₁ (castDomProd sp.hdom v).1).length (sE sp.b₂ (castDomProd sp.hdom v).2).length
      show sp.extra w v ≤ 87; dsimp only [BlobEqSpec.extra]; omega

theorem atomicL1bTbl_x_le (w : Nat) (hw : 64 ≤ w) (o : AtomicPureOp) (io : InlineOp (atomicPureOps ℓ Pt) o)
    (h : atomicL1bTbl ℓ Pt w o = some io) (v : ((atomicPureOps ℓ Pt).dom o).denote) (s : Nat) :
    io.x v ≤ 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s := by
  obtain ⟨hx, -, -, hc⟩ := l1b_entry ℓ Pt w hw o io h; have := hx v; have := Nat.mul_le_mul_left 1377 hc; omega
theorem atomicL1bTbl_req_le (w : Nat) (hw : 64 ≤ w) (o : AtomicPureOp) (io : InlineOp (atomicPureOps ℓ Pt) o)
    (h : atomicL1bTbl ℓ Pt w o = some io) (ra : Nat) : io.req ra ≤ ra + 7 := (l1b_entry ℓ Pt w hw o io h).2.1 ra
theorem atomicL1bTbl_len_le (w : Nat) (hw : 64 ≤ w) (o : AtomicPureOp) (io : InlineOp (atomicPureOps ℓ Pt) o)
    (h : atomicL1bTbl ℓ Pt w o = some io) (la : Nat) : io.len la ≤ la + 48 := (l1b_entry ℓ Pt w hw o io h).2.2.1 la

theorem bits_8 : bits 8 = 4 := by decide
theorem bits_32 : bits 32 = 6 := by decide
theorem bits_64 : bits 64 = 7 := by decide

private theorem finW_wordBlob {N : Nat} (hN : 15 ≤ N) (L : Nat) :
    FinW N (fun _ dst _ => boxFin (.const L) (.slot (dst + 1)) dst) 16 2 (2 * bits L + 2) :=
  fun _ dst _ hd _ => ⟨rfl, by simp only [boxFin, Templates.Scalar.box2, Templates.Scalar.Src.code]; widesum_auto⟩

omit [BitCodec Pt] in
theorem atomicScalarTbl_genW {N : Nat} (hN : 15 ≤ N) (o : AtomicPureOp) (io : InlineOp (atomicPureOps ℓ Pt) o)
    (h : atomicScalarTbl ℓ Pt o = some io) (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (io.code ga la) (io.len la) (io.req ra) (La + 16) := by
  cases o with
  | pu32OfNat | u32OfNat => cases h; exact genW_un hA (finW_wordBlob hN 32) (by rw [bits_32]; omega)
  | u8OfNat => cases h; exact genW_un hA (finW_wordBlob hN 8) (by rw [bits_8]; omega)
  | u64OfNat => cases h; exact genW_un hA (finW_wordBlob hN 64) (by rw [bits_64])
  | pu32ToU32 | u32ToPu32 => cases h; exact genW_un hA (finW_copy hN) (by omega)
  | _ => cases h

theorem atomicScalarEqTbl_genW (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicScalarEqTbl ℓ Pt w o = some io)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) : GenW N (io.code ga la) (io.len la) (io.req ra) La := by
  unfold atomicScalarEqTbl blobEqTbl at h; cases hs : atomicScalarEq? ℓ Pt o <;> rw [hs] at h <;> cases h
  exact genW_blobEq hN hwN ga la ra La hA

end Computational.Proofs.WordRAM.Compile.InlineWordOps2
