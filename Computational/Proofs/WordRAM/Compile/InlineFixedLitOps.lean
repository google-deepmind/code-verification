/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineLitOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineTblBnd  -- proof-setup: allow-public-import

/-!
# Inline fixed-width literal entries (lane L1e)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineFixedLitOps

open _root_.MainSecurity (BitCodec Fits)
open _root_.ReductionDsl (Ty AtomicPureOp AtomicSort atomicSig atomicPureOps)
open Computational.Proofs.WordRAM.Compile.Interface (Repr)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW genW_un)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (LitSpec litOp litOp_OK litWords
  litWords_length wordsFor_le64 litW_litWords_le finW_lit)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (encode_bitVec_length sEnc_pu32_length)

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

theorem sEnc_u8_length (v : BitVec 8) : (@sEnc (atomicSig ℓ Pt) _ .u8 v).length = 8 := encode_bitVec_length v
theorem sEnc_u32_length (v : BitVec 32) : (@sEnc (atomicSig ℓ Pt) _ .u32 v).length = 32 := encode_bitVec_length v
theorem sEnc_u64_length (v : BitVec 64) : (@sEnc (atomicSig ℓ Pt) _ .u64 v).length = 64 := encode_bitVec_length v
theorem sEnc_bv128_length (v : BitVec 128) : (@sEnc (atomicSig ℓ Pt) _ .bv128 v).length = 128 := encode_bitVec_length v
theorem sEnc_bv256_length (v : BitVec 256) : (@sEnc (atomicSig ℓ Pt) _ .bv256 v).length = 256 := encode_bitVec_length v

private theorem mkFits {w n : Nat} {bs : List Bool} (hl : bs.length = n) (hf : n < 2 ^ w) :
    Fits w bs.length := hl ▸ hf

theorem litSpec_pu32Lit (w : Nat) (k : UInt32) (hf : 32 < 2 ^ w) :
    LitSpec (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (.pu32Lit k) (@sEnc (atomicSig ℓ Pt) _ .pu32 k) :=
  ⟨mkFits (sEnc_pu32_length ℓ Pt k) hf, fun _ _ _ _ _ hp0 hbl => ⟨hp0, mkFits (sEnc_pu32_length ℓ Pt k) hf, hbl⟩⟩
theorem litSpec_u8Lit (w : Nat) (v : BitVec 8) (hf : 8 < 2 ^ w) :
    LitSpec (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (.u8Lit v) (@sEnc (atomicSig ℓ Pt) _ .u8 v) :=
  ⟨mkFits (sEnc_u8_length ℓ Pt v) hf, fun _ _ _ _ _ hp0 hbl => ⟨hp0, mkFits (sEnc_u8_length ℓ Pt v) hf, hbl⟩⟩
theorem litSpec_u32Lit (w : Nat) (v : BitVec 32) (hf : 32 < 2 ^ w) :
    LitSpec (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (.u32Lit v) (@sEnc (atomicSig ℓ Pt) _ .u32 v) :=
  ⟨mkFits (sEnc_u32_length ℓ Pt v) hf, fun _ _ _ _ _ hp0 hbl => ⟨hp0, mkFits (sEnc_u32_length ℓ Pt v) hf, hbl⟩⟩
theorem litSpec_u64Lit (w : Nat) (v : BitVec 64) (hf : 64 < 2 ^ w) :
    LitSpec (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (.u64Lit v) (@sEnc (atomicSig ℓ Pt) _ .u64 v) :=
  ⟨mkFits (sEnc_u64_length ℓ Pt v) hf, fun _ _ _ _ _ hp0 hbl => ⟨hp0, mkFits (sEnc_u64_length ℓ Pt v) hf, hbl⟩⟩
theorem litSpec_bv128Lit (w : Nat) (v : BitVec 128) (hf : 128 < 2 ^ w) :
    LitSpec (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (.bv128Lit v) (@sEnc (atomicSig ℓ Pt) _ .bv128 v) :=
  ⟨mkFits (sEnc_bv128_length ℓ Pt v) hf, fun _ _ _ _ _ hp0 hbl => ⟨hp0, mkFits (sEnc_bv128_length ℓ Pt v) hf, hbl⟩⟩
theorem litSpec_bv256Lit (w : Nat) (v : BitVec 256) (hf : 256 < 2 ^ w) :
    LitSpec (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (.bv256Lit v) (@sEnc (atomicSig ℓ Pt) _ .bv256 v) :=
  ⟨mkFits (sEnc_bv256_length ℓ Pt v) hf, fun _ _ _ _ _ hp0 hbl => ⟨hp0, mkFits (sEnc_bv256_length ℓ Pt v) hf, hbl⟩⟩

@[expose] def atomicFixedLitTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .pu32Lit k => if 32 < 2 ^ w then some (litOp (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _ .pu32 k) (.pu32Lit k)) else none
  | .u8Lit v => if 8 < 2 ^ w then some (litOp (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _ .u8 v) (.u8Lit v)) else none
  | .u32Lit v => if 32 < 2 ^ w then some (litOp (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _ .u32 v) (.u32Lit v)) else none
  | .u64Lit v => if 64 < 2 ^ w then some (litOp (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _ .u64 v) (.u64Lit v)) else none
  | .bv128Lit v => if 128 < 2 ^ w then some (litOp (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _ .bv128 v) (.bv128Lit v)) else none
  | .bv256Lit v => if 256 < 2 ^ w then some (litOp (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _ .bv256 v) (.bv256Lit v)) else none
  | _ => none

private theorem fixed_case {w : Nat} {o : AtomicPureOp} {bs : List Bool}
    {io : InlineOp (atomicPureOps ℓ Pt) o} (n c : Nat) (hn : n ≤ 256) (hnc : 6 * n + 4 ≤ 770 * c)
    (hc1 : 1 ≤ c) (hcost : (atomicPureOps ℓ Pt).cost o = c) (hl : bs.length = n)
    (sp : LitSpec (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) o bs)
    (hio : io = litOp (O := atomicPureOps ℓ Pt) w bs o) :
    ∃ bs : List Bool, bs.length ≤ 256 ∧ 6 * bs.length + 4 ≤ 770 * (atomicPureOps ℓ Pt).cost o ∧
      1 ≤ (atomicPureOps ℓ Pt).cost o ∧ io = litOp (O := atomicPureOps ℓ Pt) w bs o ∧
      LitSpec (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) o bs :=
  ⟨bs, by omega, by rw [hcost]; omega, by omega, hio, sp⟩

theorem atomicFixedLitTbl_cases (w : Nat) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicFixedLitTbl ℓ Pt w o = some io) :
    ∃ bs : List Bool, bs.length ≤ 256 ∧ 6 * bs.length + 4 ≤ 770 * (atomicPureOps ℓ Pt).cost o ∧
      1 ≤ (atomicPureOps ℓ Pt).cost o ∧ io = litOp (O := atomicPureOps ℓ Pt) w bs o ∧
      LitSpec (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) o bs := by
  cases o <;> simp only [atomicFixedLitTbl, reduceCtorEq] at h <;> split at h <;> cases h
  · exact fixed_case ℓ Pt 32 1 (by omega) (by omega) le_rfl rfl (sEnc_pu32_length ℓ Pt _) (litSpec_pu32Lit ℓ Pt w _ ‹_›) rfl
  · exact fixed_case ℓ Pt 8 1 (by omega) (by omega) le_rfl rfl (sEnc_u8_length ℓ Pt _) (litSpec_u8Lit ℓ Pt w _ ‹_›) rfl
  · exact fixed_case ℓ Pt 32 1 (by omega) (by omega) le_rfl rfl (sEnc_u32_length ℓ Pt _) (litSpec_u32Lit ℓ Pt w _ ‹_›) rfl
  · exact fixed_case ℓ Pt 64 2 (by omega) (by omega) (by omega) rfl (sEnc_u64_length ℓ Pt _) (litSpec_u64Lit ℓ Pt w _ ‹_›) rfl
  · exact fixed_case ℓ Pt 128 2 (by omega) (by omega) (by omega) rfl (sEnc_bv128_length ℓ Pt _) (litSpec_bv128Lit ℓ Pt w _ ‹_›) rfl
  · exact fixed_case ℓ Pt 256 2 (by omega) (by omega) (by omega) rfl (sEnc_bv256_length ℓ Pt _) (litSpec_bv256Lit ℓ Pt w _ ‹_›) rfl

theorem atomicFixedLitTbl_OK (w B : Nat) (hw : 0 < w) :
    (atomicFixedLitTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B := fun o io h =>
  let ⟨_, _, _, _, hio, sp⟩ := atomicFixedLitTbl_cases ℓ Pt w o io h; hio ▸ litOp_OK w B hw sp

omit [BitCodec Pt] in
private theorem pow_bound256 {w : Nat} (hw : 64 ≤ w) : 256 < 2 ^ w := by
  have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hw
  have : (256 : Nat) < 2 ^ 64 := by norm_num
  omega

theorem atomicFixedLitTbl_covers_pu32Lit (w : Nat) (hw : 64 ≤ w) (k : UInt32) : (atomicFixedLitTbl ℓ Pt w).Covers (.pu32Lit k) := by
  have := pow_bound256 hw; simp [InlineTbl.Covers, atomicFixedLitTbl, show 32 < 2 ^ w by omega]
theorem atomicFixedLitTbl_covers_u8Lit (w : Nat) (hw : 64 ≤ w) (v : BitVec 8) : (atomicFixedLitTbl ℓ Pt w).Covers (.u8Lit v) := by
  have := pow_bound256 hw; simp [InlineTbl.Covers, atomicFixedLitTbl, show 8 < 2 ^ w by omega]
theorem atomicFixedLitTbl_covers_u32Lit (w : Nat) (hw : 64 ≤ w) (v : BitVec 32) : (atomicFixedLitTbl ℓ Pt w).Covers (.u32Lit v) := by
  have := pow_bound256 hw; simp [InlineTbl.Covers, atomicFixedLitTbl, show 32 < 2 ^ w by omega]
theorem atomicFixedLitTbl_covers_u64Lit (w : Nat) (hw : 64 ≤ w) (v : BitVec 64) : (atomicFixedLitTbl ℓ Pt w).Covers (.u64Lit v) := by
  have := pow_bound256 hw; simp [InlineTbl.Covers, atomicFixedLitTbl, show 64 < 2 ^ w by omega]
theorem atomicFixedLitTbl_covers_bv128Lit (w : Nat) (hw : 64 ≤ w) (v : BitVec 128) : (atomicFixedLitTbl ℓ Pt w).Covers (.bv128Lit v) := by
  have := pow_bound256 hw; simp [InlineTbl.Covers, atomicFixedLitTbl, show 128 < 2 ^ w by omega]
theorem atomicFixedLitTbl_covers_bv256Lit (w : Nat) (hw : 64 ≤ w) (v : BitVec 256) : (atomicFixedLitTbl ℓ Pt w).Covers (.bv256Lit v) := by
  simp [InlineTbl.Covers, atomicFixedLitTbl, pow_bound256 hw]

theorem atomicFixedLitTbl_x_le (w : Nat) (hw : 64 ≤ w) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicFixedLitTbl ℓ Pt w o = some io)
    (v : ((atomicPureOps ℓ Pt).dom o).denote) (s : Nat) :
    io.x v ≤ 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s := by
  obtain ⟨bs, hl, -, hc, rfl, -⟩ := atomicFixedLitTbl_cases ℓ Pt w o io h
  show 4 * (litWords w bs).length + 6 ≤ _; rw [litWords_length (by omega)]
  have := wordsFor_le64 (L := bs.length) hw; omega

theorem atomicFixedLitTbl_req_le (w : Nat) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicFixedLitTbl ℓ Pt w o = some io) (ra : Nat) :
    io.req ra ≤ ra + 7 := by
  obtain ⟨_, -, -, -, rfl, -⟩ := atomicFixedLitTbl_cases ℓ Pt w o io h; show max 2 (ra + 1) ≤ _; omega

theorem atomicFixedLitTbl_len_le (w : Nat) (hw : 64 ≤ w) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicFixedLitTbl ℓ Pt w o = some io) (la : Nat) :
    io.len la ≤ la + 30 := by
  obtain ⟨bs, hl, -, -, rfl, -⟩ := atomicFixedLitTbl_cases ℓ Pt w o io h
  show la + (4 * (litWords w bs).length + 6) ≤ _; rw [litWords_length (by omega)]
  have := wordsFor_le64 (L := bs.length) hw; omega

theorem atomicFixedLitTbl_genW (w : Nat) (hw : 0 < w) {N : Nat} (hN : 15 ≤ N) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicFixedLitTbl ℓ Pt w o = some io)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (io.code ga la) (io.len la) (io.req ra) (1540 + La) := by
  obtain ⟨bs, hl, -, -, rfl, -⟩ := atomicFixedLitTbl_cases ℓ Pt w o io h
  have := litW_litWords_le hw bs; rw [Nat.add_comm]; exact genW_un hA (finW_lit hN (litWords w bs)) (by omega)

theorem atomicFixedLitTbl_genW_cost (w : Nat) (hw : 0 < w) {N : Nat} (hN : 15 ≤ N)
    (o : AtomicPureOp) (io : InlineOp (atomicPureOps ℓ Pt) o)
    (h : atomicFixedLitTbl ℓ Pt w o = some io) (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (io.code ga la) (io.len la) (io.req ra) (770 * (atomicPureOps ℓ Pt).cost o + La) := by
  obtain ⟨bs, -, hlc, -, rfl, -⟩ := atomicFixedLitTbl_cases ℓ Pt w o io h
  have := litW_litWords_le hw bs; rw [Nat.add_comm]; exact genW_un hA (finW_lit hN (litWords w bs)) (by omega)

theorem atomicFixedLitTbl_bnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicFixedLitTbl ℓ Pt w) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 30 N (fun _ => 1540) :=
  ⟨fun o io h v => atomicFixedLitTbl_x_le ℓ Pt w hw o io h v (s o v),
   fun o io h ra => atomicFixedLitTbl_req_le ℓ Pt w o io h ra,
   fun o io h la => atomicFixedLitTbl_len_le ℓ Pt w hw o io h la,
   fun o io h ga la ra La hA => atomicFixedLitTbl_genW ℓ Pt w (by omega) hN o io h ga la ra La hA⟩

theorem atomicFixedLitTbl_bnd_cost (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicFixedLitTbl ℓ Pt w) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 30 N (fun o => 770 * (atomicPureOps ℓ Pt).cost o) :=
  ⟨fun o io h v => atomicFixedLitTbl_x_le ℓ Pt w hw o io h v (s o v),
   fun o io h ra => atomicFixedLitTbl_req_le ℓ Pt w o io h ra,
   fun o io h la => atomicFixedLitTbl_len_le ℓ Pt w hw o io h la,
   fun o io h ga la ra La hA => atomicFixedLitTbl_genW_cost ℓ Pt w (by omega) hN o io h ga la ra La hA⟩

end Computational.Proofs.WordRAM.Compile.InlineFixedLitOps
