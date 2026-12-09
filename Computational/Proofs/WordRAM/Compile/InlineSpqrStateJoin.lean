/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateJoin -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBytesOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineScalarOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBeConvOps -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-!
# Inline `spqrStateJoin` entry (lane L1c)

Untrusted. Unconditional inline entry for `AtomicPureOp.spqrStateJoin` (`spqrStatePartsT → B 32`, `cost = 11200`), `64 ≤ w`.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineSpqrStateJoin

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits wordsFor)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps bits
  B U32 U64 BV256 spqrParamsT spqrVnT spqrPrevEntryT spqrDirT spqrEpochLinkT spqrChainT
  spqrStatePartsT spqrParamsOfV spqrVnOfV spqrDirOfV spqrChainOfV joinSpqrPrev spqrJoinEval)
open _root_.CryptoVerification.LibsignalSpqrV1 (ChainParamsPB VersionNegotiationPB EpochDirectionPB
  ChainEpochPB ChainPB)
open _root_.CryptoVerification.LibsignalSpqrV1.Proto (encodeVarintAux encodeVarint encodeKey
  encodeUint32Field encodeUint64Field encodeInt32Field encodeBytesField encodeBytesUncond
  encodeMessage encodeOptMessage encodeRepeatedMessage WireType)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regFp regHp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW genW_un)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (genW_mono_L)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (GenOKT genTouched_un InlineOp.OKT
  InlineTbl.OKT)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_bytes_length)
open Computational.Proofs.WordRAM.Compile.InlineConvOps (castCodBase)
open Computational.Proofs.WordRAM.Compile.InlineBytesOps (det_lift)
open Computational.Proofs.WordRAM.Compile.InlineScalarOps (blob_word)
open Computational.Proofs.WordRAM.Compile.InlineBeConvOps (toBEBytes4_eq)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xF)
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (ProPre)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (wordsFor_le_self)
open Computational.Proofs.WordRAM.Compile.Templates.Varint (vbyte vbyte_succ)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (detTB_toDetB
  detTB_toBlockExitsTouched)
open Computational.Proofs.WordRAM.Compile.Templates.WrapPreKey (VSpec)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateJoin (leb leb_facts sext32 be4 le32
  ParamsData VnData PrevEntry DirData LinkData ChainData PartsData encU32Field encI32Field
  encU64Field encBytesUncond encBytesField encSubMsg encParamsRaw encOptParams encVnRaw encOptVn
  encPrev encDirRaw encOptDir encLinkRaw encLinks encChainRaw encOptChain encOptV1 encJoinRaw
  spqrJoinCap dirExtra linkExtra chExtra vnExtra v1Extra spqrJoinExtra U32At U64At BytesAt
  Key256At OptAt ListAt ParamsAt VnAt PrevEntryAt DirAt LinkAt ChainAt PartsAt encJoinRaw_len_bound
  spqrJoinFin spqrJoinFin_length spqrJoin_detTB)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline (blk_r singleTbl_OK singleTbl_bnd)

/-! ## 1. Wire bridge (`spqrJoinEval` = `(encJoinRaw ∘ partsDataOf).take spqrJoinCap`) -/

public section

@[expose] def paramsDataOf (p : BitVec 32 × BitVec 32) : ParamsData := (p.1.toNat, p.2.toNat)
@[expose] def vnDataOf (vn : List (BitVec 8) × BitVec 32 × BitVec 32 × Option (BitVec 32 × BitVec 32)) : VnData :=
  (vn.1, vn.2.1.toNat, vn.2.2.1.toNat, vn.2.2.2.map paramsDataOf)
@[expose] def prevEntryDataOf (e : BitVec 32 × BitVec 256) : PrevEntry := (e.1.toNat, e.2)
@[expose] def dirDataOf (d : BitVec 32 × List (BitVec 8) × List (BitVec 32 × BitVec 256) × List (BitVec 8)) : DirData :=
  (d.1.toNat, d.2.1, d.2.2.1.map prevEntryDataOf, d.2.2.2)
@[expose] def linkDataOf (lk : Option (BitVec 32 × List (BitVec 8) × List (BitVec 32 × BitVec 256) × List (BitVec 8)) ×
    Option (BitVec 32 × List (BitVec 8) × List (BitVec 32 × BitVec 256) × List (BitVec 8))) : LinkData :=
  (lk.1.map dirDataOf, lk.2.map dirDataOf)
@[expose] def chainDataOf (ch : BitVec 32 × BitVec 64 ×
    List (Option (BitVec 32 × List (BitVec 8) × List (BitVec 32 × BitVec 256) × List (BitVec 8)) ×
      Option (BitVec 32 × List (BitVec 8) × List (BitVec 32 × BitVec 256) × List (BitVec 8))) ×
    List (BitVec 8) × BitVec 64 × Option (BitVec 32 × BitVec 32)) : ChainData :=
  (ch.1.toNat, ch.2.1.toNat, ch.2.2.1.map linkDataOf, ch.2.2.2.1, ch.2.2.2.2.1.toNat, ch.2.2.2.2.2.map paramsDataOf)
@[expose] def partsDataOf {ℓ : Nat} {Pt : Type} (v : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).denote) : PartsData :=
  (v.1, v.2.1.map vnDataOf, v.2.2.map chainDataOf)

end

section WireBridge

private theorem testBit_eq_div_mod (m k : Nat) : m.testBit k = decide ((m / 2 ^ k) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1 _, Nat.and_one_is_mod]
  have : (m / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  rcases h : (m / 2 ^ k) % 2 with _ | _ | _ <;> first | rfl | omega

private theorem trunc8_or_0x80 (v : BitVec 64) :
    (v.truncate 8 ||| 0x80#8) = BitVec.ofNat 8 (v.toNat % 128 + 128) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : v.toNat % 128 + 128 < 2 ^ 8),
    Nat.mod_eq_of_lt (by decide : 128 < 2 ^ 8)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_mod_two_pow]
  by_cases hi : i < 8
  · simp only [hi, decide_true, Bool.true_and]
    rw [testBit_eq_div_mod, testBit_eq_div_mod, testBit_eq_div_mod, ← Bool.decide_or]
    exact decide_eq_decide.mpr (by rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> omega)
  · have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 8 ≤ i by omega)
    simp only [hi, decide_false, Bool.false_and, Bool.false_or,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 128 < 2 ^ 8) hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : v.toNat % 128 + 128 < 2 ^ 8) hpow)]

private theorem vspec_unique {n : Nat} {a b : List (BitVec 8)} (ha : VSpec n a) (hb : VSpec n b) : a = b := by
  have hlen : a.length = b.length := by
    have := ha.len_pos
    have := hb.len_pos
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := ha.last_lt; have := hb.cont_ge (a.length - 1) (by omega); omega
    · have := hb.last_lt; have := ha.cont_ge (b.length - 1) (by omega); omega
  exact List.ext_getElem hlen fun j hj1 _ => BitVec.eq_of_toNat_eq (by rw [ha.bytes j hj1, hb.bytes j _])

private theorem vspec_singleton {n : Nat} (hn : n < 128) : VSpec n [BitVec.ofNat 8 n] :=
  ⟨by simp, fun j hj => by
      obtain rfl : j = 0 := by simp only [List.length_singleton] at hj; omega
      simp only [List.getElem_cons_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 256),
        vbyte, Nat.pow_zero, Nat.div_one, Nat.zero_add, Nat.pow_one, Nat.div_eq_of_lt hn]
      omega,
   by simp [hn], fun _ hi => by simp at hi⟩

private theorem encodeVarintAux_vspec : ∀ (fuel : Nat) (v : BitVec 64), v.toNat < 128 ^ (fuel + 1) →
    VSpec v.toNat (encodeVarintAux fuel v)
  | 0, v, hv => by
      rw [encodeVarintAux, show v.truncate 8 = BitVec.ofNat 8 v.toNat from BitVec.eq_of_toNat_eq (by simp)]
      exact vspec_singleton (by simpa using hv)
  | fuel + 1, v, hv => by
      rw [encodeVarintAux]
      have hlt_iff : (v < 0x80#64) ↔ v.toNat < 128 := BitVec.lt_def
      by_cases hlt : v.toNat < 128
      · rw [ite_eq_left (hlt_iff.mpr hlt),
          show v.truncate 8 = BitVec.ofNat 8 v.toNat from BitVec.eq_of_toNat_eq (by simp)]
        exact vspec_singleton hlt
      · rw [ite_eq_right (fun h => hlt (hlt_iff.mp h)), trunc8_or_0x80]
        have hsh : (v >>> 7).toNat = v.toNat / 128 := by simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have ih := encodeVarintAux_vspec fuel (v >>> 7) (by rw [hsh]; rw [Nat.pow_succ'] at hv; omega)
        rw [hsh] at ih
        refine ⟨by simp, fun j hj => ?_, ?_, fun i hi => ?_⟩
        · rcases j with _ | j
          · simp only [List.getElem_cons_zero, BitVec.toNat_ofNat, vbyte, Nat.pow_zero, Nat.div_one,
              Nat.zero_add, Nat.pow_one]
            omega
          · simp only [List.getElem_cons_succ]
            rw [← vbyte_succ]
            exact ih.bytes j (by simp only [List.length_cons] at hj; omega)
        · simp only [List.length_cons, Nat.add_sub_cancel]
          have hm : (encodeVarintAux fuel (v >>> 7)).length = (encodeVarintAux fuel (v >>> 7)).length - 1 + 1 := by
            have := ih.len_pos; omega
          have hlast := ih.last_lt
          rw [hm] at hlast ⊢
          rwa [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
        · rcases i with _ | i
          · simp only [Nat.pow_zero, Nat.div_one]; omega
          · rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
            exact ih.cont_ge i (by simp only [List.length_cons] at hi; omega)

public theorem encodeVarint_eq_leb (v : BitVec 64) : encodeVarint v = leb v.toNat :=
  vspec_unique (encodeVarintAux_vspec 10 v (lt_trans v.isLt (by decide))) (leb_facts v.toNat).1

private theorem signExtend_32_64_toNat (v : BitVec 32) : (v.signExtend 64).toNat = sext32 v.toNat := by
  have hi : (v.signExtend 64).toInt = v.toInt := BitVec.toInt_signExtend_of_le (by decide)
  have := v.isLt; have := (v.signExtend 64).isLt
  simp only [BitVec.toInt] at hi; unfold sext32; split_ifs at hi ⊢ <;> omega

private theorem joinSpqrPrev_eq (entries : List (BitVec 32 × BitVec 256)) (tail : List (BitVec 8)) :
    joinSpqrPrev entries tail = encPrev (entries.map prevEntryDataOf) tail := by
  unfold joinSpqrPrev encPrev
  rw [List.flatMap_map]
  congr 1
  refine List.flatMap_congr fun ⟨idx, key⟩ _ => ?_
  have hb (sh : Nat) : idx.extractLsb' sh 8 = BitVec.ofNat 8 ((idx.toNat / 2 ^ sh) % 256) :=
    BitVec.eq_of_toNat_eq (by simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow])
  dsimp only [prevEntryDataOf]
  rw [toBEBytes4_eq, hb 24, hb 16, hb 8, hb 0]
  simp only [be4, Nat.pow_zero, Nat.div_one]
  rfl

private theorem bv_ne_zero_beq {n : Nat} {v : BitVec n} (hv : v.toNat ≠ 0) : (v == BitVec.ofNat n 0) = false :=
  beq_eq_false_iff_ne.mpr fun h => hv (by rw [h]; simp)

private theorem encodeU32_eq {tag : BitVec 32} {tb : BitVec 8}
    (htag : encodeKey tag .varint = [tb]) (v : BitVec 32) :
    encodeUint32Field tag v = encU32Field tb v.toNat := by
  unfold encodeUint32Field encU32Field
  by_cases hv : v.toNat = 0
  · rw [show v = 0#32 from BitVec.eq_of_toNat_eq hv]; simp
  · have hze : (v.zeroExtend 64).toNat = v.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans v.isLt (by decide))]
    simp [bv_ne_zero_beq hv, hv, htag, encodeVarint_eq_leb, hze]

private theorem encodeU64_eq {tag : BitVec 32} {tb : BitVec 8}
    (htag : encodeKey tag .varint = [tb]) (v : BitVec 64) :
    encodeUint64Field tag v = encU64Field tb v.toNat := by
  unfold encodeUint64Field encU64Field
  by_cases hv : v.toNat = 0
  · rw [show v = 0#64 from BitVec.eq_of_toNat_eq hv]; simp
  · simp [bv_ne_zero_beq hv, hv, htag, encodeVarint_eq_leb]

private theorem encodeI32_eq {tag : BitVec 32} {tb : BitVec 8}
    (htag : encodeKey tag .varint = [tb]) (v : BitVec 32) :
    encodeInt32Field tag v = encI32Field tb v.toNat := by
  unfold encodeInt32Field encI32Field
  by_cases hv : v.toNat = 0
  · rw [show v = 0#32 from BitVec.eq_of_toNat_eq hv]; simp
  · simp [bv_ne_zero_beq hv, hv, htag, encodeVarint_eq_leb, signExtend_32_64_toNat]

private theorem encodeBytesField_eq {tag : BitVec 32} {tb : BitVec 8}
    (htag : encodeKey tag .lengthDelimited = [tb]) (bs : List (BitVec 8)) :
    encodeBytesField tag bs = encBytesField tb bs := by
  unfold encodeBytesField encodeBytesUncond encBytesField encBytesUncond
  rw [htag, encodeVarint_eq_leb]
  rfl

private theorem encodeKey_eq (k : Nat) (wt : WireType) (tb : BitVec 8)
    (h : (((BitVec.ofNat 32 k <<< 3) ||| wt.toU32).zeroExtend 64).toNat = tb.toNat ∧ tb.toNat < 128) :
    encodeKey (BitVec.ofNat 32 k) wt = [tb] := by
  unfold encodeKey
  rw [encodeVarint_eq_leb, h.1, vspec_unique (leb_facts tb.toNat).1 (vspec_singleton h.2), BitVec.ofNat_toNat]
  rfl

private theorem encodeMessage_eq {M : Type} (encRaw : M → List (BitVec 8)) {tag : BitVec 32} {tb : BitVec 8}
    (htag : encodeKey tag .lengthDelimited = [tb]) (m : M) :
    encodeMessage encRaw tag m = encSubMsg tb (encRaw m) := by
  unfold encodeMessage encSubMsg; dsimp only; rw [htag, encodeVarint_eq_leb]; rfl

private theorem foldr_append_eq_flatMap {α β : Type} (f : α → List β) :
    ∀ xs : List α, xs.foldr (fun x acc => f x ++ acc) [] = xs.flatMap f
  | [] => rfl
  | _ :: tl => by simp only [List.foldr_cons, List.flatMap_cons, foldr_append_eq_flatMap f tl]

private theorem encodeOptParams_eq {ℓ : Nat} {Pt : Type} {tag : BitVec 32} {tb : BitVec 8}
    (htag : encodeKey tag .lengthDelimited = [tb])
    (cp? : Option (spqrParamsT (ℓ := ℓ) (Pt := Pt)).denote) :
    encodeOptMessage ChainParamsPB.encodeRaw tag (cp?.map spqrParamsOfV) = encOptParams tb (cp?.map paramsDataOf) := by
  cases cp? with
  | none => rfl
  | some p =>
    simp only [Option.map_some, encodeOptMessage, encOptParams, encodeMessage_eq _ htag,
      ChainParamsPB.encodeRaw, spqrParamsOfV, paramsDataOf, encParamsRaw,
      encodeU32_eq (encodeKey_eq 1 .varint 0x08#8 (by decide)),
      encodeU32_eq (encodeKey_eq 2 .varint 0x10#8 (by decide))]

private theorem encodeOptDir_eq {ℓ : Nat} {Pt : Type} {tag : BitVec 32} {tb : BitVec 8}
    (htag : encodeKey tag .lengthDelimited = [tb])
    (d? : Option (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) :
    encodeOptMessage EpochDirectionPB.encodeRaw tag (d?.map spqrDirOfV) = encOptDir tb (d?.map dirDataOf) := by
  cases d? with
  | none => rfl
  | some d =>
    simp only [Option.map_some, encodeOptMessage, encOptDir, encodeMessage_eq _ htag,
      EpochDirectionPB.encodeRaw, spqrDirOfV, dirDataOf, encDirRaw,
      encodeU32_eq (encodeKey_eq 1 .varint 0x08#8 (by decide)),
      encodeBytesField_eq (encodeKey_eq 2 .lengthDelimited 0x12#8 (by decide)),
      encodeBytesField_eq (encodeKey_eq 3 .lengthDelimited 0x1a#8 (by decide)), joinSpqrPrev_eq]

private theorem spqrJoinEval_eq {ℓ : Nat} {Pt : Type} (v : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).denote) :
    spqrJoinEval v = (encJoinRaw (partsDataOf v)).take spqrJoinCap := by
  obtain ⟨v1?, vn?, ch?⟩ := v
  unfold spqrJoinEval partsDataOf encJoinRaw spqrJoinCap; dsimp only
  congr 1; congr 1
  · congr 1
    · cases vn? with
      | none => rfl
      | some vn =>
        rw [Option.map_some, Option.map_some]
        dsimp only [encodeOptMessage, encOptVn]
        rw [encodeMessage_eq _ (encodeKey_eq 1 .lengthDelimited 0x0a#8 (by decide))]
        simp only [VersionNegotiationPB.encodeRaw, spqrVnOfV, vnDataOf, encVnRaw,
          encodeBytesField_eq (encodeKey_eq 1 .lengthDelimited 0x0a#8 (by decide)),
          encodeI32_eq (encodeKey_eq 2 .varint 0x10#8 (by decide)),
          encodeI32_eq (encodeKey_eq 3 .varint 0x18#8 (by decide)),
          encodeOptParams_eq (encodeKey_eq 4 .lengthDelimited 0x22#8 (by decide))]
    · cases ch? with
      | none => rfl
      | some ch =>
        rw [Option.map_some, Option.map_some]
        dsimp only [encodeOptMessage, encOptChain]
        rw [encodeMessage_eq _ (encodeKey_eq 2 .lengthDelimited 0x12#8 (by decide))]
        simp only [ChainPB.encodeRaw, spqrChainOfV, chainDataOf, encChainRaw,
          encodeI32_eq (encodeKey_eq 1 .varint 0x08#8 (by decide)),
          encodeU64_eq (encodeKey_eq 2 .varint 0x10#8 (by decide)),
          encodeBytesField_eq (encodeKey_eq 4 .lengthDelimited 0x22#8 (by decide)),
          encodeU64_eq (encodeKey_eq 5 .varint 0x28#8 (by decide)),
          encodeOptParams_eq (encodeKey_eq 6 .lengthDelimited 0x32#8 (by decide))]
        congr 2; congr 1; congr 1; congr 1
        unfold encodeRepeatedMessage encLinks
        rw [foldr_append_eq_flatMap, List.flatMap_map, List.flatMap_map]
        refine List.flatMap_congr fun ⟨s?, r?⟩ _ => ?_
        simp only [encodeMessage_eq _ (encodeKey_eq 3 .lengthDelimited 0x1a#8 (by decide)),
          ChainEpochPB.encodeRaw, linkDataOf, encLinkRaw,
          encodeOptDir_eq (encodeKey_eq 1 .lengthDelimited 0x0a#8 (by decide)),
          encodeOptDir_eq (encodeKey_eq 2 .lengthDelimited 0x12#8 (by decide))]
  · cases v1? with
    | none => rfl
    | some v1Raw =>
      simp only [encOptV1, encodeMessage_eq id (encodeKey_eq 3 .lengthDelimited 0x1a#8 (by decide)),
        encBytesUncond, id_eq]
      rfl

end WireBridge

/-! ## 2. Layout extraction, `FinPost` at `hp + 12`, and `GenOK` -/

section Entry

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

@[expose] public def codeSpqrStateJoin (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => spqrJoinFin w dst oF)

private theorem u32At_of_repr {w hb hp ptr : Nat} {m0 : Nat → Nat} (hw : 64 ≤ w) {v : BitVec 32}
    (h : Repr w (@sEnc (atomicSig ℓ Pt) _) hb hp m0 (U32 (ℓ := ℓ) (Pt := Pt)) v ptr) : U32At hp m0 ptr v.toNat := by
  obtain ⟨hx2, hval⟩ := blob_word (L := 32) (by decide) (by omega) rfl h
  exact ⟨by omega, v.isLt, hval.symm⟩

private theorem u64At_of_repr {w hb hp ptr : Nat} {m0 : Nat → Nat} (hw : 64 ≤ w) {v : BitVec 64}
    (h : Repr w (@sEnc (atomicSig ℓ Pt) _) hb hp m0 (U64 (ℓ := ℓ) (Pt := Pt)) v ptr) : U64At hp m0 ptr v.toNat := by
  obtain ⟨hx2, hval⟩ := blob_word (L := 64) (by decide) hw rfl h
  exact ⟨by omega, v.isLt, hval.symm⟩

private theorem bytesAt_of_repr {w hb hp ptr : Nat} {m0 : Nat → Nat} {k : ℕ+} {bs : List (BitVec 8)}
    (h : Repr w (@sEnc (atomicSig ℓ Pt) _) hb hp m0 (B (ℓ := ℓ) (Pt := Pt) k) bs ptr) : BytesAt w hb hp m0 ptr bs := by
  obtain ⟨_, hf, hblob⟩ := h
  change Fits w (BitCodec.encode bs).length at hf
  rw [encode_bytes_length] at hf
  exact ⟨hblob, hf⟩

private theorem optAt_of_repr {w hb hp ptr : Nat} {m0 : Nat → Nat} {t : Ty (atomicSig ℓ Pt)}
    {α : Type} {f : t.denote → α} {P : Nat → α → Prop}
    (hP : ∀ x p, Repr w (@sEnc (atomicSig ℓ Pt) _) hb hp m0 t x p → P p (f x)) :
    ∀ (o? : Option t.denote), Repr w (@sEnc (atomicSig ℓ Pt) _) hb hp m0 (.opt t) o? ptr → OptAt P hp m0 ptr (o?.map f)
  | none, h => h
  | some x, ⟨hpos, _, hlt, hx⟩ => ⟨hpos, by omega, hP x (m0 ptr) hx⟩

private theorem listAt_of_repr {w hb hp ptr : Nat} {m0 : Nat → Nat} {t : Ty (atomicSig ℓ Pt)}
    {α : Type} {f : t.denote → α} {P : Nat → α → Prop}
    (hP : ∀ x p, Repr w (@sEnc (atomicSig ℓ Pt) _) hb hp m0 t x p → P p (f x)) (xs : List t.denote)
    (h : Repr w (@sEnc (atomicSig ℓ Pt) _) hb hp m0 (.list t) xs ptr) : ListAt P w hp m0 ptr (xs.map f) := by
  obtain ⟨_, _, hhi, hlen, hflen, hcells⟩ := h
  refine ⟨by omega, by simp [hlen], by simpa using hflen, fun k hk => ?_⟩
  simp only [List.length_map] at hk
  obtain ⟨_, hc_hi, hrc⟩ := hcells k hk
  exact ⟨by omega, by simp only [List.getElem_map]; exact hP xs[k] _ hrc⟩

private theorem paramsAt_of_repr {w hb hp ptr : Nat} {m0 : Nat → Nat} (hw : 64 ≤ w)
    (pm : (spqrParamsT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : Repr w (@sEnc (atomicSig ℓ Pt) _) hb hp m0 (spqrParamsT (ℓ := ℓ) (Pt := Pt)) pm ptr) :
    ParamsAt hp m0 ptr (paramsDataOf pm) :=
  let ⟨_, _, hhi, h1, h2⟩ := h
  ⟨by omega, u32At_of_repr ℓ Pt hw h1, u32At_of_repr ℓ Pt hw h2⟩

private theorem dirAt_of_repr {w hb hp ptr : Nat} {m0 : Nat → Nat} (hw : 64 ≤ w)
    (d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : Repr w (@sEnc (atomicSig ℓ Pt) _) hb hp m0 (spqrDirT (ℓ := ℓ) (Pt := Pt)) d ptr) :
    DirAt w hb hp m0 ptr (dirDataOf d) := by
  obtain ⟨_, _, hp_hi, rCtr, _, _, hp1_hi, rNext, _, _, hp2_hi, rEnt, rTail⟩ := h
  exact ⟨m0 (ptr + 1), m0 (m0 (ptr + 1) + 1), by omega, by omega, by omega, rfl, rfl,
    u32At_of_repr ℓ Pt hw rCtr, bytesAt_of_repr ℓ Pt rNext,
    listAt_of_repr ℓ Pt (fun _ _ ⟨_, _, hhi, h1, h2⟩ => ⟨by omega, u32At_of_repr ℓ Pt hw h1, h2.2.2⟩) d.2.2.1 rEnt,
    bytesAt_of_repr ℓ Pt rTail⟩

public theorem extract_partsAt {w fp hp hb dst : Nat} {m0 : Nat → Nat}
    (hw : 64 ≤ w) (hdst : fp + (dst + 1) < hb) (hbh : hb ≤ hp)
    (v : ((atomicPureOps ℓ Pt).dom AtomicPureOp.spqrStateJoin).denote)
    (hR : Repr w (@sEnc (atomicSig ℓ Pt) _) hb hp m0
      ((atomicPureOps ℓ Pt).dom AtomicPureOp.spqrStateJoin) v (m0 (fp + (dst + 1)))) :
    PartsAt w fp hp hb dst m0 (partsDataOf v) := by
  obtain ⟨_, _, hp0_hi, rV1, _, _, hp1_hi, rVn, rCh⟩ := hR
  refine ⟨hdst, hbh, m0 (fp + (dst + 1)), m0 (m0 (fp + (dst + 1)) + 1), by omega, by omega, rfl, rfl,
    by simpa [partsDataOf] using optAt_of_repr ℓ Pt (f := id) (fun _ _ => bytesAt_of_repr ℓ Pt) v.1 rV1,
    optAt_of_repr ℓ Pt (fun vn _ ⟨_, _, hp_hi, rAuth, _, _, hp1_hi, rDir, _, _, hp2_hi, rMin, rCp⟩ =>
      ⟨m0 (_ + 1), m0 (m0 (_ + 1) + 1), by omega, by omega, by omega, rfl, rfl,
        bytesAt_of_repr ℓ Pt rAuth, u32At_of_repr ℓ Pt hw rDir, u32At_of_repr ℓ Pt hw rMin,
        optAt_of_repr ℓ Pt (fun pm _ => paramsAt_of_repr ℓ Pt hw pm) vn.2.2.2 rCp⟩) v.2.1 rVn,
    optAt_of_repr ℓ Pt (fun ch p ⟨_, _, hp_hi, rDir, _, _, hp1_hi, rCe, _, _, hp2_hi, rLks, _, _, hp3_hi, rNr, _, _, hp4_hi, rSe, rCp⟩ =>
      ⟨m0 (p + 1), m0 (m0 (p + 1) + 1), m0 (m0 (m0 (p + 1) + 1) + 1), m0 (m0 (m0 (m0 (p + 1) + 1) + 1) + 1),
        by omega, by omega, by omega, by omega, by omega, rfl, rfl, rfl, rfl,
        u32At_of_repr ℓ Pt hw rDir, u64At_of_repr ℓ Pt hw rCe,
        listAt_of_repr ℓ Pt (fun lk _ ⟨_, _, hhi, h1, h2⟩ =>
          ⟨by omega, optAt_of_repr ℓ Pt (fun d _ => dirAt_of_repr ℓ Pt hw d) lk.1 h1,
            optAt_of_repr ℓ Pt (fun d _ => dirAt_of_repr ℓ Pt hw d) lk.2 h2⟩) ch.2.2.1 rLks,
        bytesAt_of_repr ℓ Pt rNr, u64At_of_repr ℓ Pt hw rSe,
        optAt_of_repr ℓ Pt (fun pm _ => paramsAt_of_repr ℓ Pt hw pm) ch.2.2.2.2.2 rCp⟩) v.2.2 rCh⟩

private theorem finPost_of_join {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {cb : S.Base} (h : t = .base cb) (v : t.denote) {fp hp hb dst q0 f0 L k : Nat}
    {m0 : Nat → Nat} {bs : List Bool} {c c' : RAMCfg numRegs}
    (hbs : enc cb (castCodBase h v) = bs) (hL : bs.length = L) (hw : 0 < w) (hk : L + 13 ≤ k) (hfL : Fits w L)
    (hc : ProPre fp hp m0 q0 f0 c)
    (hJ : c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = (hp + 12) + 1 + wordsFor w L ∧
      (∀ x, x < hp → x ≠ fp + dst → c'.data.mem x = m0 x) ∧ c'.data.mem (fp + dst) = hp + 12 ∧
      BlobAt w c'.data.mem hb (c'.data.regs regHp) (hp + 12) bs) :
    c'.queries = c.queries ∧ FinPost w enc t hb dst k v c c' := by
  obtain ⟨hq, hfp, hhp, hm, _⟩ := hc
  obtain ⟨hq', hfp', hhp', hmem, hdst, hblob⟩ := hJ
  have hWl := wordsFor_le_self (w := w) (L := L) hw
  cases h
  dsimp only [castCodBase] at hbs
  refine ⟨by rw [hq', hq], by rw [hfp', hfp], by rw [hhp', hhp]; omega, by rw [hhp', hhp]; omega,
    fun a ha hne => by rw [hm]; rw [hhp] at ha; rw [hfp] at hne; exact hmem a ha hne, ?_⟩
  show 0 < _ ∧ Fits w _ ∧ BlobAt w _ hb _ _ _
  rw [hfp, hdst, hbs]
  exact ⟨by omega, by rw [hL]; exact hfL, hblob⟩

public theorem gen_spqrStateJoin {w B : Nat} {M : RAMMacros} {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.spqrStateJoin))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOK w M (@sEnc (atomicSig ℓ Pt) _) B (codeSpqrStateJoin w ga la) (la + 4221) (opReq ra)
      (fun ρ => Xa ρ + spqrJoinExtra (partsDataOf (a.eval ρ)))
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.spqrStateJoin a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp only [codeSpqrStateJoin, codeUn, List.length_append, hlA, spqrJoinFin_length],
    fun ρ => tA ρ + spqrJoinExtra (partsDataOf (a.eval ρ)),
    fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codeSpqrStateJoin, codeUn] at hblk
  refine ExprOK.unaryDet (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.spqrStateJoin a)
    a offs dst room oP la 4221 tA (fun ρ => spqrJoinExtra (partsDataOf (a.eval ρ))) (by omega)
    (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (fun _ h => h.1) fun ρ hb {ι} {spec} _ _ => ?_
  refine det_lift _ _ fun q0 fp hp m0 f0 ⟨c0, ⟨hq0, hfp0, hhp0, hm0, _⟩, ⟨_, _, _, hdr, hbh, hfit, _⟩, _, hR⟩ => ?_
  simp only [hfp0, hhp0, hm0] at hdr hbh hfit hR
  set v := a.eval ρ
  have L := extract_partsAt ℓ Pt hw (by omega) hbh v hR
  have hlen_bnd := encJoinRaw_len_bound L
  obtain ⟨g, hg⟩ := detTB_toDetB (spqrJoin_detTB (spec := spec) (w := w) (M := M) (p := p) dst (oP + la)
    (blk_r la hblk (hlA offs (dst + 1) oP)) fp hp hb m0 q0 f0 (partsDataOf v) L hw (by omega) hfit)
  set out := (encJoinRaw (partsDataOf v)).take spqrJoinCap
  have hout_le : out.length ≤ (encJoinRaw (partsDataOf v)).length := by dsimp only [out]; rw [List.length_take]; omega
  have hev : (@sEnc (atomicSig ℓ Pt) _) (.bytes 32)
      (castCodBase (tc := (atomicPureOps ℓ Pt).cod AtomicPureOp.spqrStateJoin) (c := .bytes 32) rfl
        ((atomicPureOps ℓ Pt).eval AtomicPureOp.spqrStateJoin v)) = BitCodec.encode out := by
    change BitCodec.encode (spqrJoinEval v) = BitCodec.encode out; rw [spqrJoinEval_eq]
  exact ⟨g, hg.mono' (fun _ hc => hc) (fun _ _ hc hJ =>
    finPost_of_join (t := (atomicPureOps ℓ Pt).cod AtomicPureOp.spqrStateJoin) (cb := .bytes 32) rfl
      ((atomicPureOps ℓ Pt).eval AtomicPureOp.spqrStateJoin v) hev (enc_len out) (by omega) (by omega)
      (fits_mono hfit (by omega)) hc hJ) le_rfl⟩

end Entry

/-! ## 3. Wide-field accounting & `TblBnd` -/

section Table

private theorem wideSum_spqrJoinFin {N w dst o : Nat} (hw : 64 ≤ w) (hN : 15 ≤ N) (hwN : w ≤ N)
    (hd : dst + 1 ≤ N) (ho : o + 4221 ≤ N) : wideSum N (spqrJoinFin w dst o) ≤ 40 := by widesum_auto

private theorem prevEntries_io_ge (ℓ : Nat) (Pt : Type) :
    ∀ es : List (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).denote,
      2000 * es.length ≤ 1377 * (es.map (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).io).sum
  | [] => by simp
  | e :: tl => by
      have := prevEntries_io_ge ℓ Pt tl
      have he : (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).io e = 3 := rfl
      rw [List.length_cons, List.map_cons, List.sum_cons, he]; omega

private theorem dir_io_ge (ℓ : Nat) (Pt : Type) (d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) :
    dirExtra (dirDataOf d) ≤ 1377 * (spqrDirT (ℓ := ℓ) (Pt := Pt)).io d := by
  obtain ⟨ctr, next, entries, tail⟩ := d
  have := prevEntries_io_ge ℓ Pt entries
  change 40 * next.length + 2000 * (entries.map prevEntryDataOf).length + 4000 ≤
    1377 * (1 + 1 + (1 + ((next.length + 31) / 32 + 1) +
      (1 + (1 + (entries.map (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).io).sum) + ((tail.length + 31) / 32 + 1))))
  rw [List.length_map]; omega

private theorem optDir_io_ge (ℓ : Nat) (Pt : Type) (d? : Option (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) :
    1277 + (d?.map dirDataOf).elim 100 dirExtra ≤ 1377 * (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io d? := by
  cases d? with
  | none => change 1277 + 100 ≤ 1377 * 1; omega
  | some d =>
    have := dir_io_ge ℓ Pt d
    change 1277 + dirExtra (dirDataOf d) ≤ 1377 * (1 + (spqrDirT (ℓ := ℓ) (Pt := Pt)).io d); omega

private theorem links_io_ge (ℓ : Nat) (Pt : Type) :
    ∀ lks : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote,
      1200 * lks.length + ((lks.map linkDataOf).map linkExtra).sum ≤
        1377 * (lks.map (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io).sum
  | [] => by simp
  | ⟨s?, r?⟩ :: tl => by
      have := links_io_ge ℓ Pt tl
      have := optDir_io_ge ℓ Pt s?
      have := optDir_io_ge ℓ Pt r?
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hlk : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io (s?, r?) =
          1 + (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io s? + (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io r? := rfl
      have hle : linkExtra (linkDataOf (s?, r?)) =
          1800 + (s?.map dirDataOf).elim 100 dirExtra + (r?.map dirDataOf).elim 100 dirExtra := by
        cases s? <;> cases r? <;> rfl
      rw [hlk, hle]; omega

private theorem spqrJoinExtra_le_io (ℓ : Nat) (Pt : Type)
    (v : ((atomicPureOps ℓ Pt).dom AtomicPureOp.spqrStateJoin).denote) :
    spqrJoinExtra (partsDataOf v) ≤ 1377 * 11200 + 1377 * (atomicPureOps ℓ Pt).ioW AtomicPureOp.spqrStateJoin v := by
  rcases v with ⟨v1?, vn?, ch?⟩
  have hdom_le : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).io (v1?, vn?, ch?) ≤
      (atomicPureOps ℓ Pt).ioW AtomicPureOp.spqrStateJoin (v1?, vn?, ch?) := Nat.le_add_right _ _
  have hv1 : v1Extra v1? ≤ 1000 + 1377 * (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io v1? := by
    cases v1? with
    | none => simp [v1Extra, Ty.io]
    | some bs => change 40 * bs.length + 1000 ≤ 1000 + 1377 * (1 + ((bs.length + 31) / 32 + 1)); omega
  have hvn : vnExtra (vn?.map vnDataOf) ≤ 3000 + 1377 * (Ty.opt (spqrVnT (ℓ := ℓ) (Pt := Pt))).io vn? := by
    cases vn? with
    | none => simp [vnExtra, Ty.io]
    | some vn =>
      obtain ⟨auth, dir, minV, cp?⟩ := vn
      change 40 * auth.length + 3000 ≤
        3000 + 1377 * (1 + (1 + ((auth.length + 31) / 32 + 1) +
          (1 + 1 + (1 + 1 + (Ty.opt (spqrParamsT (ℓ := ℓ) (Pt := Pt))).io cp?))))
      omega
  have hch : chExtra (ch?.map chainDataOf) ≤ 5000 + 1377 * (Ty.opt (spqrChainT (ℓ := ℓ) (Pt := Pt))).io ch? := by
    cases ch? with
    | none => simp [chExtra, Ty.io]
    | some ch =>
      obtain ⟨dir, ce, lks, nr, se, cp?⟩ := ch
      have := links_io_ge ℓ Pt lks
      change 40 * nr.length + 1200 * (lks.map linkDataOf).length + ((lks.map linkDataOf).map linkExtra).sum + 5000 ≤
        5000 + 1377 * (1 + (1 + 1 + (1 + 1 + (1 + (1 + (lks.map (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io).sum) +
          (1 + ((nr.length + 31) / 32 + 1) + (1 + 1 + (Ty.opt (spqrParamsT (ℓ := ℓ) (Pt := Pt))).io cp?))))))
      rw [List.length_map]; omega
  have hparts : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).io (v1?, vn?, ch?) =
      1 + (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io v1? +
        (1 + (Ty.opt (spqrVnT (ℓ := ℓ) (Pt := Pt))).io vn? + (Ty.opt (spqrChainT (ℓ := ℓ) (Pt := Pt))).io ch?) := rfl
  dsimp only [partsDataOf, spqrJoinExtra]; omega

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

@[expose] public def spqrStateJoinOp (w : Nat) : InlineOp (atomicPureOps ℓ Pt) AtomicPureOp.spqrStateJoin where
  code := codeSpqrStateJoin w; len := (· + 4221); req := opReq; x v := spqrJoinExtra (partsDataOf v)

@[expose] public def atomicSpqrStateJoinTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .spqrStateJoin => some (spqrStateJoinOp ℓ Pt w)
  | _ => none

omit [BitCodec Pt] in
private theorem atomicSpqrStateJoinTbl_supp (w : Nat) :
    ∀ o io, atomicSpqrStateJoinTbl ℓ Pt w o = some io → ∃ h : o = .spqrStateJoin, h ▸ io = spqrStateJoinOp ℓ Pt w := by
  intro o io h
  cases o with
  | spqrStateJoin => exact ⟨rfl, (Option.some.inj h).symm⟩
  | _ => cases h

public theorem atomicSpqrStateJoinTbl_OK (w B : Nat) (hw : 64 ≤ w) :
    (atomicSpqrStateJoinTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  singleTbl_OK (atomicSpqrStateJoinTbl_supp ℓ Pt w) fun _ _ a ga la ra Xa hA => gen_spqrStateJoin ℓ Pt hw a ga la ra Xa hA

public theorem gen_spqrStateJoin_OKT {w B : Nat} {M : RAMMacros}
    {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.spqrStateJoin))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B (codeSpqrStateJoin w ga la) (la + 4221) (opReq ra)
      (fun ρ => Xa ρ + spqrJoinExtra (partsDataOf (a.eval ρ)))
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.spqrStateJoin a) := by
  refine GenOKT.of_genOK (gen_spqrStateJoin ℓ Pt hw a ga la ra Xa hA.toGenOK) ?_
  refine genTouched_un (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.spqrStateJoin a) a
    (fun _ dst oF => spqrJoinFin w dst oF) 4221
    (fun ρ => spqrJoinExtra (partsDataOf (a.eval ρ))) hA le_rfl
    (fun _ => by simp only [Expr.cost, Nat.mul_add]; omega) (fun _ h => h.1) ?_
  intro p _ dst room oP hrf hblk ρ hb_base ι spec _ _ T c c' hpc ⟨hFP, _, hR⟩ hc'
  obtain ⟨_, _, _, hdr, hbh, hfit, _⟩ := hFP
  exact detTB_toBlockExitsTouched (spqrJoin_detTB (spec := spec) (M := M) dst (oP + la) hblk
    (c.data.regs regFp) (c.data.regs regHp) hb_base c.data.mem c.queries (c.data.regs xF)
    (partsDataOf (a.eval ρ)) (extract_partsAt ℓ Pt hw (by omega) hbh (a.eval ρ) hR)
    hw (by omega) hfit) T c c' hpc ⟨rfl, rfl, rfl, rfl, rfl⟩ hc'

public theorem spqrStateJoinOp_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (spqrStateJoinOp ℓ Pt w) :=
  fun _ _ a ga la ra Xa hA => gen_spqrStateJoin_OKT ℓ Pt hw a ga la ra Xa hA

public theorem atomicSpqrStateJoinTbl_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicSpqrStateJoinTbl ℓ Pt w) := by
  intro o io h
  cases o with
  | spqrStateJoin => cases h; exact spqrStateJoinOp_OKT ℓ Pt w B hw
  | _ => cases h

omit [BitCodec Pt] in
public theorem atomicSpqrStateJoinTbl_covers_spqrStateJoin (w : Nat) :
    (atomicSpqrStateJoinTbl ℓ Pt w).Covers AtomicPureOp.spqrStateJoin := by
  simp [InlineOps.InlineTbl.Covers, atomicSpqrStateJoinTbl]

omit [BitCodec Pt] in
public theorem atomicSpqrStateJoinTbl_bnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ o v, (atomicSpqrStateJoinTbl ℓ Pt w o).isSome = true → (atomicPureOps ℓ Pt).ioW o v ≤ s o v) :
    TblBnd (atomicSpqrStateJoinTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 4221 N (fun _ => 40) :=
  singleTbl_bnd (atomicSpqrStateJoinTbl_supp ℓ Pt w)
    (fun v => by
      have := hs .spqrStateJoin v rfl; have := spqrJoinExtra_le_io ℓ Pt v
      change spqrJoinExtra (partsDataOf v) ≤ 1377 * 11200 + 1377 * s AtomicPureOp.spqrStateJoin v
      omega)
    (fun ra => by show max 2 (ra + 1) ≤ ra + 7; omega) (fun _ => le_rfl)
    (fun _ _ _ _ hA => genW_mono_L
      (genW_un hA (fun _ _ _ hd ho => ⟨spqrJoinFin_length .., wideSum_spqrJoinFin hw hN hwN (by omega) ho⟩) le_rfl)
      (by omega))

end Table

end Computational.Proofs.WordRAM.Compile.InlineSpqrStateJoin
