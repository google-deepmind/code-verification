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

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineSpqrStateJoin

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits wordsFor)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps bits
  B U32 U64 BV256 spqrParamsT spqrVnT spqrPrevEntryT spqrDirT spqrEpochLinkT spqrChainT
  spqrStatePartsT spqrParamsOfV spqrVnOfV spqrDirOfV spqrChainOfV joinSpqrPrev spqrJoinEval)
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
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_bytes_length)
open Computational.Proofs.WordRAM.Compile.InlineConvOps (castCodBase)
open Computational.Proofs.WordRAM.Compile.InlineBytesOps (det_lift)
open Computational.Proofs.WordRAM.Compile.InlineScalarOps (blob_word)
open Computational.Proofs.WordRAM.Compile.InlineBeConvOps (toBEBytes4_eq)
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (ProPre)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (wordsFor_le_self)
open Computational.Proofs.WordRAM.Compile.Templates.Varint (vbyte vbyte_succ)
open Computational.Proofs.WordRAM.Compile.Templates.WrapPreKey (VSpec)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateJoin (leb leb_facts sext32 be4 le32
  ParamsData VnData PrevEntry DirData LinkData ChainData PartsData encU32Field encI32Field encU64Field
  encBytesUncond encBytesField encSubMsg encParamsRaw encOptParams encVnRaw encOptVn encPrev encDirRaw
  encOptDir encLinkRaw encLinks encChainRaw encOptChain encOptV1 encJoinRaw spqrJoinCap dirExtra
  linkExtra chExtra vnExtra v1Extra spqrJoinExtra U32At U64At BytesAt Key256At OptAt ListAt ParamsAt
  VnAt PrevEntryAt DirAt LinkAt ChainAt PartsAt encJoinRaw_len_bound spqrJoinFin spqrJoinFin_length spqrJoin_det)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline (blk_r singleTbl_OK singleTbl_bnd)

/-! ## 1. Wire bridge (`spqrJoinEval` = `(encJoinRaw ∘ partsDataOf).take spqrJoinCap`) -/

section WireBridge

set_option linter.unusedSimpArgs false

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

private theorem testBit_eq_div_mod (m k : Nat) : m.testBit k = decide ((m / 2 ^ k) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1 _, Nat.and_one_is_mod]
  have : (m / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  rcases h : (m / 2 ^ k) % 2 with _ | _ | n <;> first | rfl | omega

private theorem trunc8_or_0x80 (v : BitVec 64) : (v.truncate 8 ||| 0x80#8) = BitVec.ofNat 8 (v.toNat % 128 + 128) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat % 128 + 128 < 2 ^ 8), Nat.mod_eq_of_lt (by decide : 128 < 2 ^ 8)]
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or, Nat.testBit_mod_two_pow]
  by_cases hi : i < 8
  · simp only [hi, decide_true, Bool.true_and]
    rw [testBit_eq_div_mod, testBit_eq_div_mod, testBit_eq_div_mod, ← Bool.decide_or]
    apply decide_eq_decide.mpr; rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> omega
  · have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 8 ≤ i by omega)
    simp [hi, Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 128 < 2 ^ 8) hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : v.toNat % 128 + 128 < 2 ^ 8) hpow)]

private theorem vspec_unique {n : Nat} {a b : List (BitVec 8)} (ha : VSpec n a) (hb : VSpec n b) : a = b := by
  have hlen : a.length = b.length := by
    have := ha.len_pos; have := hb.len_pos; by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := ha.last_lt; have := hb.cont_ge (a.length - 1) (by omega); omega
    · have := hb.last_lt; have := ha.cont_ge (b.length - 1) (by omega); omega
  exact List.ext_getElem hlen fun j hj1 hj2 => BitVec.eq_of_toNat_eq (by rw [ha.bytes j hj1, hb.bytes j hj2])

private theorem vspec_singleton {n : Nat} (hn : n < 128) : VSpec n [BitVec.ofNat 8 n] :=
  ⟨by simp, fun j hj => by
      obtain rfl : j = 0 := by simp at hj; omega
      simp only [List.getElem_cons_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 256),
        vbyte, Nat.pow_zero, Nat.div_one, Nat.zero_add, Nat.pow_one, Nat.div_eq_of_lt hn]; omega,
   by simp [hn], fun _ hi => by simp at hi⟩

private theorem leb_of_lt {n : Nat} (hn : n < 128) : leb n = [BitVec.ofNat 8 n] :=
  vspec_unique (leb_facts n).1 (vspec_singleton hn)

private theorem encodeVarintAux_vspec : ∀ (fuel : Nat) (v : BitVec 64), v.toNat < 128 ^ (fuel + 1) →
    VSpec v.toNat (_root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux fuel v)
  | 0, v, hv => by
      rw [_root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux,
        show v.truncate 8 = BitVec.ofNat 8 v.toNat from BitVec.eq_of_toNat_eq (by simp)]
      exact vspec_singleton (by simpa using hv)
  | fuel + 1, v, hv => by
      rw [_root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux]
      have hlt_iff : (v < 0x80#64) ↔ v.toNat < 128 := BitVec.lt_def
      by_cases hlt : v.toNat < 128
      · simp only [hlt_iff.mpr hlt, ↓reduceIte]
        rw [show v.truncate 8 = BitVec.ofNat 8 v.toNat from BitVec.eq_of_toNat_eq (by simp)]
        exact vspec_singleton hlt
      · simp only [show ¬ (v < 0x80#64) from fun h => hlt (hlt_iff.mp h), ↓reduceIte]
        rw [trunc8_or_0x80]
        have hsh : (v >>> 7).toNat = v.toNat / 128 := by simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have ih := encodeVarintAux_vspec fuel (v >>> 7) (by rw [hsh]; rw [Nat.pow_succ'] at hv; omega)
        rw [hsh] at ih
        refine ⟨by simp, fun j hj => ?_, ?_, fun i hi => ?_⟩
        · rcases j with _ | j
          · simp only [List.getElem_cons_zero, BitVec.toNat_ofNat, vbyte, Nat.pow_zero, Nat.div_one, Nat.zero_add, Nat.pow_one]; omega
          · simp only [List.getElem_cons_succ]; rw [← vbyte_succ]; exact ih.bytes j (by simp at hj; omega)
        · simp only [List.length_cons, Nat.add_sub_cancel]
          have hm : (_root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux fuel (v >>> 7)).length =
              (_root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux fuel (v >>> 7)).length - 1 + 1 := by
            have := ih.len_pos; omega
          have hlast := ih.last_lt; rw [hm] at hlast ⊢; rwa [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
        · rcases i with _ | i
          · simp only [Nat.pow_zero, Nat.div_one]; omega
          · rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]; exact ih.cont_ge i (by simp at hi; omega)

theorem encodeVarint_eq_leb (v : BitVec 64) :
    _root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint v = leb v.toNat :=
  vspec_unique (encodeVarintAux_vspec 10 v (lt_trans v.isLt (by decide))) (leb_facts v.toNat).1

private theorem signExtend_32_64_toNat (v : BitVec 32) : (v.signExtend 64).toNat = sext32 v.toNat := by
  have hi : (v.signExtend 64).toInt = v.toInt := BitVec.toInt_signExtend_of_le (by decide)
  have := v.isLt; have := (v.signExtend 64).isLt; simp only [BitVec.toInt] at hi; unfold sext32; split_ifs at hi ⊢ <;> omega

private theorem joinSpqrPrev_eq (entries : List (BitVec 32 × BitVec 256)) (tail : List (BitVec 8)) :
    joinSpqrPrev entries tail = encPrev (entries.map prevEntryDataOf) tail := by
  unfold joinSpqrPrev encPrev; rw [List.flatMap_map]; congr 1
  refine List.flatMap_congr fun ⟨idx, key⟩ _ => ?_
  have hb (sh : Nat) : idx.extractLsb' sh 8 = BitVec.ofNat 8 ((idx.toNat / 2 ^ sh) % 256) :=
    BitVec.eq_of_toNat_eq (by simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow])
  dsimp only [prevEntryDataOf]; rw [toBEBytes4_eq, hb 24, hb 16, hb 8, hb 0]; simp [be4]; rfl

private theorem bv_ne_zero_beq {n : Nat} {v : BitVec n} (hv : v.toNat ≠ 0) : (v == BitVec.ofNat n 0) = false :=
  beq_eq_false_iff_ne.mpr fun h => hv (by rw [h]; simp)

private theorem encodeU32_eq {tag : BitVec 32} {tb : BitVec 8}
    (htag : _root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeKey tag .varint = [tb]) (v : BitVec 32) :
    _root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeUint32Field tag v = encU32Field tb v.toNat := by
  unfold _root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeUint32Field encU32Field
  by_cases hv : v.toNat = 0
  · have hv0 : v = 0#32 := BitVec.eq_of_toNat_eq hv; simp [hv0, hv]
  · have hze : (v.zeroExtend 64).toNat = v.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans v.isLt (by decide))]
    simp [bv_ne_zero_beq hv, hv, htag, encodeVarint_eq_leb, hze]

private theorem encodeU64_eq {tag : BitVec 32} {tb : BitVec 8}
    (htag : _root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeKey tag .varint = [tb]) (v : BitVec 64) :
    _root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeUint64Field tag v = encU64Field tb v.toNat := by
  unfold _root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeUint64Field encU64Field
  by_cases hv : v.toNat = 0
  · have hv0 : v = 0#64 := BitVec.eq_of_toNat_eq hv; simp [hv0, hv]
  · simp [bv_ne_zero_beq hv, hv, htag, encodeVarint_eq_leb]

private theorem encodeI32_eq {tag : BitVec 32} {tb : BitVec 8}
    (htag : _root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeKey tag .varint = [tb]) (v : BitVec 32) :
    _root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeInt32Field tag v = encI32Field tb v.toNat := by
  unfold _root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeInt32Field encI32Field
  by_cases hv : v.toNat = 0
  · have hv0 : v = 0#32 := BitVec.eq_of_toNat_eq hv; simp [hv0, hv]
  · simp [bv_ne_zero_beq hv, hv, htag, encodeVarint_eq_leb, signExtend_32_64_toNat]

private theorem encodeBytesField_eq {tag : BitVec 32} {tb : BitVec 8}
    (htag : _root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeKey tag .lengthDelimited = [tb]) (bs : List (BitVec 8)) :
    _root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeBytesField tag bs = encBytesField tb bs := by
  unfold _root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeBytesField _root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeBytesUncond encBytesField encBytesUncond
  rw [htag, encodeVarint_eq_leb]; rfl

private theorem or_two_mul8 (k : Nat) : (k * 8) ||| 2 = k * 8 + 2 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
  rcases i with _ | _ | i
  · rw [testBit_eq_div_mod, testBit_eq_div_mod, testBit_eq_div_mod, ← Bool.decide_or]; apply decide_eq_decide.mpr; omega
  · rw [testBit_eq_div_mod, testBit_eq_div_mod, testBit_eq_div_mod, ← Bool.decide_or]; apply decide_eq_decide.mpr; omega
  · have h2 : (2 : Nat).testBit (i + 2) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h2, Bool.or_false, testBit_eq_div_mod, testBit_eq_div_mod, show 2 ^ (i + 2) = 4 * 2 ^ i by rw [Nat.pow_add]; ring,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, show (k * 8 + 2) / 4 = (k * 8) / 4 by omega]

private theorem tag_varint (k : Nat) (hk : k < 16) :
    _root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeKey (BitVec.ofNat 32 k) .varint = [BitVec.ofNat 8 (8 * k)] := by
  unfold _root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeKey _root_.CryptoVerification.LibsignalSpqrV1.Proto.WireType.toU32
  rw [encodeVarint_eq_leb, show (((BitVec.ofNat 32 k <<< 3) ||| 0#32).zeroExtend 64).toNat = 8 * k by
      simp only [BitVec.or_zero, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; norm_num; omega,
    leb_of_lt (by omega)]

private theorem tag_lenDelim (k : Nat) (hk : k < 16) :
    _root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeKey (BitVec.ofNat 32 k) .lengthDelimited = [BitVec.ofNat 8 (8 * k + 2)] := by
  unfold _root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeKey _root_.CryptoVerification.LibsignalSpqrV1.Proto.WireType.toU32
  rw [encodeVarint_eq_leb, show (((BitVec.ofNat 32 k <<< 3) ||| 2#32).zeroExtend 64).toNat = 8 * k + 2 by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      rw [show (k % 2 ^ 32 * 2 ^ 3) % 2 ^ 32 = k * 8 by norm_num; omega, show (2 : Nat) % 2 ^ 32 = 2 by norm_num,
        or_two_mul8 k, Nat.mod_eq_of_lt (by omega)]; omega,
    leb_of_lt (by omega)]

private theorem encodeMessage_eq {M : Type} (encRaw : M → List (BitVec 8)) {tag : BitVec 32} {tb : BitVec 8}
    (htag : _root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeKey tag .lengthDelimited = [tb]) (m : M) :
    _root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage encRaw tag m = encSubMsg tb (encRaw m) := by
  unfold _root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage encSubMsg; dsimp only; rw [htag, encodeVarint_eq_leb]; rfl

private theorem foldr_append_eq_flatMap {α β : Type} (f : α → List β) :
    ∀ xs : List α, xs.foldr (fun x acc => f x ++ acc) [] = xs.flatMap f
  | [] => rfl
  | _ :: tl => by simp only [List.foldr_cons, List.flatMap_cons, foldr_append_eq_flatMap f tl]

private theorem encodeOptParams_eq {ℓ : Nat} {Pt : Type} {tag : BitVec 32} {tb : BitVec 8}
    (htag : _root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeKey tag .lengthDelimited = [tb])
    (cp? : Option (spqrParamsT (ℓ := ℓ) (Pt := Pt)).denote) :
    _root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage _root_.CryptoVerification.LibsignalSpqrV1.ChainParamsPB.encodeRaw tag
        (cp?.map spqrParamsOfV) = encOptParams tb (cp?.map paramsDataOf) := by
  cases cp? with
  | none => rfl
  | some p =>
    simp only [Option.map_some, _root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage, encOptParams,
      encodeMessage_eq _ htag, _root_.CryptoVerification.LibsignalSpqrV1.ChainParamsPB.encodeRaw, spqrParamsOfV,
      paramsDataOf, encParamsRaw, encodeU32_eq (tag_varint 1 (by decide)), encodeU32_eq (tag_varint 2 (by decide))]

private theorem encodeOptDir_eq {ℓ : Nat} {Pt : Type} {tag : BitVec 32} {tb : BitVec 8}
    (htag : _root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeKey tag .lengthDelimited = [tb])
    (d? : Option (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) :
    _root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage _root_.CryptoVerification.LibsignalSpqrV1.EpochDirectionPB.encodeRaw tag
        (d?.map spqrDirOfV) = encOptDir tb (d?.map dirDataOf) := by
  cases d? with
  | none => rfl
  | some d =>
    simp only [Option.map_some, _root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage, encOptDir,
      encodeMessage_eq _ htag, _root_.CryptoVerification.LibsignalSpqrV1.EpochDirectionPB.encodeRaw, spqrDirOfV, dirDataOf,
      encDirRaw, encodeU32_eq (tag_varint 1 (by decide)), encodeBytesField_eq (tag_lenDelim 2 (by decide)),
      encodeBytesField_eq (tag_lenDelim 3 (by decide)), joinSpqrPrev_eq]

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
        dsimp only [_root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage, encOptVn]
        rw [encodeMessage_eq _ (tag_lenDelim 1 (by decide))]
        simp only [_root_.CryptoVerification.LibsignalSpqrV1.VersionNegotiationPB.encodeRaw, spqrVnOfV, vnDataOf, encVnRaw,
          encodeBytesField_eq (tag_lenDelim 1 (by decide)), encodeI32_eq (tag_varint 2 (by decide)),
          encodeI32_eq (tag_varint 3 (by decide)), encodeOptParams_eq (tag_lenDelim 4 (by decide))]
    · cases ch? with
      | none => rfl
      | some ch =>
        rw [Option.map_some, Option.map_some]
        dsimp only [_root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage, encOptChain]
        rw [encodeMessage_eq _ (tag_lenDelim 2 (by decide))]
        dsimp only [_root_.CryptoVerification.LibsignalSpqrV1.ChainPB.encodeRaw, spqrChainOfV, chainDataOf, encChainRaw]
        have hlks : _root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeRepeatedMessage _root_.CryptoVerification.LibsignalSpqrV1.ChainEpochPB.encodeRaw 3#32
            (ch.2.2.1.map fun x => ({ send := x.1.map spqrDirOfV, recv := x.2.map spqrDirOfV } : _root_.CryptoVerification.LibsignalSpqrV1.ChainEpochPB)) =
            encLinks (ch.2.2.1.map linkDataOf) := by
          unfold _root_.CryptoVerification.LibsignalSpqrV1.Proto.encodeRepeatedMessage encLinks
          rw [foldr_append_eq_flatMap, List.flatMap_map, List.flatMap_map]
          refine List.flatMap_congr fun ⟨s?, r?⟩ _ => ?_
          rw [encodeMessage_eq _ (tag_lenDelim 3 (by decide))]
          simp only [_root_.CryptoVerification.LibsignalSpqrV1.ChainEpochPB.encodeRaw, linkDataOf, encLinkRaw,
            encodeOptDir_eq (tag_lenDelim 1 (by decide)), encodeOptDir_eq (tag_lenDelim 2 (by decide))]
        rw [hlks]
        simp only [encodeI32_eq (tag_varint 1 (by decide)), encodeU64_eq (tag_varint 2 (by decide)),
          encodeBytesField_eq (tag_lenDelim 4 (by decide)), encodeU64_eq (tag_varint 5 (by decide)),
          encodeOptParams_eq (tag_lenDelim 6 (by decide))]
  · cases v1? with
    | none => rfl
    | some v1Raw => simp only [encOptV1, encodeMessage_eq id (tag_lenDelim 3 (by decide)), encBytesUncond, id_eq]; rfl

end WireBridge

/-! ## 2. Layout extraction, `FinPost` at `hp + 12`, and `GenOK` -/

section Entry

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

@[expose] def codeSpqrStateJoin (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => spqrJoinFin w dst oF)

private theorem u32At_of_repr {w hb hp ptr : Nat} {m0 : Nat → Nat} (hw : 64 ≤ w) {v : BitVec 32}
    (h : Repr w (@sEnc (atomicSig ℓ Pt) _) hb hp m0 (U32 (ℓ := ℓ) (Pt := Pt)) v ptr) : U32At hp m0 ptr v.toNat := by
  obtain ⟨hx2, hval⟩ := blob_word (L := 32) (by decide) (by omega) rfl h; exact ⟨by omega, v.isLt, hval.symm⟩

private theorem u64At_of_repr {w hb hp ptr : Nat} {m0 : Nat → Nat} (hw : 64 ≤ w) {v : BitVec 64}
    (h : Repr w (@sEnc (atomicSig ℓ Pt) _) hb hp m0 (U64 (ℓ := ℓ) (Pt := Pt)) v ptr) : U64At hp m0 ptr v.toNat := by
  obtain ⟨hx2, hval⟩ := blob_word (L := 64) (by decide) hw rfl h; exact ⟨by omega, v.isLt, hval.symm⟩

private theorem bytesAt_of_repr {w hb hp ptr : Nat} {m0 : Nat → Nat} {k : ℕ+} {bs : List (BitVec 8)}
    (h : Repr w (@sEnc (atomicSig ℓ Pt) _) hb hp m0 (B (ℓ := ℓ) (Pt := Pt) k) bs ptr) : BytesAt w hb hp m0 ptr bs := by
  obtain ⟨_, hf, hblob⟩ := h; change Fits w (BitCodec.encode bs).length at hf; rw [encode_bytes_length] at hf; exact ⟨hblob, hf⟩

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
  simp only [List.length_map] at hk; obtain ⟨_, hc_hi, hrc⟩ := hcells k hk
  exact ⟨by omega, by simp only [List.getElem_map]; exact hP xs[k] _ hrc⟩

private theorem paramsAt_of_repr {w hb hp ptr : Nat} {m0 : Nat → Nat} (hw : 64 ≤ w)
    (pm : (spqrParamsT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : Repr w (@sEnc (atomicSig ℓ Pt) _) hb hp m0 (spqrParamsT (ℓ := ℓ) (Pt := Pt)) pm ptr) :
    ParamsAt hp m0 ptr (paramsDataOf pm) :=
  let ⟨_, _, hhi, h1, h2⟩ := h; ⟨by omega, u32At_of_repr ℓ Pt hw h1, u32At_of_repr ℓ Pt hw h2⟩

private theorem dirAt_of_repr {w hb hp ptr : Nat} {m0 : Nat → Nat} (hw : 64 ≤ w)
    (d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : Repr w (@sEnc (atomicSig ℓ Pt) _) hb hp m0 (spqrDirT (ℓ := ℓ) (Pt := Pt)) d ptr) :
    DirAt w hb hp m0 ptr (dirDataOf d) := by
  obtain ⟨_, _, hp_hi, rCtr, _, _, hp1_hi, rNext, _, _, hp2_hi, rEnt, rTail⟩ := h
  exact ⟨m0 (ptr + 1), m0 (m0 (ptr + 1) + 1), by omega, by omega, by omega, rfl, rfl,
    u32At_of_repr ℓ Pt hw rCtr, bytesAt_of_repr ℓ Pt rNext,
    listAt_of_repr ℓ Pt (fun _ _ ⟨_, _, hhi, h1, h2⟩ => ⟨by omega, u32At_of_repr ℓ Pt hw h1, h2.2.2⟩) d.2.2.1 rEnt,
    bytesAt_of_repr ℓ Pt rTail⟩

theorem extract_partsAt {w fp hp hb dst : Nat} {m0 : Nat → Nat}
    (hw : 64 ≤ w) (hdst : fp + (dst + 1) < hb) (hbh : hb ≤ hp)
    (v : ((atomicPureOps ℓ Pt).dom AtomicPureOp.spqrStateJoin).denote)
    (hR : Repr w (@sEnc (atomicSig ℓ Pt) _) hb hp m0
      ((atomicPureOps ℓ Pt).dom AtomicPureOp.spqrStateJoin) v (m0 (fp + (dst + 1)))) :
    PartsAt w fp hp hb dst m0 (partsDataOf v) := by
  obtain ⟨_, _, hp0_hi, rV1, _, _, hp1_hi, rVn, rCh⟩ := hR
  refine ⟨hdst, hbh, m0 (fp + (dst + 1)), m0 (m0 (fp + (dst + 1)) + 1), by omega, by omega, rfl, rfl,
    by simpa [partsDataOf] using optAt_of_repr ℓ Pt (f := id) (fun _ _ hbs => bytesAt_of_repr ℓ Pt hbs) v.1 rV1,
    optAt_of_repr ℓ Pt (fun vn _ ⟨_, _, hp_hi, rAuth, _, _, hp1_hi, rDir, _, _, hp2_hi, rMin, rCp⟩ =>
      ⟨m0 (_ + 1), m0 (m0 (_ + 1) + 1), by omega, by omega, by omega, rfl, rfl,
        bytesAt_of_repr ℓ Pt rAuth, u32At_of_repr ℓ Pt hw rDir, u32At_of_repr ℓ Pt hw rMin,
        optAt_of_repr ℓ Pt (fun pm _ hp' => paramsAt_of_repr ℓ Pt hw pm hp') vn.2.2.2 rCp⟩) v.2.1 rVn,
    optAt_of_repr ℓ Pt (fun ch p ⟨_, _, hp_hi, rDir, _, _, hp1_hi, rCe, _, _, hp2_hi, rLks, _, _, hp3_hi, rNr, _, _, hp4_hi, rSe, rCp⟩ =>
      ⟨m0 (p + 1), m0 (m0 (p + 1) + 1), m0 (m0 (m0 (p + 1) + 1) + 1), m0 (m0 (m0 (m0 (p + 1) + 1) + 1) + 1),
        by omega, by omega, by omega, by omega, by omega, rfl, rfl, rfl, rfl,
        u32At_of_repr ℓ Pt hw rDir, u64At_of_repr ℓ Pt hw rCe,
        listAt_of_repr ℓ Pt (fun lk _ ⟨_, _, hhi, h1, h2⟩ =>
          ⟨by omega, optAt_of_repr ℓ Pt (fun d _ hd => dirAt_of_repr ℓ Pt hw d hd) lk.1 h1,
            optAt_of_repr ℓ Pt (fun d _ hd => dirAt_of_repr ℓ Pt hw d hd) lk.2 h2⟩) ch.2.2.1 rLks,
        bytesAt_of_repr ℓ Pt rNr, u64At_of_repr ℓ Pt hw rSe,
        optAt_of_repr ℓ Pt (fun pm _ hp' => paramsAt_of_repr ℓ Pt hw pm hp') ch.2.2.2.2.2 rCp⟩) v.2.2 rCh⟩

private theorem finPost_of_join {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {cb : S.Base} (h : t = .base cb) (v : t.denote) {fp hp hb dst q0 f0 L k : Nat}
    {m0 : Nat → Nat} {bs : List Bool} {c c' : RAMCfg numRegs}
    (hbs : enc cb (castCodBase h v) = bs) (hL : bs.length = L) (hw : 0 < w) (hk : L + 13 ≤ k) (hfL : Fits w L)
    (hc : ProPre fp hp m0 q0 f0 c)
    (hJ : c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = (hp + 12) + 1 + wordsFor w L ∧
      (∀ x, x < hp → x ≠ fp + dst → c'.data.mem x = m0 x) ∧ c'.data.mem (fp + dst) = hp + 12 ∧
      BlobAt w c'.data.mem hb (c'.data.regs regHp) (hp + 12) bs) :
    c'.queries = c.queries ∧ FinPost w enc t hb dst k v c c' := by
  obtain ⟨hq, hfp, hhp, hm, _⟩ := hc; obtain ⟨hq', hfp', hhp', hmem, hdst, hblob⟩ := hJ
  have hWl := wordsFor_le_self (w := w) (L := L) hw
  cases h
  dsimp only [castCodBase] at hbs
  refine ⟨by rw [hq', hq], by rw [hfp', hfp], by rw [hhp', hhp]; omega, by rw [hhp', hhp]; omega,
    fun a ha hne => by rw [hm]; rw [hhp] at ha; rw [hfp] at hne; exact hmem a ha hne, ?_⟩
  show 0 < _ ∧ Fits w _ ∧ BlobAt w _ hb _ _ _
  rw [hfp, hdst, hbs]; exact ⟨by omega, by rw [hL]; exact hfL, hblob⟩

theorem gen_spqrStateJoin {w B : Nat} {M : RAMMacros} {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.spqrStateJoin))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOK w M (@sEnc (atomicSig ℓ Pt) _) B (codeSpqrStateJoin w ga la) (la + 4221) (opReq ra)
      (fun ρ => Xa ρ + spqrJoinExtra (partsDataOf (a.eval ρ)))
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.spqrStateJoin a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp only [codeSpqrStateJoin, codeUn, List.length_append, hlA, spqrJoinFin_length],
    fun ρ => tA ρ + spqrJoinExtra (partsDataOf (a.eval ρ)), fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codeSpqrStateJoin, codeUn] at hblk
  refine ExprOK.unaryDet (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.spqrStateJoin a)
    a offs dst room oP la 4221 tA (fun ρ => spqrJoinExtra (partsDataOf (a.eval ρ))) (by omega)
    (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (fun _ h => h.1) fun ρ hb {ι} {spec} _ _ => ?_
  refine det_lift _ _ fun q0 fp hp m0 f0 ⟨c0, ⟨hq0, hfp0, hhp0, hm0, _⟩, ⟨_, _, _, hdr, hbh, hfit, _⟩, _, hR⟩ => ?_
  simp only [hfp0, hhp0, hm0] at hdr hbh hfit hR
  set v := a.eval ρ; have hw0 : 0 < w := by omega
  have L := extract_partsAt ℓ Pt hw (by omega) hbh v hR
  have hlen_bnd := encJoinRaw_len_bound L
  obtain ⟨g, hg⟩ := spqrJoin_det (spec := spec) (w := w) (M := M) (p := p) dst (oP + la)
    (blk_r la hblk (hlA offs (dst + 1) oP)) fp hp hb m0 q0 f0 (partsDataOf v) L hw (by omega) hfit
  set out := (encJoinRaw (partsDataOf v)).take spqrJoinCap
  have hout_le : out.length ≤ (encJoinRaw (partsDataOf v)).length := by dsimp only [out]; rw [List.length_take]; omega
  have hev : (@sEnc (atomicSig ℓ Pt) _) (.bytes 32)
      (castCodBase (tc := (atomicPureOps ℓ Pt).cod AtomicPureOp.spqrStateJoin) (c := .bytes 32) rfl
        ((atomicPureOps ℓ Pt).eval AtomicPureOp.spqrStateJoin v)) = BitCodec.encode out := by
    change BitCodec.encode (spqrJoinEval v) = BitCodec.encode out; rw [spqrJoinEval_eq]
  exact ⟨g, hg.mono' (fun _ hc => hc) (fun _ _ hc hJ =>
    finPost_of_join (t := (atomicPureOps ℓ Pt).cod AtomicPureOp.spqrStateJoin) (cb := .bytes 32) rfl
      ((atomicPureOps ℓ Pt).eval AtomicPureOp.spqrStateJoin v) hev (enc_len out) hw0 (by omega) (fits_mono hfit (by omega)) hc hJ) le_rfl⟩

end Entry

/-! ## 3. Wide-field accounting & `TblBnd` -/

section Table

set_option linter.unusedSimpArgs false

private theorem bits_spqrJoinCap_le : bits spqrJoinCap ≤ 19 := by
  unfold bits
  have := Nat.log_lt_of_lt_pow (b := 2) (by unfold spqrJoinCap; decide) (by unfold spqrJoinCap; decide : spqrJoinCap < 2 ^ 19)
  omega

private theorem wideSum_spqrJoinFin {N w dst o : Nat} (hw : 64 ≤ w) (hN : 15 ≤ N) (hwN : w ≤ N)
    (hd : dst + 1 ≤ N) (ho : o + 4221 ≤ N) : wideSum N (spqrJoinFin w dst o) ≤ 40 := by widesum_auto

private theorem prevEntries_io_ge (ℓ : Nat) (Pt : Type) :
    ∀ es : List (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).denote,
      2000 * es.length ≤ 1377 * (es.map (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).io).sum
  | [] => by simp
  | e :: tl => by
      have := prevEntries_io_ge ℓ Pt tl; have he : (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).io e = 3 := rfl
      rw [List.length_cons, List.map_cons, List.sum_cons, he]; omega

private theorem dir_io_ge (ℓ : Nat) (Pt : Type) (d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) :
    dirExtra (dirDataOf d) ≤ 1377 * (spqrDirT (ℓ := ℓ) (Pt := Pt)).io d := by
  obtain ⟨ctr, next, entries, tail⟩ := d; have := prevEntries_io_ge ℓ Pt entries
  have hd : (spqrDirT (ℓ := ℓ) (Pt := Pt)).io (ctr, next, entries, tail) =
      1 + 1 + (1 + ((next.length + 31) / 32 + 1) +
        (1 + (1 + (entries.map (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).io).sum) + ((tail.length + 31) / 32 + 1))) := rfl
  rw [hd]; simp only [dirDataOf, dirExtra, List.length_map]; omega

private theorem links_io_ge (ℓ : Nat) (Pt : Type) :
    ∀ lks : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote,
      1200 * lks.length + ((lks.map linkDataOf).map linkExtra).sum ≤
        1377 * (lks.map (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io).sum
  | [] => by simp
  | ⟨s?, r?⟩ :: tl => by
      have ih := links_io_ge ℓ Pt tl
      have h0 : 1200 + linkExtra (linkDataOf (s?, r?)) ≤ 1377 * (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io (s?, r?) := by
        have hlk : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io (s?, r?) =
            1 + (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io s? + (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io r? := rfl
        rw [hlk]; cases s? <;> cases r?
        · change 1200 + (1800 + 100 + 100) ≤ 1377 * (1 + 1 + 1); omega
        · case none.some d2 => have := dir_io_ge ℓ Pt d2; change 1200 + (1800 + 100 + dirExtra (dirDataOf d2)) ≤ 1377 * (1 + 1 + (1 + (spqrDirT (ℓ := ℓ) (Pt := Pt)).io d2)); omega
        · case some.none d1 => have := dir_io_ge ℓ Pt d1; change 1200 + (1800 + dirExtra (dirDataOf d1) + 100) ≤ 1377 * (1 + (1 + (spqrDirT (ℓ := ℓ) (Pt := Pt)).io d1) + 1); omega
        · case some.some d1 d2 => have := dir_io_ge ℓ Pt d1; have := dir_io_ge ℓ Pt d2; change 1200 + (1800 + dirExtra (dirDataOf d1) + dirExtra (dirDataOf d2)) ≤ 1377 * (1 + (1 + (spqrDirT (ℓ := ℓ) (Pt := Pt)).io d1) + (1 + (spqrDirT (ℓ := ℓ) (Pt := Pt)).io d2)); omega
      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem spqrJoinExtra_le_io (ℓ : Nat) (Pt : Type)
    (v : ((atomicPureOps ℓ Pt).dom AtomicPureOp.spqrStateJoin).denote) :
    spqrJoinExtra (partsDataOf v) ≤ 1377 * 11200 + 1377 * (atomicPureOps ℓ Pt).ioW AtomicPureOp.spqrStateJoin v := by
  rcases v with ⟨v1?, vn?, ch?⟩
  have hdom_le : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).io (v1?, vn?, ch?) ≤
      (atomicPureOps ℓ Pt).ioW AtomicPureOp.spqrStateJoin (v1?, vn?, ch?) := by
    change (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).io (v1?, vn?, ch?) ≤ (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).io (v1?, vn?, ch?) + _; omega
  have hv1 : v1Extra v1? ≤ 1000 + 1377 * (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io v1? := by
    cases v1? with | none => simp [v1Extra, Ty.io] | some bs => change 40 * bs.length + 1000 ≤ 1000 + 1377 * (1 + ((bs.length + 31) / 32 + 1)); omega
  have hvn : vnExtra (vn?.map vnDataOf) ≤ 3000 + 1377 * (Ty.opt (spqrVnT (ℓ := ℓ) (Pt := Pt))).io vn? := by
    cases vn? with
    | none => simp [vnExtra, Ty.io]
    | some vn =>
      obtain ⟨auth, dir, minV, cp?⟩ := vn
      have hvn_io : (Ty.opt (spqrVnT (ℓ := ℓ) (Pt := Pt))).io (some (auth, dir, minV, cp?)) =
          1 + (1 + ((auth.length + 31) / 32 + 1) + (1 + 1 + (1 + 1 + (Ty.opt (spqrParamsT (ℓ := ℓ) (Pt := Pt))).io cp?))) := rfl
      rw [hvn_io]; simp only [Option.map_some, vnDataOf, vnExtra]; omega
  have hch : chExtra (ch?.map chainDataOf) ≤ 5000 + 1377 * (Ty.opt (spqrChainT (ℓ := ℓ) (Pt := Pt))).io ch? := by
    cases ch? with
    | none => simp [chExtra, Ty.io]
    | some ch =>
      obtain ⟨dir, ce, lks, nr, se, cp?⟩ := ch
      have := links_io_ge ℓ Pt lks
      have hch_io : (Ty.opt (spqrChainT (ℓ := ℓ) (Pt := Pt))).io (some (dir, ce, lks, nr, se, cp?)) =
          1 + (1 + 1 + (1 + 1 + (1 + (1 + (lks.map (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io).sum) +
            (1 + ((nr.length + 31) / 32 + 1) + (1 + 1 + (Ty.opt (spqrParamsT (ℓ := ℓ) (Pt := Pt))).io cp?))))) := rfl
      rw [hch_io]; simp only [Option.map_some, chainDataOf, chExtra, List.length_map]; omega
  have hparts : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).io (v1?, vn?, ch?) =
      1 + (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io v1? +
        (1 + (Ty.opt (spqrVnT (ℓ := ℓ) (Pt := Pt))).io vn? + (Ty.opt (spqrChainT (ℓ := ℓ) (Pt := Pt))).io ch?) := rfl
  dsimp only [partsDataOf, spqrJoinExtra]; omega

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

@[expose] def spqrStateJoinOp (w : Nat) : InlineOp (atomicPureOps ℓ Pt) AtomicPureOp.spqrStateJoin where
  code := codeSpqrStateJoin w; len := (· + 4221); req := opReq; x v := spqrJoinExtra (partsDataOf v)

@[expose] def atomicSpqrStateJoinTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .spqrStateJoin => some (spqrStateJoinOp ℓ Pt w)
  | _ => none

omit [BitCodec Pt] in
private theorem atomicSpqrStateJoinTbl_supp (w : Nat) :
    ∀ o io, atomicSpqrStateJoinTbl ℓ Pt w o = some io → ∃ h : o = .spqrStateJoin, h ▸ io = spqrStateJoinOp ℓ Pt w := by
  intro o io h; cases o <;> simp only [atomicSpqrStateJoinTbl, reduceCtorEq, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩

theorem atomicSpqrStateJoinTbl_OK (w B : Nat) (hw : 64 ≤ w) :
    (atomicSpqrStateJoinTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  singleTbl_OK (atomicSpqrStateJoinTbl_supp ℓ Pt w) fun _ _ a ga la ra Xa hA => gen_spqrStateJoin ℓ Pt hw a ga la ra Xa hA

omit [BitCodec Pt] in
theorem atomicSpqrStateJoinTbl_covers_spqrStateJoin (w : Nat) :
    (atomicSpqrStateJoinTbl ℓ Pt w).Covers AtomicPureOp.spqrStateJoin := by
  simp [InlineOps.InlineTbl.Covers, atomicSpqrStateJoinTbl]

omit [BitCodec Pt] in
private theorem atomicSpqrStateJoinTbl_bnd_W (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ o v, (atomicSpqrStateJoinTbl ℓ Pt w o).isSome = true → (atomicPureOps ℓ Pt).ioW o v ≤ s o v)
    (W : AtomicPureOp → Nat) (hW : 40 ≤ W AtomicPureOp.spqrStateJoin) :
    TblBnd (atomicSpqrStateJoinTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 4221 N W :=
  singleTbl_bnd (atomicSpqrStateJoinTbl_supp ℓ Pt w)
    (fun v => by
      have := hs .spqrStateJoin v rfl; have := spqrJoinExtra_le_io ℓ Pt v
      have hc : (atomicPureOps ℓ Pt).cost AtomicPureOp.spqrStateJoin = 11200 := rfl
      show spqrJoinExtra (partsDataOf v) ≤ 1377 * (atomicPureOps ℓ Pt).cost AtomicPureOp.spqrStateJoin + 1377 * s AtomicPureOp.spqrStateJoin v
      rw [hc]; omega)
    (fun ra => by show max 2 (ra + 1) ≤ ra + 7; omega) (fun _ => le_rfl)
    (fun _ _ _ _ hA => genW_mono_L (genW_un hA (fun _ _ _ hd ho => ⟨spqrJoinFin_length .., wideSum_spqrJoinFin hw hN hwN (by omega) ho⟩) le_rfl) (by omega))

omit [BitCodec Pt] in
theorem atomicSpqrStateJoinTbl_bnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ o v, (atomicSpqrStateJoinTbl ℓ Pt w o).isSome = true → (atomicPureOps ℓ Pt).ioW o v ≤ s o v) :
    TblBnd (atomicSpqrStateJoinTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 4221 N (fun _ => 40) :=
  atomicSpqrStateJoinTbl_bnd_W ℓ Pt w hw hN hwN s hs _ le_rfl

omit [BitCodec Pt] in
theorem atomicSpqrStateJoinTbl_bnd_cost (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ o v, (atomicSpqrStateJoinTbl ℓ Pt w o).isSome = true → (atomicPureOps ℓ Pt).ioW o v ≤ s o v) :
    TblBnd (atomicSpqrStateJoinTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 4221 N (fun o => (atomicPureOps ℓ Pt).cost o) :=
  atomicSpqrStateJoinTbl_bnd_W ℓ Pt w hw hN hwN s hs _ (by show 40 ≤ 11200; omega)

end Table

end Computational.Proofs.WordRAM.Compile.InlineSpqrStateJoin
