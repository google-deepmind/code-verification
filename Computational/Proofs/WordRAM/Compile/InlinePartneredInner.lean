/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineWireInner  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineScalarOps  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-!
# Inline `partneredInnerBytes` (`.prod .bool (.prod U32 (.prod hdrT (B 32))) → .opt (B 32)`, lane L1b)

Untrusted. Macro-free Word-RAM entry for `AtomicPureOp.partneredInnerBytes` (`cost = 128`, `64 ≤ w`).
Total finisher length: `505` instructions; window `R = 7`; wide-bit cap `W = 1000`;
execution time `≤ 40 * c.length + 120000 ≤ 1377 * 128 + 1377 * ioW`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlinePartneredInner

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps
  PB PU32 B U32 hdrT hdrOfV e2eDecodePreKeyMsg e2eHdrOfPreKeyMsg e2eExpectedPreKeyMsg
  e2ePartneredInnerBytes)
open _root_.CryptoVerification.E2E (PreKeyMessageFields wirePrekey wireWhisper ofU8 toU8
  fitVec u8Vec vecU8 u32)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries exec_queries)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP FinW GenW genW_un)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (det_loopK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc det_param)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_ofU8 encode_pbytes_length)
open Computational.Proofs.WordRAM.Compile.InlineScalarOps (blob_word)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb unpackWords_eq_iff_sb
  testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2
  u3 u4 u5 copyLoop rdCode rd_det fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (wordsFor_le_self)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_take fl_drop SegSt seg_loop)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len enc_gD_fl enc_gD_last
  sb_blob_fl gD_take gD_drop blob_facts)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length
  loopT_const)
open Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps (whisper_flag_zero_iff
  whisperFinOpt whisperFinOpt_det)
open Computational.Proofs.WordRAM.Compile.Templates.PreKeyParse (e2eDecodePreKeyMsg_bytes
  eq_bytes_of_e2eDecodePreKeyMsg inner_len_lt_bytes rdVal_byte PkSt runFrom PkParsedSlots
  runFrom_pk_decode_some runFrom_pk_decode_none PkPreEnd PkRealizes pkParse pkParse_length
  pkParse_det det_seq_ex ite_else_blk ite_then_blk ite_true_ex ite_false_ex wideSum_pkParse)
open Computational.Proofs.WordRAM.Compile.InlineWireInner (wireInnerWhisperChk wireInnerNone
  wireInnerOptSetup wireInnerOptSetup_det wireInnerSome wireInnerOut wireInnerOut_length
  WireSelSt wireSelSt_goto sp_wireInnerOut)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline (blk_r blk_cast det_straight_both
  singleTbl_OK singleTbl_bnd)

/-! ## 1. Pure characterization of `e2ePartneredInnerBytes` & input layout -/

private theorem nat_or_eq_zero_iff {a b : Nat} : a ||| b = 0 ↔ a = 0 ∧ b = 0 :=
  ⟨fun h => ⟨Nat.eq_of_testBit_eq fun i => by
      have hi := congrArg (·.testBit i) h; simp [Nat.testBit_or] at hi; exact hi.1.trans (Nat.zero_testBit i).symm,
    Nat.eq_of_testBit_eq fun i => by
      have hi := congrArg (·.testBit i) h; simp [Nat.testBit_or] at hi; exact hi.2.trans (Nat.zero_testBit i).symm⟩,
   by rintro ⟨rfl, rfl⟩; rfl⟩

private theorem nat_xor_eq_zero_iff {a b : Nat} : a ^^^ b = 0 ↔ a = b :=
  ⟨fun h => Nat.eq_of_testBit_eq fun i => by
      have hi := congrArg (·.testBit i) h; simp [Nat.testBit_xor] at hi; exact hi,
   by rintro rfl; exact Nat.eq_of_testBit_eq fun i => by simp⟩

/-- Expected `idx`-th byte of `u8Vec N xs` (`xs[idx]` if `idx < xs.length`, else `0`). -/
@[expose] def expByte (xs : List UInt8) (idx : Nat) : Nat :=
  if h : idx < xs.length then (xs[idx]'h).toNat else 0

private theorem expByte_lt_256 (xs : List UInt8) (idx : Nat) : expByte xs idx < 256 := by
  unfold expByte; split_ifs with h
  · exact (xs[idx]'h).toBitVec.isLt
  · decide

private theorem u8Vec_getElem_toNat (N : Nat) (xs : List UInt8) {k : Nat} (hk : k < N) :
    ((u8Vec N xs).toList[k]'(by rw [(u8Vec N xs).toList_length]; exact hk)).toNat =
      expByte xs k := by
  have hge : (u8Vec N xs).toList[k]'(by rw [(u8Vec N xs).toList_length]; exact hk) =
      ((ofU8 xs ++ List.replicate N 0#8).take N)[k]'(by simp [hk]) := rfl
  rw [hge, List.getElem_take]; unfold expByte
  by_cases h : k < xs.length
  · simp only [h, ↓reduceDIte]; rw [List.getElem_append_left (by simpa [ofU8] using h)]; simp [ofU8]
  · simp only [h, ↓reduceDIte]; rw [List.getElem_append_right (by simp [ofU8]; omega), List.getElem_replicate]; rfl

private theorem u8Vec_eq_iff {N : Nat} (v : List.Vector (BitVec 8) N) (xs : List UInt8) :
    v = u8Vec N xs ↔
      ∀ k (hk : k < N), (v.toList[k]'(by rw [v.toList_length]; exact hk)).toNat = expByte xs k :=
  ⟨by rintro rfl k hk; exact u8Vec_getElem_toNat N xs hk, fun hall => List.Vector.eq _ _ <|
    List.ext_getElem (by rw [v.toList_length, (u8Vec N xs).toList_length]) fun k hk1 _ => by
      have hkN : k < N := by rw [← v.toList_length]; exact hk1
      exact BitVec.eq_of_toNat_eq ((hall k hkN).trans (u8Vec_getElem_toNat N xs hkN).symm)⟩

private theorem ofU8_toU8_id : ∀ bs : List (BitVec 8), ofU8 (toU8 bs) = bs
  | [] => rfl
  | b :: rest => by show (UInt8.ofBitVec b).toBitVec :: ofU8 (toU8 rest) = b :: rest; rw [UInt8.toBitVec_ofBitVec, ofU8_toU8_id]

private theorem toU8_ofU8_id : ∀ xs : List UInt8, toU8 (ofU8 xs) = xs
  | [] => rfl
  | x :: rest => by show UInt8.ofBitVec x.toBitVec :: toU8 (ofU8 rest) = x :: rest; rw [UInt8.ofBitVec_toBitVec, toU8_ofU8_id]

private theorem vecU8_eq_iff {N : Nat} (v : List.Vector (BitVec 8) N) (xs : List UInt8) :
    vecU8 v = xs ↔ xs.length = N ∧ v = u8Vec N xs := by
  constructor
  · rintro rfl
    refine ⟨by simp [vecU8, toU8, v.toList_length], List.Vector.eq _ _ ?_⟩
    show v.toList = (ofU8 (toU8 v.toList) ++ List.replicate N 0#8).take N
    rw [ofU8_toU8_id, List.take_append_of_le_length (by rw [v.toList_length]), List.take_of_length_le (by rw [v.toList_length])]
  · rintro ⟨hlen, rfl⟩
    have hlen' : (ofU8 xs).length = N := by simpa [ofU8] using hlen
    show toU8 ((ofU8 xs ++ List.replicate N 0#8).take N) = xs
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), toU8_ofU8_id]

/-- Single-byte mismatch accumulator update (`1 + 2 * msgByte` vs `1 + 2 * expByte`). -/
@[expose] def cmpStepAcc (bs : List (BitVec 8)) (pos : Nat) (xs : List UInt8) (idx acc : Nat) : Nat :=
  if h : pos + idx < bs.length then acc ||| ((1 + 2 * (bs[pos + idx]'h).toNat) ^^^ (1 + 2 * expByte xs idx)) else acc

/-- Prefix mismatch accumulator across `0 .. n - 1`. -/
@[expose] def cmpPrefixAcc (bs : List (BitVec 8)) (pos : Nat) (xs : List UInt8) : Nat → Nat → Nat
  | 0, acc0 => acc0
  | idx + 1, acc0 => cmpStepAcc bs pos xs idx (cmpPrefixAcc bs pos xs idx acc0)

private theorem cmpStepAcc_lt {w : Nat} (hw : 16 ≤ w) (bs : List (BitVec 8)) (pos : Nat)
    (xs : List UInt8) (idx : Nat) {acc : Nat} (hacc : acc < 2 ^ w) :
    cmpStepAcc bs pos xs idx acc < 2 ^ w := by
  unfold cmpStepAcc; split_ifs with h
  · have := (bs[pos + idx]'h).isLt; have := expByte_lt_256 xs idx
    exact Nat.or_lt_two_pow hacc (Nat.xor_lt_two_pow (fits_two_pow_le hw (by omega)) (fits_two_pow_le hw (by omega)))
  · exact hacc

theorem cmpPrefixAcc_lt {w : Nat} (hw : 16 ≤ w) (bs : List (BitVec 8)) (pos : Nat)
    (xs : List UInt8) : ∀ n {acc0 : Nat}, acc0 < 2 ^ w → cmpPrefixAcc bs pos xs n acc0 < 2 ^ w
  | 0, _, hacc => hacc
  | idx + 1, _, hacc => cmpStepAcc_lt hw bs pos xs idx (cmpPrefixAcc_lt hw bs pos xs idx hacc)

private theorem cmpPrefixAcc_eq_zero_iff (bs : List (BitVec 8)) (pos : Nat) (xs : List UInt8) :
    ∀ n (hle : pos + n ≤ bs.length) (acc0 : Nat),
      (cmpPrefixAcc bs pos xs n acc0 = 0 ↔
        acc0 = 0 ∧ ∀ j (hj : j < n), (bs[pos + j]'(by omega)).toNat = expByte xs j)
  | 0, _, acc0 => by simp [cmpPrefixAcc]
  | idx + 1, hle, acc0 => by
    have hpi : pos + idx < bs.length := by omega
    simp only [cmpPrefixAcc, cmpStepAcc, hpi, ↓reduceDIte, nat_or_eq_zero_iff,
      cmpPrefixAcc_eq_zero_iff bs pos xs idx (by omega) acc0, nat_xor_eq_zero_iff]
    refine ⟨fun ⟨⟨h0, hall⟩, hlast⟩ => ⟨h0, fun j hj => by
        by_cases hji : j < idx
        · exact hall j hji
        · obtain rfl : j = idx := by omega
          omega⟩,
      fun ⟨h0, hall⟩ => ⟨⟨h0, fun j hj => hall j (by omega)⟩, by have := hall idx (by omega); omega⟩⟩

private theorem cmpPrefixAcc_vec_eq_zero_iff {N : Nat} (bs : List (BitVec 8)) (pos : Nat)
    (v : List.Vector (BitVec 8) N) (xs : List UInt8)
    (hle : pos + N ≤ bs.length) (hslice : (bs.drop pos).take N = v.toList) (acc0 : Nat) :
    cmpPrefixAcc bs pos xs N acc0 = 0 ↔ acc0 = 0 ∧ v = u8Vec N xs := by
  have hget : ∀ k (hk : k < N), v.toList[k]'(by rw [v.toList_length]; exact hk) = bs[pos + k]'(by omega) := fun k hk => by
    have h1 : ((bs.drop pos).take N)[k]'(by simp [List.length_drop]; omega) =
        v.toList[k]'(by rw [v.toList_length]; exact hk) := by simp [hslice]
    rw [← h1, List.getElem_take, List.getElem_drop]
  rw [cmpPrefixAcc_eq_zero_iff bs pos xs N hle acc0, u8Vec_eq_iff]
  exact and_congr_right' ⟨fun hall k hk => by rw [hget k hk]; exact hall k hk,
    fun hall k hk => by rw [← hget k hk]; exact hall k hk⟩

@[expose] def opkHasOpt {α : Type} : Option α → Nat | none => 0 | some _ => 1
@[expose] def opkValBv : Option (BitVec 32) → Nat | none => 0 | some v => v.toNat
@[expose] def opkValU32 : Option UInt32 → Nat | none => 0 | some u => u.toNat

private theorem opkHasOpt_lt {α : Type} (o : Option α) : opkHasOpt o < 2 ^ 32 := by cases o <;> simp [opkHasOpt]
private theorem opkValBv_lt (o : Option (BitVec 32)) : opkValBv o < 2 ^ 32 := by cases o with | none => decide | some v => exact v.isLt
private theorem opkValU32_lt (o : Option UInt32) : opkValU32 o < 2 ^ 32 := by cases o with | none => decide | some u => exact u.toBitVec.isLt

/-- Initial scalar/header-length mismatch accumulator written to `mem[hp + 11]`. -/
@[expose] def partneredInitAcc (bobAcc : Bool) (regIdA : BitVec 32)
    (ikAPk ekAPk : List UInt8) (spkId : UInt32) (opkId? : Option UInt32)
    (pqspkId : UInt32) (kemCt : List UInt8) (m : PreKeyMessageFields) : Nat :=
  let bWord := if bobAcc then 1 else 0
  let regTerm := (1 - bWord) * (m.regId.toNat ^^^ regIdA.toNat)
  let spkDiff := m.spkId.toNat ^^^ spkId.toNat
  let opkHasDiff := opkHasOpt m.opkId ^^^ opkHasOpt opkId?
  let opkValDiff := opkValBv m.opkId ^^^ opkValU32 opkId?
  let pqspkDiff := m.kpkId.toNat ^^^ pqspkId.toNat
  let lenTerm := bWord * ((((9 * ikAPk.length + 1) ^^^ 289) |||
    ((9 * ekAPk.length + 1) ^^^ 289)) ||| ((9 * kemCt.length + 1) ^^^ 14113))
  (((((regTerm ||| spkDiff) ||| opkHasDiff) ||| opkValDiff) ||| pqspkDiff) ||| lenTerm)

/-- Final mismatch accumulator after all 3 `cmpU8Vec` passes (`ikAPk`, `ekAPk`, `kemCt`). -/
@[expose] def partneredFinalAcc (bs : List (BitVec 8)) (ikPos bkPos kyberPos : Nat)
    (bobAcc : Bool) (regIdA : BitVec 32) (ikAPk ekAPk : List UInt8) (spkId : UInt32)
    (opkId? : Option UInt32) (pqspkId : UInt32) (kemCt : List UInt8)
    (m : PreKeyMessageFields) : Nat :=
  let acc0 := partneredInitAcc bobAcc regIdA ikAPk ekAPk spkId opkId? pqspkId kemCt m
  let acc1 := cmpPrefixAcc bs ikPos ikAPk 32 acc0
  let acc2 := cmpPrefixAcc bs bkPos ekAPk 32 acc1
  cmpPrefixAcc bs kyberPos kemCt 1568 acc2

theorem partneredInitAcc_lt {w : Nat} (hw : 64 ≤ w) (bobAcc : Bool) (regIdA : BitVec 32)
    (ikAPk ekAPk : List UInt8) (spkId : UInt32) (opkId? : Option UInt32)
    (pqspkId : UInt32) (kemCt : List UInt8) (m : PreKeyMessageFields)
    (hLik : Fits w (9 * ikAPk.length + 1)) (hLek : Fits w (9 * ekAPk.length + 1))
    (hLkem : Fits w (9 * kemCt.length + 1)) :
    partneredInitAcc bobAcc regIdA ikAPk ekAPk spkId opkId? pqspkId kemCt m < 2 ^ w := by
  have h2_32 : 2 ^ 32 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlt32 : ∀ {x : Nat}, x < 2 ^ 32 → x < 2 ^ w := fun hx => lt_of_lt_of_le hx h2_32
  have hw16 : 16 ≤ w := by omega
  have hreg : (1 - (if bobAcc then 1 else 0)) * (m.regId.toNat ^^^ regIdA.toNat) < 2 ^ w := by
    have hx := hlt32 (Nat.xor_lt_two_pow m.regId.isLt regIdA.isLt)
    cases bobAcc
    · simpa using hx
    · simp
  have hlenM : (((9 * ikAPk.length + 1) ^^^ 289) ||| ((9 * ekAPk.length + 1) ^^^ 289)) |||
      ((9 * kemCt.length + 1) ^^^ 14113) < 2 ^ w :=
    Nat.or_lt_two_pow (Nat.or_lt_two_pow
      (Nat.xor_lt_two_pow hLik (fits_two_pow_le hw16 (by omega)))
      (Nat.xor_lt_two_pow hLek (fits_two_pow_le hw16 (by omega))))
      (Nat.xor_lt_two_pow hLkem (fits_two_pow_le hw16 (by omega)))
  have hlen : (if bobAcc then 1 else 0) * ((((9 * ikAPk.length + 1) ^^^ 289) |||
      ((9 * ekAPk.length + 1) ^^^ 289)) ||| ((9 * kemCt.length + 1) ^^^ 14113)) < 2 ^ w := by
    cases bobAcc
    · simp
    · simpa using hlenM
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow
    hreg (hlt32 (Nat.xor_lt_two_pow m.spkId.isLt spkId.toBitVec.isLt)))
    (hlt32 (Nat.xor_lt_two_pow (opkHasOpt_lt m.opkId) (opkHasOpt_lt opkId?))))
    (hlt32 (Nat.xor_lt_two_pow (opkValBv_lt m.opkId) (opkValU32_lt opkId?))))
    (hlt32 (Nat.xor_lt_two_pow m.kpkId.isLt pqspkId.toBitVec.isLt))) hlen

private theorem opk_exp_eq_iff (opkM : Option (BitVec 32)) (opkH : Option UInt32) :
    opkM = opkH.map (fun id => BitVec.ofNat 32 id.toNat) ↔
      opkHasOpt opkM = opkHasOpt opkH ∧ opkValBv opkM = opkValU32 opkH := by
  cases opkM <;> cases opkH <;> simp [opkHasOpt, opkValBv, opkValU32]
  case some.some v u => exact ⟨fun h => by subst h; rfl, fun h => BitVec.eq_of_toNat_eq h⟩

private theorem opk_u32_eq_iff (opkM : Option (BitVec 32)) (opkH : Option UInt32) :
    opkM.map u32 = opkH ↔ opkHasOpt opkM = opkHasOpt opkH ∧ opkValBv opkM = opkValU32 opkH := by
  cases opkM <;> cases opkH <;> simp [opkHasOpt, opkValBv, opkValU32]
  case some.some v u => exact ⟨by rintro rfl; rfl, fun h => UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)⟩

private theorem partneredFinalAcc_zero_iff (bs : List (BitVec 8)) (ikPos bkPos kyberPos : Nat)
    (bobAcc : Bool) (regIdA : BitVec 32) (ikAPk ekAPk : List UInt8) (spkId : UInt32)
    (opkId? : Option UInt32) (pqspkId : UInt32) (kemCt : List UInt8)
    (m : PreKeyMessageFields) (hdec : e2eDecodePreKeyMsg bs = some m)
    (hik_le : ikPos + 32 ≤ bs.length) (hik_sl : (bs.drop ikPos).take 32 = m.idPub.toList)
    (hbk_le : bkPos + 32 ≤ bs.length) (hbk_sl : (bs.drop bkPos).take 32 = m.baseKey.toList)
    (hct_le : kyberPos + 1568 ≤ bs.length) (hct_sl : (bs.drop kyberPos).take 1568 = m.kyberCt.toList) :
    let sh : SignalPqxdh.HandshakeHdr := ⟨ikAPk, ekAPk, spkId, opkId?, pqspkId, kemCt⟩
    (partneredFinalAcc bs ikPos bkPos kyberPos bobAcc regIdA ikAPk ekAPk spkId opkId? pqspkId kemCt m = 0 ↔
      if !bobAcc then (bs == wirePrekey :: (e2eExpectedPreKeyMsg regIdA sh m.inner).bytes) = true
      else (e2eHdrOfPreKeyMsg m == sh) = true) := by
  intro sh
  unfold partneredFinalAcc partneredInitAcc; dsimp only
  rw [cmpPrefixAcc_vec_eq_zero_iff bs kyberPos m.kyberCt kemCt hct_le hct_sl,
    cmpPrefixAcc_vec_eq_zero_iff bs bkPos m.baseKey ekAPk hbk_le hbk_sl,
    cmpPrefixAcc_vec_eq_zero_iff bs ikPos m.idPub ikAPk hik_le hik_sl]
  have hbs := eq_bytes_of_e2eDecodePreKeyMsg hdec
  cases bobAcc with
  | false =>
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, Nat.one_mul,
      Nat.zero_mul, Nat.or_zero, nat_or_eq_zero_iff, nat_xor_eq_zero_iff, beq_iff_eq]
    have hbytes_iff : bs = wirePrekey :: (e2eExpectedPreKeyMsg regIdA sh m.inner).bytes ↔
        m = e2eExpectedPreKeyMsg regIdA sh m.inner :=
      ⟨fun h => Option.some.inj (by have h1 := e2eDecodePreKeyMsg_bytes (e2eExpectedPreKeyMsg regIdA sh m.inner); rw [← h, hdec] at h1; exact h1),
       fun h => by rw [← h, hbs]⟩
    rw [hbytes_iff]
    refine ⟨fun ⟨⟨⟨⟨⟨⟨⟨hreg, hspk⟩, hopkH⟩, hopkV⟩, hpq⟩, hik⟩, hbk⟩, hct⟩ => by
        cases m; simp only [e2eExpectedPreKeyMsg, PreKeyMessageFields.mk.injEq]
        exact ⟨BitVec.eq_of_toNat_eq hreg, (opk_exp_eq_iff _ _).mpr ⟨hopkH, hopkV⟩,
          BitVec.eq_of_toNat_eq (by change _ = (BitVec.ofNat 32 spkId.toNat).toNat; rw [hspk, BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt spkId.toBitVec.isLt).symm),
          BitVec.eq_of_toNat_eq (by change _ = (BitVec.ofNat 32 pqspkId.toNat).toNat; rw [hpq, BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt pqspkId.toBitVec.isLt).symm),
          hct, hbk, hik, trivial⟩,
      fun hm => by
        have hreg := congrArg PreKeyMessageFields.regId hm
        have hopk := (opk_exp_eq_iff m.opkId opkId?).mp (by simpa [e2eExpectedPreKeyMsg] using congrArg PreKeyMessageFields.opkId hm)
        exact ⟨⟨⟨⟨⟨⟨⟨by simp [e2eExpectedPreKeyMsg] at hreg; rw [hreg],
          by simpa [e2eExpectedPreKeyMsg, Nat.mod_eq_of_lt spkId.toBitVec.isLt] using congrArg (fun x => x.spkId.toNat) hm⟩,
          hopk.1⟩, hopk.2⟩,
          by simpa [e2eExpectedPreKeyMsg, Nat.mod_eq_of_lt pqspkId.toBitVec.isLt] using congrArg (fun x => x.kpkId.toNat) hm⟩,
          by simpa [e2eExpectedPreKeyMsg] using congrArg PreKeyMessageFields.idPub hm⟩,
          by simpa [e2eExpectedPreKeyMsg] using congrArg PreKeyMessageFields.baseKey hm⟩,
          by simpa [e2eExpectedPreKeyMsg] using congrArg PreKeyMessageFields.kyberCt hm⟩⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.zero_mul,
      Nat.zero_or, Nat.one_mul, nat_or_eq_zero_iff, nat_xor_eq_zero_iff, beq_iff_eq]
    refine ⟨fun ⟨⟨⟨⟨⟨⟨⟨hspk, hopkH⟩, hopkV⟩, hpq⟩, ⟨hlik, hlek⟩, hlct⟩, hik⟩, hbk⟩, hct⟩ => by
        simp only [e2eHdrOfPreKeyMsg, sh, SignalPqxdh.HandshakeHdr.mk.injEq]
        exact ⟨(vecU8_eq_iff m.idPub ikAPk).mpr ⟨by omega, hik⟩, (vecU8_eq_iff m.baseKey ekAPk).mpr ⟨by omega, hbk⟩,
          UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hspk), (opk_u32_eq_iff m.opkId opkId?).mpr ⟨hopkH, hopkV⟩,
          UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hpq), (vecU8_eq_iff m.kyberCt kemCt).mpr ⟨by omega, hct⟩⟩,
      fun hhdr => by
        obtain ⟨hik_len, hik⟩ := (vecU8_eq_iff m.idPub ikAPk).mp (by simpa [e2eHdrOfPreKeyMsg] using congrArg SignalPqxdh.HandshakeHdr.ikAPk hhdr)
        obtain ⟨hek_len, hbk⟩ := (vecU8_eq_iff m.baseKey ekAPk).mp (by simpa [e2eHdrOfPreKeyMsg] using congrArg SignalPqxdh.HandshakeHdr.ekAPk hhdr)
        obtain ⟨hct_len, hct⟩ := (vecU8_eq_iff m.kyberCt kemCt).mp (by simpa [e2eHdrOfPreKeyMsg] using congrArg SignalPqxdh.HandshakeHdr.kemCt hhdr)
        have hopk := (opk_u32_eq_iff m.opkId opkId?).mp (by simpa [e2eHdrOfPreKeyMsg] using congrArg SignalPqxdh.HandshakeHdr.opkId? hhdr)
        exact ⟨⟨⟨⟨⟨⟨⟨by simpa [e2eHdrOfPreKeyMsg, u32] using congrArg (fun x => x.spkId.toNat) hhdr,
          hopk.1⟩, hopk.2⟩,
          by simpa [e2eHdrOfPreKeyMsg, u32] using congrArg (fun x => x.pqspkId.toNat) hhdr⟩,
          ⟨by omega, by omega⟩, by omega⟩, hik⟩, hbk⟩, hct⟩⟩

theorem partnered_prekey_eval_some (ℓ : Nat) (Pt : Type)
    (bobAcc : Bool) (regIdA : BitVec 32)
    (hdr : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) (bs : List (BitVec 8))
    (m : PreKeyMessageFields) (ikPos bkPos kyberPos : Nat)
    (hdec : e2eDecodePreKeyMsg bs = some m)
    (hik_le : ikPos + 32 ≤ bs.length) (hik_sl : (bs.drop ikPos).take 32 = m.idPub.toList)
    (hbk_le : bkPos + 32 ≤ bs.length) (hbk_sl : (bs.drop bkPos).take 32 = m.baseKey.toList)
    (hct_le : kyberPos + 1568 ≤ bs.length) (hct_sl : (bs.drop kyberPos).take 1568 = m.kyberCt.toList)
    (hacc0 : partneredFinalAcc bs ikPos bkPos kyberPos bobAcc regIdA hdr.1 hdr.2.1 hdr.2.2.1
      hdr.2.2.2.1 hdr.2.2.2.2.1 hdr.2.2.2.2.2 m = 0) :
    (atomicPureOps ℓ Pt).eval .partneredInnerBytes (bobAcc, (regIdA, (hdr, bs))) =
      some m.inner := by
  obtain ⟨ikAPk, ekAPk, spkId, opkId?, pqspkId, kemCt⟩ := hdr
  have htake : m.inner.take bs.length = m.inner := List.take_of_length_le (Nat.le_of_lt (eq_bytes_of_e2eDecodePreKeyMsg hdec ▸ inner_len_lt_bytes m))
  have hcond := (partneredFinalAcc_zero_iff bs ikPos bkPos kyberPos bobAcc regIdA ikAPk ekAPk
    spkId opkId? pqspkId kemCt m hdec hik_le hik_sl hbk_le hbk_sl hct_le hct_sl).mp hacc0
  change e2ePartneredInnerBytes bobAcc regIdA (hdrOfV (ikAPk, (ekAPk, (spkId, (opkId?, (pqspkId, kemCt)))))) bs = some m.inner
  unfold e2ePartneredInnerBytes hdrOfV
  cases bobAcc <;> (simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcond ⊢; simp [hdec, hcond, htake])

theorem partnered_prekey_eval_none (ℓ : Nat) (Pt : Type)
    (bobAcc : Bool) (regIdA : BitVec 32)
    (hdr : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) (bs : List (BitVec 8))
    (m : PreKeyMessageFields) (ikPos bkPos kyberPos : Nat)
    (hdec : e2eDecodePreKeyMsg bs = some m)
    (hik_le : ikPos + 32 ≤ bs.length) (hik_sl : (bs.drop ikPos).take 32 = m.idPub.toList)
    (hbk_le : bkPos + 32 ≤ bs.length) (hbk_sl : (bs.drop bkPos).take 32 = m.baseKey.toList)
    (hct_le : kyberPos + 1568 ≤ bs.length) (hct_sl : (bs.drop kyberPos).take 1568 = m.kyberCt.toList)
    (hnz : partneredFinalAcc bs ikPos bkPos kyberPos bobAcc regIdA hdr.1 hdr.2.1 hdr.2.2.1
      hdr.2.2.2.1 hdr.2.2.2.2.1 hdr.2.2.2.2.2 m ≠ 0) :
    (atomicPureOps ℓ Pt).eval .partneredInnerBytes (bobAcc, (regIdA, (hdr, bs))) = none := by
  obtain ⟨ikAPk, ekAPk, spkId, opkId?, pqspkId, kemCt⟩ := hdr
  have hiff := partneredFinalAcc_zero_iff bs ikPos bkPos kyberPos bobAcc regIdA ikAPk ekAPk
    spkId opkId? pqspkId kemCt m hdec hik_le hik_sl hbk_le hbk_sl hct_le hct_sl
  change e2ePartneredInnerBytes bobAcc regIdA (hdrOfV (ikAPk, (ekAPk, (spkId, (opkId?, (pqspkId, kemCt)))))) bs = none
  unfold e2ePartneredInnerBytes hdrOfV
  cases bobAcc
  · have hf : (bs == wirePrekey :: (e2eExpectedPreKeyMsg regIdA ⟨ikAPk, ekAPk, spkId, opkId?, pqspkId, kemCt⟩ m.inner).bytes) = false :=
      Bool.eq_false_iff.mpr fun ht => hnz (hiff.mpr (by simpa using ht))
    simp [hdec, hf]
  · have hf : (e2eHdrOfPreKeyMsg m == (⟨ikAPk, ekAPk, spkId, opkId?, pqspkId, kemCt⟩ : SignalPqxdh.HandshakeHdr)) = false :=
      Bool.eq_false_iff.mpr fun ht => hnz (hiff.mpr (by simpa using ht))
    simp [hdec, hf]

theorem partnered_nonprekey_eval_some (ℓ : Nat) (Pt : Type)
    (regIdA : BitVec 32) (hdr : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) (body : List (BitVec 8))
    (hdec : e2eDecodePreKeyMsg (wireWhisper :: body) = none) :
    (atomicPureOps ℓ Pt).eval .partneredInnerBytes (true, (regIdA, (hdr, wireWhisper :: body))) =
      some body := by
  change e2ePartneredInnerBytes true regIdA (hdrOfV hdr) (wireWhisper :: body) = some body
  simp [e2ePartneredInnerBytes, hdec]

theorem partnered_nonprekey_eval_none (ℓ : Nat) (Pt : Type)
    (bobAcc : Bool) (regIdA : BitVec 32)
    (hdr : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) (bs : List (BitVec 8))
    (hdec : e2eDecodePreKeyMsg bs = none)
    (hno : ¬ (bobAcc = true ∧ ∃ body, bs = wireWhisper :: body)) :
    (atomicPureOps ℓ Pt).eval .partneredInnerBytes (bobAcc, (regIdA, (hdr, bs))) = none := by
  change e2ePartneredInnerBytes bobAcc regIdA (hdrOfV hdr) bs = none
  unfold e2ePartneredInnerBytes
  cases bobAcc with
  | false => simp [hdec]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdec]
    cases bs with | nil => rfl | cons t body =>
      by_cases ht : t = wireWhisper
      · exact (hno ⟨rfl, body, congrArg (· :: body) ht⟩).elim
      · simp [ht]

/-- Pointer-chain accessors on `m0` starting at `root = m0 (fp + (dst + 1))`. -/
@[expose] def partP1   (m0 : Nat → Nat) (root : Nat) : Nat := m0 (root + 1)
@[expose] def partPReg (m0 : Nat → Nat) (root : Nat) : Nat := m0 (partP1 m0 root)
@[expose] def partP2   (m0 : Nat → Nat) (root : Nat) : Nat := m0 (partP1 m0 root + 1)
@[expose] def partPHdr (m0 : Nat → Nat) (root : Nat) : Nat := m0 (partP2 m0 root)
@[expose] def partXC   (m0 : Nat → Nat) (root : Nat) : Nat := m0 (partP2 m0 root + 1)
@[expose] def partPIk  (m0 : Nat → Nat) (root : Nat) : Nat := m0 (partPHdr m0 root)
@[expose] def partH1   (m0 : Nat → Nat) (root : Nat) : Nat := m0 (partPHdr m0 root + 1)
@[expose] def partPEk  (m0 : Nat → Nat) (root : Nat) : Nat := m0 (partH1 m0 root)
@[expose] def partH2   (m0 : Nat → Nat) (root : Nat) : Nat := m0 (partH1 m0 root + 1)
@[expose] def partPSpk (m0 : Nat → Nat) (root : Nat) : Nat := m0 (partH2 m0 root)
@[expose] def partH3   (m0 : Nat → Nat) (root : Nat) : Nat := m0 (partH2 m0 root + 1)
@[expose] def partPOpk (m0 : Nat → Nat) (root : Nat) : Nat := m0 (partH3 m0 root)
@[expose] def partH4   (m0 : Nat → Nat) (root : Nat) : Nat := m0 (partH3 m0 root + 1)
@[expose] def partPPq  (m0 : Nat → Nat) (root : Nat) : Nat := m0 (partH4 m0 root)
@[expose] def partPKem (m0 : Nat → Nat) (root : Nat) : Nat := m0 (partH4 m0 root + 1)

/-- Flattened pointer/blob/scalar facts unpacked from `Repr` of `.partneredInnerBytes`'s input. -/
structure PartDomLayout (w hbase hp root : Nat) (m0 : Nat → Nat)
    (bobAcc : Bool) (regIdA : BitVec 32)
    (ikAPk ekAPk : List UInt8) (spkId : UInt32) (opkId? : Option UInt32)
    (pqspkId : UInt32) (kemCt : List UInt8) (bs : List (BitVec 8)) : Prop where
  root_le   : root + 2 ≤ hp
  b_eq      : m0 root = if bobAcc then 1 else 0
  p1_le     : partP1 m0 root + 2 ≤ hp
  preg_le   : partPReg m0 root + 2 ≤ hp
  reg_val   : m0 (partPReg m0 root + 1) &&& 4294967295 = regIdA.toNat
  p2_le     : partP2 m0 root + 2 ≤ hp
  phdr_le   : partPHdr m0 root + 2 ≤ hp
  fit_bs    : Fits w (9 * bs.length + 1)
  blob_bs   : BlobAt w m0 hbase hp (partXC m0 root) (BitCodec.encode bs)
  pik_le    : partPIk m0 root + 1 ≤ hp
  pik_hdr   : m0 (partPIk m0 root) = 9 * ikAPk.length + 1
  fit_ik    : Fits w (9 * ikAPk.length + 1)
  blob_ik   : BlobAt w m0 hbase hp (partPIk m0 root) (BitCodec.encode (ofU8 ikAPk))
  h1_le     : partH1 m0 root + 2 ≤ hp
  pek_le    : partPEk m0 root + 1 ≤ hp
  pek_hdr   : m0 (partPEk m0 root) = 9 * ekAPk.length + 1
  fit_ek    : Fits w (9 * ekAPk.length + 1)
  blob_ek   : BlobAt w m0 hbase hp (partPEk m0 root) (BitCodec.encode (ofU8 ekAPk))
  h2_le     : partH2 m0 root + 2 ≤ hp
  pspk_le   : partPSpk m0 root + 2 ≤ hp
  spk_val   : m0 (partPSpk m0 root + 1) &&& 4294967295 = spkId.toNat
  h3_le     : partH3 m0 root + 2 ≤ hp
  opk_none  : opkId? = none → partPOpk m0 root = 0
  opk_some  : ∀ u, opkId? = some u →
                0 < partPOpk m0 root ∧ partPOpk m0 root + 1 ≤ hp ∧
                  m0 (partPOpk m0 root) + 2 ≤ hp ∧
                  m0 (m0 (partPOpk m0 root) + 1) &&& 4294967295 = u.toNat
  h4_le     : partH4 m0 root + 2 ≤ hp
  ppq_le    : partPPq m0 root + 2 ≤ hp
  pq_val    : m0 (partPPq m0 root + 1) &&& 4294967295 = pqspkId.toNat
  pkem_le   : partPKem m0 root + 1 ≤ hp
  pkem_hdr  : m0 (partPKem m0 root) = 9 * kemCt.length + 1
  fit_kem   : Fits w (9 * kemCt.length + 1)
  blob_kem  : BlobAt w m0 hbase hp (partPKem m0 root) (BitCodec.encode (ofU8 kemCt))

private theorem unpack_pbytes {ℓ : Nat} {Pt : Type} [BitCodec Pt] {w hbase hp ptr : Nat} {m0 : Nat → Nat}
    {n : ℕ+} {xs : List UInt8}
    (hR : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp m0 (.base (.pbytes n)) xs ptr) :
    ptr + 1 ≤ hp ∧ m0 ptr = 9 * xs.length + 1 ∧ Fits w (9 * xs.length + 1) ∧
      BlobAt w m0 hbase hp ptr (BitCodec.encode (ofU8 xs)) := by
  obtain ⟨_, hfit, hblob⟩ := hR
  have henc : @sEnc (atomicSig ℓ Pt) _ (.pbytes n) xs = BitCodec.encode (ofU8 xs) := (encode_ofU8 xs).symm
  have hlen : (@sEnc (atomicSig ℓ Pt) _ (.pbytes n) xs).length = 9 * xs.length + 1 := encode_pbytes_length xs
  exact ⟨by have := hblob.2.2.1; omega, hblob.1.trans hlen, hlen ▸ hfit, henc ▸ hblob⟩

theorem unpack_partnered_dom {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    {w hbase hp root : Nat} {m0 : Nat → Nat} (hw : 64 ≤ w)
    {bobAcc : Bool} {regIdA : BitVec 32}
    {hdr : (hdrT (ℓ := ℓ) (Pt := Pt)).denote} {bs : List (BitVec 8)}
    (hR : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp m0
      ((atomicPureOps ℓ Pt).dom .partneredInnerBytes) (bobAcc, (regIdA, (hdr, bs))) root) :
    PartDomLayout w hbase hp root m0 bobAcc regIdA hdr.1 hdr.2.1 hdr.2.2.1 hdr.2.2.2.1
      hdr.2.2.2.2.1 hdr.2.2.2.2.2 bs := by
  have hw32 : 32 ≤ w := by omega
  have hand32 : ∀ x : Nat, x &&& 4294967295 = x % 2 ^ 32 := fun x => Nat.and_two_pow_sub_one_eq_mod x 32
  obtain ⟨_, _, hroot_le, hbR, _, _, hp1_le, hregR, _, _, hp2_le,
    ⟨_, _, hphdr_le, hikR, _, _, hh1_le, hekR, _, _, hh2_le, hspkR, _, _, hh3_le, hopkR, _, _, hh4_le, hpqR, hkemR⟩,
    ⟨_, hfit_bs0, hblob_bs⟩⟩ := hR
  obtain ⟨hpreg_le, hreg_mod⟩ := blob_word (L := 32) (bv := regIdA) (by norm_num) hw32 rfl hregR
  obtain ⟨hpspk_le, hspk_mod⟩ := blob_word (L := 32) (bv := hdr.2.2.1.toBitVec) (by norm_num) hw32 rfl hspkR
  obtain ⟨hppq_le, hpq_mod⟩ := blob_word (L := 32) (bv := hdr.2.2.2.2.1.toBitVec) (by norm_num) hw32 rfl hpqR
  obtain ⟨hpik_le, hpik_hdr, hfit_ik, hblob_ik⟩ := unpack_pbytes hikR
  obtain ⟨hpek_le, hpek_hdr, hfit_ek, hblob_ek⟩ := unpack_pbytes hekR
  obtain ⟨hpkem_le, hpkem_hdr, hfit_kem, hblob_kem⟩ := unpack_pbytes hkemR
  exact
    { root_le := hroot_le, b_eq := hbR, p1_le := hp1_le, preg_le := hpreg_le,
      reg_val := by rw [hand32]; exact hreg_mod.symm, p2_le := hp2_le, phdr_le := hphdr_le,
      fit_bs := (enc_len bs) ▸ hfit_bs0, blob_bs := hblob_bs,
      pik_le := hpik_le, pik_hdr := hpik_hdr, fit_ik := hfit_ik, blob_ik := hblob_ik,
      h1_le := hh1_le, pek_le := hpek_le, pek_hdr := hpek_hdr, fit_ek := hfit_ek, blob_ek := hblob_ek,
      h2_le := hh2_le, pspk_le := hpspk_le, spk_val := by rw [hand32]; exact hspk_mod.symm,
      h3_le := hh3_le, opk_none := fun h => by rw [h] at hopkR; exact hopkR,
      opk_some := fun u h => by
        rw [h] at hopkR; obtain ⟨hp0, _, hp1, huR⟩ := hopkR
        obtain ⟨hpu_le, hu_mod⟩ := blob_word (L := 32) (bv := u.toBitVec) (by norm_num) hw32 rfl huR
        exact ⟨hp0, hp1, hpu_le, by rw [hand32]; exact hu_mod.symm⟩,
      h4_le := hh4_le, ppq_le := hppq_le, pq_val := by rw [hand32]; exact hpq_mod.symm,
      pkem_le := hpkem_le, pkem_hdr := hpkem_hdr, fit_kem := hfit_kem, blob_kem := hblob_kem }

private theorem sb_slice_eq {w : Nat} (hw0 : 0 < w) {m0 : Nat → Nat} {hb hp x pos : Nat}
    {bs slice : List (BitVec 8)} (hBlob : BlobAt w m0 hb hp x (BitCodec.encode bs))
    (hle : pos + slice.length ≤ bs.length) (hslice : (bs.drop pos).take slice.length = slice)
    {i : Nat} (hi : i < 9 * slice.length) :
    sb w m0 (x + 1) (9 * pos + i) = (BitCodec.encode slice).getD i false := by
  rw [sb_blob_fl hw0 hBlob (9 * pos + i) (by omega),
    ← gD_drop, ← fl_drop, ← gD_take (n := 9 * slice.length) hi, ← fl_take, hslice, ← enc_gD_fl slice hi]

private theorem whisper_and_lt (a : Nat) : a &&& 511 < 512 := lt_of_le_of_lt Nat.and_le_right (by norm_num)
private theorem whisper_xor_lt (a : Nat) : (a &&& 511) ^^^ 5 < 512 := Nat.xor_lt_two_pow (n := 9) (whisper_and_lt a) (by norm_num)

/-! ## 2. Code blocks -/

@[expose] def partX (n : Nat) : Nat := 40 * n + 120000

@[expose] def partLdX (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u5 1, .const u1 dst, .bin .add u1 regFp u1, .bin .add u1 u1 u5, .load u1 u1,
   .bin .add u1 u1 u5, .load u1 u1, .bin .add u1 u1 u5, .load u1 u1, .bin .add u1 u1 u5, .load xA u1]

@[expose] def partWhisperBob (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u5 1, .const u1 dst, .bin .add u1 regFp u1, .bin .add u1 u1 u5, .load u1 u1,
   .load u1 u1, .bin .sub u1 u5 u1, .bin .add u3 u3 u1]

@[expose] def partNonPrekey (dst : Nat) : List (RAMInstr numRegs) :=
  wireInnerWhisperChk ++ partWhisperBob dst

@[expose] def partUnpackA (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u5 1, .const u1 10, .bin .add u1 regHp u1, .store u1 xA,
   .const u1 dst, .bin .add u1 regFp u1, .bin .add u1 u1 u5, .load u1 u1, .load xS u1,
   .bin .add u1 u1 u5, .load u1 u1, .load u3 u1, .bin .add u3 u3 u5, .load u3 u3,
   .bin .add u1 u1 u5, .load u1 u1, .load xD u1, .const xP 4294967295, .bin .and u3 u3 xP,
   .const u2 6, .bin .add u2 regHp u2, .load u2 u2, .bin .xor u2 u2 u3,
   .bin .sub u3 u5 xS, .bin .mul xF u3 u2]

@[expose] def partUnpackIkEk : List (RAMInstr numRegs) :=
  [.const u4 3, .bin .add u4 regHp u4, .load u1 u4, .load u2 xD, .const u3 288,
   .const u4 14, .bin .add u4 regHp u4, .store u4 u1, .bin .add u4 u4 u5, .store u4 u2,
   .bin .add u4 u4 u5, .store u4 u3, .bin .add xD xD u5, .load xD xD,
   .const u1 2, .bin .add u1 regHp u1, .load u1 u1, .load u2 xD,
   .bin .add u4 u4 u5, .store u4 u1, .bin .add u4 u4 u5, .store u4 u2,
   .bin .add u4 u4 u5, .store u4 u3, .bin .add xD xD u5, .load xD xD]

@[expose] def partUnpackSpk : List (RAMInstr numRegs) :=
  [.load u1 xD, .bin .add u1 u1 u5, .load u1 u1, .bin .and u1 u1 xP,
   .const u2 7, .bin .add u2 regHp u2, .load u2 u2, .bin .xor u2 u2 u1, .bin .or xF xF u2,
   .bin .add xD xD u5, .load xD xD]

@[expose] def partUnpackOpkPre : List (RAMInstr numRegs) :=
  [.load u4 xD, .bin .add xD xD u5, .load xD xD, .const u2 0]

@[expose] def partOpkSome : List (RAMInstr numRegs) :=
  [.const u1 1, .load u3 u4, .bin .add u3 u3 u5, .load u3 u3, .bin .and u3 u3 xP]

@[expose] def partOpkNone : List (RAMInstr numRegs) := [.const u1 0, .const u3 0]

@[expose] def partUnpackOpkPost : List (RAMInstr numRegs) :=
  [.load u2 regHp, .bin .xor u1 u2 u1, .bin .or xF xF u1,
   .bin .add u2 regHp u5, .load u2 u2, .bin .xor u3 u2 u3, .bin .or xF xF u3]

@[expose] def partUnpackOpk (o : Nat) : List (RAMInstr numRegs) :=
  partUnpackOpkPre ++ iteCode (.eq u4 u2) partOpkSome partOpkNone (o + 4) ++ partUnpackOpkPost

@[expose] def partUnpackKem : List (RAMInstr numRegs) :=
  [.load u1 xD, .bin .add u1 u1 u5, .load u1 u1, .bin .and u1 u1 xP,
   .const u2 8, .bin .add u2 regHp u2, .load u2 u2, .bin .xor u2 u2 u1, .bin .or xF xF u2,
   .bin .add xD xD u5, .load xE xD, .const u1 9, .bin .add u1 regHp u1, .load u1 u1,
   .const u3 14112, .const u4 20, .bin .add u4 regHp u4, .store u4 u1,
   .bin .add u4 u4 u5, .store u4 xE, .bin .add u4 u4 u5, .store u4 u3]

@[expose] def partLenAndInit : List (RAMInstr numRegs) :=
  [.const u4 289, .const u1 15, .bin .add u1 regHp u1, .load u2 u1, .load u2 u2, .bin .xor u2 u2 u4,
   .const u3 3, .bin .add u1 u1 u3, .load u3 u1, .load u3 u3, .bin .xor u3 u3 u4, .bin .or u2 u2 u3,
   .load u3 xE, .const u4 14113, .bin .xor u3 u3 u4, .bin .or u2 u2 u3, .bin .mul u2 xS u2,
   .bin .or xF xF u2, .const u1 11, .bin .add u1 regHp u1, .store u1 xF,
   .const u1 0, .const u3 13, .bin .add u3 regHp u3, .store u3 u1, .const u2 9]

@[expose] def partScalars (dst o : Nat) : List (RAMInstr numRegs) :=
  partUnpackA dst ++ partUnpackIkEk ++ partUnpackSpk ++ partUnpackOpk (o + 62) ++
    partUnpackKem ++ partLenAndInit

@[expose] def cmpSaveU3 : List (RAMInstr numRegs) :=
  [.const u1 12, .bin .add u1 regHp u1, .store u1 u3]

@[expose] def cmpSwap : List (RAMInstr numRegs) :=
  [.copy u1 xA, .copy xA xD, .copy xD u1, .copy u1 xS, .copy xS xP, .copy xP u1]

@[expose] def cmpReadHdr : List (RAMInstr numRegs) := cmpSwap ++ rdCode ++ cmpSwap

@[expose] def cmpTail : List (RAMInstr numRegs) :=
  [.const u1 12, .bin .add u1 regHp u1, .load u1 u1, .bin .xor u3 u1 u3,
   .const u2 11, .bin .add u2 regHp u2, .load u4 u2, .bin .or u4 u4 u3, .store u2 u4,
   .const u5 9, .bin .add xP xP u5, .bin .add xS xS u5]

@[expose] def cmpBody (oB : Nat) : List (RAMInstr numRegs) :=
  rdCode ++ cmpSaveU3 ++ iteCode (.lt xP xF) [.const u3 1] cmpReadHdr (oB + 22) ++ cmpTail

@[expose] def cmpLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xS xE) (oL + 68 + 2) :: (cmpBody (oL + 1) ++ [.jump oL])

@[expose] def cmpOuterPre : List (RAMInstr numRegs) :=
  [.const u5 1, .const u3 10, .bin .add u3 regHp u3, .load xA u3,
   .const u3 14, .bin .add u3 regHp u3, .bin .add u3 u3 u1, .load xS u3,
   .bin .add u3 u3 u5, .load u4 u3, .bin .add u3 u3 u5, .load u3 u3, .bin .add xE xS u3,
   .load xF u4, .bin .sub xF xF u5, .bin .add xD u4 u5, .const xP 0]

@[expose] def cmpOuterStep : List (RAMInstr numRegs) :=
  [.const u3 13, .bin .add u3 regHp u3, .load u1 u3, .const u4 3, .bin .add u1 u1 u4,
   .store u3 u1, .const u2 9]

@[expose] def cmpOuterBody (oOB : Nat) : List (RAMInstr numRegs) :=
  cmpOuterPre ++ cmpLoop (oOB + 17) ++ cmpOuterStep

@[expose] def cmpOuterLoop (oO : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u1 u2) (oO + 94 + 2) :: (cmpOuterBody (oO + 1) ++ [.jump oO])

@[expose] def partPrekeyFinish : List (RAMInstr numRegs) :=
  [.const u1 10, .bin .add u1 regHp u1, .load xA u1, .const u1 4, .bin .add u1 regHp u1, .load xS u1,
   .const u1 5, .bin .add u1 regHp u1, .load u2 u1, .const u4 9, .bin .mul u2 u2 u4,
   .bin .add xE xS u2, .const u1 11, .bin .add u1 regHp u1, .load u3 u1]

@[expose] def partPrekey (dst oT : Nat) : List (RAMInstr numRegs) :=
  partScalars dst oT ++ cmpOuterLoop (oT + 130) ++ partPrekeyFinish

@[expose] def partSel (dst o : Nat) : List (RAMInstr numRegs) :=
  [.const u2 22] ++ iteCode (.eq xD u2) (partNonPrekey dst) (partPrekey dst (o + 18)) (o + 1)

@[expose] def partneredInnerFin (w dst oF : Nat) : List (RAMInstr numRegs) :=
  partLdX dst ++ pkParse w (oF + 11) ++ partSel dst (oF + 182) ++ wireInnerOut dst (oF + 441)

@[simp] theorem partLdX_length (dst : Nat) : (partLdX dst).length = 11 := rfl
@[simp] theorem partWhisperBob_length (dst : Nat) : (partWhisperBob dst).length = 8 := rfl
@[simp] theorem partNonPrekey_length (dst : Nat) : (partNonPrekey dst).length = 15 := rfl
@[simp] theorem partUnpackA_length (dst : Nat) : (partUnpackA dst).length = 25 := rfl
@[simp] theorem partUnpackIkEk_length : partUnpackIkEk.length = 26 := rfl
@[simp] theorem partUnpackSpk_length : partUnpackSpk.length = 11 := rfl
@[simp] theorem partUnpackOpkPre_length : partUnpackOpkPre.length = 4 := rfl
@[simp] theorem partOpkSome_length : partOpkSome.length = 5 := rfl
@[simp] theorem partOpkNone_length : partOpkNone.length = 2 := rfl
@[simp] theorem partUnpackOpkPost_length : partUnpackOpkPost.length = 7 := rfl
@[simp] theorem partUnpackOpk_length (o : Nat) : (partUnpackOpk o).length = 20 := rfl
@[simp] theorem partUnpackKem_length : partUnpackKem.length = 22 := rfl
@[simp] theorem partLenAndInit_length : partLenAndInit.length = 26 := rfl
@[simp] theorem partScalars_length (dst o : Nat) : (partScalars dst o).length = 130 := by simp [partScalars]
@[simp] theorem cmpSaveU3_length : cmpSaveU3.length = 3 := rfl
@[simp] theorem cmpSwap_length : cmpSwap.length = 6 := rfl
@[simp] theorem cmpReadHdr_length : cmpReadHdr.length = 31 := rfl
@[simp] theorem cmpTail_length : cmpTail.length = 12 := rfl
@[simp] theorem cmpBody_length (oB : Nat) : (cmpBody oB).length = 68 := by simp [cmpBody]
@[simp] theorem cmpLoop_length (oL : Nat) : (cmpLoop oL).length = 70 := by simp [cmpLoop]
@[simp] theorem cmpOuterPre_length : cmpOuterPre.length = 17 := rfl
@[simp] theorem cmpOuterStep_length : cmpOuterStep.length = 7 := rfl
@[simp] theorem cmpOuterBody_length (oOB : Nat) : (cmpOuterBody oOB).length = 94 := by simp [cmpOuterBody]
@[simp] theorem cmpOuterLoop_length (oO : Nat) : (cmpOuterLoop oO).length = 96 := by simp [cmpOuterLoop]
@[simp] theorem partPrekeyFinish_length : partPrekeyFinish.length = 15 := rfl
@[simp] theorem partPrekey_length (dst oT : Nat) : (partPrekey dst oT).length = 241 := by simp [partPrekey]
@[simp] theorem partSel_length (dst o : Nat) : (partSel dst o).length = 259 := by simp [partSel, iteCode_length]
@[simp] theorem partneredInnerFin_length (w dst oF : Nat) : (partneredInnerFin w dst oF).length = 505 := by simp [partneredInnerFin]

/-! ## 3. Deterministic execution specs (`DetB`) -/

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-- Unified post-condition of `partneredInnerFin`. -/
@[expose] def PartPost {ℓ : Nat} {Pt : Type} (w : Nat)
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (hb fp hp dst : Nat)
    (inp : ((atomicPureOps ℓ Pt).dom .partneredInnerBytes).denote)
    (m0 : Nat → Nat) (q0 : Nat) (c' : RAMCfg numRegs) : Prop :=
  c'.queries = q0 ∧ c'.data.regs regFp = fp ∧
  hp ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ hp + partX inp.2.2.2.length ∧
  (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
  Repr (S := atomicSig ℓ Pt) w enc hb (c'.data.regs regHp) c'.data.mem (.opt (.base (.bytes 32)))
    ((atomicPureOps ℓ Pt).eval .partneredInnerBytes inp) (c'.data.mem (fp + dst))

theorem partPost_goto {ℓ : Nat} {Pt : Type}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {hb fp hp dst : Nat} {inp : ((atomicPureOps ℓ Pt).dom .partneredInnerBytes).denote}
    {m0 : Nat → Nat} {q0 : Nat} (c : RAMCfg numRegs) (pc' : Nat)
    (h : PartPost (ℓ := ℓ) (Pt := Pt) w enc hb fp hp dst inp m0 q0 c) :
    PartPost (ℓ := ℓ) (Pt := Pt) w enc hb fp hp dst inp m0 q0 (goto c pc') := by
  simpa [PartPost] using h

set_option linter.unusedSimpArgs false in
theorem partLdX_det (dst oF : Nat) (hb : BlockAt p oF (partLdX dst))
    (q0 fp hp root extra : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w)
    (hfit : Fits w (hp + extra)) (hdst : fp + dst + 2 ≤ hp)
    (hroot : root + 2 ≤ hp) (hp1 : m0 (root + 1) + 2 ≤ hp)
    (hp2 : m0 (m0 (root + 1) + 1) + 2 ≤ hp) :
    let x := m0 (m0 (m0 (root + 1) + 1) + 1)
    DetB (spec := spec) w M p oF 11
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = root)
      (execs (partLdX dst))
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp ∧
        c'.data.regs xA = x ∧ c'.data.mem = m0) 11 := by
  intro x; have hfd1 : fp + dst + 1 = fp + (dst + 1) := by omega
  exact det_straight_both (partLdX dst) oF hb fun _ ⟨hq, hfp, hhp, hm, hrt⟩ =>
    ⟨by exec_simp [partLdX, hfp, hm, hfd1, hrt]; det_fits,
     by exec_simp [partLdX, x, hq, hfp, hhp, hm, hfd1, hrt]⟩

set_option linter.unusedSimpArgs false in
theorem partNonPrekey_det (dst oE : Nat) (hb : BlockAt p oE (partNonPrekey dst))
    (fp hp root x N_c q0 : Nat) (bobAcc : Bool) (m0 : Nat → Nat) (sf : PkSt) (hw : 16 ≤ w)
    (hdst : fp + dst + 2 ≤ hp) (hroot_eq : m0 (fp + (dst + 1)) = root)
    (hroot : root + 2 ≤ hp) (hb_eq : m0 root = if bobAcc then 1 else 0)
    (hx : x + 2 ≤ hp) (hfh : Fits w hp) :
    let flag := ((9 - 9 * N_c) + ((m0 (x + 1) &&& 511) ^^^ 5)) + (1 - if bobAcc then 1 else 0)
    DetB (spec := spec) w M p oE 15
      (PkPreEnd w fp hp x N_c m0 q0 sf) (execs (partNonPrekey dst))
      (fun _ c' => WireSelSt w fp hp x 9 (9 * N_c) flag m0 q0 c') 15 := by
  intro flag; have hand := whisper_and_lt (m0 (x + 1)); have hxor := whisper_xor_lt (m0 (x + 1))
  have hfd1 : fp + dst + 1 = fp + (dst + 1) := by omega
  have hb_le : (if bobAcc then 1 else 0) ≤ 1 := by cases bobAcc <;> decide
  exact det_straight_both (partNonPrekey dst) oE hb fun c ⟨hq, hfp, hhp, hW, hM, hB, hxA, hxE, _, _, _, _, hlow, _⟩ => by
    have hm1 : c.data.mem (x + 1) = m0 (x + 1) := hlow (x + 1) (by omega)
    have hmr0 : c.data.mem (fp + (dst + 1)) = root := by rw [hlow (fp + (dst + 1)) (by omega), hroot_eq]
    have hmr1 : c.data.mem root = if bobAcc then 1 else 0 := by rw [hlow root (by omega), hb_eq]
    refine ⟨by exec_simp [partNonPrekey, wireInnerWhisperChk, partWhisperBob, List.cons_append, List.nil_append, hfp, hB, hxA, hxE, hm1, hfd1, hmr0, hmr1]; det_fits, ?_⟩
    exec_simp [WireSelSt, partNonPrekey, wireInnerWhisperChk, partWhisperBob, List.cons_append, List.nil_append, flag, hq, hfp, hhp, hW, hM, hB, hxA, hxE, hm1, hfd1, hmr0, hmr1]
    exact hlow

/-- Shared base invariant preserved throughout `partScalars` and `cmpOuterLoop`. -/
@[expose] def PartBaseInv (w fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (sf : PkSt)
    (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
  c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 511 ∧
  (∀ z, z < hp → c.data.mem z = m0 z) ∧
  (∀ j, j < 10 → c.data.mem (hp + j) = sf.slots j)

theorem partBaseInv_goto {fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {sf : PkSt}
    (c : RAMCfg numRegs) (pc' : Nat) (h : PartBaseInv w fp hp m0 q0 sf c) :
    PartBaseInv w fp hp m0 q0 sf (goto c pc') := by simpa [PartBaseInv] using h

set_option linter.unusedSimpArgs false in
theorem partUnpackA_det (dst o : Nat) (hb : BlockAt p o (partUnpackA dst))
    (fp hp root x N_c q0 : Nat) (bobAcc : Bool) (regIdA : BitVec 32) (m : PreKeyMessageFields)
    (m0 : Nat → Nat) (sf : PkSt) (hw : 64 ≤ w)
    (hdst : fp + dst + 2 ≤ hp) (hfh : Fits w (hp + 23))
    (hroot_eq : m0 (fp + (dst + 1)) = root) (hroot : root + 2 ≤ hp)
    (hb_eq : m0 root = if bobAcc then 1 else 0)
    (hp1 : m0 (root + 1) + 2 ≤ hp) (hpreg : m0 (m0 (root + 1)) + 2 ≤ hp)
    (hreg : m0 (m0 (m0 (root + 1)) + 1) &&& 4294967295 = regIdA.toNat)
    (hp2 : m0 (m0 (root + 1) + 1) + 2 ≤ hp) (hs6 : sf.slots 6 = m.regId.toNat) :
    let regTerm := (1 - if bobAcc then 1 else 0) * (m.regId.toNat ^^^ regIdA.toNat)
    let pHdr := m0 (m0 (m0 (root + 1) + 1))
    DetB (spec := spec) w M p o 25 (PkPreEnd w fp hp x N_c m0 q0 sf) (execs (partUnpackA dst))
      (fun _ c' => PartBaseInv w fp hp m0 q0 sf c' ∧
        c'.data.mem (hp + 10) = x + 1 ∧ c'.data.regs xS = (if bobAcc then 1 else 0) ∧
        c'.data.regs xD = pHdr ∧ c'.data.regs xP = 4294967295 ∧
        c'.data.regs u5 = 1 ∧ c'.data.regs xF = regTerm) 25 := by
  intro regTerm pHdr
  have hw16 : 16 ≤ w := by omega
  have h2_32 : 2 ^ 32 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hfU32 : Fits w 4294967295 := lt_of_lt_of_le (by norm_num : 4294967295 < 2 ^ 32) h2_32
  have hreg_lt : regIdA.toNat < 2 ^ w := lt_of_lt_of_le regIdA.isLt h2_32
  have hx32 : m.regId.toNat ^^^ regIdA.toNat < 2 ^ w := lt_of_lt_of_le (Nat.xor_lt_two_pow m.regId.isLt regIdA.isLt) h2_32
  have hmul_fit : Fits w ((1 - if bobAcc then 1 else 0) * (m.regId.toNat ^^^ regIdA.toNat)) := by
    cases bobAcc
    · simpa [Fits] using hx32
    · simp [Fits]
  have hb_le : (if bobAcc then 1 else 0) ≤ 1 := by cases bobAcc <;> decide
  have hfd1 : fp + dst + 1 = fp + (dst + 1) := by omega
  let p1 := m0 (root + 1); let preg := m0 p1; let p2 := m0 (p1 + 1)
  have hp1' : p1 + 2 ≤ hp := hp1; have hpreg' : preg + 2 ≤ hp := hpreg; have hp2' : p2 + 2 ≤ hp := hp2
  have hreg' : m0 (preg + 1) &&& 4294967295 = regIdA.toNat := hreg
  exact det_straight_both (partUnpackA dst) o hb fun c ⟨hq, hfp, hhp, hW, hM, hB, hxA, _, _, _, _, _, hlow, hsl⟩ => by
    have hm_fd : c.data.mem (fp + (dst + 1)) = root := by rw [hlow _ (by omega), hroot_eq]
    have hm_rt : c.data.mem root = if bobAcc then 1 else 0 := by rw [hlow _ (by omega), hb_eq]
    have hm_rt1 : c.data.mem (root + 1) = p1 := hlow _ (by omega)
    have hm_p1 : c.data.mem p1 = preg := hlow _ (by omega)
    have hm_pr1 : c.data.mem (preg + 1) = m0 (preg + 1) := hlow _ (by omega)
    have hm_p11 : c.data.mem (p1 + 1) = p2 := hlow _ (by omega)
    have hm_p2 : c.data.mem p2 = pHdr := hlow _ (by omega)
    have hm_s6 : c.data.mem (hp + 6) = m.regId.toNat := by rw [hsl 6, hs6]
    have hne : ∀ a, a < hp + 10 → a ≠ hp + 10 := fun _ h => by omega
    refine ⟨?_, ?_⟩
    · exec_simp [partUnpackA, hfp, hhp, hxA, hfd1, hne (fp + (dst + 1)) (by omega), hne root (by omega),
        hne (root + 1) (by omega), hne p1 (by omega), hne (p1 + 1) (by omega),
        hne (preg + 1) (by omega), hne p2 (by omega),
        hne (hp + 6) (by omega), hm_fd, hm_rt, hm_rt1, hm_p1, hm_pr1, hm_p11, hm_s6, hreg']
      and_intros <;> first
        | exact hfU32 | exact hreg_lt | exact hx32 | exact hmul_fit
        | exact fits_two_pow_le hw16 (by omega)
        | exact fits_mono hfh (by omega)
    · exec_simp [PartBaseInv, partUnpackA, regTerm, hq, hfp, hhp, hW, hM, hB, hxA, hfd1,
        hne (fp + (dst + 1)) (by omega), hne root (by omega), hne (root + 1) (by omega),
        hne p1 (by omega), hne (p1 + 1) (by omega),
        hne (preg + 1) (by omega), hne p2 (by omega),
        hne (hp + 6) (by omega), hm_fd, hm_rt, hm_rt1, hm_p1, hm_pr1, hm_p11, hm_p2, hm_s6, hreg']
      exact ⟨fun z hz => by rw [ite_eq_right (by omega)]; exact hlow z hz,
        fun j hj => by rw [ite_eq_right (by omega)]; exact hsl j⟩

set_option linter.unusedSimpArgs false in
theorem partUnpackIkEk_det (o : Nat) (hb : BlockAt p o partUnpackIkEk)
    (fp hp x pHdr bWord acc0 q0 : Nat) (m0 : Nat → Nat) (sf : PkSt) (hw : 16 ≤ w)
    (hfh : Fits w (hp + 23)) (hphdr : pHdr + 2 ≤ hp) (hh1 : m0 (pHdr + 1) + 2 ≤ hp) :
    let pIk := m0 pHdr; let h1 := m0 (pHdr + 1); let pEk := m0 h1; let h2 := m0 (h1 + 1)
    DetB (spec := spec) w M p o 26
      (fun c => PartBaseInv w fp hp m0 q0 sf c ∧ c.data.mem (hp + 10) = x + 1 ∧
        c.data.regs xS = bWord ∧ c.data.regs xD = pHdr ∧
        c.data.regs xP = 4294967295 ∧ c.data.regs u5 = 1 ∧ c.data.regs xF = acc0)
      (execs partUnpackIkEk)
      (fun _ c' => PartBaseInv w fp hp m0 q0 sf c' ∧ c'.data.mem (hp + 10) = x + 1 ∧
        c'.data.mem (hp + 14) = sf.slots 3 ∧ c'.data.mem (hp + 15) = pIk ∧ c'.data.mem (hp + 16) = 288 ∧
        c'.data.mem (hp + 17) = sf.slots 2 ∧ c'.data.mem (hp + 18) = pEk ∧ c'.data.mem (hp + 19) = 288 ∧
        c'.data.regs xS = bWord ∧ c'.data.regs xD = h2 ∧
        c'.data.regs xP = 4294967295 ∧ c'.data.regs u5 = 1 ∧ c'.data.regs xF = acc0) 26 := by
  intro pIk h1 pEk h2
  have hadd : hp + 14 + 1 = hp + 15 ∧ hp + 15 + 1 = hp + 16 ∧ hp + 16 + 1 = hp + 17 ∧
      hp + 17 + 1 = hp + 18 ∧ hp + 18 + 1 = hp + 19 := by omega
  have hne : ∀ a k, a < hp + 14 → 14 ≤ k → a ≠ hp + k := fun _ _ _ _ => by omega
  exact det_straight_both partUnpackIkEk o hb fun c ⟨⟨hq, hfp, hhp, hW, hM, hB, hlow, hsl⟩, hm10, hxS, hxD, hxP, hu5, hxF⟩ => by
    have hm_ik : c.data.mem pHdr = pIk := hlow _ (by omega)
    have hm_hdr1 : c.data.mem (pHdr + 1) = h1 := hlow _ (by omega)
    have hm_ek : c.data.mem h1 = pEk := hlow _ (by dsimp only [h1]; omega)
    have hm_h11 : c.data.mem (h1 + 1) = h2 := hlow _ (by dsimp only [h1]; omega)
    have hm_s3 : c.data.mem (hp + 3) = sf.slots 3 := hsl 3 (by decide)
    have hm_s2 : c.data.mem (hp + 2) = sf.slots 2 := hsl 2 (by decide)
    refine ⟨?_, ?_⟩
    · exec_simp [partUnpackIkEk, hhp, hxD, hu5, hadd.1, hadd.2.1, hadd.2.2.1, hadd.2.2.2.1, hadd.2.2.2.2,
        hne (pHdr + 1) 14 (by omega) (by omega), hne (pHdr + 1) 15 (by omega) (by omega),
        hne (pHdr + 1) 16 (by omega) (by omega), hm_hdr1]
      and_intros <;> first | exact fits_two_pow_le hw (by omega) | exact fits_mono hfh (by (try dsimp only [h1]); omega)
    · exec_simp [PartBaseInv, partUnpackIkEk, Nat.add_left_cancel_iff, hq, hfp, hhp, hW, hM, hB,
        hxS, hxD, hxP, hu5, hxF, hm10, hadd.1, hadd.2.1, hadd.2.2.1, hadd.2.2.2.1, hadd.2.2.2.2,
        hne (pHdr + 1) 14 (by omega) (by omega), hne (pHdr + 1) 15 (by omega) (by omega),
        hne (pHdr + 1) 16 (by omega) (by omega),
        hne h1 14 (by dsimp only [h1]; omega) (by omega), hne h1 15 (by dsimp only [h1]; omega) (by omega),
        hne h1 16 (by dsimp only [h1]; omega) (by omega),
        hne (h1 + 1) 14 (by dsimp only [h1]; omega) (by omega), hne (h1 + 1) 15 (by dsimp only [h1]; omega) (by omega),
        hne (h1 + 1) 16 (by dsimp only [h1]; omega) (by omega),
        hne (h1 + 1) 17 (by dsimp only [h1]; omega) (by omega), hne (h1 + 1) 18 (by dsimp only [h1]; omega) (by omega),
        hne (h1 + 1) 19 (by dsimp only [h1]; omega) (by omega),
        hm_ik, hm_hdr1, hm_ek, hm_h11, hm_s3, hm_s2]
      exact ⟨fun z hz => by (repeat rw [ite_eq_right (by omega)]); exact hlow z hz,
        fun j hj => by (repeat rw [ite_eq_right (by omega)]); exact hsl j hj⟩

set_option linter.unusedSimpArgs false in
theorem partUnpackSpk_det (o : Nat) (hb : BlockAt p o partUnpackSpk)
    (fp hp h2 bWord acc0 q0 : Nat) (spkId : UInt32) (m : PreKeyMessageFields)
    (m0 : Nat → Nat) (sf : PkSt) {Inv : (Nat → Nat) → Prop} (hw : 64 ≤ w)
    (hfh : Fits w (hp + 23)) (hh2 : h2 + 2 ≤ hp) (hpspk : m0 h2 + 2 ≤ hp)
    (hspk : m0 (m0 h2 + 1) &&& 4294967295 = spkId.toNat)
    (hs7 : sf.slots 7 = m.spkId.toNat) (hacc0 : acc0 < 2 ^ w) :
    let h3 := m0 (h2 + 1); let acc1 := acc0 ||| (m.spkId.toNat ^^^ spkId.toNat)
    DetB (spec := spec) w M p o 11
      (fun c => PartBaseInv w fp hp m0 q0 sf c ∧ Inv c.data.mem ∧
        c.data.regs xS = bWord ∧ c.data.regs xD = h2 ∧
        c.data.regs xP = 4294967295 ∧ c.data.regs u5 = 1 ∧ c.data.regs xF = acc0)
      (execs partUnpackSpk)
      (fun _ c' => PartBaseInv w fp hp m0 q0 sf c' ∧ Inv c'.data.mem ∧
        c'.data.regs xS = bWord ∧ c'.data.regs xD = h3 ∧
        c'.data.regs xP = 4294967295 ∧ c'.data.regs u5 = 1 ∧ c'.data.regs xF = acc1) 11 := by
  intro h3 acc1
  have hw16 : 16 ≤ w := by omega
  have h2_32 : 2 ^ 32 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hspk_lt : spkId.toNat < 2 ^ w := lt_of_lt_of_le spkId.toBitVec.isLt h2_32
  have hx_lt : m.spkId.toNat ^^^ spkId.toNat < 2 ^ w := lt_of_lt_of_le (Nat.xor_lt_two_pow m.spkId.isLt spkId.toBitVec.isLt) h2_32
  have hor_lt : acc0 ||| (m.spkId.toNat ^^^ spkId.toNat) < 2 ^ w := Nat.or_lt_two_pow hacc0 hx_lt
  exact det_straight_both partUnpackSpk o hb fun c ⟨⟨hq, hfp, hhp, hW, hM, hB, hlow, hsl⟩, hinv, hxS, hxD, hxP, hu5, hxF⟩ => by
    have hm_h2 : c.data.mem h2 = m0 h2 := hlow _ (by omega)
    have hm_spk : c.data.mem (m0 h2 + 1) = m0 (m0 h2 + 1) := hlow _ (by omega)
    have hm_h21 : c.data.mem (h2 + 1) = h3 := hlow _ (by omega)
    have hm_s7 : c.data.mem (hp + 7) = m.spkId.toNat := by rw [hsl 7 (by decide), hs7]
    refine ⟨?_, ?_⟩
    · exec_simp [partUnpackSpk, hhp, hxD, hxP, hu5, hxF, hm_h2, hm_spk, hspk, hm_s7]
      and_intros <;> first | exact hspk_lt | exact hx_lt | exact hor_lt | exact fits_two_pow_le hw16 (by omega) | exact fits_mono hfh (by omega)
    · exec_simp [PartBaseInv, partUnpackSpk, acc1, hq, hfp, hhp, hW, hM, hB, hxS, hxD, hxP, hu5, hxF, hm_h2, hm_spk, hspk, hm_h21, hm_s7]
      exact ⟨⟨hlow, hsl⟩, hinv⟩

set_option linter.unusedSimpArgs false in
theorem partUnpackOpk_det (o : Nat) (hb : BlockAt p o (partUnpackOpk o))
    (fp hp h3 bWord acc1 q0 : Nat) (opkId? : Option UInt32) (m : PreKeyMessageFields)
    (m0 : Nat → Nat) (sf : PkSt) {Inv : (Nat → Nat) → Prop} (hw : 64 ≤ w)
    (hfh : Fits w (hp + 23)) (hh3 : h3 + 2 ≤ hp)
    (hopk_none : opkId? = none → m0 h3 = 0)
    (hopk_some : ∀ u, opkId? = some u →
      0 < m0 h3 ∧ m0 h3 + 1 ≤ hp ∧ m0 (m0 h3) + 2 ≤ hp ∧
        m0 (m0 (m0 h3) + 1) &&& 4294967295 = u.toNat)
    (hs0 : sf.slots 0 = opkHasOpt m.opkId) (hs1 : sf.slots 1 = opkValBv m.opkId)
    (hacc1 : acc1 < 2 ^ w) :
    let h4 := m0 (h3 + 1)
    let acc2 := (acc1 ||| (opkHasOpt m.opkId ^^^ opkHasOpt opkId?)) ||| (opkValBv m.opkId ^^^ opkValU32 opkId?)
    ∃ g, DetB (spec := spec) w M p o 20
      (fun c => PartBaseInv w fp hp m0 q0 sf c ∧ Inv c.data.mem ∧
        c.data.regs xS = bWord ∧ c.data.regs xD = h3 ∧
        c.data.regs xP = 4294967295 ∧ c.data.regs u5 = 1 ∧ c.data.regs xF = acc1) g
      (fun _ c' => PartBaseInv w fp hp m0 q0 sf c' ∧ Inv c'.data.mem ∧
        c'.data.regs xS = bWord ∧ c'.data.regs xD = h4 ∧
        c'.data.regs xP = 4294967295 ∧ c'.data.regs u5 = 1 ∧ c'.data.regs xF = acc2) 18 := by
  intro h4 acc2
  have hw16 : 16 ≤ w := by omega
  have h2_32 : 2 ^ 32 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hbPre : BlockAt p o partUnpackOpkPre := hb.left.left
  have hbIte : BlockAt p (o + 4) (iteCode (.eq u4 u2) partOpkSome partOpkNone (o + 4)) := hb.left.right
  have hbPost : BlockAt p (o + 13) partUnpackOpkPost := blk_cast (blk_r 13 hb (by simp)) (by omega)
  let pOpt := m0 h3
  let St (rD : Nat) (c : RAMCfg numRegs) : Prop :=
    PartBaseInv w fp hp m0 q0 sf c ∧ Inv c.data.mem ∧ c.data.regs xS = bWord ∧
    c.data.regs xD = rD ∧ c.data.regs xP = 4294967295 ∧ c.data.regs u5 = 1 ∧ c.data.regs xF = acc1
  have hPre : DetB (spec := spec) w M p o 4 (St h3) (execs partUnpackOpkPre)
      (fun _ c1 => St h4 c1 ∧ c1.data.regs u4 = pOpt ∧ c1.data.regs u2 = 0) 4 :=
    det_straight_both partUnpackOpkPre o hbPre fun c ⟨⟨hq, hfp, hhp, hW, hM, hB, hlow, hsl⟩, hinv, hxS, hxD, hxP, hu5, hxF⟩ => by
      have hm_h3 : c.data.mem h3 = pOpt := hlow _ (by omega)
      have hm_h31 : c.data.mem (h3 + 1) = h4 := hlow _ (by omega)
      refine ⟨by exec_simp [partUnpackOpkPre, hxD, hu5]; and_intros <;> first | exact fits_two_pow_le hw16 (by omega) | exact fits_mono hfh (by omega), ?_⟩
      exec_simp [St, PartBaseInv, partUnpackOpkPre, hq, hfp, hhp, hW, hM, hB, hxS, hxD, hxP, hu5, hxF, hm_h3, hm_h31]
      exact ⟨⟨hlow, hsl⟩, hinv⟩
  have hMid : ∃ g, DetB (spec := spec) w M p (o + 4) 9 (fun c1 => St h4 c1 ∧ c1.data.regs u4 = pOpt ∧ c1.data.regs u2 = 0) g
      (fun _ c2 => St h4 c2 ∧ c2.data.regs u1 = opkHasOpt opkId? ∧ c2.data.regs u3 = opkValU32 opkId?) 7 := by
    cases ho : opkId? with
    | none =>
      have hp0 : pOpt = 0 := hopk_none ho
      have hT : DetB (spec := spec) w M p (o + 4 + 5 + 2) 2 (St h4) (execs partOpkNone)
          (fun _ c2 => St h4 c2 ∧ c2.data.regs u1 = opkHasOpt (none : Option UInt32) ∧ c2.data.regs u3 = opkValU32 none) 2 :=
        det_straight_both partOpkNone _ (ite_then_blk hbIte) fun _ ⟨⟨hq, hfp, hhp, hW, hM, hB, hlow, hsl⟩, hinv, hxS, hxD, hxP, hu5, hxF⟩ =>
          ⟨by exec_simp [partOpkNone]; exact ⟨fits_two_pow_le hw16 (by omega), fits_two_pow_le hw16 (by omega)⟩,
           by exec_simp [St, PartBaseInv, partOpkNone, opkHasOpt, opkValU32, hq, hfp, hhp, hW, hM, hB, hxS, hxD, hxP, hu5, hxF]; exact ⟨⟨hlow, hsl⟩, hinv⟩⟩
      exact ite_true_ex (.eq u4 u2) partOpkSome partOpkNone (o + 4) hbIte ⟨_, hT⟩
        (fun _ _ ⟨_, hu4, hu2⟩ => by simp [condHolds, hu4, hu2, hp0])
        (fun c _ ⟨⟨hb0, hrest⟩, _, _⟩ => ⟨partBaseInv_goto c _ hb0, hrest⟩)
    | some u =>
      obtain ⟨hp_pos, hp_le, hpu_le, hu_val⟩ := hopk_some u ho
      have hu_lt : u.toNat < 2 ^ w := lt_of_lt_of_le u.toBitVec.isLt h2_32
      have hE : DetB (spec := spec) w M p (o + 4 + 1) 5 (fun c1 => St h4 c1 ∧ c1.data.regs u4 = pOpt) (execs partOpkSome)
          (fun _ c2 => St h4 c2 ∧ c2.data.regs u1 = opkHasOpt (some u) ∧ c2.data.regs u3 = opkValU32 (some u)) 5 :=
        det_straight_both partOpkSome _ (ite_else_blk hbIte) fun c1 ⟨⟨⟨hq, hfp, hhp, hW, hM, hB, hlow, hsl⟩, hinv, hxS, hxD, hxP, hu5, hxF⟩, hu4⟩ => by
          have hm_opt : c1.data.mem pOpt = m0 pOpt := hlow _ (by dsimp only [pOpt]; omega)
          have hm_u : c1.data.mem (m0 pOpt + 1) = m0 (m0 pOpt + 1) := hlow _ (by dsimp only [pOpt]; omega)
          have hu_val' : m0 (m0 pOpt + 1) &&& 4294967295 = u.toNat := hu_val
          refine ⟨by exec_simp [partOpkSome, hxP, hu5, hu4, hm_opt, hm_u, hu_val']
                     and_intros <;> first | exact hu_lt | exact fits_two_pow_le hw16 (by omega) | exact fits_mono hfh (by (try dsimp only [pOpt] at hpu_le ⊢); omega), ?_⟩
          exec_simp [St, PartBaseInv, partOpkSome, opkHasOpt, opkValU32, hq, hfp, hhp, hW, hM, hB, hxS, hxD, hxP, hu5, hxF, hu4, hm_opt, hm_u, hu_val']
          exact ⟨⟨hlow, hsl⟩, hinv⟩
      exact ite_false_ex (.eq u4 u2) partOpkSome partOpkNone (o + 4) hbIte
        (fun c pc' ⟨⟨hb0, hrest⟩, hu1, hu3⟩ => ⟨⟨partBaseInv_goto c pc' hb0, hrest⟩, hu1, hu3⟩) ⟨_, hE⟩
        (fun _ _ ⟨_, hu4, hu2⟩ => by simp only [condHolds, hu4, hu2, decide_eq_false_iff_not]; dsimp only [pOpt]; omega)
        (fun c _ ⟨⟨hb0, hrest⟩, hu4, _⟩ => ⟨⟨partBaseInv_goto c _ hb0, hrest⟩, hu4⟩)
  have hH_lt : opkHasOpt m.opkId ^^^ opkHasOpt opkId? < 2 ^ w :=
    lt_of_lt_of_le (Nat.xor_lt_two_pow (opkHasOpt_lt m.opkId) (opkHasOpt_lt opkId?)) h2_32
  have hV_lt : opkValBv m.opkId ^^^ opkValU32 opkId? < 2 ^ w :=
    lt_of_lt_of_le (Nat.xor_lt_two_pow (opkValBv_lt m.opkId) (opkValU32_lt opkId?)) h2_32
  have hPost : DetB (spec := spec) w M p (o + 13) 7
      (fun c2 => St h4 c2 ∧ c2.data.regs u1 = opkHasOpt opkId? ∧ c2.data.regs u3 = opkValU32 opkId?)
      (execs partUnpackOpkPost)
      (fun _ c' => PartBaseInv w fp hp m0 q0 sf c' ∧ Inv c'.data.mem ∧
        c'.data.regs xS = bWord ∧ c'.data.regs xD = h4 ∧
        c'.data.regs xP = 4294967295 ∧ c'.data.regs u5 = 1 ∧ c'.data.regs xF = acc2) 7 :=
    det_straight_both partUnpackOpkPost (o + 13) hbPost fun c2 ⟨⟨⟨hq, hfp, hhp, hW, hM, hB, hlow, hsl⟩, hinv, hxS, hxD, hxP, hu5, hxF⟩, hu1, hu3⟩ => by
      have hm0 : c2.data.mem hp = opkHasOpt m.opkId := by simpa using (hsl 0 (by decide)).trans hs0
      have hm1 : c2.data.mem (hp + 1) = opkValBv m.opkId := by rw [hsl 1 (by decide), hs1]
      refine ⟨by exec_simp [partUnpackOpkPost, hhp, hu5, hxF, hu1, hu3, hm0, hm1]
                 exact ⟨hH_lt, Nat.or_lt_two_pow hacc1 hH_lt, fits_mono hfh (by omega), hV_lt, Nat.or_lt_two_pow (Nat.or_lt_two_pow hacc1 hH_lt) hV_lt⟩, ?_⟩
      exec_simp [PartBaseInv, partUnpackOpkPost, acc2, hq, hfp, hhp, hW, hM, hB, hxS, hxD, hxP, hu5, hxF, hu1, hu3, hm0, hm1]
      exact ⟨⟨hlow, hsl⟩, hinv⟩
  exact det_seq_ex (o := o) (la := 13) (lb := 7)
    (det_seq_ex (o := o) (la := 4) (lb := 9) ⟨_, hPre⟩ hMid (t := 11) le_rfl) ⟨_, hPost⟩ (t := 18) le_rfl

set_option linter.unusedSimpArgs false in
theorem partUnpackKem_det (o : Nat) (hb : BlockAt p o partUnpackKem)
    (fp hp x h4 pIk pEk bWord acc2 q0 : Nat) (pqspkId : UInt32) (m : PreKeyMessageFields)
    (m0 : Nat → Nat) (sf : PkSt) (hw : 64 ≤ w) (hfh : Fits w (hp + 23))
    (hh4 : h4 + 2 ≤ hp) (hppq : m0 h4 + 2 ≤ hp)
    (hpq : m0 (m0 h4 + 1) &&& 4294967295 = pqspkId.toNat)
    (hs8 : sf.slots 8 = m.kpkId.toNat) (hacc2 : acc2 < 2 ^ w) :
    let pKem := m0 (h4 + 1); let acc3 := acc2 ||| (m.kpkId.toNat ^^^ pqspkId.toNat)
    DetB (spec := spec) w M p o 22
      (fun c => PartBaseInv w fp hp m0 q0 sf c ∧
        (c.data.mem (hp + 10) = x + 1 ∧ c.data.mem (hp + 14) = sf.slots 3 ∧ c.data.mem (hp + 15) = pIk ∧
         c.data.mem (hp + 16) = 288 ∧ c.data.mem (hp + 17) = sf.slots 2 ∧ c.data.mem (hp + 18) = pEk ∧
         c.data.mem (hp + 19) = 288) ∧
        c.data.regs xS = bWord ∧ c.data.regs xD = h4 ∧
        c.data.regs xP = 4294967295 ∧ c.data.regs u5 = 1 ∧ c.data.regs xF = acc2)
      (execs partUnpackKem)
      (fun _ c' => PartBaseInv w fp hp m0 q0 sf c' ∧
        c'.data.mem (hp + 10) = x + 1 ∧ c'.data.mem (hp + 14) = sf.slots 3 ∧ c'.data.mem (hp + 15) = pIk ∧
        c'.data.mem (hp + 16) = 288 ∧ c'.data.mem (hp + 17) = sf.slots 2 ∧ c'.data.mem (hp + 18) = pEk ∧
        c'.data.mem (hp + 19) = 288 ∧ c'.data.mem (hp + 20) = sf.slots 9 ∧ c'.data.mem (hp + 21) = pKem ∧
        c'.data.mem (hp + 22) = 14112 ∧
        c'.data.regs xS = bWord ∧ c'.data.regs xE = pKem ∧ c'.data.regs xF = acc3) 22 := by
  intro pKem acc3
  have hw16 : 16 ≤ w := by omega
  have h2_32 : 2 ^ 32 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpq_lt : pqspkId.toNat < 2 ^ w := lt_of_lt_of_le pqspkId.toBitVec.isLt h2_32
  have hx_lt : m.kpkId.toNat ^^^ pqspkId.toNat < 2 ^ w := lt_of_lt_of_le (Nat.xor_lt_two_pow m.kpkId.isLt pqspkId.toBitVec.isLt) h2_32
  have hor_lt : acc2 ||| (m.kpkId.toNat ^^^ pqspkId.toNat) < 2 ^ w := Nat.or_lt_two_pow hacc2 hx_lt
  have h20_21 : hp + 20 + 1 = hp + 21 := by omega
  have h21_22 : hp + 21 + 1 = hp + 22 := by omega
  exact det_straight_both partUnpackKem o hb fun c ⟨⟨hq, hfp, hhp, hW, hM, hB, hlow, hsl⟩, ⟨hm10, hm14, hm15, hm16, hm17, hm18, hm19⟩, hxS, hxD, hxP, hu5, hxF⟩ => by
    have hm_h4 : c.data.mem h4 = m0 h4 := hlow _ (by omega)
    have hm_pq : c.data.mem (m0 h4 + 1) = m0 (m0 h4 + 1) := hlow _ (by omega)
    have hm_h41 : c.data.mem (h4 + 1) = pKem := hlow _ (by omega)
    have hm_s8 : c.data.mem (hp + 8) = m.kpkId.toNat := by rw [hsl 8 (by decide), hs8]
    have hm_s9 : c.data.mem (hp + 9) = sf.slots 9 := hsl 9 (by decide)
    refine ⟨?_, ?_⟩
    · exec_simp [partUnpackKem, hhp, hxD, hxP, hu5, hxF, h20_21, h21_22, hm_h4, hm_pq, hpq, hm_s8]
      and_intros <;> first | exact hpq_lt | exact hx_lt | exact hor_lt | exact fits_two_pow_le hw16 (by omega) | exact fits_mono hfh (by omega)
    · exec_simp [PartBaseInv, partUnpackKem, acc3, Nat.add_left_cancel_iff, hq, hfp, hhp, hW, hM, hB,
        hxS, hxD, hxP, hu5, hxF, hm10, hm14, hm15, hm16, hm17, hm18, hm19, h20_21, h21_22, hm_h4, hm_pq, hpq, hm_h41, hm_s8, hm_s9]
      exact ⟨fun z hz => by (repeat rw [ite_eq_right (by omega)]); exact hlow z hz,
        fun j hj => by (repeat rw [ite_eq_right (by omega)]); exact hsl j hj⟩

set_option linter.unusedSimpArgs false in
theorem partLenAndInit_det (o : Nat) (hb : BlockAt p o partLenAndInit)
    (fp hp x pIk pEk pKem acc3 q0 : Nat) (bobAcc : Bool)
    (ikAPk ekAPk kemCt : List UInt8) (m0 : Nat → Nat) (sf : PkSt) (hw : 64 ≤ w)
    (hfh : Fits w (hp + 23))
    (hpik : pIk + 1 ≤ hp) (hpik_hdr : m0 pIk = 9 * ikAPk.length + 1) (hfit_ik : Fits w (9 * ikAPk.length + 1))
    (hpek : pEk + 1 ≤ hp) (hpek_hdr : m0 pEk = 9 * ekAPk.length + 1) (hfit_ek : Fits w (9 * ekAPk.length + 1))
    (hpkem : pKem + 1 ≤ hp) (hpkem_hdr : m0 pKem = 9 * kemCt.length + 1) (hfit_kem : Fits w (9 * kemCt.length + 1))
    (hacc3 : acc3 < 2 ^ w) :
    let bWord := if bobAcc then 1 else 0
    let lenTerm := bWord * ((((9 * ikAPk.length + 1) ^^^ 289) |||
      ((9 * ekAPk.length + 1) ^^^ 289)) ||| ((9 * kemCt.length + 1) ^^^ 14113))
    let initAcc := acc3 ||| lenTerm
    DetB (spec := spec) w M p o 26
      (fun c => PartBaseInv w fp hp m0 q0 sf c ∧
        c.data.mem (hp + 10) = x + 1 ∧ c.data.mem (hp + 14) = sf.slots 3 ∧ c.data.mem (hp + 15) = pIk ∧
        c.data.mem (hp + 16) = 288 ∧ c.data.mem (hp + 17) = sf.slots 2 ∧ c.data.mem (hp + 18) = pEk ∧
        c.data.mem (hp + 19) = 288 ∧ c.data.mem (hp + 20) = sf.slots 9 ∧ c.data.mem (hp + 21) = pKem ∧
        c.data.mem (hp + 22) = 14112 ∧ c.data.regs xS = bWord ∧ c.data.regs xE = pKem ∧ c.data.regs xF = acc3)
      (execs partLenAndInit)
      (fun _ c' => PartBaseInv w fp hp m0 q0 sf c' ∧
        c'.data.mem (hp + 10) = x + 1 ∧ c'.data.mem (hp + 11) = initAcc ∧ c'.data.mem (hp + 13) = 0 ∧
        c'.data.mem (hp + 14) = sf.slots 3 ∧ c'.data.mem (hp + 15) = pIk ∧ c'.data.mem (hp + 16) = 288 ∧
        c'.data.mem (hp + 17) = sf.slots 2 ∧ c'.data.mem (hp + 18) = pEk ∧ c'.data.mem (hp + 19) = 288 ∧
        c'.data.mem (hp + 20) = sf.slots 9 ∧ c'.data.mem (hp + 21) = pKem ∧ c'.data.mem (hp + 22) = 14112 ∧
        c'.data.regs u1 = 0 ∧ c'.data.regs u2 = 9) 26 := by
  intro bWord lenTerm initAcc
  have hw16 : 16 ≤ w := by omega
  have h15_18 : hp + 15 + 3 = hp + 18 := by omega
  have hxik : (9 * ikAPk.length + 1) ^^^ 289 < 2 ^ w := Nat.xor_lt_two_pow hfit_ik (fits_two_pow_le hw16 (by omega))
  have hxek : (9 * ekAPk.length + 1) ^^^ 289 < 2 ^ w := Nat.xor_lt_two_pow hfit_ek (fits_two_pow_le hw16 (by omega))
  have hxkem : (9 * kemCt.length + 1) ^^^ 14113 < 2 ^ w := Nat.xor_lt_two_pow hfit_kem (fits_two_pow_le hw16 (by omega))
  have hor12 := Nat.or_lt_two_pow hxik hxek; have hor123 := Nat.or_lt_two_pow hor12 hxkem
  have hlen_lt : lenTerm < 2 ^ w := by
    dsimp only [lenTerm, bWord]
    cases bobAcc
    · simp
    · simpa using hor123
  have hinit_lt : initAcc < 2 ^ w := Nat.or_lt_two_pow hacc3 hlen_lt
  exact det_straight_both partLenAndInit o hb fun c ⟨⟨hq, hfp, hhp, hW, hM, hB, hlow, hsl⟩, hm10, hm14, hm15, hm16, hm17, hm18, hm19, hm20, hm21, hm22, hxS, hxE, hxF⟩ => by
    have hmik : c.data.mem pIk = 9 * ikAPk.length + 1 := by rw [hlow _ (by omega), hpik_hdr]
    have hmek : c.data.mem pEk = 9 * ekAPk.length + 1 := by rw [hlow _ (by omega), hpek_hdr]
    have hmkem : c.data.mem pKem = 9 * kemCt.length + 1 := by rw [hlow _ (by omega), hpkem_hdr]
    refine ⟨?_, ?_⟩
    · exec_simp [partLenAndInit, hhp, hm15, hm18, hxS, hxE, hxF, h15_18, hmik, hmek, hmkem]
      and_intros <;> first
        | exact hxik | exact hxek | exact hxkem | exact hor12 | exact hor123 | exact hlen_lt | exact hinit_lt
        | exact fits_two_pow_le hw16 (by omega) | exact fits_mono hfh (by omega)
    · exec_simp [PartBaseInv, partLenAndInit, initAcc, lenTerm, Nat.add_left_cancel_iff, hq, hfp, hhp, hW, hM, hB,
        hm10, hm14, hm15, hm16, hm17, hm18, hm19, hm20, hm21, hm22, hxS, hxE, hxF, h15_18, hmik, hmek, hmkem]
      exact ⟨fun z hz => by rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact hlow z hz,
        fun j hj => by rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact hsl j hj⟩

/-- Descriptor table state `mem[hp + 14 .. hp + 22]` preserved across `cmpOuterLoop`. -/
@[expose] def PartDescTable (hp x pIk pEk pKem : Nat) (sf : PkSt) (mem : Nat → Nat) : Prop :=
  mem (hp + 10) = x + 1 ∧
  mem (hp + 14) = sf.slots 3 ∧ mem (hp + 15) = pIk ∧ mem (hp + 16) = 288 ∧
  mem (hp + 17) = sf.slots 2 ∧ mem (hp + 18) = pEk ∧ mem (hp + 19) = 288 ∧
  mem (hp + 20) = sf.slots 9 ∧ mem (hp + 21) = pKem ∧ mem (hp + 22) = 14112

theorem partScalars_det (dst o : Nat) (hb : BlockAt p o (partScalars dst o))
    (hbase fp hp root x N_c q0 : Nat) (bobAcc : Bool) (regIdA : BitVec 32)
    (ikAPk ekAPk : List UInt8) (spkId : UInt32) (opkId? : Option UInt32)
    (pqspkId : UInt32) (kemCt : List UInt8) (bs : List (BitVec 8))
    (m : PreKeyMessageFields) (m0 : Nat → Nat) (sf : PkSt) (hw : 64 ≤ w)
    (hdst : fp + dst + 2 ≤ hp) (hfh : Fits w (hp + 23))
    (hroot_eq : m0 (fp + (dst + 1)) = root)
    (hL : PartDomLayout w hbase hp root m0 bobAcc regIdA ikAPk ekAPk spkId opkId? pqspkId kemCt bs)
    (hslots : PkParsedSlots bs m m0 hp sf.slots) :
    let pIk := partPIk m0 root; let pEk := partPEk m0 root; let pKem := partPKem m0 root
    let initAcc := partneredInitAcc bobAcc regIdA ikAPk ekAPk spkId opkId? pqspkId kemCt m
    ∃ g, DetB (spec := spec) w M p o 130 (PkPreEnd w fp hp x N_c m0 q0 sf) g
      (fun _ c' => PartBaseInv w fp hp m0 q0 sf c' ∧ PartDescTable hp x pIk pEk pKem sf c'.data.mem ∧
        c'.data.mem (hp + 11) = initAcc ∧ c'.data.mem (hp + 13) = 0 ∧
        c'.data.regs u1 = 0 ∧ c'.data.regs u2 = 9) 128 := by
  intro pIk pEk pKem initAcc
  let pHdr := partPHdr m0 root
  have h2_32 : 2 ^ 32 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hs0 : sf.slots 0 = opkHasOpt m.opkId := by have h0 := hslots.1; cases ho : m.opkId <;> simp [opkHasOpt, ho] at h0 ⊢ <;> exact h0
  have hs1 : sf.slots 1 = opkValBv m.opkId := by have h1 := hslots.2.1; cases ho : m.opkId <;> simp [opkValBv, ho] at h1 ⊢ <;> exact h1
  let bWord := if bobAcc then 1 else 0
  let regTerm := (1 - bWord) * (m.regId.toNat ^^^ regIdA.toNat)
  let acc1 := regTerm ||| (m.spkId.toNat ^^^ spkId.toNat)
  let acc2 := (acc1 ||| (opkHasOpt m.opkId ^^^ opkHasOpt opkId?)) ||| (opkValBv m.opkId ^^^ opkValU32 opkId?)
  let acc3 := acc2 ||| (m.kpkId.toNat ^^^ pqspkId.toNat)
  have hreg_lt : regTerm < 2 ^ w := by
    have hx := lt_of_lt_of_le (Nat.xor_lt_two_pow m.regId.isLt regIdA.isLt) h2_32
    dsimp only [regTerm, bWord]
    cases bobAcc
    · simpa using hx
    · simp
  have hacc1_lt : acc1 < 2 ^ w := Nat.or_lt_two_pow hreg_lt (lt_of_lt_of_le (Nat.xor_lt_two_pow m.spkId.isLt spkId.toBitVec.isLt) h2_32)
  have hacc2_lt : acc2 < 2 ^ w := Nat.or_lt_two_pow
    (Nat.or_lt_two_pow hacc1_lt (lt_of_lt_of_le (Nat.xor_lt_two_pow (opkHasOpt_lt m.opkId) (opkHasOpt_lt opkId?)) h2_32))
    (lt_of_lt_of_le (Nat.xor_lt_two_pow (opkValBv_lt m.opkId) (opkValU32_lt opkId?)) h2_32)
  have hacc3_lt : acc3 < 2 ^ w := Nat.or_lt_two_pow hacc2_lt (lt_of_lt_of_le (Nat.xor_lt_two_pow m.kpkId.isLt pqspkId.toBitVec.isLt) h2_32)
  let InvIkEk (mem : Nat → Nat) : Prop :=
    mem (hp + 10) = x + 1 ∧ mem (hp + 14) = sf.slots 3 ∧ mem (hp + 15) = pIk ∧ mem (hp + 16) = 288 ∧
    mem (hp + 17) = sf.slots 2 ∧ mem (hp + 18) = pEk ∧ mem (hp + 19) = 288
  have dA := partUnpackA_det (spec := spec) (M := M) dst o hb.left.left.left.left.left fp hp root x N_c q0 bobAcc
    regIdA m m0 sf hw hdst hfh hroot_eq hL.root_le hL.b_eq hL.p1_le hL.preg_le hL.reg_val hL.p2_le hslots.2.2.2.2.2.2.1
  have dIk := (partUnpackIkEk_det (spec := spec) (M := M) (o + 25) hb.left.left.left.left.right fp hp x pHdr bWord
    regTerm q0 m0 sf (by omega) hfh hL.phdr_le hL.h1_le).mono'
    (Q' := fun _ c' => PartBaseInv w fp hp m0 q0 sf c' ∧ InvIkEk c'.data.mem ∧
      c'.data.regs xS = bWord ∧ c'.data.regs xD = partH2 m0 root ∧
      c'.data.regs xP = 4294967295 ∧ c'.data.regs u5 = 1 ∧ c'.data.regs xF = regTerm)
    (fun _ h => h) (fun _ _ _ ⟨hb0, h10, h14, h15, h16, h17, h18, h19, hrest⟩ => ⟨hb0, ⟨h10, h14, h15, h16, h17, h18, h19⟩, hrest⟩) le_rfl
  have dSpk := partUnpackSpk_det (spec := spec) (M := M) (Inv := InvIkEk) (o + 51) (blk_cast (blk_r 51 hb.left.left.left (by simp)) (by omega))
    fp hp (partH2 m0 root) bWord regTerm q0 spkId m m0 sf hw hfh hL.h2_le hL.pspk_le hL.spk_val hslots.2.2.2.2.2.2.2.1 hreg_lt
  have dOpk := partUnpackOpk_det (spec := spec) (M := M) (Inv := InvIkEk) (o + 62) (blk_cast (blk_r 62 hb.left.left (by simp)) (by omega))
    fp hp (partH3 m0 root) bWord acc1 q0 opkId? m m0 sf hw hfh hL.h3_le hL.opk_none hL.opk_some hs0 hs1 hacc1_lt
  have dKem := partUnpackKem_det (spec := spec) (M := M) (o + 82) (blk_cast (blk_r 82 hb.left (by simp)) (by omega))
    fp hp x (partH4 m0 root) pIk pEk bWord acc2 q0 pqspkId m m0 sf hw hfh hL.h4_le hL.ppq_le hL.pq_val hslots.2.2.2.2.2.2.2.2.1 hacc2_lt
  have dLen := (partLenAndInit_det (spec := spec) (M := M) (o + 104) (blk_cast (blk_r 104 hb (by simp)) (by omega))
    fp hp x pIk pEk pKem acc3 q0 bobAcc ikAPk ekAPk kemCt m0 sf hw hfh hL.pik_le hL.pik_hdr hL.fit_ik hL.pek_le
    hL.pek_hdr hL.fit_ek hL.pkem_le hL.pkem_hdr hL.fit_kem hacc3_lt).mono'
    (Q' := fun _ c' => PartBaseInv w fp hp m0 q0 sf c' ∧ PartDescTable hp x pIk pEk pKem sf c'.data.mem ∧
      c'.data.mem (hp + 11) = initAcc ∧ c'.data.mem (hp + 13) = 0 ∧ c'.data.regs u1 = 0 ∧ c'.data.regs u2 = 9)
    (fun _ h => h) (fun _ _ _ ⟨hb0, h10, h11, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, hu1, hu2⟩ =>
      ⟨hb0, ⟨h10, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩, h11, h13, hu1, hu2⟩) le_rfl
  exact det_seq_ex (o := o) (la := 104) (lb := 26)
    (det_seq_ex (o := o) (la := 82) (lb := 22)
      (det_seq_ex (o := o) (la := 62) (lb := 20)
        (det_seq_ex (o := o) (la := 51) (lb := 11)
          (det_seq_ex (o := o) (la := 25) (lb := 26) ⟨_, dA⟩ ⟨_, dIk⟩ (t := 51) le_rfl)
          ⟨_, dSpk⟩ (t := 62) le_rfl) dOpk (t := 80) le_rfl) ⟨_, dKem⟩ (t := 102) le_rfl) ⟨_, dLen⟩ (t := 128) le_rfl

/-- Inner `cmpLoop` invariant at `k` remaining iterations (`idx = N - k`). -/
@[expose] def CmpLoopInv (w fp hp x pos pXs N acc0 cur : Nat) (bs : List (BitVec 8)) (xs : List UInt8)
    (pIk pEk pKem : Nat) (m0 : Nat → Nat) (q0 : Nat) (sf : PkSt) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  k ≤ N ∧ PartBaseInv w fp hp m0 q0 sf c ∧ PartDescTable hp x pIk pEk pKem sf c.data.mem ∧
  c.data.mem (hp + 13) = cur ∧ c.data.mem (hp + 11) = cmpPrefixAcc bs pos xs (N - k) acc0 ∧
  c.data.regs xA = x + 1 ∧ c.data.regs xS = 9 * (pos + (N - k)) ∧ c.data.regs xE = 9 * (pos + N) ∧
  c.data.regs xD = pXs + 1 ∧ c.data.regs xP = 9 * (N - k) ∧ c.data.regs xF = 9 * xs.length

theorem cmpLoopInv_goto {fp hp x pos pXs N acc0 cur : Nat} {bs : List (BitVec 8)} {xs : List UInt8}
    {pIk pEk pKem : Nat} {m0 : Nat → Nat} {q0 : Nat} {sf : PkSt} {k : Nat} (c : RAMCfg numRegs) (pc' : Nat)
    (h : CmpLoopInv w fp hp x pos pXs N acc0 cur bs xs pIk pEk pKem m0 q0 sf k c) :
    CmpLoopInv w fp hp x pos pXs N acc0 cur bs xs pIk pEk pKem m0 q0 sf k (goto c pc') := by
  simpa [CmpLoopInv, PartBaseInv, goto] using h

set_option linter.unusedSimpArgs false in
private theorem cmpSwap_det (o : Nat) (hb : BlockAt p o cmpSwap) (aVal sVal dVal pVal : Nat) :
    DetB (spec := spec) w M p o 6
      (fun c => c.data.regs xA = aVal ∧ c.data.regs xS = sVal ∧ c.data.regs xD = dVal ∧ c.data.regs xP = pVal)
      (execs cmpSwap)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs xW = c.data.regs xW ∧ c'.data.regs xMask = c.data.regs xMask ∧
        c'.data.regs xB = c.data.regs xB ∧ c'.data.regs xE = c.data.regs xE ∧
        c'.data.regs xF = c.data.regs xF ∧ c'.data.regs u3 = c.data.regs u3 ∧
        c'.data.regs xA = dVal ∧ c'.data.regs xS = pVal ∧ c'.data.regs xD = aVal ∧ c'.data.regs xP = sVal) 6 :=
  det_straight_both cmpSwap o hb fun _ ⟨hA, hS, hD, hP⟩ =>
    ⟨by simp [cmpSwap, SafeAll, Safe], by exec_simp [cmpSwap, hA, hS, hD, hP]⟩

theorem cmpReadHdr_det (o : Nat) (hb : BlockAt p o cmpReadHdr)
    (hbase fp hp x pos pXs N idx : Nat) (xs : List UInt8) (m0 : Nat → Nat) (q0 : Nat) (sf : PkSt)
    {MemInv : (Nat → Nat) → Prop} (hw : 16 ≤ w)
    (hfh : Fits w hp) (hfitXs : Fits w (9 * xs.length + 1))
    (hBlobXs : BlobAt w m0 hbase hp pXs (BitCodec.encode (ofU8 xs))) (hidx : idx < xs.length) :
    ∃ g, DetB (spec := spec) w M p o 31
      (fun c => PartBaseInv w fp hp m0 q0 sf c ∧ MemInv c.data.mem ∧
        c.data.regs xA = x + 1 ∧ c.data.regs xS = 9 * (pos + idx) ∧ c.data.regs xE = 9 * (pos + N) ∧
        c.data.regs xD = pXs + 1 ∧ c.data.regs xP = 9 * idx ∧ c.data.regs xF = 9 * xs.length) g
      (fun _ c' => PartBaseInv w fp hp m0 q0 sf c' ∧ MemInv c'.data.mem ∧
        c'.data.regs xA = x + 1 ∧ c'.data.regs xS = 9 * (pos + idx) ∧ c'.data.regs xE = 9 * (pos + N) ∧
        c'.data.regs xD = pXs + 1 ∧ c'.data.regs xP = 9 * idx ∧ c'.data.regs xF = 9 * xs.length ∧
        c'.data.regs u3 = 1 + 2 * expByte xs idx) 31 := by
  have hw0 : 0 < w := by omega
  obtain ⟨_, _, hpXs_end⟩ := blob_facts hw0 hBlobXs
  have hof_len : (ofU8 xs).length = xs.length := by simp [ofU8]
  rw [hof_len] at hpXs_end
  have hdiv_le : (9 * idx) / w ≤ (9 * xs.length) / w := Nat.div_le_div_right (by omega)
  let R (a s d p_ : Nat) (c : RAMCfg numRegs) : Prop :=
    PartBaseInv w fp hp m0 q0 sf c ∧ MemInv c.data.mem ∧ c.data.regs xA = a ∧ c.data.regs xS = s ∧
    c.data.regs xE = 9 * (pos + N) ∧ c.data.regs xD = d ∧ c.data.regs xP = p_ ∧ c.data.regs xF = 9 * xs.length
  have h1' : DetB (spec := spec) w M p o 6 (R (x + 1) (9 * (pos + idx)) (pXs + 1) (9 * idx)) (execs cmpSwap)
      (fun _ c1 => R (pXs + 1) (9 * idx) (x + 1) (9 * (pos + idx)) c1) 6 :=
    (cmpSwap_det o hb.left.left (x + 1) (9 * (pos + idx)) (pXs + 1) (9 * idx)).mono'
      (fun _ ⟨_, _, hA, hS, _, hD, hP, _⟩ => ⟨hA, hS, hD, hP⟩)
      (fun _ _ ⟨⟨hq, hfp, hhp, hW, hM, hB, hlow, hsl⟩, hmi, _, _, hE, _, _, hF⟩
        ⟨hq', hm', hfp', hhp', hW', hM', hB', hE', hF', _, hA', hS', hD', hP'⟩ =>
        ⟨⟨hq'.trans hq, hfp'.trans hfp, hhp'.trans hhp, hW'.trans hW, hM'.trans hM, hB'.trans hB, hm' ▸ hlow, hm' ▸ hsl⟩,
          hm' ▸ hmi, hA', hS', hE'.trans hE, hD', hP', hF'.trans hF⟩) le_rfl
  have h2' : DetB (spec := spec) w M p (o + 6) 19 (R (pXs + 1) (9 * idx) (x + 1) (9 * (pos + idx))) (execs rdCode)
      (fun _ c2 => R (pXs + 1) (9 * idx) (x + 1) (9 * (pos + idx)) c2 ∧ c2.data.regs u3 = 1 + 2 * expByte xs idx) 19 :=
    (rd_det (o + 6) hb.left.right (pXs + 1) (9 * idx) hw (fits_mono hfh (by omega)) (fits_mono hfitXs (by omega))).mono'
      (fun _ ⟨hb0, _, hA, hS, _⟩ => ⟨hb0.2.2.2.1, hb0.2.2.2.2.1, hA, hS, hb0.2.2.2.2.2.1⟩)
      (fun _ _ ⟨⟨hq, hfp, hhp, hW, hM, hB, hlow, hsl⟩, hmi, hA, hS, hE, hD, hP, hF⟩ ⟨hq', hm', hkeep, hu3⟩ => by
        have hidx' : idx < (ofU8 xs).length := by rw [hof_len]; exact hidx
        rw [rdVal_byte hw hBlobXs hlow hidx', show ((ofU8 xs)[idx]'hidx').toNat = expByte xs idx by unfold expByte; simp [hidx, ofU8]] at hu3
        exact ⟨⟨⟨hq'.trans hq, (hkeep regFp (by decide)).trans hfp, (hkeep regHp (by decide)).trans hhp,
          (hkeep xW (by decide)).trans hW, (hkeep xMask (by decide)).trans hM, (hkeep xB (by decide)).trans hB,
          hm' ▸ hlow, hm' ▸ hsl⟩, hm' ▸ hmi, (hkeep xA (by decide)).trans hA, (hkeep xS (by decide)).trans hS,
          (hkeep xE (by decide)).trans hE, (hkeep xD (by decide)).trans hD, (hkeep xP (by decide)).trans hP,
          (hkeep xF (by decide)).trans hF⟩, hu3⟩) le_rfl
  have h3' : DetB (spec := spec) w M p (o + 25) 6
      (fun c2 => R (pXs + 1) (9 * idx) (x + 1) (9 * (pos + idx)) c2 ∧ c2.data.regs u3 = 1 + 2 * expByte xs idx)
      (execs cmpSwap) (fun _ c' => R (x + 1) (9 * (pos + idx)) (pXs + 1) (9 * idx) c' ∧ c'.data.regs u3 = 1 + 2 * expByte xs idx) 6 :=
    (cmpSwap_det (o + 25) (blk_cast (blk_r 25 hb (by simp)) (by omega)) (pXs + 1) (9 * idx) (x + 1) (9 * (pos + idx))).mono'
      (fun _ ⟨⟨_, _, hA, hS, _, hD, hP, _⟩, _⟩ => ⟨hA, hS, hD, hP⟩)
      (fun _ _ ⟨⟨⟨hq, hfp, hhp, hW, hM, hB, hlow, hsl⟩, hmi, _, _, hE, _, _, hF⟩, hu3⟩
        ⟨hq', hm', hfp', hhp', hW', hM', hB', hE', hF', hu3', hA', hS', hD', hP'⟩ =>
        ⟨⟨⟨hq'.trans hq, hfp'.trans hfp, hhp'.trans hhp, hW'.trans hW, hM'.trans hM, hB'.trans hB, hm' ▸ hlow, hm' ▸ hsl⟩,
          hm' ▸ hmi, hA', hS', hE'.trans hE, hD', hP', hF'.trans hF⟩, hu3'.trans hu3⟩) le_rfl
  obtain ⟨g, hg⟩ := det_seq_ex (o := o) (la := 25) (lb := 6)
    (det_seq_ex (o := o) (la := 6) (lb := 19) ⟨_, h1'⟩ ⟨_, h2'⟩ (t := 25) le_rfl) ⟨_, h3'⟩ (t := 31) le_rfl
  exact ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ ⟨⟨hb0, hmi, hA, hS, hE, hD, hP, hF⟩, hu3⟩ => ⟨hb0, hmi, hA, hS, hE, hD, hP, hF, hu3⟩) le_rfl⟩

set_option linter.unusedSimpArgs false in
theorem cmpBody_det (oB : Nat) (hb : BlockAt p oB (cmpBody oB))
    (hbase fp hp x pos pXs N acc0 cur k : Nat) (bs : List (BitVec 8)) (xs : List UInt8)
    (pIk pEk pKem : Nat) (m0 : Nat → Nat) (q0 : Nat) (sf : PkSt) (hw : 16 ≤ w)
    (hfh : Fits w (hp + 23)) (hfBs : Fits w (9 * bs.length + 1))
    (hBlobBs : BlobAt w m0 hbase hp x (BitCodec.encode bs)) (hpos_le : pos + N ≤ bs.length)
    (hfitXs : Fits w (9 * xs.length + 1))
    (hBlobXs : BlobAt w m0 hbase hp pXs (BitCodec.encode (ofU8 xs)))
    (hacc0 : acc0 < 2 ^ w) (hk : k + 1 ≤ N) :
    ∃ g, DetB (spec := spec) w M p oB 68
      (CmpLoopInv w fp hp x pos pXs N acc0 cur bs xs pIk pEk pKem m0 q0 sf (k + 1)) g
      (fun _ c' => CmpLoopInv w fp hp x pos pXs N acc0 cur bs xs pIk pEk pKem m0 q0 sf k c') 67 := by
  have hw0 : 0 < w := by omega
  let idx := N - (k + 1); have hpos_idx : pos + idx < bs.length := by dsimp only [idx]; omega
  obtain ⟨-, -, hxh⟩ := blob_facts hw0 hBlobBs
  have hdiv_bs : (9 * (pos + idx)) / w ≤ (9 * bs.length) / w := Nat.div_le_div_right (by omega)
  let accCur := cmpPrefixAcc bs pos xs idx acc0
  have haccCur : accCur < 2 ^ w := cmpPrefixAcc_lt hw bs pos xs idx hacc0
  let msgVal := 1 + 2 * (bs[pos + idx]'hpos_idx).toNat
  let expVal := 1 + 2 * expByte xs idx
  have hmsg_lt : msgVal < 2 ^ w := fits_two_pow_le hw (by have := (bs[pos + idx]'hpos_idx).isLt; dsimp only [msgVal]; omega)
  have hexp_lt : expVal < 2 ^ w := fits_two_pow_le hw (by have := expByte_lt_256 xs idx; dsimp only [expVal]; omega)
  let MemInv1 (mem : Nat → Nat) : Prop :=
    PartDescTable hp x pIk pEk pKem sf mem ∧ mem (hp + 13) = cur ∧ mem (hp + 11) = accCur ∧ mem (hp + 12) = msgVal
  have hbIte : BlockAt p (oB + 22) (iteCode (.lt xP xF) [.const u3 1] cmpReadHdr (oB + 22)) := blk_cast (blk_r 22 hb.left (by simp)) (by omega)
  have h1 : DetB (spec := spec) w M p oB 19 (CmpLoopInv w fp hp x pos pXs N acc0 cur bs xs pIk pEk pKem m0 q0 sf (k + 1)) (execs rdCode)
      (fun _ c1 => PartBaseInv w fp hp m0 q0 sf c1 ∧ PartDescTable hp x pIk pEk pKem sf c1.data.mem ∧
        c1.data.mem (hp + 13) = cur ∧ c1.data.mem (hp + 11) = accCur ∧
        c1.data.regs xA = x + 1 ∧ c1.data.regs xS = 9 * (pos + idx) ∧ c1.data.regs xE = 9 * (pos + N) ∧
        c1.data.regs xD = pXs + 1 ∧ c1.data.regs xP = 9 * idx ∧ c1.data.regs xF = 9 * xs.length ∧ c1.data.regs u3 = msgVal) 19 :=
    (rd_det oB hb.left.left.left (x + 1) (9 * (pos + idx)) hw (fits_mono hfh (by omega)) (fits_mono hfBs (by omega))).mono'
      (fun _ ⟨_, hb0, _, _, _, hA, hS, _⟩ => ⟨hb0.2.2.2.1, hb0.2.2.2.2.1, hA, hS, hb0.2.2.2.2.2.1⟩)
      (fun _ _ ⟨_, ⟨hq, hfp, hhp, hW, hM, hB, hlow, hsl⟩, hdesc, hm13, hm11, hA, hS, hE, hD, hP, hF⟩ ⟨hq', hm', hkeep, hu3⟩ => by
        rw [rdVal_byte hw hBlobBs hlow hpos_idx] at hu3
        exact ⟨⟨hq'.trans hq, (hkeep regFp (by decide)).trans hfp, (hkeep regHp (by decide)).trans hhp,
          (hkeep xW (by decide)).trans hW, (hkeep xMask (by decide)).trans hM, (hkeep xB (by decide)).trans hB,
          hm' ▸ hlow, hm' ▸ hsl⟩, hm' ▸ hdesc, hm' ▸ hm13, hm' ▸ hm11, (hkeep xA (by decide)).trans hA,
          (hkeep xS (by decide)).trans hS, (hkeep xE (by decide)).trans hE, (hkeep xD (by decide)).trans hD,
          (hkeep xP (by decide)).trans hP, (hkeep xF (by decide)).trans hF, hu3⟩) le_rfl
  have h2 : DetB (spec := spec) w M p (oB + 19) 3
      (fun c1 => PartBaseInv w fp hp m0 q0 sf c1 ∧ PartDescTable hp x pIk pEk pKem sf c1.data.mem ∧
        c1.data.mem (hp + 13) = cur ∧ c1.data.mem (hp + 11) = accCur ∧
        c1.data.regs xA = x + 1 ∧ c1.data.regs xS = 9 * (pos + idx) ∧ c1.data.regs xE = 9 * (pos + N) ∧
        c1.data.regs xD = pXs + 1 ∧ c1.data.regs xP = 9 * idx ∧ c1.data.regs xF = 9 * xs.length ∧ c1.data.regs u3 = msgVal)
      (execs cmpSaveU3)
      (fun _ c2 => PartBaseInv w fp hp m0 q0 sf c2 ∧ MemInv1 c2.data.mem ∧
        c2.data.regs xA = x + 1 ∧ c2.data.regs xS = 9 * (pos + idx) ∧ c2.data.regs xE = 9 * (pos + N) ∧
        c2.data.regs xD = pXs + 1 ∧ c2.data.regs xP = 9 * idx ∧ c2.data.regs xF = 9 * xs.length) 3 :=
    det_straight_both cmpSaveU3 (oB + 19) hb.left.left.right
      fun _ ⟨⟨hq, hfp, hhp, hW, hM, hB, hlow, hsl⟩, ⟨hm10, hm14, hm15, hm16, hm17, hm18, hm19, hm20, hm21, hm22⟩, hm13, hm11, hA, hS, hE, hD, hP, hF, hu3⟩ => by
        refine ⟨by exec_simp [cmpSaveU3, hhp]; and_intros <;> first | exact fits_two_pow_le hw (by omega) | exact fits_mono hfh (by omega), ?_⟩
        exec_simp [PartBaseInv, MemInv1, PartDescTable, cmpSaveU3, Nat.add_left_cancel_iff,
          hq, hfp, hhp, hW, hM, hB, hm10, hm14, hm15, hm16, hm17, hm18, hm19, hm20, hm21, hm22, hm13, hm11, hA, hS, hE, hD, hP, hF, hu3]
        exact ⟨fun z hz => by rw [ite_eq_right (by omega)]; exact hlow z hz, fun j hj => by rw [ite_eq_right (by omega)]; exact hsl j hj⟩
  have h3 : ∃ g, DetB (spec := spec) w M p (oB + 22) 34
      (fun c2 => PartBaseInv w fp hp m0 q0 sf c2 ∧ MemInv1 c2.data.mem ∧
        c2.data.regs xA = x + 1 ∧ c2.data.regs xS = 9 * (pos + idx) ∧ c2.data.regs xE = 9 * (pos + N) ∧
        c2.data.regs xD = pXs + 1 ∧ c2.data.regs xP = 9 * idx ∧ c2.data.regs xF = 9 * xs.length) g
      (fun _ c3 => PartBaseInv w fp hp m0 q0 sf c3 ∧ MemInv1 c3.data.mem ∧
        c3.data.regs xA = x + 1 ∧ c3.data.regs xS = 9 * (pos + idx) ∧ c3.data.regs xE = 9 * (pos + N) ∧
        c3.data.regs xD = pXs + 1 ∧ c3.data.regs xP = 9 * idx ∧ c3.data.regs xF = 9 * xs.length ∧ c3.data.regs u3 = expVal) 33 := by
    by_cases hidx : idx < xs.length
    · exact ite_true_ex (.lt xP xF) [.const u3 1] cmpReadHdr (oB + 22) hbIte
        (cmpReadHdr_det (MemInv := MemInv1) (oB + 22 + 1 + 2) (ite_then_blk hbIte) hbase fp hp x pos pXs N idx xs m0 q0 sf hw
          (fits_mono hfh (by omega)) hfitXs hBlobXs hidx)
        (fun _ _ ⟨_, _, _, _, _, _, hP, hF⟩ => by simp [condHolds, hP, hF]; omega)
        (fun c _ ⟨hb0, hrest⟩ => ⟨partBaseInv_goto c _ hb0, hrest⟩) (hoT := by simp) (hlt := cmpReadHdr_length) (hL := by simp)
    · have hexp1 : expVal = 1 := by dsimp only [expVal]; unfold expByte; simp [hidx]
      have hE : DetB (spec := spec) w M p (oB + 22 + 1) 1
          (fun c2 => PartBaseInv w fp hp m0 q0 sf c2 ∧ MemInv1 c2.data.mem ∧
            c2.data.regs xA = x + 1 ∧ c2.data.regs xS = 9 * (pos + idx) ∧ c2.data.regs xE = 9 * (pos + N) ∧
            c2.data.regs xD = pXs + 1 ∧ c2.data.regs xP = 9 * idx ∧ c2.data.regs xF = 9 * xs.length)
          (execs [.const u3 1])
          (fun _ c3 => PartBaseInv w fp hp m0 q0 sf c3 ∧ MemInv1 c3.data.mem ∧
            c3.data.regs xA = x + 1 ∧ c3.data.regs xS = 9 * (pos + idx) ∧ c3.data.regs xE = 9 * (pos + N) ∧
            c3.data.regs xD = pXs + 1 ∧ c3.data.regs xP = 9 * idx ∧ c3.data.regs xF = 9 * xs.length ∧ c3.data.regs u3 = expVal) 1 :=
        det_straight_both [.const u3 1] (oB + 22 + 1) (ite_else_blk hbIte)
          fun _ ⟨⟨hq, hfp, hhp, hW, hM, hB, hlow, hsl⟩, hmi, hA, hS, hE, hD, hP, hF⟩ =>
            ⟨by simp [SafeAll, Safe]; exact fits_two_pow_le hw (by omega),
             by exec_simp [PartBaseInv, hexp1, hq, hfp, hhp, hW, hM, hB, hA, hS, hE, hD, hP, hF]; exact ⟨⟨hlow, hsl⟩, hmi⟩⟩
      exact ite_false_ex (.lt xP xF) [.const u3 1] cmpReadHdr (oB + 22) hbIte
        (fun c pc' ⟨hb0, hrest⟩ => ⟨partBaseInv_goto c pc' hb0, hrest⟩) ⟨_, hE⟩
        (fun _ _ ⟨_, _, _, _, _, _, hP, hF⟩ => by simp [condHolds, hP, hF]; omega)
        (fun c _ ⟨hb0, hrest⟩ => ⟨partBaseInv_goto c _ hb0, hrest⟩)
  have haccNext_eq : cmpPrefixAcc bs pos xs (N - k) acc0 = accCur ||| (msgVal ^^^ expVal) := by
    rw [show N - k = idx + 1 by dsimp only [idx]; omega, cmpPrefixAcc, cmpStepAcc]; simp [hpos_idx, accCur, msgVal, expVal]
  have h4 : DetB (spec := spec) w M p (oB + 56) 12
      (fun c3 => PartBaseInv w fp hp m0 q0 sf c3 ∧ MemInv1 c3.data.mem ∧
        c3.data.regs xA = x + 1 ∧ c3.data.regs xS = 9 * (pos + idx) ∧ c3.data.regs xE = 9 * (pos + N) ∧
        c3.data.regs xD = pXs + 1 ∧ c3.data.regs xP = 9 * idx ∧ c3.data.regs xF = 9 * xs.length ∧ c3.data.regs u3 = expVal)
      (execs cmpTail) (fun _ c' => CmpLoopInv w fp hp x pos pXs N acc0 cur bs xs pIk pEk pKem m0 q0 sf k c') 12 :=
    det_straight_both cmpTail (oB + 56) (blk_cast (blk_r 56 hb (by simp)) (by omega))
      fun _ ⟨⟨hq, hfp, hhp, hW, hM, hB, hlow, hsl⟩, ⟨⟨hm10, hm14, hm15, hm16, hm17, hm18, hm19, hm20, hm21, hm22⟩, hm13, hm11, hm12⟩, hA, hS, hE, hD, hP, hF, hu3⟩ => by
        refine ⟨?_, ?_⟩
        · exec_simp [cmpTail, hhp, hm11, hm12, hS, hP, hu3]
          exact ⟨fits_two_pow_le hw (by omega), fits_mono hfh (by omega), Nat.xor_lt_two_pow hmsg_lt hexp_lt,
            fits_two_pow_le hw (by omega), fits_mono hfh (by omega), Nat.or_lt_two_pow haccCur (Nat.xor_lt_two_pow hmsg_lt hexp_lt),
            fits_two_pow_le hw (by omega), fits_mono hfBs (by dsimp only [idx]; omega), fits_mono hfBs (by dsimp only [idx]; omega)⟩
        · exec_simp [CmpLoopInv, PartBaseInv, PartDescTable, cmpTail, haccNext_eq, Nat.add_left_cancel_iff,
            hq, hfp, hhp, hW, hM, hB, hm10, hm14, hm15, hm16, hm17, hm18, hm19, hm20, hm21, hm22, hm13, hm11, hm12, hA, hS, hE, hD, hP, hF, hu3]
          exact ⟨by omega, ⟨fun z hz => by rw [ite_eq_right (by omega)]; exact hlow z hz,
            fun j hj => by rw [ite_eq_right (by omega)]; exact hsl j hj⟩, by dsimp only [idx]; omega, by dsimp only [idx]; omega⟩
  exact det_seq_ex (o := oB) (la := 56) (lb := 12)
    (det_seq_ex (o := oB) (la := 22) (lb := 34)
      (det_seq_ex (o := oB) (la := 19) (lb := 3) ⟨_, h1⟩ ⟨_, h2⟩ (t := 22) le_rfl) h3 (t := 55) le_rfl)
    ⟨_, h4⟩ (t := 67) le_rfl

theorem cmpLoop_det (oL : Nat) (hb : BlockAt p oL (cmpLoop oL))
    (hbase fp hp x pos pXs N acc0 cur : Nat) (bs : List (BitVec 8)) (xs : List UInt8)
    (pIk pEk pKem : Nat) (m0 : Nat → Nat) (q0 : Nat) (sf : PkSt) (hw : 16 ≤ w)
    (hfh : Fits w (hp + 23)) (hfBs : Fits w (9 * bs.length + 1))
    (hBlobBs : BlobAt w m0 hbase hp x (BitCodec.encode bs)) (hpos_le : pos + N ≤ bs.length)
    (hfitXs : Fits w (9 * xs.length + 1))
    (hBlobXs : BlobAt w m0 hbase hp pXs (BitCodec.encode (ofU8 xs))) (hacc0 : acc0 < 2 ^ w) :
    ∃ g, DetB (spec := spec) w M p oL 70
      (CmpLoopInv w fp hp x pos pXs N acc0 cur bs xs pIk pEk pKem m0 q0 sf N) g
      (fun _ c' => CmpLoopInv w fp hp x pos pXs N acc0 cur bs xs pIk pEk pKem m0 q0 sf 0 c')
      (69 * N + 1) := by
  have hbL : BlockAt p oL ([RAMInstr.branch (.eq xS xE) (oL + 68 + 2)] ++ (cmpBody (oL + 1) ++ [RAMInstr.jump oL])) := hb
  obtain ⟨gL, hgL⟩ := det_loopK (spec := spec) (w := w) (M := M) (p := p)
    (fun _ => 67) (.eq xS xE) (CmpLoopInv w fp hp x pos pXs N acc0 cur bs xs pIk pEk pKem m0 q0 sf)
    (fun c => (c.data.regs xE - c.data.regs xS) / 9) hbL.left.singleton
    (by simpa only [List.length_singleton, cmpBody_length] using hbL.right.right.singleton)
    (fun _ c pc' h => cmpLoopInv_goto c pc' h)
    (fun _ _ ⟨_, _, _, _, _, _, hS, hE, _⟩ => by simp [condHolds, hS, hE])
    (fun _ _ _ ⟨hk, _, _, _, _, _, hS, hE, _⟩ => by simp [condHolds, hS, hE]; omega)
    (fun _ _ ⟨hk, _, _, _, _, _, hS, hE, _⟩ => by rw [hS, hE]; omega)
    (fun k => by
      by_cases hk : k + 1 ≤ N
      · exact cmpBody_det (oL + 1) hbL.right.left hbase fp hp x pos pXs N acc0 cur k bs xs pIk pEk pKem m0 q0 sf hw hfh hfBs hBlobBs hpos_le hfitXs hBlobXs hacc0 hk
      · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) (oL + 1) 68 67 id (fun _ _ => False)).mono' (fun _ h => absurd h.1 hk) (fun _ _ _ h => h.elim) le_rfl⟩) N
  exact ⟨gL, hgL.mono' (fun _ h => h) (fun _ _ _ h => h) (by simpa only [loopT_const] using le_rfl)⟩

set_option linter.unusedSimpArgs false in
theorem cmpSinglePass_det (oOB : Nat) (hb : BlockAt p oOB (cmpOuterBody oOB))
    (hbase fp hp x pos pXs N acc0 cur : Nat) (bs : List (BitVec 8)) (xs : List UInt8)
    (pIk pEk pKem : Nat) (m0 : Nat → Nat) (q0 : Nat) (sf : PkSt) (hw : 16 ≤ w)
    (hfh : Fits w (hp + 23)) (hfBs : Fits w (9 * bs.length + 1)) (hcur : cur = 0 ∨ cur = 3 ∨ cur = 6)
    (hBlobBs : BlobAt w m0 hbase hp x (BitCodec.encode bs)) (hpos_le : pos + N ≤ bs.length)
    (hpXs : pXs + 1 ≤ hp) (hpXs_hdr : m0 pXs = 9 * xs.length + 1)
    (hfitXs : Fits w (9 * xs.length + 1))
    (hBlobXs : BlobAt w m0 hbase hp pXs (BitCodec.encode (ofU8 xs))) (hacc0 : acc0 < 2 ^ w) :
    ∃ g, DetB (spec := spec) w M p oOB 94
      (fun c => PartBaseInv w fp hp m0 q0 sf c ∧ PartDescTable hp x pIk pEk pKem sf c.data.mem ∧
        c.data.mem (hp + 13) = cur ∧ c.data.mem (hp + 11) = acc0 ∧
        c.data.mem (hp + 14 + cur) = 9 * pos ∧ c.data.mem (hp + 14 + cur + 1) = pXs ∧
        c.data.mem (hp + 14 + cur + 2) = 9 * N ∧ c.data.regs u1 = cur) g
      (fun _ c' => PartBaseInv w fp hp m0 q0 sf c' ∧ PartDescTable hp x pIk pEk pKem sf c'.data.mem ∧
        c'.data.mem (hp + 13) = cur + 3 ∧ c'.data.mem (hp + 11) = cmpPrefixAcc bs pos xs N acc0 ∧
        c'.data.regs u1 = cur + 3 ∧ c'.data.regs u2 = 9) (25 + 69 * N) := by
  have hcur_le : cur ≤ 6 := by omega
  have h1 : DetB (spec := spec) w M p oOB 17
      (fun c => PartBaseInv w fp hp m0 q0 sf c ∧ PartDescTable hp x pIk pEk pKem sf c.data.mem ∧
        c.data.mem (hp + 13) = cur ∧ c.data.mem (hp + 11) = acc0 ∧
        c.data.mem (hp + 14 + cur) = 9 * pos ∧ c.data.mem (hp + 14 + cur + 1) = pXs ∧
        c.data.mem (hp + 14 + cur + 2) = 9 * N ∧ c.data.regs u1 = cur) (execs cmpOuterPre)
      (fun _ c1 => CmpLoopInv w fp hp x pos pXs N acc0 cur bs xs pIk pEk pKem m0 q0 sf N c1) 17 :=
    det_straight_both cmpOuterPre oOB hb.left.left fun c ⟨⟨hq, hfp, hhp, hW, hM, hB, hlow, hsl⟩, hdesc, hm13, hm11, hd0, hd1, hd2, hu1⟩ => by
      have hm10 : c.data.mem (hp + 10) = x + 1 := hdesc.1
      have hm_xs : c.data.mem pXs = 9 * xs.length + 1 := by rw [hlow _ (by omega), hpXs_hdr]
      have h14a : hp + 14 + cur + 1 + 1 = hp + 14 + cur + 2 := by omega
      refine ⟨?_, ?_⟩
      · exec_simp [cmpOuterPre, hhp, hd0, hd1, h14a, hd2, hu1, hm_xs]
        and_intros <;> first | exact fits_two_pow_le hw (by omega) | exact fits_mono hfh (by omega) | exact fits_mono hfBs (by omega) | exact fits_mono hfitXs (by omega)
      · exec_simp [CmpLoopInv, PartBaseInv, cmpOuterPre, Nat.sub_self, cmpPrefixAcc,
          hq, hfp, hhp, hW, hM, hB, hm10, hm13, hm11, hd0, hd1, h14a, hd2, hu1, hm_xs]
        exact ⟨le_rfl, ⟨hlow, hsl⟩, hdesc, by omega, by omega, by omega⟩
  have h2 := cmpLoop_det (spec := spec) (M := M) (oOB + 17) hb.left.right hbase fp hp x pos pXs N acc0 cur bs xs pIk pEk pKem m0 q0 sf hw hfh hfBs hBlobBs hpos_le hfitXs hBlobXs hacc0
  have h3 : DetB (spec := spec) w M p (oOB + 87) 7 (CmpLoopInv w fp hp x pos pXs N acc0 cur bs xs pIk pEk pKem m0 q0 sf 0) (execs cmpOuterStep)
      (fun _ c' => PartBaseInv w fp hp m0 q0 sf c' ∧ PartDescTable hp x pIk pEk pKem sf c'.data.mem ∧
        c'.data.mem (hp + 13) = cur + 3 ∧ c'.data.mem (hp + 11) = cmpPrefixAcc bs pos xs N acc0 ∧
        c'.data.regs u1 = cur + 3 ∧ c'.data.regs u2 = 9) 7 :=
    det_straight_both cmpOuterStep (oOB + 87) (blk_cast (blk_r 87 hb (by simp)) (by omega))
      fun _ ⟨_, ⟨hq, hfp, hhp, hW, hM, hB, hlow, hsl⟩, ⟨hm10, hm14, hm15, hm16, hm17, hm18, hm19, hm20, hm21, hm22⟩, hm13, hm11, _⟩ => by
        rw [Nat.sub_zero] at hm11
        refine ⟨by exec_simp [cmpOuterStep, hhp, hm13]; and_intros <;> first | exact fits_two_pow_le hw (by omega) | exact fits_mono hfh (by omega), ?_⟩
        exec_simp [PartBaseInv, PartDescTable, cmpOuterStep, Nat.add_left_cancel_iff,
          hq, hfp, hhp, hW, hM, hB, hm10, hm14, hm15, hm16, hm17, hm18, hm19, hm20, hm21, hm22, hm13, hm11]
        exact ⟨fun z hz => by rw [ite_eq_right (by omega)]; exact hlow z hz, fun j hj => by rw [ite_eq_right (by omega)]; exact hsl j hj⟩
  exact det_seq_ex (o := oOB) (la := 87) (lb := 7)
    (det_seq_ex (o := oOB) (la := 17) (lb := 70) ⟨_, h1⟩ h2 (t := 18 + 69 * N) (by omega)) ⟨_, h3⟩ (t := 25 + 69 * N) (by omega)

@[expose] def outerPassAcc (bs : List (BitVec 8)) (ikPos bkPos kyberPos : Nat)
    (ikAPk ekAPk kemCt : List UInt8) (initAcc : Nat) : Nat → Nat
  | 0 => initAcc
  | 1 => cmpPrefixAcc bs ikPos ikAPk 32 initAcc
  | 2 => cmpPrefixAcc bs bkPos ekAPk 32 (cmpPrefixAcc bs ikPos ikAPk 32 initAcc)
  | _ => cmpPrefixAcc bs kyberPos kemCt 1568 (cmpPrefixAcc bs bkPos ekAPk 32 (cmpPrefixAcc bs ikPos ikAPk 32 initAcc))

@[expose] def outerT : Nat → Nat | 0 => 25 + 69 * 1568 | _ => 25 + 69 * 32

theorem cmpOuterLoop_det (oO : Nat) (hb : BlockAt p oO (cmpOuterLoop oO))
    (hbase fp hp x ikPos bkPos kyberPos pIk pEk pKem initAcc : Nat)
    (bs : List (BitVec 8)) (ikAPk ekAPk kemCt : List UInt8)
    (m0 : Nat → Nat) (q0 : Nat) (sf : PkSt) (hw : 16 ≤ w)
    (hfh : Fits w (hp + 23)) (hfBs : Fits w (9 * bs.length + 1))
    (hBlobBs : BlobAt w m0 hbase hp x (BitCodec.encode bs))
    (hs3 : sf.slots 3 = 9 * ikPos) (hik_le : ikPos + 32 ≤ bs.length)
    (hs2 : sf.slots 2 = 9 * bkPos) (hbk_le : bkPos + 32 ≤ bs.length)
    (hs9 : sf.slots 9 = 9 * kyberPos) (hct_le : kyberPos + 1568 ≤ bs.length)
    (hpIk : pIk + 1 ≤ hp) (hpIk_hdr : m0 pIk = 9 * ikAPk.length + 1) (hfitIk : Fits w (9 * ikAPk.length + 1))
    (hBlobIk : BlobAt w m0 hbase hp pIk (BitCodec.encode (ofU8 ikAPk)))
    (hpEk : pEk + 1 ≤ hp) (hpEk_hdr : m0 pEk = 9 * ekAPk.length + 1) (hfitEk : Fits w (9 * ekAPk.length + 1))
    (hBlobEk : BlobAt w m0 hbase hp pEk (BitCodec.encode (ofU8 ekAPk)))
    (hpKem : pKem + 1 ≤ hp) (hpKem_hdr : m0 pKem = 9 * kemCt.length + 1) (hfitKem : Fits w (9 * kemCt.length + 1))
    (hBlobKem : BlobAt w m0 hbase hp pKem (BitCodec.encode (ofU8 kemCt))) (hinit : initAcc < 2 ^ w) :
    ∃ g, DetB (spec := spec) w M p oO 96
      (fun c => PartBaseInv w fp hp m0 q0 sf c ∧ PartDescTable hp x pIk pEk pKem sf c.data.mem ∧
        c.data.mem (hp + 11) = initAcc ∧ c.data.mem (hp + 13) = 0 ∧ c.data.regs u1 = 0 ∧ c.data.regs u2 = 9) g
      (fun _ c' => PartBaseInv w fp hp m0 q0 sf c' ∧ PartDescTable hp x pIk pEk pKem sf c'.data.mem ∧
        c'.data.mem (hp + 11) = outerPassAcc bs ikPos bkPos kyberPos ikAPk ekAPk kemCt initAcc 3) 112690 := by
  have hbL : BlockAt p oO ([RAMInstr.branch (.eq u1 u2) (oO + 94 + 2)] ++ (cmpOuterBody (oO + 1) ++ [RAMInstr.jump oO])) := hb
  let Inv (k : Nat) (c : RAMCfg numRegs) : Prop :=
    k ≤ 3 ∧ PartBaseInv w fp hp m0 q0 sf c ∧ PartDescTable hp x pIk pEk pKem sf c.data.mem ∧
    c.data.mem (hp + 11) = outerPassAcc bs ikPos bkPos kyberPos ikAPk ekAPk kemCt initAcc (3 - k) ∧
    c.data.mem (hp + 13) = 3 * (3 - k) ∧ c.data.regs u1 = 3 * (3 - k) ∧ c.data.regs u2 = 9
  have hacc1 := cmpPrefixAcc_lt hw bs ikPos ikAPk 32 hinit
  have hacc2 := cmpPrefixAcc_lt hw bs bkPos ekAPk 32 hacc1
  obtain ⟨gL, hgL⟩ := det_loopK (spec := spec) (w := w) (M := M) (p := p)
    outerT (.eq u1 u2) Inv (fun c => (9 - c.data.regs u1) / 3) hbL.left.singleton
    (by simpa only [List.length_singleton, cmpOuterBody_length] using hbL.right.right.singleton)
    (fun _ c pc' ⟨hk, hb0, hrest⟩ => ⟨hk, partBaseInv_goto c pc' hb0, hrest⟩)
    (fun _ _ ⟨_, _, _, _, _, hu1, hu2⟩ => by simp [condHolds, hu1, hu2])
    (fun _ _ _ ⟨hk, _, _, _, _, hu1, hu2⟩ => by simp [condHolds, hu1, hu2]; omega)
    (fun _ _ ⟨hk, _, _, _, _, hu1, _⟩ => by rw [hu1]; omega)
    (fun k => by
      by_cases hk : k + 1 ≤ 3
      · rcases (by omega : k = 2 ∨ k = 1 ∨ k = 0) with rfl | rfl | rfl
        · obtain ⟨gP, hgP⟩ := cmpSinglePass_det (spec := spec) (M := M) (oO + 1) hbL.right.left hbase fp hp x ikPos pIk 32 initAcc 0 bs ikAPk pIk pEk pKem m0 q0 sf hw hfh hfBs (Or.inl rfl) hBlobBs hik_le hpIk hpIk_hdr hfitIk hBlobIk hinit
          exact ⟨gP, hgP.mono' (fun _ ⟨_, hb0, hd, h11, h13, hu1, _⟩ => ⟨hb0, hd, h13, h11, by simpa [hs3] using hd.2.1, by simpa using hd.2.2.1, by simpa using hd.2.2.2.1, hu1⟩) (fun _ _ _ ⟨hb0, hd, h13, h11, hu1, hu2⟩ => ⟨by decide, hb0, hd, h11, h13, hu1, hu2⟩) le_rfl⟩
        · obtain ⟨gP, hgP⟩ := cmpSinglePass_det (spec := spec) (M := M) (oO + 1) hbL.right.left hbase fp hp x bkPos pEk 32 (outerPassAcc bs ikPos bkPos kyberPos ikAPk ekAPk kemCt initAcc 1) 3 bs ekAPk pIk pEk pKem m0 q0 sf hw hfh hfBs (Or.inr (Or.inl rfl)) hBlobBs hbk_le hpEk hpEk_hdr hfitEk hBlobEk hacc1
          exact ⟨gP, hgP.mono' (fun _ ⟨_, hb0, hd, h11, h13, hu1, _⟩ => by
            rw [show hp + 14 + 3 = hp + 17 by omega, show hp + 17 + 1 = hp + 18 by omega, show hp + 17 + 2 = hp + 19 by omega]
            exact ⟨hb0, hd, h13, h11, by rw [hd.2.2.2.2.1, hs2], hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1, hu1⟩) (fun _ _ _ ⟨hb0, hd, h13, h11, hu1, hu2⟩ => ⟨by decide, hb0, hd, h11, h13, hu1, hu2⟩) le_rfl⟩
        · obtain ⟨gP, hgP⟩ := cmpSinglePass_det (spec := spec) (M := M) (oO + 1) hbL.right.left hbase fp hp x kyberPos pKem 1568 (outerPassAcc bs ikPos bkPos kyberPos ikAPk ekAPk kemCt initAcc 2) 6 bs kemCt pIk pEk pKem m0 q0 sf hw hfh hfBs (Or.inr (Or.inr rfl)) hBlobBs hct_le hpKem hpKem_hdr hfitKem hBlobKem hacc2
          exact ⟨gP, hgP.mono' (fun _ ⟨_, hb0, hd, h11, h13, hu1, _⟩ => by
            rw [show hp + 14 + 6 = hp + 20 by omega, show hp + 20 + 1 = hp + 21 by omega, show hp + 20 + 2 = hp + 22 by omega]
            exact ⟨hb0, hd, h13, h11, by rw [hd.2.2.2.2.2.2.2.1, hs9], hd.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2, hu1⟩) (fun _ _ _ ⟨hb0, hd, h13, h11, hu1, hu2⟩ => ⟨by decide, hb0, hd, h11, h13, hu1, hu2⟩) le_rfl⟩
      · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) (oO + 1) 94 (outerT k) id (fun _ _ => False)).mono' (fun _ h => absurd h.1 hk) (fun _ _ _ h => h.elim) le_rfl⟩) 3
  exact ⟨gL, hgL.mono' (fun _ h => ⟨le_rfl, h⟩) (fun _ _ _ ⟨_, hb0, hdesc, hm11, _⟩ => ⟨hb0, hdesc, hm11⟩) (by decide)⟩

set_option linter.unusedSimpArgs false in
private theorem partPrekeyFinish_det (o : Nat) (hb : BlockAt p o partPrekeyFinish)
    (fp hp x pos len finalAcc pIk pEk pKem q0 : Nat) (m0 : Nat → Nat) (sf : PkSt)
    (hw : 16 ≤ w) (hfh : Fits w (hp + 23)) (hfLx : Fits w (9 * (pos + len) + 1))
    (hs4 : sf.slots 4 = 9 * pos) (hs5 : sf.slots 5 = len) :
    DetB (spec := spec) w M p o 15
      (fun c => PartBaseInv w fp hp m0 q0 sf c ∧ PartDescTable hp x pIk pEk pKem sf c.data.mem ∧ c.data.mem (hp + 11) = finalAcc)
      (execs partPrekeyFinish) (fun _ c' => WireSelSt w fp hp x (9 * pos) (9 * pos + 9 * len) finalAcc m0 q0 c') 15 :=
  det_straight_both partPrekeyFinish o hb fun c ⟨⟨hq, hfp, hhp, hW, hM, hB, hlow, hsl⟩, hdesc, hm11⟩ => by
    have hm10 : c.data.mem (hp + 10) = x + 1 := hdesc.1
    have hm4 : c.data.mem (hp + 4) = 9 * pos := by rw [hsl 4 (by decide), hs4]
    have hm5 : c.data.mem (hp + 5) = len := by rw [hsl 5 (by decide), hs5]
    refine ⟨?_, ?_⟩
    · exec_simp [partPrekeyFinish, hhp, hm4, hm5]
      and_intros <;> first | exact fits_two_pow_le hw (by omega) | exact fits_mono hfh (by omega) | exact fits_mono hfLx (by omega)
    · exec_simp [WireSelSt, partPrekeyFinish, hq, hfp, hhp, hW, hM, hB, hm10, hm4, hm5, hm11]
      exact ⟨by omega, hlow⟩

private theorem partPrekey_det (dst oT : Nat) (hb : BlockAt p oT (partPrekey dst oT))
    (hbase fp hp root ikPos bkPos innerPos kyberPos q0 : Nat) (bobAcc : Bool) (regIdA : BitVec 32)
    (ikAPk ekAPk : List UInt8) (spkId : UInt32) (opkId? : Option UInt32)
    (pqspkId : UInt32) (kemCt : List UInt8) (bs : List (BitVec 8))
    (m : PreKeyMessageFields) (m0 : Nat → Nat) (sf : PkSt) (hw : 64 ≤ w)
    (hdst : fp + dst + 2 ≤ hp) (hfh : Fits w (hp + 23)) (hroot_eq : m0 (fp + (dst + 1)) = root)
    (hL : PartDomLayout w hbase hp root m0 bobAcc regIdA ikAPk ekAPk spkId opkId? pqspkId kemCt bs)
    (hslots : PkParsedSlots bs m m0 hp sf.slots)
    (hs3 : sf.slots 3 = 9 * ikPos) (hik_le : ikPos + 32 ≤ bs.length)
    (hs2 : sf.slots 2 = 9 * bkPos) (hbk_le : bkPos + 32 ≤ bs.length)
    (hs4 : sf.slots 4 = 9 * innerPos) (hin_le : innerPos + m.inner.length ≤ bs.length)
    (hs9 : sf.slots 9 = 9 * kyberPos) (hct_le : kyberPos + 1568 ≤ bs.length) :
    let x := partXC m0 root
    let finalAcc := partneredFinalAcc bs ikPos bkPos kyberPos bobAcc regIdA ikAPk ekAPk spkId opkId? pqspkId kemCt m
    ∃ g, DetB (spec := spec) w M p oT 241 (PkPreEnd w fp hp x bs.length m0 q0 sf) g
      (fun _ c' => WireSelSt w fp hp x (9 * innerPos) (9 * innerPos + 9 * m.inner.length) finalAcc m0 q0 c') 112833 := by
  intro x finalAcc; have hw16 : 16 ≤ w := by omega
  have d1 := partScalars_det (spec := spec) (M := M) dst oT hb.left.left hbase fp hp root x bs.length q0
    bobAcc regIdA ikAPk ekAPk spkId opkId? pqspkId kemCt bs m m0 sf hw hdst hfh hroot_eq hL hslots
  have d2 := cmpOuterLoop_det (spec := spec) (M := M) (oT + 130) (blk_cast (blk_r 130 hb.left (partScalars_length dst oT)) rfl)
    hbase fp hp x ikPos bkPos kyberPos (partPIk m0 root) (partPEk m0 root) (partPKem m0 root)
    (partneredInitAcc bobAcc regIdA ikAPk ekAPk spkId opkId? pqspkId kemCt m) bs ikAPk ekAPk kemCt m0 q0 sf
    hw16 hfh hL.fit_bs hL.blob_bs hs3 hik_le hs2 hbk_le hs9 hct_le hL.pik_le hL.pik_hdr hL.fit_ik hL.blob_ik
    hL.pek_le hL.pek_hdr hL.fit_ek hL.blob_ek hL.pkem_le hL.pkem_hdr hL.fit_kem hL.blob_kem
    (partneredInitAcc_lt hw bobAcc regIdA ikAPk ekAPk spkId opkId? pqspkId kemCt m hL.fit_ik hL.fit_ek hL.fit_kem)
  have d3 := partPrekeyFinish_det (spec := spec) (M := M) (oT + 226) (blk_cast (blk_r 226 hb (by simp)) (by omega))
    fp hp x innerPos m.inner.length finalAcc (partPIk m0 root) (partPEk m0 root) (partPKem m0 root) q0 m0 sf
    hw16 hfh (fits_mono hL.fit_bs (by omega)) hs4 hslots.2.2.2.2.2.1
  exact det_seq_ex (o := oT) (la := 226) (lb := 15)
    (det_seq_ex (o := oT) (la := 130) (lb := 96) d1 d2 (t := 112818) (by omega)) ⟨_, d3⟩ (t := 112833) (by omega)

set_option linter.unusedSimpArgs false in
private theorem partSel_set_u2 (o : Nat) (hb : BlockAt p o [.const u2 22])
    (fp hp x N_c q0 : Nat) (m0 : Nat → Nat) (sf : PkSt) (hw : 16 ≤ w) :
    ∃ g, DetB (spec := spec) w M p o 1 (PkRealizes w fp hp x N_c m0 q0 sf) g
      (fun _ c1 => PkPreEnd w fp hp x N_c m0 q0 sf c1 ∧ c1.data.regs u2 = 22) 1 :=
  ⟨_, det_straight_both [.const u2 22] o hb fun _ ⟨⟨hq, hfp, hhp, hW, hM, hB, hxA, hxE, hxD, hxS, hxP, hxF, hlow, hsl⟩, _⟩ =>
    ⟨by simp [SafeAll, Safe]; exact fits_two_pow_le hw (by omega),
     by exec_simp [PkPreEnd, hq, hfp, hhp, hW, hM, hB, hxA, hxE, hxD, hxS, hxP, hxF]; exact ⟨hlow, hsl⟩⟩⟩

theorem partSel_prekey_det (dst o : Nat) (hb : BlockAt p o (partSel dst o))
    (hbase fp hp root ikPos bkPos innerPos kyberPos q0 : Nat) (bobAcc : Bool) (regIdA : BitVec 32)
    (ikAPk ekAPk : List UInt8) (spkId : UInt32) (opkId? : Option UInt32)
    (pqspkId : UInt32) (kemCt : List UInt8) (bs : List (BitVec 8))
    (m : PreKeyMessageFields) (m0 : Nat → Nat) (sf : PkSt) (hw : 64 ≤ w) (hst22 : sf.core.st = 22)
    (hdst : fp + dst + 2 ≤ hp) (hfh : Fits w (hp + 23)) (hroot_eq : m0 (fp + (dst + 1)) = root)
    (hL : PartDomLayout w hbase hp root m0 bobAcc regIdA ikAPk ekAPk spkId opkId? pqspkId kemCt bs)
    (hslots : PkParsedSlots bs m m0 hp sf.slots)
    (hs3 : sf.slots 3 = 9 * ikPos) (hik_le : ikPos + 32 ≤ bs.length)
    (hs2 : sf.slots 2 = 9 * bkPos) (hbk_le : bkPos + 32 ≤ bs.length)
    (hs4 : sf.slots 4 = 9 * innerPos) (hin_le : innerPos + m.inner.length ≤ bs.length)
    (hs9 : sf.slots 9 = 9 * kyberPos) (hct_le : kyberPos + 1568 ≤ bs.length) :
    let x := partXC m0 root
    let finalAcc := partneredFinalAcc bs ikPos bkPos kyberPos bobAcc regIdA ikAPk ekAPk spkId opkId? pqspkId kemCt m
    ∃ g, DetB (spec := spec) w M p o 259 (PkRealizes w fp hp x bs.length m0 q0 sf) g
      (fun _ c' => WireSelSt w fp hp x (9 * innerPos) (9 * innerPos + 9 * m.inner.length) finalAcc m0 q0 c') 112836 := by
  intro x finalAcc
  have hb0 : BlockAt p o ([RAMInstr.const u2 22] ++ iteCode (.eq xD u2) (partNonPrekey dst) (partPrekey dst (o + 18)) (o + 1)) := hb
  exact det_seq_ex (o := o) (la := 1) (lb := 258)
    (partSel_set_u2 o hb0.left fp hp x bs.length q0 m0 sf (by omega))
    (ite_true_ex (tB := 112835) (.eq xD u2) (partNonPrekey dst) (partPrekey dst (o + 18)) (o + 1) hb0.right
      (partPrekey_det dst (o + 18) (ite_then_blk hb0.right) hbase fp hp root ikPos bkPos innerPos kyberPos q0
        bobAcc regIdA ikAPk ekAPk spkId opkId? pqspkId kemCt bs m m0 sf hw hdst hfh hroot_eq hL hslots
        hs3 hik_le hs2 hbk_le hs4 hin_le hs9 hct_le)
      (fun _ _ ⟨hp0, hu2⟩ => by simp [condHolds, hp0.2.2.2.2.2.2.2.2.1, hu2, hst22])
      (fun _ _ ⟨hp0, _⟩ => by simpa [PkPreEnd, goto] using hp0)
      (hoT := by simp) (hlt := partPrekey_length _ _) (hL := by simp)) (t := 112836) le_rfl

theorem partSel_nonprekey_det (dst o : Nat) (hb : BlockAt p o (partSel dst o))
    (fp hp root x N_c q0 : Nat) (bobAcc : Bool) (m0 : Nat → Nat) (sf : PkSt) (hw : 16 ≤ w)
    (hst23 : sf.core.st = 23) (hdst : fp + dst + 2 ≤ hp) (hroot_eq : m0 (fp + (dst + 1)) = root)
    (hroot : root + 2 ≤ hp) (hb_eq : m0 root = if bobAcc then 1 else 0) (hx : x + 2 ≤ hp) (hfh : Fits w hp) :
    let flag := ((9 - 9 * N_c) + ((m0 (x + 1) &&& 511) ^^^ 5)) + (1 - if bobAcc then 1 else 0)
    ∃ g, DetB (spec := spec) w M p o 259 (PkRealizes w fp hp x N_c m0 q0 sf) g
      (fun _ c' => WireSelSt w fp hp x 9 (9 * N_c) flag m0 q0 c') 18 := by
  intro flag
  have hb0 : BlockAt p o ([RAMInstr.const u2 22] ++ iteCode (.eq xD u2) (partNonPrekey dst) (partPrekey dst (o + 18)) (o + 1)) := hb
  exact det_seq_ex (o := o) (la := 1) (lb := 258)
    (partSel_set_u2 o hb0.left fp hp x N_c q0 m0 sf hw)
    (ite_false_ex (tB := 17) (.eq xD u2) (partNonPrekey dst) (partPrekey dst (o + 18)) (o + 1) hb0.right
      wireSelSt_goto ⟨_, partNonPrekey_det dst (o + 2) (ite_else_blk hb0.right) fp hp root x N_c q0 bobAcc m0 sf hw hdst hroot_eq hroot hb_eq hx hfh⟩
      (fun _ _ ⟨hp0, hu2⟩ => by simp [condHolds, hp0.2.2.2.2.2.2.2.2.1, hu2, hst23])
      (fun _ _ ⟨hp0, _⟩ => by simpa [PkPreEnd, goto] using hp0)
      (hoE := by omega) (hle := partNonPrekey_length _) (hL := by simp)) (t := 18) le_rfl

private theorem partSome_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (inp : ((atomicPureOps ℓ Pt).dom .partneredInnerBytes).denote) (slice : List (BitVec 8))
    (heval : (atomicPureOps ℓ Pt).eval .partneredInnerBytes inp = some slice)
    (hbase dst oS fp hp x pos q0 : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w)
    (hb : BlockAt p oS (wireInnerSome dst oS)) (hdst : fp + dst < hbase) (hhb : hbase ≤ hp)
    (hfit : Fits w (hp + partX inp.2.2.2.length)) (hBlob : BlobAt w m0 hbase hp x (BitCodec.encode inp.2.2.2))
    (hle : pos + slice.length ≤ inp.2.2.2.length) (hslice : (inp.2.2.2.drop pos).take slice.length = slice) :
    ∃ g, DetB (spec := spec) w M p oS 58
      (WireSelSt w fp hp x (9 * pos) (9 * pos + 9 * slice.length) 0 m0 q0) g
      (fun _ c' => PartPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst inp m0 q0 c')
      (38 * slice.length + 21) := by
  obtain ⟨bobAcc, regIdA, hdr, bs⟩ := inp; dsimp only at hfit hBlob hle hslice
  have hw0 : 0 < w := by omega
  obtain ⟨-, -, hxh⟩ := blob_facts hw0 hBlob
  have hz_src := Nat.zero_le (9 * bs.length / w); have hd_src := Nat.div_le_self (9 * bs.length) w
  have hd_dst := Nat.div_le_self (9 * slice.length) w
  have hfit' : Fits w (hp + (40 * bs.length + 120000)) := hfit
  let Lb := 9 * slice.length + 1
  have hsrc : ∀ i, i < 9 * pos + 9 * slice.length → x + 1 + i / w < hp := fun i hi => by
    have : i / w ≤ 9 * bs.length / w := Nat.div_le_div_right (by omega); omega
  have hSet := wireInnerOptSetup_det (spec := spec) (M := M) oS hb.left fp hp x pos slice.length q0 m0 hw
    (fits_mono hfit' (by omega)) (fits_mono hfit' (by omega))
  obtain ⟨gL, hLoop⟩ := seg_loop (spec := spec) (M := M) (oS + 10) hb.right.left fp (hp + 1) Lb
    (Function.update m0 hp (hp + 1)) q0 (fun _ => false) 0 (x + 1) (9 * pos) slice.length hp hw
    (fits_mono hfit' (by omega))
    (fits_mono hfit' (by have : (9 * pos + 9 * slice.length) / w ≤ 9 * bs.length / w := Nat.div_le_div_right (by omega); omega))
    (fits_mono hfit' (by omega)) (fits_mono hfit' (by rw [Nat.zero_add]; omega))
    (fun i hi => Nat.lt_succ_of_lt (hsrc i hi))
  have hFin := whisperFinOpt_det (spec := spec) (M := M) (oS + 10 + 38) dst hb.right.right fp (hp + 1) Lb hp hw
    (by dsimp only [Lb]; omega) (fits_mono hfit' (by dsimp only [Lb]; omega)) (fits_mono hfit' (by omega))
    (fits_mono hfit' (by show (hp + 1) + (9 * slice.length) / w + 1 + 1 ≤ _; omega))
  have hA2 := MacroExtDet.det_seq (MacroExtDet.det_seq hSet hLoop fun _ _ _ hq => hq) hFin
    fun _ _ _ ⟨_, ⟨_, hF', hH', hW', _, _, _, _, _, hhd, _, _⟩, hxF'⟩ => ⟨hF', hH', hW', hxF', hhd⟩
  refine ⟨_, hA2.mono' (fun _ h => h) (fun c _ _ ⟨⟨_, ⟨hq1, _, _, _, _, _, _, _, hlow1, hhd1, hbits1, hinv1⟩, _⟩, hq2, hF2, hH2, hm2⟩ => ?_) (by omega)⟩
  have hWl := wordsFor_le_self (w := w) (L := Lb) hw0
  have hLb_enc : (BitCodec.encode slice).length = Lb := enc_len slice
  refine ⟨by rw [hq2, hq1], hF2, by rw [hH2]; omega, by rw [hH2]; show (hp + 1) + 1 + wordsFor w Lb ≤ hp + (40 * bs.length + 120000); dsimp only [Lb] at hWl ⊢; omega,
    fun a ha hne => by rw [hm2, Function.update_of_ne hne, hlow1 a (by omega), Function.update_of_ne (by omega)], ?_⟩
  rw [heval]
  have hm_hp : Function.update ((execs wireInnerOptSetup c |> gL)).data.mem (fp + dst) hp hp = hp + 1 := by
    rw [Function.update_of_ne (by omega), hlow1 hp (by omega), Function.update_self]
  have henc : @sEnc (atomicSig ℓ Pt) _ (.bytes 32) slice = BitCodec.encode slice := rfl
  simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr]
  rw [hH2, hm2, Function.update_self, hm_hp, henc]
  refine ⟨by omega, hhb, by omega, by omega, hLb_enc ▸ fits_mono hfit' (by dsimp only [Lb]; omega),
    by rw [Function.update_of_ne (by omega), hhd1, hLb_enc], by omega, by rw [hLb_enc], ?_⟩
  rw [unpackWords_eq_iff_sb hw0]; intro i hi; rw [hLb_enc] at hi
  have hsbm : sb w (Function.update ((execs wireInnerOptSetup c |> gL)).data.mem (fp + dst) hp) ((hp + 1) + 1) i =
      sb w ((execs wireInnerOptSetup c |> gL)).data.mem ((hp + 1) + 1) i := by
    unfold sb; rw [Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (show fp + dst < (hp + 1) + 1 by omega) (Nat.le_add_right _ _)))]
  have hgd : (BitCodec.encode slice)[i]'(by rw [hLb_enc]; exact hi) = (BitCodec.encode slice).getD i false := by
    simp [List.getD, List.getElem?_eq_getElem (by rw [hLb_enc]; exact hi)]
  rw [hsbm, hgd]
  by_cases hi9 : i < 9 * slice.length
  · have hb1 := hbits1 i (by omega); beta_reduce at hb1
    rw [hb1, ite_eq_right (Nat.not_lt_zero i), Nat.sub_zero]
    have hsbm1 : sb w (Function.update m0 hp (hp + 1)) (x + 1) (9 * pos + i) = sb w m0 (x + 1) (9 * pos + i) := by
      unfold sb; rw [Function.update_of_ne (Nat.ne_of_lt (hsrc (9 * pos + i) (by omega)))]
    rw [hsbm1, sb_slice_eq hw0 hBlob hle hslice hi9]
  · obtain rfl : i = 9 * slice.length := by dsimp only [Lb] at hi; omega
    rw [enc_gD_last slice]; unfold sb; rw [Nat.zero_add] at hinv1; exact testBit_false_of_lt_pow hinv1 le_rfl

set_option linter.unusedSimpArgs false in
private theorem partNone_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (inp : ((atomicPureOps ℓ Pt).dom .partneredInnerBytes).denote)
    (heval : (atomicPureOps ℓ Pt).eval .partneredInnerBytes inp = none)
    (hbase dst oN fp hp x S E flag q0 : Nat) (m0 : Nat → Nat)
    (hb : BlockAt p oN (wireInnerNone dst)) (hdst : fp + dst < hp) (hfh : Fits w hp) :
    DetB (spec := spec) w M p oN 3
      (fun c => WireSelSt w fp hp x S E flag m0 q0 c ∧ c.data.regs u4 = 0) (execs (wireInnerNone dst))
      (fun _ c' => PartPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst inp m0 q0 c') 3 :=
  det_straight_both (wireInnerNone dst) oN hb fun _ ⟨⟨hq, hfp, hhp, _, _, _, _, _, _, _, hlow⟩, hu4⟩ => by
    refine ⟨by exec_simp [wireInnerNone, hfp]; exact ⟨fits_mono hfh (by omega), fits_mono hfh (by omega)⟩, ?_⟩
    refine ⟨by exec_simp [wireInnerNone, hq], by exec_simp [wireInnerNone, hfp],
      by exec_simp [wireInnerNone, hhp, le_refl],
      by exec_simp [wireInnerNone, hhp]; exact Nat.le_add_right hp _,
      fun a ha hne => by exec_simp [wireInnerNone, hfp]; rw [ite_eq_right hne]; exact hlow a ha, ?_⟩
    change Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase _ _ (.opt (B 32))
      (AtomicPureOp.eval ℓ Pt .partneredInnerBytes inp) _
    change AtomicPureOp.eval ℓ Pt .partneredInnerBytes inp = none at heval
    rw [heval]; exec_simp [wireInnerNone, hfp, hu4]; rfl

set_option linter.unusedSimpArgs false in
private theorem partOut_set_u4 (o : Nat) (hb : BlockAt p o [.const u4 0])
    (fp hp x S E flag q0 : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w) :
    ∃ g, DetB (spec := spec) w M p o 1 (WireSelSt w fp hp x S E flag m0 q0) g
      (fun _ c1 => WireSelSt w fp hp x S E flag m0 q0 c1 ∧ c1.data.regs u4 = 0) 1 :=
  ⟨_, det_straight_both [.const u4 0] o hb fun _ ⟨hq, hfp, hhp, hW, hM, hB, hxA, hxS, hxE, hu3, hlow⟩ =>
    ⟨by simp [SafeAll, Safe]; exact fits_two_pow_le hw (by omega),
     by exec_simp [WireSelSt, hq, hfp, hhp, hW, hM, hB, hxA, hxS, hxE, hu3]; exact hlow⟩⟩

theorem partOut_some_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (inp : ((atomicPureOps ℓ Pt).dom .partneredInnerBytes).denote) (slice : List (BitVec 8))
    (heval : (atomicPureOps ℓ Pt).eval .partneredInnerBytes inp = some slice)
    (hbase dst o fp hp x pos q0 : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w)
    (hb : BlockAt p o (wireInnerOut dst o)) (hdst : fp + dst < hbase) (hhb : hbase ≤ hp)
    (hfit : Fits w (hp + partX inp.2.2.2.length)) (hBlob : BlobAt w m0 hbase hp x (BitCodec.encode inp.2.2.2))
    (hle : pos + slice.length ≤ inp.2.2.2.length) (hslice : (inp.2.2.2.drop pos).take slice.length = slice) :
    ∃ g, DetB (spec := spec) w M p o 64
      (WireSelSt w fp hp x (9 * pos) (9 * pos + 9 * slice.length) 0 m0 q0) g
      (fun _ c' => PartPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst inp m0 q0 c')
      (38 * slice.length + 24) := by
  have hb0 : BlockAt p o ([RAMInstr.const u4 0] ++ iteCode (.eq u3 u4) (wireInnerNone dst) (wireInnerSome dst (o + 6)) (o + 1)) := hb
  have h2 : ∃ g, DetB (spec := spec) w M p (o + 1) 63
      (fun c1 => WireSelSt w fp hp x (9 * pos) (9 * pos + 9 * slice.length) 0 m0 q0 c1 ∧ c1.data.regs u4 = 0) g
      (fun _ c' => PartPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst inp m0 q0 c') (38 * slice.length + 23) :=
    ite_true_ex (.eq u3 u4) (wireInnerNone dst) (wireInnerSome dst (o + 6)) (o + 1) hb0.right
      (partSome_det ℓ Pt inp slice heval hbase dst (o + 6) fp hp x pos q0 m0 hw (ite_then_blk hb0.right) hdst hhb hfit hBlob hle hslice)
      (fun _ _ ⟨hsel, hu4⟩ => by simp [condHolds, hsel.2.2.2.2.2.2.2.2.2.1, hu4])
      (fun c _ ⟨hsel, _⟩ => wireSelSt_goto c _ hsel)
  exact det_seq_ex (partOut_set_u4 o hb0.left fp hp x (9 * pos) (9 * pos + 9 * slice.length) 0 q0 m0 hw) h2 (by omega)

theorem partOut_none_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (inp : ((atomicPureOps ℓ Pt).dom .partneredInnerBytes).denote)
    (heval : (atomicPureOps ℓ Pt).eval .partneredInnerBytes inp = none)
    (hbase dst o fp hp x S E flag q0 : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w)
    (hb : BlockAt p o (wireInnerOut dst o)) (hnz : flag ≠ 0) (hdst : fp + dst < hp) (hfh : Fits w hp) :
    ∃ g, DetB (spec := spec) w M p o 64 (WireSelSt w fp hp x S E flag m0 q0) g
      (fun _ c' => PartPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst inp m0 q0 c') 6 := by
  have hb0 : BlockAt p o ([RAMInstr.const u4 0] ++ iteCode (.eq u3 u4) (wireInnerNone dst) (wireInnerSome dst (o + 6)) (o + 1)) := hb
  have h2 : ∃ g, DetB (spec := spec) w M p (o + 1) 63
      (fun c1 => WireSelSt w fp hp x S E flag m0 q0 c1 ∧ c1.data.regs u4 = 0) g
      (fun _ c' => PartPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst inp m0 q0 c') 5 :=
    ite_false_ex (.eq u3 u4) (wireInnerNone dst) (wireInnerSome dst (o + 6)) (o + 1) hb0.right partPost_goto
      ⟨_, partNone_det ℓ Pt inp heval hbase dst (o + 2) fp hp x S E flag q0 m0 (ite_else_blk hb0.right) hdst hfh⟩
      (fun _ _ ⟨hsel, hu4⟩ => by simp only [condHolds, hsel.2.2.2.2.2.2.2.2.2.1, hu4, decide_eq_false_iff_not]; exact hnz)
      (fun c _ ⟨hsel, hu4⟩ => ⟨wireSelSt_goto c _ hsel, hu4⟩)
  exact det_seq_ex (partOut_set_u4 o hb0.left fp hp x S E flag q0 m0 hw) h2 (by omega)

private theorem part_fin_close {ℓ : Nat} {Pt : Type} [BitCodec Pt] {oF hbase fp hp dst root q0 t1 t2 : Nat}
    {m0 : Nat → Nat} {inp : ((atomicPureOps ℓ Pt).dom .partneredInnerBytes).denote}
    {Mid Pextra : RAMCfg numRegs → Prop}
    (h123 : ∃ g, DetB (spec := spec) w M p oF 441
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = root) g (fun _ c' => Mid c') t1)
    (hOut : ∃ g, DetB (spec := spec) w M p (oF + 441) 64 Mid g
      (fun _ c' => PartPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst inp m0 q0 c') t2)
    (ht : t1 + t2 ≤ partX inp.2.2.2.length) :
    ∃ g, DetB (spec := spec) w M p oF 505
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = root ∧ Pextra c) g
      (fun c c' => (c.queries, c.data.regs regFp, c.data.regs regHp, c.data.mem (c.data.regs regFp + (dst + 1)), c.data.mem) = (q0, fp, hp, root, m0) →
        PartPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase (c.data.regs regFp) (c.data.regs regHp) dst inp c.data.mem c.queries c')
      (partX inp.2.2.2.length) := by
  obtain ⟨gF, hgF⟩ := det_seq_ex (o := oF) (la := 441) (lb := 64) h123 hOut (t := partX inp.2.2.2.length) ht
  exact ⟨gF, hgF.mono' (fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩)
    (fun _ _ ⟨hq0, hfp, hhp, hm, _⟩ hq _ => by rw [hq0, hfp, hhp, hm]; exact hq) le_rfl⟩

theorem partneredInnerFin_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (inp : ((atomicPureOps ℓ Pt).dom .partneredInnerBytes).denote)
    (hbase dst room oF : Nat) (hroom : 2 ≤ room) (hw : 64 ≤ w)
    (hblk : BlockAt p oF (partneredInnerFin w dst oF)) :
    ∃ g, DetB (spec := spec) w M p oF 505
      (fun c =>
        (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧
          hbase ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + partX inp.2.2.2.length)) ∧
        PartDomLayout w hbase (c.data.regs regHp) (c.data.mem (c.data.regs regFp + (dst + 1))) c.data.mem
          inp.1 inp.2.1 inp.2.2.1.1 inp.2.2.1.2.1 inp.2.2.1.2.2.1 inp.2.2.1.2.2.2.1
          inp.2.2.1.2.2.2.2.1 inp.2.2.1.2.2.2.2.2 inp.2.2.2) g
      (fun c c' => PartPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase
        (c.data.regs regFp) (c.data.regs regHp) dst inp c.data.mem c.queries c')
      (partX inp.2.2.2.length) := by
  obtain ⟨bobAcc, regIdA, ⟨ikAPk, ekAPk, spkId, opkId?, pqspkId, kemCt⟩, bs⟩ := inp
  let hdr : (hdrT (ℓ := ℓ) (Pt := Pt)).denote := (ikAPk, (ekAPk, (spkId, (opkId?, (pqspkId, kemCt)))))
  have hw0 : 0 < w := by omega
  have hw16 : 16 ≤ w := by omega
  have hbSel : BlockAt p (oF + 182) (partSel dst (oF + 182)) := blk_cast (blk_r 182 hblk.left (by simp)) (by omega)
  have hbOut : BlockAt p (oF + 441) (wireInnerOut dst (oF + 441)) := blk_cast (blk_r 441 hblk (by simp)) (by omega)
  refine det_param _
    (fun c => (c.queries, c.data.regs regFp, c.data.regs regHp, c.data.mem (c.data.regs regFp + (dst + 1)), c.data.mem))
    (fun ⟨q0, fp, hp, root, m0⟩ c =>
      c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = root ∧
      ((fp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ hp ∧ Fits w (hp + partX bs.length)) ∧
        PartDomLayout w hbase hp root m0 bobAcc regIdA ikAPk ekAPk spkId opkId? pqspkId kemCt bs)) _
    (fun _ ⟨hP, hL⟩ => ⟨rfl, rfl, rfl, rfl, rfl, hP, hL⟩) fun ⟨q0, fp, hp, root, m0⟩ => ?_
  by_cases hValid : m0 (fp + (dst + 1)) = root ∧
      (fp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ hp ∧ Fits w (hp + partX bs.length)) ∧
      PartDomLayout w hbase hp root m0 bobAcc regIdA ikAPk ekAPk spkId opkId? pqspkId kemCt bs
  swap
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) oF 505 _ id (fun _ _ => False)).mono'
      (fun _ ⟨_, _, _, _, hroot_eq, hP, hL⟩ => hValid ⟨hroot_eq, hP, hL⟩) (fun _ _ _ h => h.elim) le_rfl⟩
  obtain ⟨hroot_eq, ⟨hdr_rm, _, hbh, hfit⟩, hL⟩ := hValid
  let x := partXC m0 root; obtain ⟨hLx, -, hxh⟩ := blob_facts hw0 hL.blob_bs
  have hz_src := Nat.zero_le (9 * bs.length / w)
  have hfit' : Fits w (hp + (40 * bs.length + 120000)) := hfit
  have h12 := det_seq_ex (o := oF) (la := 11) (lb := 171)
    ⟨_, partLdX_det (spec := spec) (M := M) dst oF hblk.left.left.left q0 fp hp root (partX bs.length) m0 hw16 hfit (by omega) hL.root_le hL.p1_le hL.p2_le⟩
    (pkParse_det (spec := spec) (M := M) (oF + 11) hblk.left.left.right hbase fp hp x q0 bs m0 hw hL.blob_bs (fits_mono hfit' (by omega)) (fits_mono hfit' (by omega)))
    (t := bs.length + 3361) (by omega)
  let F := 43 + bs.length / 128; let sf := runFrom F bs.length bs (PkSt.init m0 hp)
  cases hdec : e2eDecodePreKeyMsg bs with
  | some m =>
    obtain ⟨hcore, hslots⟩ := runFrom_pk_decode_some (F := F) rfl hdec m0 hp le_rfl
    obtain ⟨bkPos, hs2, hbk_le, hbk_sl⟩ := hslots.2.2.1
    obtain ⟨ikPos, hs3, hik_le, hik_sl⟩ := hslots.2.2.2.1
    obtain ⟨innerPos, hs4, hin_le, hin_sl⟩ := hslots.2.2.2.2.1
    obtain ⟨kyberPos, hs9, hct_eq, hct_sl⟩ := hslots.2.2.2.2.2.2.2.2.2.1
    have hct_le : kyberPos + 1568 ≤ bs.length := le_of_eq hct_eq
    have h123 := det_seq_ex (o := oF) (la := 182) (lb := 259) h12
      (partSel_prekey_det dst (oF + 182) hbSel hbase fp hp root ikPos bkPos innerPos kyberPos q0
        bobAcc regIdA ikAPk ekAPk spkId opkId? pqspkId kemCt bs m m0 sf hw (by rw [hcore]) (by omega)
        (fits_mono hfit' (by omega)) hroot_eq hL hslots hs3 hik_le hs2 hbk_le hs4 hin_le hs9 hct_le)
      (t := bs.length + 116197) (by omega)
    let finalAcc := partneredFinalAcc bs ikPos bkPos kyberPos bobAcc regIdA ikAPk ekAPk spkId opkId? pqspkId kemCt m
    by_cases hacc0 : finalAcc = 0
    · have hacc0' : partneredFinalAcc bs ikPos bkPos kyberPos bobAcc regIdA ikAPk ekAPk spkId opkId? pqspkId kemCt m = 0 := hacc0
      rw [hacc0'] at h123
      exact part_fin_close h123
        (partOut_some_det ℓ Pt (bobAcc, (regIdA, (hdr, bs))) m.inner
          (partnered_prekey_eval_some ℓ Pt bobAcc regIdA hdr bs m ikPos bkPos kyberPos hdec hik_le hik_sl hbk_le hbk_sl hct_le hct_sl hacc0)
          hbase dst (oF + 441) fp hp x innerPos q0 m0 hw16 hbOut (by omega) hbh hfit hL.blob_bs hin_le hin_sl)
        (by show _ ≤ 40 * bs.length + 120000; omega)
    · exact part_fin_close h123
        (partOut_none_det ℓ Pt (bobAcc, (regIdA, (hdr, bs)))
          (partnered_prekey_eval_none ℓ Pt bobAcc regIdA hdr bs m ikPos bkPos kyberPos hdec hik_le hik_sl hbk_le hbk_sl hct_le hct_sl hacc0)
          hbase dst (oF + 441) fp hp x (9 * innerPos) (9 * innerPos + 9 * m.inner.length) finalAcc q0 m0 hw16 hbOut hacc0 (by omega) (fits_mono hfit' (by omega)))
        (by show _ ≤ 40 * bs.length + 120000; omega)
  | none =>
    have h123 := det_seq_ex (o := oF) (la := 182) (lb := 259) h12
      (partSel_nonprekey_det dst (oF + 182) hbSel fp hp root x bs.length q0 bobAcc m0 sf hw16
        (runFrom_pk_decode_none (F := F) rfl hdec m0 hp le_rfl) (by omega) hroot_eq hL.root_le hL.b_eq (by omega) (fits_mono hfit' (by omega)))
      (t := bs.length + 3379) (by omega)
    have hflag_eq : (9 - 9 * bs.length) + ((m0 (x + 1) &&& 511) ^^^ 5) =
        (10 - (BitCodec.encode bs).length) + ((m0 (x + 1) &&& 511) ^^^ 5) := by rw [enc_len]; omega
    by_cases hWh : bobAcc = true ∧ ∃ body, bs = wireWhisper :: body
    · obtain ⟨rfl, body, rfl⟩ := hWh
      have hflag0 : ((9 - 9 * (wireWhisper :: body).length) + ((m0 (x + 1) &&& 511) ^^^ 5)) + (1 - if true then 1 else 0) = 0 := by
        simp only [↓reduceIte, Nat.sub_self, Nat.add_zero, hflag_eq]
        exact (whisper_flag_zero_iff hw16 m0 (x + 1) (wireWhisper :: body) hL.blob_bs.2.2.2).mpr ⟨body, rfl⟩
      rw [hflag0, show 9 * (wireWhisper :: body).length = 9 * 1 + 9 * body.length by simp [List.length_cons]; omega] at h123
      exact part_fin_close h123
        (partOut_some_det ℓ Pt (true, (regIdA, (hdr, wireWhisper :: body))) body (partnered_nonprekey_eval_some ℓ Pt regIdA hdr body hdec)
          hbase dst (oF + 441) fp hp x 1 q0 m0 hw16 hbOut (by omega) hbh hfit hL.blob_bs (by simp [List.length_cons]; omega) (by simp))
        (by show _ ≤ 40 * (wireWhisper :: body).length + 120000; simp [List.length_cons]; omega)
    · let flag := ((9 - 9 * bs.length) + ((m0 (x + 1) &&& 511) ^^^ 5)) + (1 - if bobAcc then 1 else 0)
      have hflag_nz : flag ≠ 0 := fun hz => by
        dsimp only [flag] at hz
        cases bobAcc
        · simp at hz
        · simp only [↓reduceIte, Nat.sub_self, Nat.add_zero, hflag_eq] at hz
          exact hWh ⟨rfl, (whisper_flag_zero_iff hw16 m0 (x + 1) bs hL.blob_bs.2.2.2).mp hz⟩
      exact part_fin_close h123
        (partOut_none_det ℓ Pt (bobAcc, (regIdA, (hdr, bs))) (partnered_nonprekey_eval_none ℓ Pt bobAcc regIdA hdr bs hdec hWh)
          hbase dst (oF + 441) fp hp x 9 (9 * bs.length) flag q0 m0 hw16 hbOut hflag_nz (by omega) (fits_mono hfit' (by omega)))
        (by show _ ≤ 40 * bs.length + 120000; omega)

end Det

/-! ## 4. Wide-field accounting (`wideSum_partneredInnerFin ≤ 1000`) -/

section Wide

private theorem wideSum_partSel_le {N dst o : Nat} (hN : 15 ≤ N) (hd : dst ≤ N) (ho : o + 259 ≤ N) :
    wideSum N (partSel dst o) ≤ 210 := by widesum_auto

private theorem wideSum_partneredInnerFin {N w dst oF : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (hd : dst ≤ N) (ho : oF + 505 ≤ N) : wideSum N (partneredInnerFin w dst oF) ≤ 1000 := by
  widesum_auto [wideSum_pkParse, wideSum_partSel_le, sp_wireInnerOut]

end Wide

/-! ## 5. `GenOK` and `atomicPartneredInnerTbl` -/

section Table

variable (ℓ : Nat) (Pt : Type)

@[expose] def codePartneredInner (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => partneredInnerFin w dst oF)

theorem gen_partneredInner [BitCodec Pt] {w B : Nat} {M : RAMMacros}
    {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.partneredInnerBytes))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOK w M (@sEnc (atomicSig ℓ Pt) _) B (codePartneredInner w ga la) (la + 505) (opReq ra)
      (fun ρ => Xa ρ + partX (a.eval ρ).2.2.2.length)
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.partneredInnerBytes a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp only [codePartneredInner, codeUn, List.length_append, hlA, partneredInnerFin_length],
    fun ρ => tA ρ + partX (a.eval ρ).2.2.2.length,
    fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codePartneredInner, codeUn] at hblk
  refine ExprOK.unaryDet (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.partneredInnerBytes a) a
    offs dst room oP la 505 tA (fun ρ => partX (a.eval ρ).2.2.2.length)
    (by omega) (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (fun _ h => h.1) fun ρ hb_base {ι} {spec} _ _ => ?_
  obtain ⟨g, hg⟩ := partneredInnerFin_det (spec := spec) (w := w) (M := M) (p := p)
    ℓ Pt (a.eval ρ) hb_base dst room (oP + la) (by omega) hw (blk_r la hblk (hlA offs (dst + 1) oP))
  exact ⟨g, hg.mono' (fun _ ⟨⟨_, _, hb0, hw', hbh, hfit, _⟩, _, hR⟩ => ⟨⟨hw', hb0, hbh, hfit⟩, unpack_partnered_dom hw hR⟩)
    (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩) le_rfl⟩

@[expose] def partneredInnerBytesOp (w : Nat) : InlineOp (atomicPureOps ℓ Pt) .partneredInnerBytes where
  code := codePartneredInner w; len := fun la => la + 505; req := opReq; x := fun v => partX v.2.2.2.length

@[expose] def atomicPartneredInnerTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .partneredInnerBytes => some (partneredInnerBytesOp ℓ Pt w)
  | _ => none

private theorem atomicPartneredInnerTbl_supp (w : Nat) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicPartneredInnerTbl ℓ Pt w o = some io) :
    ∃ heq : o = .partneredInnerBytes, heq ▸ io = partneredInnerBytesOp ℓ Pt w := by
  cases o <;> simp only [atomicPartneredInnerTbl, reduceCtorEq, Option.some.injEq] at h
  exact ⟨rfl, h.symm⟩

theorem atomicPartneredInnerTbl_OK [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    (atomicPartneredInnerTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  singleTbl_OK (atomicPartneredInnerTbl_supp ℓ Pt w) fun _ _ a ga la ra Xa hA => gen_partneredInner ℓ Pt hw a ga la ra Xa hA

theorem atomicPartneredInnerTbl_covers_partneredInnerBytes (w : Nat) :
    (atomicPartneredInnerTbl ℓ Pt w).Covers AtomicPureOp.partneredInnerBytes := by
  simp [InlineTbl.Covers, atomicPartneredInnerTbl]

theorem atomicPartneredInnerTbl_bnd (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ v, (atomicPureOps ℓ Pt).ioW .partneredInnerBytes v ≤ s .partneredInnerBytes v) :
    TblBnd (atomicPartneredInnerTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 505 N (fun _ => 1000) :=
  singleTbl_bnd (atomicPartneredInnerTbl_supp ℓ Pt w)
    (fun ⟨bobAcc, regIdA, hdr, bs⟩ => by
      have hs' := hs (bobAcc, regIdA, hdr, bs)
      have hdom : bs.length / 32 + 1 ≤ ((atomicPureOps ℓ Pt).dom .partneredInnerBytes).io (bobAcc, regIdA, hdr, bs) := by
        show bs.length / 32 + 1 ≤ 1 + 1 + (1 + 1 + (1 + (hdrT (ℓ := ℓ) (Pt := Pt)).io hdr + ((bs.length + 31) / 32 + 1))); omega
      have hio : bs.length / 32 + 1 ≤ (atomicPureOps ℓ Pt).ioW .partneredInnerBytes (bobAcc, regIdA, hdr, bs) :=
        le_trans hdom (Nat.le_add_right _ _)
      have hcost : (atomicPureOps ℓ Pt).cost .partneredInnerBytes = 128 := rfl
      show partX bs.length ≤ 1377 * (atomicPureOps ℓ Pt).cost .partneredInnerBytes + 1377 * s .partneredInnerBytes (bobAcc, regIdA, hdr, bs)
      unfold partX; rw [hcost]; omega)
    (fun ra => by show max 2 (ra + 1) ≤ ra + 7; omega) (fun _ => le_rfl)
    (fun ga la ra La hA => by
      rw [Nat.add_comm]
      exact genW_un (rf := 2) hA (fun _ dst oF hd ho => ⟨partneredInnerFin_length w dst oF, wideSum_partneredInnerFin hN hwN (by omega) ho⟩) le_rfl)

end Table

end Computational.Proofs.WordRAM.Compile.InlinePartneredInner
