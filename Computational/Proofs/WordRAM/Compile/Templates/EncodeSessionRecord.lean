/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.ConvFin -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeCompile -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.DslBitCodecProofs -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesIte
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac

/-!
# Macro-free `encodeSessionRecord` building blocks (lane A1)

Untrusted. Pure wire/bit-stream characterizations and small-constant (`SmallP N` at `15 ≤ N`,
`w ≤ N`, zero wide bits) Word-RAM combinators for `AtomicPureOp.encodeSessionRecord`:

* Pure equivalences connecting `CryptoVerification.LibsignalProtoCodec.encodeVarint` / `encodeKey`
  to `leb : Nat → List (BitVec 8)` and `sext32`, plus bit-stream decomposition of `GhostState Bytes`
  and `BinState`.
* `AppendSt17` (packed output bit-stream at `hp + 17`, leaving `hp + 0 .. hp + 15` for scratch and
  `hp + 16` for the output blob header) and `RecOutSt` (on-the-fly `768000`-byte clamped record
  emitter state `isB :: fl (xs.take 768000)` with `mem[hp + 0] = 768000 - xs.length`).
* Generalized bit-field reader `rdKCode k1 k2` (`k = k1 * k2 ≤ 32`), varint length helpers
  `lebLenCode` / `u32FldLenCode` / `i32FldLenCode`, clamped record emitters (`emitCByteReg`,
  `emitCLit`, `emitCVar`, `emitCU32Fld`, `emitCI32Fld`, `emitCRaw32`, `emitCFramedBytes`,
  `emitCPad`), and Stage-(c) raw bit-stream copiers (`copyNatCode`, `copyRaw256Code`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords natToBits instBitCodecList)
open _root_.ReductionDsl (bits partyToBool)
open CryptoGames (Party)
open CryptoGames.LibsignalSession (PublicKey IdentityKey PrivateKey KeyPair ChainKey
  MessageKeyGenerator SenderChain ReceiverChain SessionState GhostState djbType)
open CryptoGames.HMAC (keyToBytes32)
open CryptoVerification.LibsignalProtoCodec (WireType encodeVarintAux encodeVarint encodeKey)
open CryptoVerification.E2E (Bytes EpochGhost BinState lenField bytesField uint32Field msgField
  RecordExtras uint64FieldX int32FieldX optUint32FieldX encPendingPreKeyX encPendingKyberX
  encChainKey encMessageKey encSenderChain encReceiverChain encStateUnderExtras
  encodeRecordUnderExtras binStateOfUnderExtras)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_loop det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT loopT_zero loopT_succ det_loopK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (det_param DetB.len_eq)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one
  and_two_pow_sub_one_lt shift_one_lt shift_mask_full shift_mask_full_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb rdVal rdVal_lt rdVal_sb mask_shr
  memW memW_other sb_memW_lt sb_memW_field memW_inv wr_fits unpackWords_eq_iff_sb
  testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2
  u3 u4 u5 rdCode wrCode stepCode bodyCode copyLoop CopyInv copyLoop_det rd_det wr_det Keep
  fits_two_pow_le fits_lt_add)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_nil fl_cons fl_append fl_length
  fl_take fl_drop encode_eq_fl enc8_length wordsFor_eq)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length wordsFor_le_self)
open Computational.Proofs.WordRAM.Compile.Templates.Varint (vbyte vbyte_succ vbyte_lt
  frame_lt frame_testBit_zero frame_testBit_succ)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length
  ite_true_det ite_false_det fits_64 shl_32 mul_mask_64 loopT_const)

/-! ## 1. Pure LEB128, `sext32`, and `LibsignalProtoCodec` equivalences -/

section PureWire

/-- Arbitrary-`ℕ` LEB128 varint encoder. -/
def leb (n : Nat) : List (BitVec 8) :=
  if n < 128 then [BitVec.ofNat 8 n]
  else BitVec.ofNat 8 (n % 128 + 128) :: leb (n / 128)
termination_by n
decreasing_by omega

@[expose] def lebLen (n : Nat) : Nat := (leb n).length

theorem leb_lt128 {n : Nat} (h : n < 128) : leb n = [BitVec.ofNat 8 n] := by
  rw [leb]; simp [h]

theorem leb_ge128 {n : Nat} (h : 128 ≤ n) :
    leb n = BitVec.ofNat 8 (n % 128 + 128) :: leb (n / 128) := by
  rw [leb]; simp [show ¬ n < 128 by omega]

theorem lebLen_pos (n : Nat) : 1 ≤ lebLen n := by
  unfold lebLen
  rw [leb]
  split_ifs <;> simp

theorem lebLen_step {n : Nat} (h : 128 ≤ n) : lebLen n = lebLen (n / 128) + 1 := by
  unfold lebLen
  rw [leb_ge128 h, List.length_cons]

private theorem lebLen_pow : ∀ (k n : Nat), 1 ≤ k → n < 128 ^ k → lebLen n ≤ k
  | 0, _, hk, _ => by omega
  | k + 1, n, _, hn => by
    unfold lebLen
    rw [leb]
    split_ifs with hlt
    · simp
    · simp only [List.length_cons]
      rcases k with _ | k'
      · simp only [Nat.zero_add, Nat.pow_one] at hn; omega
      · have hn' : n / 128 < 128 ^ (k' + 1) := by rw [Nat.pow_succ'] at hn; omega
        have := lebLen_pow (k' + 1) (n / 128) (by omega) hn'
        unfold lebLen at this
        omega

theorem lebLen_u32 {n : Nat} (h : n < 2 ^ 32) : lebLen n ≤ 5 :=
  lebLen_pow 5 n (by decide) (lt_trans h (by decide))

theorem lebLen_u64 {n : Nat} (h : n < 2 ^ 64) : lebLen n ≤ 10 :=
  lebLen_pow 10 n (by decide) (lt_trans h (by decide))

theorem lebLen_mod64 (n : Nat) : lebLen (n % 2 ^ 64) ≤ 10 :=
  lebLen_u64 (Nat.mod_lt _ (by decide))

private theorem nat_lt128_or128 : ∀ r : Fin 128, (r.val ||| 128) = r.val + 128 := by decide

private theorem bv64_cont_byte (v : BitVec 64) :
    (((v &&& 127) ||| 128).setWidth 8) = BitVec.ofNat 8 (v.toNat % 128 + 128) := by
  apply BitVec.eq_of_toNat_eq
  have hand : (v &&& 127).toNat = v.toNat % 128 := by
    rw [BitVec.toNat_and, show (127 : BitVec 64).toNat = 2 ^ 7 - 1 by decide, and_two_pow_sub_one]
    rfl
  have hor : ((v &&& 127) ||| 128).toNat = v.toNat % 128 + 128 := by
    rw [BitVec.toNat_or, hand, show (128 : BitVec 64).toNat = 128 by decide]
    exact nat_lt128_or128 ⟨v.toNat % 128, Nat.mod_lt _ (by decide)⟩
  rw [BitVec.toNat_setWidth, hor, BitVec.toNat_ofNat]

private theorem encodeVarintAux_eq_leb :
    ∀ (k : Nat) (v : BitVec 64), 1 ≤ k → v.toNat < 128 ^ k →
      encodeVarintAux k v = leb v.toNat
  | 0, _, hk, _ => by omega
  | k + 1, v, _, hv => by
    simp only [encodeVarintAux]
    by_cases hlt : v.toNat < 128
    · simp only [show v.toNat < 0x80 from hlt, ↓reduceIte, leb_lt128 hlt]
      congr 1
    · have hge : 128 ≤ v.toNat := by omega
      rcases k with _ | k'
      · simp only [Nat.zero_add, Nat.pow_one] at hv; omega
      · simp only [show ¬ v.toNat < 0x80 by omega, ↓reduceIte, leb_ge128 hge]
        have hshr : (v >>> 7).toNat = v.toNat / 128 := by
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have hv' : (v >>> 7).toNat < 128 ^ (k' + 1) := by
          rw [hshr]; rw [Nat.pow_succ'] at hv; omega
        rw [bv64_cont_byte v, encodeVarintAux_eq_leb (k' + 1) (v >>> 7) (by omega) hv', hshr]

theorem encodeVarint_eq_leb (v : BitVec 64) : encodeVarint v = leb v.toNat :=
  encodeVarintAux_eq_leb 10 v (by decide) (lt_trans v.isLt (by decide))

theorem encodeKey_small (tag : Nat) (wt : WireType) (h : tag * 8 + wt.toNat < 128) :
    encodeKey tag wt = [BitVec.ofNat 8 (tag * 8 + wt.toNat)] := by
  unfold encodeKey
  rw [encodeVarint_eq_leb]
  have htn : (BitVec.ofNat 64 (tag * 8 + wt.toNat)).toNat = tag * 8 + wt.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [htn, leb_lt128 h]

/-- Unsigned 64-bit value of `(BitVec.ofNat 32 u).signExtend 64` for `u < 2 ^ 32`. -/
@[expose] def sext32 (u : Nat) : Nat :=
  if u < 2 ^ 31 then u else u + (2 ^ 64 - 2 ^ 32)

theorem sext32_lt {u : Nat} (hu : u < 2 ^ 32) : sext32 u < 2 ^ 64 := by
  unfold sext32
  have hMK : (2 : Nat) ^ 32 < 2 ^ 64 := by norm_num
  generalize (2 : Nat) ^ 64 = K, (2 : Nat) ^ 32 = M at hMK hu ⊢
  split_ifs <;> omega

theorem sext32_eval {u : Nat} (hu : u < 2 ^ 32) :
    u + ((u >>> 31) * (2 ^ 32 - 1)) <<< 32 = sext32 u := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  unfold sext32
  split_ifs with hlt
  · rw [Nat.div_eq_of_lt hlt]; simp
  · have hdiv : u / 2 ^ 31 = 1 := by
      have h2 : (2 : Nat) ^ 32 = 2 * 2 ^ 31 := by norm_num
      omega
    have hmul : (2 ^ 32 - 1) * 2 ^ 32 = 2 ^ 64 - 2 ^ 32 := by decide
    rw [hdiv, Nat.one_mul, hmul]

theorem toNat_signExtend64 (v : BitVec 32) : (v.signExtend 64).toNat = sext32 v.toNat := by
  have hv : v.toNat < 2 ^ 32 := v.isLt
  have hs_lt : sext32 v.toNat < 2 ^ 64 := sext32_lt hv
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj64 : j < 64
  · change (v.signExtend 64).getLsbD j = (sext32 v.toNat).testBit j
    rw [BitVec.getLsbD_signExtend]
    simp only [hj64, decide_true, Bool.true_and]
    by_cases hj32 : j < 32
    · simp only [hj32, ↓reduceIte]
      unfold sext32
      split_ifs with hlt
      · rfl
      · have hmod : (v.toNat + (2 ^ 64 - 2 ^ 32)) % 2 ^ (j + 1) = v.toNat % 2 ^ (j + 1) := by
          have hd : 2 ^ (j + 1) ∣ (2 ^ 64 - 2 ^ 32) := ⟨(2 ^ 32 - 1) * 2 ^ (31 - j), by
            have h1 : (2 : Nat) ^ 64 - 2 ^ 32 = (2 ^ 32 - 1) * 2 ^ 32 := by decide
            have h2 : (2 : Nat) ^ 32 = 2 ^ (j + 1) * 2 ^ (31 - j) := by
              rw [← Nat.pow_add]; congr 1; omega
            rw [h1, h2]; ring⟩
          rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hd, Nat.add_zero, Nat.mod_mod]
        change v.toNat.testBit j = (v.toNat + (2 ^ 64 - 2 ^ 32)).testBit j
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have h1 : v.toNat % 2 ^ (j + 1) = v.toNat % 2 ^ j + 2 ^ j * (v.toNat / 2 ^ j % 2) :=
          Nat.mod_pow_succ
        have h2 : (v.toNat + (2 ^ 64 - 2 ^ 32)) % 2 ^ (j + 1) =
            (v.toNat + (2 ^ 64 - 2 ^ 32)) % 2 ^ j +
              2 ^ j * ((v.toNat + (2 ^ 64 - 2 ^ 32)) / 2 ^ j % 2) :=
          Nat.mod_pow_succ
        have hp : 0 < 2 ^ j := Nat.two_pow_pos j
        have hr1 : v.toNat % 2 ^ j < 2 ^ j := Nat.mod_lt _ hp
        have hr2 : (v.toNat + (2 ^ 64 - 2 ^ 32)) % 2 ^ j < 2 ^ j := Nat.mod_lt _ hp
        have hq : v.toNat / 2 ^ j % 2 = (v.toNat + (2 ^ 64 - 2 ^ 32)) / 2 ^ j % 2 := by
          have heq : v.toNat % 2 ^ j + 2 ^ j * (v.toNat / 2 ^ j % 2) =
              (v.toNat + (2 ^ 64 - 2 ^ 32)) % 2 ^ j +
                2 ^ j * ((v.toNat + (2 ^ 64 - 2 ^ 32)) / 2 ^ j % 2) := by
            rw [← h1, ← h2, hmod]
          have hb1 : v.toNat / 2 ^ j % 2 = 0 ∨ v.toNat / 2 ^ j % 2 = 1 := by omega
          have hb2 : (v.toNat + (2 ^ 64 - 2 ^ 32)) / 2 ^ j % 2 = 0 ∨
              (v.toNat + (2 ^ 64 - 2 ^ 32)) / 2 ^ j % 2 = 1 := by omega
          rcases hb1 with e1 | e1 <;> rcases hb2 with e2 | e2 <;>
            simp only [e1, e2, Nat.mul_zero, Nat.mul_one] at heq ⊢ <;> omega
        rw [hq]
    · simp only [hj32, ↓reduceIte]
      have hmsb : v.msb = decide (2 ^ 31 ≤ v.toNat) := by
        rw [BitVec.msb_eq_getLsbD_last]
        change v.toNat.testBit 31 = decide (2 ^ 31 ≤ v.toNat)
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hp31 : (2 : Nat) ^ 31 = 2147483648 := by norm_num
        by_cases hlt : v.toNat < 2 ^ 31
        · have : v.toNat / 2 ^ 31 = 0 := Nat.div_eq_of_lt hlt
          rw [this, hp31]; simp; omega
        · have : v.toNat / 2 ^ 31 = 1 := by
            have h2 : (2 : Nat) ^ 32 = 2 * 2 ^ 31 := by norm_num
            omega
          rw [this, hp31]; simp; omega
      rw [hmsb]
      unfold sext32
      split_ifs with hlt
      · simp only [show ¬ 2 ^ 31 ≤ v.toNat by omega, decide_false]
        exact (testBit_false_of_lt_pow hlt (by omega)).symm
      · simp only [show 2 ^ 31 ≤ v.toNat by omega, decide_true]
        have hdiv : (v.toNat + (2 ^ 64 - 2 ^ 32)) / 2 ^ 32 = 2 ^ 32 - 1 := by
          have h1 : (2 : Nat) ^ 64 - 2 ^ 32 = (2 ^ 32 - 1) * 2 ^ 32 := by decide
          rw [h1, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hv, Nat.zero_add]
        have hsh : (v.toNat + (2 ^ 64 - 2 ^ 32)).testBit j =
            ((v.toNat + (2 ^ 64 - 2 ^ 32)) >>> 32).testBit (j - 32) := by
          rw [Nat.testBit_shiftRight, show 32 + (j - 32) = j by omega]
        rw [hsh, Nat.shiftRight_eq_div_pow, hdiv, Nat.testBit_two_pow_sub_one]
        simp [show j - 32 < 32 by omega]
  · rw [testBit_false_of_lt_pow (BitVec.isLt _) (by omega),
      testBit_false_of_lt_pow hs_lt (by omega)]

@[expose] def u32Fld (tag : BitVec 8) (u : Nat) : List (BitVec 8) :=
  if u = 0 then [] else tag :: leb u

@[expose] def u32FldLen (u : Nat) : Nat :=
  if u = 0 then 0 else 1 + lebLen u

@[expose] def i32Fld (tag : BitVec 8) (u : Nat) : List (BitVec 8) :=
  if u = 0 then [] else tag :: leb (sext32 u)

@[expose] def i32FldLen (u : Nat) : Nat :=
  if u = 0 then 0 else 1 + lebLen (sext32 u)

@[expose] def lenFld (tag : BitVec 8) (bs : List (BitVec 8)) : List (BitVec 8) :=
  tag :: leb (bs.length % 2 ^ 64) ++ bs

@[expose] def bytesFld (tag : BitVec 8) (bs : List (BitVec 8)) : List (BitVec 8) :=
  if bs.isEmpty then [] else lenFld tag bs

@[simp] theorem u32Fld_length (tag : BitVec 8) (u : Nat) : (u32Fld tag u).length = u32FldLen u := by
  unfold u32Fld u32FldLen lebLen; split_ifs <;> simp [Nat.add_comm]

@[simp] theorem i32Fld_length (tag : BitVec 8) (u : Nat) : (i32Fld tag u).length = i32FldLen u := by
  unfold i32Fld i32FldLen lebLen; split_ifs <;> simp [Nat.add_comm]

@[simp] theorem lenFld_length (tag : BitVec 8) (bs : List (BitVec 8)) :
    (lenFld tag bs).length = 1 + lebLen (bs.length % 2 ^ 64) + bs.length := by
  simp [lenFld, lebLen, Nat.add_assoc, Nat.add_comm 1]

theorem uint32Field_eq (tag : Nat) (v : BitVec 32) (ht : tag * 8 < 128) :
    uint32Field tag v = u32Fld (BitVec.ofNat 8 (tag * 8)) v.toNat := by
  unfold uint32Field u32Fld
  have hz : (v = 0) ↔ (v.toNat = 0) :=
    ⟨fun h => by subst h; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  by_cases h0 : v = 0
  · subst h0; simp
  · have h0' : v.toNat ≠ 0 := fun h => h0 (hz.mpr h)
    simp only [h0, h0', ↓reduceIte]
    rw [encodeKey_small tag .varint (by simpa [WireType.toNat] using ht),
      encodeVarint_eq_leb, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (lt_trans v.isLt (by decide : 2 ^ 32 < 2 ^ 64))]
    simp [WireType.toNat]

theorem int32FieldX_eq (tag : Nat) (v : BitVec 32) (ht : tag * 8 < 128) :
    int32FieldX tag v = i32Fld (BitVec.ofNat 8 (tag * 8)) v.toNat := by
  unfold int32FieldX i32Fld
  have hz : (v = 0) ↔ (v.toNat = 0) :=
    ⟨fun h => by subst h; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  by_cases h0 : v = 0
  · subst h0; simp
  · have h0' : v.toNat ≠ 0 := fun h => h0 (hz.mpr h)
    simp only [h0, h0', ↓reduceIte]
    rw [encodeKey_small tag .varint (by simpa [WireType.toNat] using ht),
      encodeVarint_eq_leb, toNat_signExtend64]
    simp [WireType.toNat]

theorem optUint32FieldX_eq (tag : Nat) (v? : Option (BitVec 32)) (ht : tag * 8 < 128) :
    optUint32FieldX tag v? =
      match v? with | none => [] | some v => BitVec.ofNat 8 (tag * 8) :: leb v.toNat := by
  cases v? with
  | none => rfl
  | some v =>
    simp only [optUint32FieldX, encodeKey_small tag .varint (by simpa [WireType.toNat] using ht),
      encodeVarint_eq_leb, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (lt_trans v.isLt (by decide : 2 ^ 32 < 2 ^ 64)),
      WireType.toNat, Nat.add_zero, List.singleton_append]

theorem lenField_eq (tag : Nat) (bs : List (BitVec 8)) (ht : tag * 8 + 2 < 128) :
    lenField tag bs = lenFld (BitVec.ofNat 8 (tag * 8 + 2)) bs := by
  unfold lenField lenFld
  rw [encodeKey_small tag .lengthDelimited (by simpa [WireType.toNat] using ht),
    encodeVarint_eq_leb, BitVec.toNat_ofNat]
  simp [WireType.toNat]

theorem bytesField_eq (tag : Nat) (bs : List (BitVec 8)) (ht : tag * 8 + 2 < 128) :
    bytesField tag bs = bytesFld (BitVec.ofNat 8 (tag * 8 + 2)) bs := by
  unfold bytesField bytesFld
  cases bs <;> simp [lenField_eq tag _ ht]

theorem msgField_some_eq (tag : Nat) (bs : List (BitVec 8)) (ht : tag * 8 + 2 < 128) :
    msgField tag (some bs) = lenFld (BitVec.ofNat 8 (tag * 8 + 2)) bs :=
  lenField_eq tag bs ht

end PureWire

/-! ## 2. Scratch layout, `AppendSt17`, `RecOutSt`, and small-constant builders -/

section MachineStates

abbrev sRem    : Nat := 0
abbrev sA      : Nat := 1
abbrev sCur    : Nat := 2
abbrev sAcc    : Nat := 3
abbrev sParty  : Nat := 4
abbrev sPend   : Nat := 5
abbrev sRcPos  : Nat := 6
abbrev sPqPos  : Nat := 7
abbrev sPqLen  : Nat := 8
abbrev sEpPos  : Nat := 9
abbrev sLocReg : Nat := 10
abbrev sRemReg : Nat := 11
abbrev sEkPtr  : Nat := 12
abbrev sKemPtr : Nat := 13
abbrev sTmp0   : Nat := 14
abbrev sTmp1   : Nat := 15

@[expose] def recCapBytes : Nat := 768000

/-- Packed output bit-stream state at `hp + 17` (header at `hp + 16`, scratch at `hp + 0 .. 15`). -/
@[expose] def AppendSt17 (w fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List Bool)
    (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
  c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 511 ∧
  c.data.regs xD = hp + 17 ∧ c.data.regs xP = bs.length ∧
  (∀ x, x < hp → c.data.mem x = m0 x) ∧
  (∀ i (hi : i < bs.length), sb w c.data.mem (hp + 17) i = bs[i]) ∧
  c.data.mem (hp + 17 + bs.length / w) < 2 ^ (bs.length % w)

theorem appendSt17_goto {w fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs : List Bool}
    {c : RAMCfg numRegs} (pc' : Nat) (h : AppendSt17 w fp hp m0 q0 bs c) :
    AppendSt17 w fp hp m0 q0 bs (goto c pc') := h

/-- Unified clamped `SessionRecord` byte-emitter invariant:
`AppendSt17` holds `isB :: fl (xs.take 768000)` and `mem[hp + 0] = 768000 - xs.length`. -/
@[expose] def RecOutSt (w fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool)
    (xs : List (BitVec 8)) (c : RAMCfg numRegs) : Prop :=
  AppendSt17 w fp hp m0 q0 (isB :: fl (xs.take recCapBytes)) c ∧
  c.data.mem (hp + sRem) = recCapBytes - xs.length

theorem recOutSt_goto {w fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {isB : Bool}
    {xs : List (BitVec 8)} {c : RAMCfg numRegs} (pc' : Nat)
    (h : RecOutSt w fp hp m0 q0 isB xs c) :
    RecOutSt w fp hp m0 q0 isB xs (goto c pc') := h

theorem appendSt17_regOnly {code : List (RAMInstr numRegs)} {w fp hp : Nat} {m0 : Nat → Nat}
    {q0 : Nat} {bs : List Bool} {c : RAMCfg numRegs}
    (hA : AppendSt17 w fp hp m0 q0 bs c)
    (hR : Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore.RegOnlyAvoid
      [regFp, regHp, xW, xMask, xB, xD, xP] code = true) :
    AppendSt17 w fp hp m0 q0 bs (execs code c) := by
  obtain ⟨hm, hr⟩ :=
    Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore.execs_regOnly
      [regFp, regHp, xW, xMask, xB, xD, xP] code c hR
  exact ⟨(execs_queries code c).trans hA.1,
    (hr regFp (by decide)).trans hA.2.1, (hr regHp (by decide)).trans hA.2.2.1,
    (hr xW (by decide)).trans hA.2.2.2.1, (hr xMask (by decide)).trans hA.2.2.2.2.1,
    (hr xB (by decide)).trans hA.2.2.2.2.2.1, (hr xD (by decide)).trans hA.2.2.2.2.2.2.1,
    (hr xP (by decide)).trans hA.2.2.2.2.2.2.2.1,
    by rw [hm]; exact hA.2.2.2.2.2.2.2.2.1,
    by simpa only [hm] using hA.2.2.2.2.2.2.2.2.2.1,
    by rw [hm]; exact hA.2.2.2.2.2.2.2.2.2.2⟩

theorem recOutSt_regOnly {code : List (RAMInstr numRegs)} {w fp hp : Nat} {m0 : Nat → Nat}
    {q0 : Nat} {isB : Bool} {xs : List (BitVec 8)} {c : RAMCfg numRegs}
    (hR : RecOutSt w fp hp m0 q0 isB xs c)
    (hC : Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore.RegOnlyAvoid
      [regFp, regHp, xW, xMask, xB, xD, xP] code = true) :
    RecOutSt w fp hp m0 q0 isB xs (execs code c) :=
  ⟨appendSt17_regOnly hR.1 hC, by
    rw [(Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore.execs_regOnly
      [regFp, regHp, xW, xMask, xB, xD, xP] code c hC).1]; exact hR.2⟩

theorem recOutSt_of_scr_keep {code : List (RAMInstr numRegs)} {w fp hp : Nat} {m0 : Nat → Nat}
    {q0 : Nat} {isB : Bool} {xs : List (BitVec 8)} {c : RAMCfg numRegs}
    (hR : RecOutSt w fp hp m0 q0 isB xs c)
    (hAv : Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore.AvoidRegs
      [regFp, regHp, xW, xMask, xB, xD, xP] code = true)
    (hk : ∀ z, ¬(hp + 1 ≤ z ∧ z < hp + 16) → (execs code c).data.mem z = c.data.mem z) :
    RecOutSt w fp hp m0 q0 isB xs (execs code c) := by
  have hr := Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore.execs_avoidRegs
    [regFp, regHp, xW, xMask, xB, xD, xP] code c hAv
  obtain ⟨⟨hq, hfp, hhp, hW, hM, hB, hD, hP, hlo, hbits, hinv⟩, hrem⟩ := hR
  exact ⟨⟨(execs_queries code c).trans hq, (hr regFp (by decide)).trans hfp,
      (hr regHp (by decide)).trans hhp, (hr xW (by decide)).trans hW,
      (hr xMask (by decide)).trans hM, (hr xB (by decide)).trans hB,
      (hr xD (by decide)).trans hD, (hr xP (by decide)).trans hP,
      fun x hx => (hk x (by omega)).trans (hlo x hx),
      fun i hi => by
        unfold sb; rw [hk _ (by generalize i / w = q; omega)]; exact hbits i hi,
      by rw [hk _ (by generalize (isB :: fl (xs.take recCapBytes)).length / w = q; omega)]; exact hinv⟩,
    (hk _ (by unfold sRem; omega)).trans hrem⟩

/-- Scratch preservation on `[hp + 1, hp + 16)`. -/
@[expose] def KeepScr1 (hp : Nat) (c c' : RAMCfg numRegs) : Prop :=
  ∀ k, 1 ≤ k → k < 16 → c'.data.mem (hp + k) = c.data.mem (hp + k)

/-- Scratch preservation on all `[hp + 0, hp + 16)`. -/
@[expose] def KeepScrAll (hp : Nat) (c c' : RAMCfg numRegs) : Prop :=
  ∀ k, k < 16 → c'.data.mem (hp + k) = c.data.mem (hp + k)

theorem recOut_bits_le (isB : Bool) (xs : List (BitVec 8)) :
    (isB :: fl (xs.take recCapBytes)).length ≤ 6912001 := by
  simp only [List.length_cons, fl_length, List.length_take, recCapBytes]
  omega

/-- Load scratch `mem[hp + s]` into `d` (`d ≠ u5`, `s ≤ 15`, 3 instructions). -/
@[expose] def ldScr (s : Nat) (d : Fin numRegs) : List (RAMInstr numRegs) :=
  [.const u5 s, .bin .add u5 regHp u5, .load d u5]

/-- Store `src` into scratch `mem[hp + s]` (`src ≠ u5`, `s ≤ 15`, 3 instructions). -/
@[expose] def stScr (s : Nat) (src : Fin numRegs) : List (RAMInstr numRegs) :=
  [.const u5 s, .bin .add u5 regHp u5, .store u5 src]

/-- Load byte constant `b.toNat < 256` into `d` (`d ≠ u5`, all constants `≤ 15`, 5 instructions). -/
@[expose] def constByte (d : Fin numRegs) (b : BitVec 8) : List (RAMInstr numRegs) :=
  [.const d (b.toNat / 16), .const u5 4, .bin .shiftLeft d d u5,
   .const u5 (b.toNat % 16), .bin .add d d u5]

/-- Load `32` into `d` (self-only register ops, 4 instructions). -/
@[expose] def const32 (d : Fin numRegs) : List (RAMInstr numRegs) :=
  [.const d 4, .bin .add d d d, .bin .add d d d, .bin .add d d d]

/-- Load `256` into `d` (self-only register ops, 4 instructions). -/
@[expose] def const256 (d : Fin numRegs) : List (RAMInstr numRegs) :=
  [.const d 2, .bin .mul d d d, .bin .mul d d d, .bin .mul d d d]

/-- Load `768000 = ((15 <<< 4) + 10) * 3 <<< 10` into `d` (`d ≠ u5`, 9 instructions). -/
@[expose] def const768000 (d : Fin numRegs) : List (RAMInstr numRegs) :=
  [.const d 15, .const u5 4, .bin .shiftLeft d d u5,
   .const u5 10, .bin .add d d u5,
   .const u5 3, .bin .mul d d u5,
   .const u5 10, .bin .shiftLeft d d u5]

/-- Mask `xA := xA % 2^64` (`xA &&& (2^64 - 1)`, clobbers `u3, u4, u5`, 9 instructions). -/
@[expose] def maskMod64XACode : List (RAMInstr numRegs) :=
  [.const u4 1, .const u3 8, .const u5 8, .bin .mul u3 u3 u5,
   .bin .sub u3 u3 u4, .bin .shiftLeft u5 u4 u3,
   .bin .sub u3 u5 u4, .bin .add u3 u5 u3, .bin .and xA xA u3]

/-- Open `AppendSt17` at `hp + 17` (`17 = 9 + 8`, 15 instructions, all constants `≤ 15`). -/
@[expose] def append17SetupCode (w : Nat) : List (RAMInstr numRegs) :=
  [.const u1 9, .const u5 8, .bin .add u1 u1 u5,
   .bin .add xD regHp u1,
   .const xP 0, .store xD xP,
   .const u1 1, .const xW w,
   .bin .sub xMask xW u1, .bin .shiftLeft u2 u1 xMask,
   .bin .sub xMask u2 u1, .bin .add xMask u2 xMask,
   .const xB 9, .bin .shiftLeft xB u1 xB, .bin .sub xB xB u1]

/-- Close `AppendSt17` into `BlobAt` at `hp + 16`, store in `mem[fp + dst]`, bump `regHp`
(`16 = 8 + 8`, `18 = 9 + 9`, 16 instructions). -/
@[expose] def append17FinCode (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u1 8, .const u5 8, .bin .add u1 u1 u5,
   .bin .add u2 regHp u1, .store u2 xP,
   .const u1 1, .bin .sub u3 xP u1, .bin .div u3 u3 xW,
   .const u4 dst, .bin .add u4 regFp u4, .store u4 u2,
   .const u1 9, .const u5 9, .bin .add u1 u1 u5,
   .bin .add regHp regHp u1, .bin .add regHp regHp u3]

/-- Append `k`-bit field in `u3` (`1 ≤ k ≤ 9`) to `AppendSt17` (16 instructions). -/
@[expose] def emitField17Code (k : Nat) : List (RAMInstr numRegs) :=
  wrCode ++ [.const u5 k, .bin .add xP xP u5]

@[expose] def emitFalse17Code : List (RAMInstr numRegs) := [.const u3 0] ++ emitField17Code 1
@[expose] def emitTrue17Code  : List (RAMInstr numRegs) := [.const u3 1] ++ emitField17Code 1

/-- Append 32-bit field in `u3` (`u3 < 2^32`) to `AppendSt17` (19 instructions). -/
@[expose] def emitField32Code : List (RAMInstr numRegs) :=
  wrCode ++ (const32 u5 ++ [.bin .add xP xP u5])

@[simp] theorem ldScr_length (s : Nat) (d : Fin numRegs) : (ldScr s d).length = 3 := rfl
@[simp] theorem stScr_length (s : Nat) (src : Fin numRegs) : (stScr s src).length = 3 := rfl
@[simp] theorem constByte_length (d : Fin numRegs) (b : BitVec 8) :
    (constByte d b).length = 5 := rfl
@[simp] theorem const32_length (d : Fin numRegs) : (const32 d).length = 4 := rfl
@[simp] theorem const256_length (d : Fin numRegs) : (const256 d).length = 4 := rfl
@[simp] theorem const768000_length (d : Fin numRegs) : (const768000 d).length = 9 := rfl
@[simp] theorem maskMod64XACode_length : maskMod64XACode.length = 9 := rfl
@[simp] theorem append17SetupCode_length (w : Nat) : (append17SetupCode w).length = 15 := rfl
@[simp] theorem append17FinCode_length (dst : Nat) : (append17FinCode dst).length = 16 := rfl
@[simp] theorem emitField17Code_length (k : Nat) : (emitField17Code k).length = 16 := rfl
@[simp] theorem emitFalse17Code_length : emitFalse17Code.length = 17 := rfl
@[simp] theorem emitTrue17Code_length : emitTrue17Code.length = 17 := rfl
@[simp] theorem emitField32Code_length : emitField32Code.length = 19 := rfl

end MachineStates

/-! ## 3. Straight-line `DetB` lemmas for stream setup/finish, field write, and `rdKCode` -/

section BaseBlocks

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

set_option linter.unusedSimpArgs false in
theorem append17Setup_det (o : Nat) (hb : BlockAt p o (append17SetupCode w)) (fp hp : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (hw : 64 ≤ w) (hfh : Fits w (hp + 17)) :
    DetB (spec := spec) w M p o 15
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem = m0)
      (execs (append17SetupCode w))
      (fun _ c' => AppendSt17 w fp hp m0 q0 [] c' ∧
        ∀ k, k < 16 → c'.data.mem (hp + k) = m0 (hp + k))
      15 := by
  have hw16 : 16 ≤ w := by omega
  have hw1 : 1 ≤ w := by omega
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (append17SetupCode w) o hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨_, _, hH, _⟩ := hc
    simp +decide only [append17SetupCode, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
      set_regs, set_mem, Function.update_apply, ite_true, ite_false, hH, true_and, and_true]
    have hwfit : Fits w w := Nat.lt_two_pow_self
    exact ⟨fits_two_pow_le hw16 (by norm_num), fits_two_pow_le hw16 (by norm_num),
      fits_two_pow_le hw16 (by norm_num), hfh, fits_two_pow_le hw16 (by norm_num),
      fits_two_pow_le hw16 (by norm_num), hwfit, fits_mono hwfit (Nat.sub_le _ _),
      shift_one_lt (by omega), fits_mono (shift_one_lt (by omega)) (Nat.sub_le _ _),
      shift_mask_full_lt hw1, fits_two_pow_le hw16 (by norm_num),
      fits_two_pow_le hw16 (by decide), fits_two_pow_le hw16 (by decide)⟩
  · obtain ⟨hq, hF, hH, hm⟩ := hc
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals simp +decide only [append17SetupCode, execs_cons, execs_nil, exec, RAMBinOp.eval,
      set_regs, set_mem, Function.update_apply, ite_true, ite_false, hH, hF, hm, execs_queries, hq]
    · exact shift_mask_full hw1
    · intro x hx; simp only [show x ≠ hp + 17 by omega, ite_false]
    · intro i hi; simp at hi
    · simp
    · intro k hk; simp only [show hp + k ≠ hp + 17 by omega, ite_false]

set_option linter.unusedSimpArgs false in
theorem append17Fin_det (o dst : Nat) (hb : BlockAt p o (append17FinCode dst))
    (fp hp hb_base : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List Bool) (hw : 64 ≤ w)
    (hL : 1 ≤ bs.length) (hfL : Fits w bs.length) (hfd : Fits w (fp + dst)) (hbh : hb_base ≤ hp)
    (hfp_lt : fp + dst < hp) (hfh : Fits w (hp + 18 + (bs.length - 1) / w)) :
    DetB (spec := spec) w M p o 16
      (AppendSt17 w fp hp m0 q0 bs)
      (execs (append17FinCode dst))
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧
        c'.data.regs regHp = hp + 17 + wordsFor w bs.length ∧
        (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
        0 < hp + 16 ∧ Fits w bs.length ∧
        BlobAt w c'.data.mem hb_base (c'.data.regs regHp) (hp + 16) bs ∧
        c'.data.mem (fp + dst) = hp + 16)
      16 := by
  have hw16 : 16 ≤ w := by omega
  have hw0 : 0 < w := by omega
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (append17FinCode dst) o hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨_, hF, hH, hW, _, _, _, hP, _, _, _⟩ := hc
    simp +decide only [append17FinCode, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
      set_regs, set_mem, Function.update_apply, ite_true, ite_false, hH, hF, hW, hP,
      true_and, and_true]
    exact ⟨fits_two_pow_le hw16 (by norm_num), fits_two_pow_le hw16 (by norm_num),
      fits_two_pow_le hw16 (by norm_num),
      fits_mono hfh (le_trans (by omega) (Nat.le_add_right _ _)),
      fits_two_pow_le hw16 (by norm_num), fits_mono hfL (Nat.sub_le _ _),
      fits_mono hfL (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)),
      fits_mono hfd (by omega), hfd,
      fits_two_pow_le hw16 (by norm_num), fits_two_pow_le hw16 (by norm_num),
      fits_two_pow_le hw16 (by norm_num),
      fits_mono hfh (Nat.le_add_right _ _), hfh⟩
  · obtain ⟨hq, hF, hH, hW, _, _, _, hP, hlow, hbits, _⟩ := hc
    refine ⟨by simp [execs_queries, hq], ?_, ?_, ?_, by omega, hfL, ?_, ?_⟩
    · simp +decide only [append17FinCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
        Function.update_apply, ite_true, ite_false, hF]
    · simp +decide only [append17FinCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
        set_mem, Function.update_apply, ite_true, ite_false, hH, hW, hP]
      rw [wordsFor_eq hw0 hL]
      generalize (bs.length - 1) / w = q
      omega
    · intro a ha hne
      simp +decide only [append17FinCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
        set_mem, Function.update_apply, ite_true, ite_false, hH, hF]
      simp only [hne, show a ≠ hp + 16 by omega, ite_false]
      exact hlow a ha
    · refine ⟨?_, by omega, ?_, ?_⟩
      · simp +decide only [append17FinCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
          set_mem, Function.update_apply, ite_true, ite_false, hH, hF, hP]
        simp only [show hp + 16 ≠ fp + dst by omega, ite_false]
      · show (hp + 16) + 1 + wordsFor w bs.length ≤ (execs (append17FinCode dst) c).data.regs regHp
        simp +decide only [append17FinCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
          set_mem, Function.update_apply, ite_true, ite_false, hH, hW, hP]
        rw [wordsFor_eq hw0 hL]
        generalize (bs.length - 1) / w = q
        omega
      · rw [unpackWords_eq_iff_sb hw0]
        intro i hi
        have h1 : hp + 16 + 1 + i / w ≠ fp + dst :=
          Nat.ne_of_gt (Nat.lt_of_lt_of_le hfp_lt (by generalize i / w = q; omega))
        have h2 : hp + 16 + 1 + i / w ≠ hp + 16 := by generalize i / w = q; omega
        unfold sb
        simp +decide only [append17FinCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
          set_mem, Function.update_apply, ite_true, ite_false, hH, hF]
        simp only [h1, h2, ite_false]
        exact hbits i hi
    · simp +decide only [append17FinCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
        set_mem, Function.update_apply, ite_true, ite_false, hH, hF]

set_option linter.unusedSimpArgs false in
/-- Generalized `wrCode` spec for any `1 ≤ k ≤ 32` (`64 ≤ w`), preserving `Keep` and all addresses
below `d`. -/
theorem wrK_det (o : Nat) (hb : BlockAt p o wrCode) (d P g k : Nat) (hw : 64 ≤ w)
    (hk : k ≤ 32) (hg : g < 2 ^ k) (hfd : Fits w (d + P / w + 1)) (hfP : Fits w P) :
    DetB (spec := spec) w M p o 14
      (fun c => c.data.regs xW = w ∧ c.data.regs xD = d ∧ c.data.regs xP = P ∧
        c.data.regs u3 = g ∧ c.data.mem (d + P / w) < 2 ^ (P % w))
      (execs wrCode)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = memW w c.data.mem d P g ∧ Keep c c')
      14 := by
  have hw0 : 0 < w := by omega
  have hw16 : 16 ≤ w := by omega
  have hR : P % w < w := Nat.mod_lt _ hw0
  have hg' : g < 2 ^ w := lt_of_lt_of_le hg (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) wrCode o hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨hW, hD, hP, h3, hinv⟩ := hc
    obtain ⟨f1, f2, f3, f4, f5⟩ := wr_fits hw0 (P % w) g w (c.data.mem (d + P / w)) hR le_rfl hg' hinv
    have hwfit : Fits w w := Nat.lt_two_pow_self
    simp +decide only [wrCode, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
      set_regs, set_mem, Function.update_apply, ite_true, ite_false, hW, hD, hP, h3,
      true_and, and_true]
    exact ⟨fits_mono hfP (Nat.div_le_self _ _), fits_mono hwfit (le_of_lt hR),
      fits_mono hfd (by omega), fits_mono hwfit (Nat.sub_le _ _), f1,
      lt_of_le_of_lt f2 hg', f3, f4, f5, fits_two_pow_le hw16 (by norm_num), hfd⟩
  · obtain ⟨hW, hD, hP, h3, _⟩ := hc
    refine ⟨by simp [execs_queries], ?_, ?_⟩
    · simp +decide only [wrCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
        Function.update_apply, ite_true, ite_false, hW, hD, hP, h3]
      rfl
    · intro i hi
      have h11 : i ≠ u1 := fun h => by subst h; simp at hi
      have h12 : i ≠ u2 := fun h => by subst h; simp at hi
      have h13 : i ≠ u3 := fun h => by subst h; simp at hi
      have h14 : i ≠ u4 := fun h => by subst h; simp at hi
      have h15 : i ≠ u5 := fun h => by subst h; simp at hi
      simp +decide only [wrCode, execs_cons, execs_nil, exec, set_regs, Function.update_apply,
        h11, h12, h13, h14, h15, ite_false]

private theorem emitFieldK_det (o k lenS : Nat) (step : List (RAMInstr numRegs))
    (hb : BlockAt p o (wrCode ++ step)) (fp hp g : Nat) (m0 : Nat → Nat) (q0 : Nat)
    (bs chunk : List Bool) (hw : 64 ≤ w) (hk1 : 1 ≤ k) (hk32 : k ≤ 32) (hg : g < 2 ^ k)
    (hchunk_len : chunk.length = k)
    (hchunk_bits : ∀ t (ht : t < k), g.testBit t = chunk[t]'(by omega))
    (hfP : Fits w (bs.length + k)) (hfd : Fits w (hp + 17 + bs.length / w + 1))
    (hS : DetB (spec := spec) w M p (o + 14) lenS
      (fun c => c.data.regs xP = bs.length) (execs step)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs xP = bs.length + k ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xP → c'.data.regs i = c.data.regs i) lenS) :
    DetB (spec := spec) w M p o (14 + lenS)
      (fun c => AppendSt17 w fp hp m0 q0 bs c ∧ c.data.regs u3 = g)
      (fun c => execs step (execs wrCode c))
      (fun c c' => AppendSt17 w fp hp m0 q0 (bs ++ chunk) c' ∧
        (∀ x, x < hp + 17 → c'.data.mem x = c.data.mem x) ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xP → c'.data.regs i = c.data.regs i))
      (14 + lenS) := by
  have hw0 : 0 < w := by omega
  have hW := wrK_det (spec := spec) (M := M) o hb.left (hp + 17) bs.length g k hw hk32 hg hfd
    (fits_mono hfP (by omega))
  refine (det_seq
    (hW.mono' (Pre' := fun c => AppendSt17 w fp hp m0 q0 bs c ∧ c.data.regs u3 = g)
      (Q' := fun c c' => (c'.queries = c.queries ∧
        c'.data.mem = memW w c.data.mem (hp + 17) bs.length g ∧ Keep c c') ∧
        AppendSt17 w fp hp m0 q0 bs c)
      (fun c ⟨hA, hu3⟩ => ⟨hA.2.2.2.1, hA.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.1, hu3,
        hA.2.2.2.2.2.2.2.2.2.2⟩)
      (fun c _ hc hq => ⟨hq, hc.1⟩) le_rfl)
    hS (fun _ _ _ ⟨⟨_, _, hK⟩, hA⟩ => by rw [hK xP (by decide)]; exact hA.2.2.2.2.2.2.2.1)).mono'
    (fun _ h => h) (fun c _ _ ⟨⟨⟨hq1, hm1, hK1⟩, hA⟩, hq2, hm2, hP2, hK2⟩ => ?_) le_rfl
  set c' := execs step (execs wrCode c)
  obtain ⟨hq0, hFp, hHp, hW0, hM0, hB0, hD0, hP0, hlow, hbits, hinv⟩ := hA
  have hmem : c'.data.mem = memW w c.data.mem (hp + 17) bs.length g := hm2.trans hm1
  have hregs : ∀ i : Fin numRegs, i.val < 11 → i ≠ xP → c'.data.regs i = c.data.regs i :=
    fun i hi hne => (hK2 i hi hne).trans (hK1 i hi)
  have hbelow : ∀ x, x < hp + 17 → c'.data.mem x = c.data.mem x := fun x hx => by
    rw [hmem, memW_other _ _ _ _ _
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)))
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))]
  refine ⟨⟨by rw [hq2, hq1, hq0],
    by rw [hregs regFp (by decide) (by decide), hFp], by rw [hregs regHp (by decide) (by decide), hHp],
    by rw [hregs xW (by decide) (by decide), hW0], by rw [hregs xMask (by decide) (by decide), hM0],
    by rw [hregs xB (by decide) (by decide), hB0], by rw [hregs xD (by decide) (by decide), hD0],
    by rw [hP2, List.length_append, hchunk_len],
    fun x hx => by rw [hbelow x (by omega)]; exact hlow x hx,
    fun i hi => by
      rw [List.length_append, hchunk_len] at hi
      by_cases hilt : i < bs.length
      · rw [hmem, sb_memW_lt hw0 _ _ _ _ _ hilt, hbits i hilt, List.getElem_append_left hilt]
      · obtain ⟨t, rfl⟩ : ∃ t, i = bs.length + t := ⟨i - bs.length, by omega⟩
        rw [hmem, sb_memW_field hw0 _ _ _ _ _ (by omega) hinv, hchunk_bits t (by omega),
          List.getElem_append_right (by omega)]; simp,
    by rw [hmem, List.length_append, hchunk_len]; exact memW_inv hw0 _ _ _ _ _ (by omega) hg hinv⟩,
    hbelow, hregs⟩

set_option linter.unusedSimpArgs false in
theorem emitField17_det (o k : Nat) (hb : BlockAt p o (emitField17Code k))
    (fp hp g : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs chunk : List Bool)
    (hw : 64 ≤ w) (hk1 : 1 ≤ k) (hk9 : k ≤ 9) (hg : g < 2 ^ k)
    (hchunk_len : chunk.length = k)
    (hchunk_bits : ∀ t (ht : t < k), g.testBit t = chunk[t]'(by omega))
    (hfP : Fits w (bs.length + k)) (hfd : Fits w (hp + 17 + bs.length / w + 1)) :
    DetB (spec := spec) w M p o 16
      (fun c => AppendSt17 w fp hp m0 q0 bs c ∧ c.data.regs u3 = g)
      (fun c => execs [.const u5 k, .bin .add xP xP u5] (execs wrCode c))
      (fun c c' => AppendSt17 w fp hp m0 q0 (bs ++ chunk) c' ∧
        (∀ x, x < hp + 17 → c'.data.mem x = c.data.mem x) ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xP → c'.data.regs i = c.data.regs i))
      16 :=
  emitFieldK_det o k 2 [.const u5 k, .bin .add xP xP u5] hb fp hp g m0 q0 bs chunk hw hk1 (by omega)
    hg hchunk_len hchunk_bits hfP hfd
    ((det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 14) hb.right).mono'
      (fun _ hc => by det_simp [hc]; exact ⟨fits_64 hw (by omega), hfP⟩)
      (fun _ _ hc _ => ⟨by simp [execs_queries], rfl, by det_simp [hc], fun i hi hne => by
        have h15 : i ≠ u5 := (fun h => by subst h; simp at hi); det_simp [hne, h15]⟩) le_rfl)

theorem emitBool17_det (o : Nat) (b : Bool)
    (hb : BlockAt p o (if b then emitTrue17Code else emitFalse17Code))
    (fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List Bool)
    (hw : 64 ≤ w) (hfP : Fits w (bs.length + 1)) (hfd : Fits w (hp + 17 + bs.length / w + 1)) :
    ∃ g, DetB (spec := spec) w M p o 17
      (AppendSt17 w fp hp m0 q0 bs) g
      (fun c c' => AppendSt17 w fp hp m0 q0 (bs ++ [b]) c' ∧
        (∀ x, x < hp + 17 → c'.data.mem x = c.data.mem x) ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xP → c'.data.regs i = c.data.regs i))
      17 := by
  have hb' : BlockAt p o ([.const u3 b.toNat] ++ emitField17Code 1) := by cases b <;> simpa [emitTrue17Code, emitFalse17Code] using hb
  have h0 : DetB (spec := spec) w M p o 1 (AppendSt17 w fp hp m0 q0 bs) (execs [.const u3 b.toNat])
      (fun c c' => (AppendSt17 w fp hp m0 q0 bs c' ∧ c'.data.regs u3 = b.toNat) ∧ c'.data.mem = c.data.mem ∧ Keep c c') 1 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const u3 b.toNat] o hb'.left).mono'
      (fun _ _ => ⟨fits_64 hw (by cases b <;> decide), trivial⟩)
      (fun c _ hA _ => ⟨⟨appendSt17_regOnly hA (by rfl), rfl⟩, rfl, fun i hi => by
        have h13 : i ≠ u3 := (fun h => by subst h; simp at hi); det_simp [h13]⟩) le_rfl
  have h1 := emitField17_det (spec := spec) (M := M) (o + 1) 1 hb'.right fp hp b.toNat m0 q0 bs [b]
    hw le_rfl (by omega) (by cases b <;> decide) rfl
    (fun t ht => by match t, ht with | 0, _ => cases b <;> rfl | n + 1, h => omega) hfP hfd
  exact ⟨_, (det_seq h0 h1 (fun _ _ _ h => h.1)).mono' (fun _ h => h)
    (fun _ _ _ ⟨⟨_, hm0, hK0⟩, hA', hm1, hK1⟩ =>
      ⟨hA', fun x hx => (hm1 x hx).trans (congrFun hm0 x), fun i hi hne => (hK1 i hi hne).trans (hK0 i hi)⟩) le_rfl⟩

set_option linter.unusedSimpArgs false in
theorem emitField32_det (o : Nat) (hb : BlockAt p o emitField32Code)
    (fp hp g : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs chunk : List Bool)
    (hw : 64 ≤ w) (hg : g < 2 ^ 32)
    (hchunk_len : chunk.length = 32)
    (hchunk_bits : ∀ t (ht : t < 32), g.testBit t = chunk[t]'(by omega))
    (hfP : Fits w (bs.length + 32)) (hfd : Fits w (hp + 17 + bs.length / w + 1)) :
    DetB (spec := spec) w M p o 19
      (fun c => AppendSt17 w fp hp m0 q0 bs c ∧ c.data.regs u3 = g)
      (fun c => execs (const32 u5 ++ [.bin .add xP xP u5]) (execs wrCode c))
      (fun c c' => AppendSt17 w fp hp m0 q0 (bs ++ chunk) c' ∧
        (∀ x, x < hp + 17 → c'.data.mem x = c.data.mem x) ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xP → c'.data.regs i = c.data.regs i))
      19 :=
  emitFieldK_det o 32 5 (const32 u5 ++ [.bin .add xP xP u5]) hb fp hp g m0 q0 bs chunk hw (by decide)
    le_rfl hg hchunk_len hchunk_bits hfP hfd
    ((det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 14) hb.right).mono'
      (fun _ hc => by det_simp [const32, hc]; exact ⟨fits_64 hw (by decide), fits_64 hw (by decide),
        fits_64 hw (by decide), fits_64 hw (by decide), hfP⟩)
      (fun _ _ hc _ => ⟨by simp [const32, execs_queries], rfl, by det_simp [const32, hc], fun i hi hne => by
        have h15 : i ≠ u5 := (fun h => by subst h; simp at hi); det_simp [const32, hne, h15]⟩) le_rfl)

/-- Generalized `k = k1 * k2` bit-field reader (`1 ≤ k ≤ 32`, `k1, k2 ≤ 15`, 27 instructions).
Leaves all registers `< 11` (including `xB`) and all memory untouched. -/
@[expose] def rdKCode (k1 k2 : Nat) : List (RAMInstr numRegs) :=
  [.bin .div u1 xS xW,
   .bin .mod u2 xS xW,
   .bin .add u1 xA u1,
   .load u3 u1,
   .bin .and u3 u3 xMask,
   .bin .shiftRight u3 u3 u2,
   .const u4 1,
   .bin .add u1 u1 u4,
   .load u1 u1,
   .const u4 k1,
   .const u5 k2,
   .bin .mul u4 u4 u5,
   .bin .add u5 u4 u2,
   .bin .sub u5 u5 xW,
   .const u4 1,
   .bin .shiftLeft u5 u4 u5,
   .bin .sub u5 u5 u4,
   .bin .and u1 u1 u5,
   .bin .sub u5 xW u2,
   .bin .shiftLeft u1 u1 u5,
   .bin .or u3 u3 u1,
   .const u5 k1,
   .const u1 k2,
   .bin .mul u5 u5 u1,
   .bin .shiftLeft u5 u4 u5,
   .bin .sub u5 u5 u4,
   .bin .and u3 u3 u5]

@[simp] theorem rdKCode_length (k1 k2 : Nat) : (rdKCode k1 k2).length = 27 := rfl

private theorem shl_mask_ltK {w r k x : Nat} (hr : r < w) (hk : k ≤ w) :
    (x &&& ((1 <<< (k + r - w)) - 1)) <<< (w - r) < 2 ^ w := by
  have h1 : 1 <<< (k + r - w) = 2 ^ (k + r - w) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [h1, and_two_pow_sub_one, Nat.shiftLeft_eq]
  have hlt : x % 2 ^ (k + r - w) < 2 ^ (k + r - w) := Nat.mod_lt _ (Nat.two_pow_pos _)
  by_cases h : k + r ≤ w
  · have : k + r - w = 0 := by omega
    rw [this] at hlt ⊢
    have : x % 2 ^ 0 = 0 := Nat.mod_one x
    rw [this, Nat.zero_mul]; exact Nat.two_pow_pos w
  · calc x % 2 ^ (k + r - w) * 2 ^ (w - r) < 2 ^ (k + r - w) * 2 ^ (w - r) :=
          Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)
      _ = 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hk

private theorem rdK_eq {w k : Nat} (hk : k ≤ w) (x0 x1 r : Nat) :
    (((x0 &&& (2 ^ w - 1)) >>> r) ||| ((x1 &&& ((1 <<< (k + r - w)) - 1)) <<< (w - r))) &&&
      ((1 <<< k) - 1) = rdVal w x0 x1 r k := by
  unfold rdVal
  have h1 : 1 <<< (k + r - w) = 2 ^ (k + r - w) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have h2 : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [mask_shr hk, h1, h2]

set_option linter.unusedSimpArgs false in
theorem rdK_det (o k1 k2 : Nat) (hb : BlockAt p o (rdKCode k1 k2)) (a S : Nat)
    (hw : 64 ≤ w) (hk1 : k1 ≤ 15) (hk2 : k2 ≤ 15) (hk : k1 * k2 ≤ 32)
    (hfa : Fits w (a + S / w + 1)) (hfS : Fits w S) :
    DetB (spec := spec) w M p o 27
      (fun c => c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧
        c.data.regs xA = a ∧ c.data.regs xS = S)
      (execs (rdKCode k1 k2))
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u3 = rdVal w (c.data.mem (a + S / w)) (c.data.mem (a + S / w + 1))
          (S % w) (k1 * k2))
      27 := by
  have hw16 : 16 ≤ w := by omega
  have hw0 : 0 < w := by omega
  have hr : S % w < w := Nat.mod_lt _ hw0
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (rdKCode k1 k2) o hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨hW, hM, hA, hS⟩ := hc
    simp +decide only [rdKCode, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
      set_regs, set_mem, Function.update_apply, ite_true, ite_false, hW, hM, hA, hS,
      true_and, and_true]
    have hwfit : Fits w w := Nat.lt_two_pow_self
    have h5 : Fits w ((c.data.mem (a + S / w) &&& 2 ^ w - 1) >>> (S % w)) :=
      lt_of_le_of_lt (Nat.shiftRight_le _ _) (and_two_pow_sub_one_lt le_rfl)
    have hkr : Fits w (k1 * k2 + S % w) := by
      have htwo : 2 * w ≤ 2 ^ w := by
        have h := Nat.lt_two_pow_self (n := w - 1)
        have : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
        omega
      unfold Fits; omega
    have h16 : Fits w (1 <<< (k1 * k2 + S % w - w)) := shift_one_lt (by omega)
    have h17 : Fits w (1 <<< (k1 * k2 + S % w - w) - 1) := fits_mono h16 (Nat.sub_le _ _)
    have h20 : Fits w ((c.data.mem (a + S / w + 1) &&& 1 <<< (k1 * k2 + S % w - w) - 1) <<<
        (w - S % w)) := shl_mask_ltK hr (by omega)
    have h21 := Nat.or_lt_two_pow h5 h20
    have h25 : Fits w (1 <<< (k1 * k2)) := shift_one_lt (by omega)
    exact ⟨fits_mono hfS (Nat.div_le_self _ _), fits_mono hwfit (le_of_lt hr),
      fits_mono hfa (by omega), and_two_pow_sub_one_lt le_rfl, h5,
      fits_two_pow_le hw16 (by norm_num), hfa,
      fits_two_pow_le hw16 (by omega), fits_two_pow_le hw16 (by omega),
      fits_two_pow_le hw16 (by omega), hkr, fits_mono hkr (Nat.sub_le _ _),
      fits_two_pow_le hw16 (by norm_num), h16, h17,
      lt_of_le_of_lt Nat.and_le_right h17, fits_mono hwfit (Nat.sub_le _ _), h20, h21,
      fits_two_pow_le hw16 (by omega), fits_two_pow_le hw16 (by omega),
      fits_two_pow_le hw16 (by omega), h25, fits_mono h25 (Nat.sub_le _ _),
      lt_of_le_of_lt Nat.and_le_left h21⟩
  · obtain ⟨hW, hM, hA, hS⟩ := hc
    refine ⟨by simp [rdKCode, execs_queries], ?_, ?_, ?_⟩
    · simp +decide only [rdKCode, execs_cons, execs_nil, exec, set_mem]
    · intro i hi
      have h11 : i ≠ u1 := fun h => by subst h; simp at hi
      have h12 : i ≠ u2 := fun h => by subst h; simp at hi
      have h13 : i ≠ u3 := fun h => by subst h; simp at hi
      have h14 : i ≠ u4 := fun h => by subst h; simp at hi
      have h15 : i ≠ u5 := fun h => by subst h; simp at hi
      simp +decide only [rdKCode, execs_cons, execs_nil, exec, set_regs, Function.update_apply,
        h11, h12, h13, h14, h15, ite_false]
    · simp +decide only [rdKCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
        Function.update_apply, ite_true, ite_false, hW, hM, hA, hS]
      exact rdK_eq (by omega) _ _ _

end BaseBlocks

/-! ## 4. LEB128 length helpers (`lebLenCode`, `u32FldLenCode`, `i32FldLenCode`) -/

section Scanners

/-- Compute `u3 := lebLen xA` (`xA` clobbered, `u1, u2, u3, u4` clobbered; 10 instructions). -/
@[expose] def lebLenBody : List (RAMInstr numRegs) :=
  [.const u4 1, .bin .add u3 u3 u4, .const u2 7, .bin .shiftRight xA xA u2]

@[expose] def lebLenLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xA u1) (oL + 4 + 2) :: (lebLenBody ++ [.jump oL])

@[expose] def lebLenCode (o : Nat) : List (RAMInstr numRegs) :=
  [.const u3 1, .const u1 0, .const u2 7, .bin .shiftRight xA xA u2] ++ lebLenLoop (o + 4)

@[expose] def u32FldLenCode (o : Nat) : List (RAMInstr numRegs) :=
  [.const u1 0] ++
    iteCode (.eq xA u1)
      (lebLenCode (o + 2) ++ [.const u4 1, .bin .add u3 u3 u4])
      [.const u3 0]
      (o + 1)

@[expose] def sext32XACode : List (RAMInstr numRegs) :=
  [.const u4 4, .const u5 8, .bin .mul u4 u4 u5,
   .const u1 1, .bin .sub u3 u4 u1,
   .bin .shiftRight u2 xA u3,
   .bin .shiftLeft u5 u1 u4, .bin .sub u5 u5 u1,
   .bin .mul u2 u2 u5, .bin .shiftLeft u2 u2 u4,
   .bin .add xA xA u2]

@[expose] def i32FldLenCode (o : Nat) : List (RAMInstr numRegs) :=
  [.const u1 0] ++
    iteCode (.eq xA u1)
      (sext32XACode ++ lebLenCode (o + 13) ++ [.const u4 1, .bin .add u3 u3 u4])
      [.const u3 0]
      (o + 1)

@[simp] theorem lebLenBody_length : lebLenBody.length = 4 := rfl
@[simp] theorem lebLenLoop_length (oL : Nat) : (lebLenLoop oL).length = 6 := rfl
@[simp] theorem lebLenCode_length (o : Nat) : (lebLenCode o).length = 10 := rfl
@[simp] theorem u32FldLenCode_length (o : Nat) : (u32FldLenCode o).length = 16 := rfl
@[simp] theorem sext32XACode_length : sext32XACode.length = 11 := rfl
@[simp] theorem i32FldLenCode_length (o : Nat) : (i32FldLenCode o).length = 27 := rfl

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

set_option linter.unusedSimpArgs false in
theorem lebLen_det (o : Nat) (hb : BlockAt p o (lebLenCode o))
    (n : Nat) (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 : Nat)
    (hw : 64 ≤ w) (hn : n < 2 ^ 64) :
    ∃ g, DetB (spec := spec) w M p o 10
      (fun c => c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs xA = n ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c.data.regs i = rs i))
      g
      (fun _ c' => c'.queries = q0 ∧ c'.data.mem = m0 ∧ c'.data.regs u3 = lebLen n ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = rs i))
      65 := by
  have hbL : BlockAt p (o + 4) (lebLenLoop (o + 4)) := hb.right
  set L := lebLen n - 1
  have hL_le : L ≤ 9 := by have := lebLen_u64 hn; omega
  have hdiv_pow : ∀ j, j < L → 1 ≤ (n / 128) / 128 ^ j := fun j hj => by
    by_contra h0
    have hz : n / (128 * 128 ^ j) = 0 := by rw [← Nat.div_div_eq_div_mul, Nat.eq_zero_of_not_pos h0]
    have := lebLen_pow (j + 1) n (by omega) (by
      have hd := Nat.div_add_mod n (128 * 128 ^ j)
      have hm := Nat.mod_lt n (show 0 < 128 * 128 ^ j by positivity)
      rw [hz, Nat.mul_zero, Nat.zero_add] at hd; rw [Nat.pow_succ']; omega)
    omega
  have hdiv_end : (n / 128) / 128 ^ L = 0 := by
    have hstep : ∀ m, m / 128 ^ (lebLen m - 1) < 128 := fun m => by
      induction m using Nat.strongRecOn with
      | ind m ih =>
        by_cases hm128 : m < 128
        · have : lebLen m = 1 := by unfold lebLen; rw [leb_lt128 hm128]; rfl
          rw [this]; simp [hm128]
        · rw [lebLen_step (by omega)]
          have hp' : 1 ≤ lebLen (m / 128) := lebLen_pos _
          rw [show lebLen (m / 128) + 1 - 1 = (lebLen (m / 128) - 1) + 1 by omega,
            Nat.pow_succ', ← Nat.div_div_eq_div_mul]
          exact ih (m / 128) (Nat.div_lt_self (by omega) (by decide))
    rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
    exact Nat.div_eq_of_lt (hstep n)
  let Inv : Nat → RAMCfg numRegs → Prop := fun k c =>
    k ≤ L ∧ c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs u1 = 0 ∧
    c.data.regs u3 = 1 + (L - k) ∧ c.data.regs xA = (n / 128) / 128 ^ (L - k) ∧
    (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c.data.regs i = rs i)
  have hPre : DetB (spec := spec) w M p o 4
      (fun c => c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs xA = n ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c.data.regs i = rs i))
      (execs [.const u3 1, .const u1 0, .const u2 7, .bin .shiftRight xA xA u2]) (fun _ c' => Inv L c') 4 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hb.left).mono'
      (fun _ hc => by det_simp [hc.2.2.1]; exact ⟨fits_64 hw (by decide), fits_64 hw (by decide),
        fits_64 hw (by decide), fits_64 hw (lt_of_le_of_lt (Nat.shiftRight_le _ _) hn)⟩)
      (fun _ _ ⟨hq, hm, hxA, hrs⟩ _ => ⟨le_rfl, hq, hm, rfl, by det_simp [Nat.sub_self, Nat.add_zero],
        by det_simp [hxA, Nat.shiftRight_eq_div_pow, Nat.sub_self, Nat.pow_zero, Nat.div_one], fun i hi hne => by
          have h11 : i ≠ u1 := (fun h => by subst h; simp at hi)
          have h12 : i ≠ u2 := (fun h => by subst h; simp at hi)
          have h13 : i ≠ u3 := (fun h => by subst h; simp at hi)
          det_simp [hne, h11, h12, h13]; exact hrs i hi hne⟩) le_rfl
  have hbr : p[o + 4]? = some (.branch (.eq xA u1) ((o + 4) + 4 + 2)) :=
    (hbL.left (b₁ := [_]) (b₂ := lebLenBody ++ [.jump (o + 4)])).singleton
  have hj : p[(o + 4) + 1 + 4]? = some (.jump (o + 4)) := by
    have := hbL.get (i := 1 + lebLenBody.length) (by simp [lebLenLoop])
    rw [← Nat.add_assoc] at this; simpa [lebLenLoop, lebLenBody] using this
  have hbB : BlockAt p (o + 5) lebLenBody :=
    (show BlockAt p (o + 4) ([RAMInstr.branch (.eq xA u1) ((o + 4) + 6)] ++ (lebLenBody ++ [.jump (o + 4)])) from hbL).right.left
  have hBody : ∀ k, DetB (spec := spec) w M p (o + 5) 4 (Inv (k + 1)) (execs lebLenBody) (fun _ c' => Inv k c') 4 := fun k => by
    by_cases hk : k + 1 ≤ L
    swap
    · exact (det_vac (spec := spec) (w := w) (M := M) (p := p) (o + 5) 4 4 _ (fun _ _ => True)).mono'
        (fun _ hc => hk hc.1) (fun _ _ hc _ => (hk hc.1).elim) le_rfl
    exact (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 5) hbB).mono'
      (fun _ ⟨_, _, _, _, hu3, hxA, _⟩ => by
        det_simp [lebLenBody, hu3, hxA]
        have hxA_lt : (n / 128) / 128 ^ (L - (k + 1)) < 2 ^ 64 :=
          lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt (Nat.div_le_self _ _) hn)
        exact ⟨fits_64 hw (by decide), fits_64 hw (by omega), fits_64 hw (by decide),
          fits_64 hw (lt_of_le_of_lt (Nat.shiftRight_le _ _) hxA_lt)⟩)
      (fun _ _ ⟨_, hq, hm, hu1, hu3, hxA, hrs⟩ _ => ⟨by omega, hq, hm, by det_simp [lebLenBody, hu1],
        by det_simp [lebLenBody, hu3]; omega,
        by det_simp [lebLenBody, hxA]
           rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 7 = 128 by norm_num, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
           congr 2; omega,
        fun i hi hne => by
          have h12 : i ≠ u2 := (fun h => by subst h; simp at hi)
          have h13 : i ≠ u3 := (fun h => by subst h; simp at hi)
          have h14 : i ≠ u4 := (fun h => by subst h; simp at hi)
          det_simp [lebLenBody, hne, h12, h13, h14]; exact hrs i hi hne⟩) le_rfl
  have hLoop := det_loop (spec := spec) (w := w) (M := M) (p := p) (.eq xA u1) Inv hbr hj (fun _ _ _ hI => hI)
    (fun _ _ ⟨_, _, _, hu1, _, hxA, _⟩ => by simp only [Nat.sub_zero, hdiv_end] at hxA; simp [condHolds, hxA, hu1])
    (fun k _ _ ⟨hk, _, _, hu1, _, hxA, _⟩ => by
      have hpos := hdiv_pow (L - (k + 1)) (by omega)
      have hne : (n / 128) / 128 ^ (L - (k + 1)) ≠ 0 := by omega
      simp [condHolds, hxA, hu1, hne])
    hBody L
  exact ⟨_, (DetB.len_eq (len' := 10) (det_seq hPre hLoop (fun _ _ _ h => h)) rfl).mono' (fun _ h => h)
    (fun _ _ _ ⟨_, _, hq, hm, _, hu3, _, hrs⟩ => ⟨hq, hm, by have := lebLen_pos n; rw [hu3]; omega, hrs⟩) (by omega)⟩

set_option linter.unusedSimpArgs false in
theorem sext32XA_det (o : Nat) (hb : BlockAt p o sext32XACode)
    (u : Nat) (hw : 64 ≤ w) (hu : u < 2 ^ 32) :
    DetB (spec := spec) w M p o 11 (fun c => c.data.regs xA = u) (execs sext32XACode)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ c'.data.regs xA = sext32 u ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i) 11 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) sext32XACode o hb).mono'
    (fun _ hc => by
      det_simp [sext32XACode, hc, show 4 * 8 = 32 from rfl, show 32 - 1 = 31 from rfl]
      have hsh : u >>> 31 ≤ 1 := by rw [Nat.shiftRight_eq_div_pow]; omega
      have hm1 : (u >>> 31) * (1 <<< 32 - 1) < 2 ^ 64 := by
        rw [shl_32]; exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hsh) (by decide)
      have hm2 : ((u >>> 31) * (1 <<< 32 - 1)) <<< 32 < 2 ^ 64 := by
        rw [shl_32, Nat.shiftLeft_eq]
        exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsh)) (by decide)
      have hsum : u + ((u >>> 31) * (1 <<< 32 - 1)) <<< 32 < 2 ^ 64 := by rw [shl_32, sext32_eval hu]; exact sext32_lt hu
      exact ⟨fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by decide),
        fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by omega),
        fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw hm1, fits_64 hw hm2, fits_64 hw hsum⟩)
    (fun _ _ hc _ => ⟨by simp [sext32XACode, execs_queries], rfl,
      by det_simp [sext32XACode, hc, show 4 * 8 = 32 from rfl, show 32 - 1 = 31 from rfl]; rw [shl_32, sext32_eval hu],
      fun i hi hne => by
        have h11 : i ≠ u1 := (fun h => by subst h; simp at hi); have h12 : i ≠ u2 := (fun h => by subst h; simp at hi)
        have h13 : i ≠ u3 := (fun h => by subst h; simp at hi); have h14 : i ≠ u4 := (fun h => by subst h; simp at hi)
        have h15 : i ≠ u5 := (fun h => by subst h; simp at hi)
        det_simp [sext32XACode, hne, h11, h12, h13, h14, h15]⟩) le_rfl

private theorem fldLenIte_det (o L tB : Nat) (armE : List (RAMInstr numRegs))
    (hb : BlockAt p o ([.const u1 0] ++ iteCode (.eq xA u1) armE [.const u3 0] (o + 1)))
    (u out : Nat) (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 : Nat) (hw : 64 ≤ w)
    (hL : armE.length + 4 = L) (hz : u = 0 → out = 0)
    (hNZ : u ≠ 0 → BlockAt p (o + 2) armE →
      ∃ gE, DetB (spec := spec) w M p (o + 2) armE.length
        (fun c => c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs xA = u ∧
          (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c.data.regs i = rs i)) gE
        (fun _ c' => c'.queries = q0 ∧ c'.data.mem = m0 ∧ c'.data.regs u3 = out ∧
          (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = rs i)) (tB - 3))
    (ht : 4 ≤ tB) :
    ∃ g, DetB (spec := spec) w M p o L
      (fun c => c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs xA = u ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c.data.regs i = rs i)) g
      (fun _ c' => c'.queries = q0 ∧ c'.data.mem = m0 ∧ c'.data.regs u3 = out ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = rs i)) tB := by
  let Pre : RAMCfg numRegs → Prop := fun c =>
    c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs xA = u ∧
      (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c.data.regs i = rs i)
  let Mid : RAMCfg numRegs → Prop := fun c => Pre c ∧ c.data.regs u1 = 0
  let Post : RAMCfg numRegs → Prop := fun c' =>
    c'.queries = q0 ∧ c'.data.mem = m0 ∧ c'.data.regs u3 = out ∧
      (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = rs i)
  have h0 : ∃ g, DetB (spec := spec) w M p o 1 Pre g (fun _ c' => Mid c') 1 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hb.left).mono'
      (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩)
      (fun _ _ ⟨hq, hm, hxA, hrs⟩ _ => ⟨⟨hq, hm, hxA, fun i hi hne => by
        have h11 : i ≠ u1 := (fun h => by subst h; simp at hi); det_simp [h11]; exact hrs i hi hne⟩, rfl⟩) le_rfl⟩
  by_cases hu0 : u = 0
  · have hT : ∃ g, DetB (spec := spec) w M p ((o + 1) + armE.length + 2) 1 Pre g (fun _ c' => Post c') 1 :=
      ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const u3 0] _
        (AutoTemplatesIte.iteThenBlk hb.right rfl)).mono'
        (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩)
        (fun _ _ ⟨hq, hm, _, hrs⟩ _ => ⟨hq, hm, (hz hu0).symm, fun i hi hne => by
          have h13 : i ≠ u3 := (fun h => by subst h; simp at hi); det_simp [h13]; exact hrs i hi hne⟩) le_rfl⟩
    have hI := AutoTemplatesIte.iteTrue (L := L - 1) (Pre := Mid) hb.right hT
      (fun _ _ ⟨⟨_, _, hxA, _⟩, hu1⟩ => by simp [condHolds, hxA, hu1, hu0])
      (fun _ _ h => h.1) rfl rfl (by simp; omega)
    exact AutoTemplatesCore.detSeqEx h0 hI rfl (by omega) (by omega)
  · have hE := hNZ hu0 (AutoTemplatesIte.iteElseBlk hb.right rfl)
    have hI := AutoTemplatesIte.iteFalse (L := L - 1) (Pre := Mid) hb.right (fun _ _ h => h) hE
      (fun _ _ ⟨⟨_, _, hxA, _⟩, hu1⟩ => by simp [condHolds, hxA, hu1, hu0])
      (fun _ _ h => h.1) rfl rfl (by simp; omega)
    exact AutoTemplatesCore.detSeqEx h0 hI rfl (by omega) (by omega)

private theorem incU3_det (o n : Nat) (hb : BlockAt p o [.const u4 1, .bin .add u3 u3 u4])
    (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 : Nat) (hw : 64 ≤ w) (hn : n < 20) :
    ∃ g, DetB (spec := spec) w M p o 2
      (fun c => c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs u3 = n ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c.data.regs i = rs i)) g
      (fun _ c' => c'.queries = q0 ∧ c'.data.mem = m0 ∧ c'.data.regs u3 = 1 + n ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = rs i)) 2 :=
  ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hb).mono'
    (fun _ hc => by det_simp [hc.2.2.1]; exact ⟨fits_64 hw (by decide), fits_64 hw (by omega)⟩)
    (fun _ _ ⟨hq, hm, hu3, hrs⟩ _ => ⟨hq, hm, by det_simp [hu3]; omega, fun i hi hne => by
      have h13 : i ≠ u3 := (fun h => by subst h; simp at hi); have h14 : i ≠ u4 := (fun h => by subst h; simp at hi)
      det_simp [h13, h14]; exact hrs i hi hne⟩) le_rfl⟩

set_option linter.unusedSimpArgs false in
theorem u32FldLen_det (o : Nat) (hb : BlockAt p o (u32FldLenCode o))
    (u : Nat) (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 : Nat)
    (hw : 64 ≤ w) (hu : u < 2 ^ 32) :
    ∃ g, DetB (spec := spec) w M p o 16
      (fun c => c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs xA = u ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c.data.regs i = rs i))
      g
      (fun _ c' => c'.queries = q0 ∧ c'.data.mem = m0 ∧ c'.data.regs u3 = u32FldLen u ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = rs i))
      75 :=
  fldLenIte_det o 16 75 _ hb u (u32FldLen u) m0 rs q0 hw rfl (fun h => by simp [u32FldLen, h])
    (fun hu0 hbE => by
      have hL := lebLen_det (spec := spec) (M := M) (o + 2) hbE.left u m0 rs q0 hw (lt_trans hu (by decide))
      have hI := incU3_det (spec := spec) (M := M) (o + 12) (lebLen u) hbE.right m0 rs q0 hw (by have := lebLen_u32 hu; omega)
      exact AutoTemplatesCore.detMonoEx (AutoTemplatesCore.detSeqEx hL hI rfl rfl (by omega))
        (fun _ h => h) (fun _ _ _ ⟨hq, hm, hu3, hrs⟩ => ⟨hq, hm, by simpa [u32FldLen, hu0] using hu3, hrs⟩) le_rfl)
    (by decide)

set_option linter.unusedSimpArgs false in
theorem i32FldLen_det (o : Nat) (hb : BlockAt p o (i32FldLenCode o))
    (u : Nat) (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 : Nat)
    (hw : 64 ≤ w) (hu : u < 2 ^ 32) :
    ∃ g, DetB (spec := spec) w M p o 27
      (fun c => c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs xA = u ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c.data.regs i = rs i))
      g
      (fun _ c' => c'.queries = q0 ∧ c'.data.mem = m0 ∧ c'.data.regs u3 = i32FldLen u ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = rs i))
      90 :=
  fldLenIte_det o 27 90 _ hb u (i32FldLen u) m0 rs q0 hw rfl (fun h => by simp [i32FldLen, h])
    (fun hu0 hbE => by
      have hSx := AutoTemplatesCore.detLiftEx (sext32XA_det (spec := spec) (M := M) (o + 2) hbE.left.left u hw hu)
        (Pre' := fun c => c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs xA = u ∧ (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c.data.regs i = rs i))
        (Post := fun c' => c'.queries = q0 ∧ c'.data.mem = m0 ∧ c'.data.regs xA = sext32 u ∧ (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = rs i))
        (fun _ hc => hc.2.2.1)
        (fun _ _ ⟨hq, hm, _, hrs⟩ ⟨hq', hm', hxA', hK'⟩ => ⟨hq'.trans hq, hm'.trans hm, hxA', fun i hi hne => (hK' i hi hne).trans (hrs i hi hne)⟩)
      have hL := lebLen_det (spec := spec) (M := M) (o + 13) hbE.left.right (sext32 u) m0 rs q0 hw (sext32_lt hu)
      have hI := incU3_det (spec := spec) (M := M) (o + 23) (lebLen (sext32 u)) hbE.right m0 rs q0 hw (by have := lebLen_u64 (sext32_lt hu); omega)
      exact AutoTemplatesCore.detMonoEx (AutoTemplatesCore.detSeqEx (AutoTemplatesCore.detSeqEx hSx hL rfl rfl le_rfl) hI rfl rfl (by omega))
        (fun _ h => h) (fun _ _ _ ⟨hq, hm, hu3, hrs⟩ => ⟨hq, hm, by simpa [i32FldLen, hu0] using hu3, hrs⟩) le_rfl)
    (by decide)

end Scanners

/-! ## 5. Clamped `RecOutSt` emitters (`emitCByteReg`, `emitCLit`, `emitCVar`, `emitCU32Fld`,
`emitCI32Fld`, `emitCRaw32`, `emitCFramedBytes`, `emitCPad`) -/

section ClampedEmitters

/-- Emit 1 byte in `xE` (`xE = b.toNat < 256`) under `RecOutSt` (28 instructions).
Preserves `xA, xS, xE, xF` and all scratch slots `hp + 1 .. hp + 15`. -/
@[expose] def emitCByteWriteArm : List (RAMInstr numRegs) :=
  [.const u4 1, .bin .sub u1 u1 u4,
   .store regHp u1,
   .bin .add u3 xE xE, .bin .add u3 u3 u4] ++ emitField17Code 9

@[expose] def emitCByteReg (o : Nat) : List (RAMInstr numRegs) :=
  [.load u1 regHp, .const u4 0] ++
    iteCode (.eq u1 u4) emitCByteWriteArm [] (o + 2)

/-- Emit literal byte `b` under `RecOutSt` (30 instructions). Preserves `xA, xS, xF`. -/
@[expose] def emitCLit (b : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  constByte xE b ++ emitCByteReg (o + 5)

@[expose] def emitCLit2 (b1 b2 : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  emitCLit b1 o ++ emitCLit b2 (o + 30)

@[expose] def emitCLit3 (b1 b2 b3 : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  emitCLit b1 o ++ emitCLit2 b2 b3 (o + 30)

@[expose] def emitCLit4 (b1 b2 b3 b4 : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  emitCLit2 b1 b2 o ++ emitCLit2 b3 b4 (o + 60)

/-- Clamped LEB128 varint emitter from `xA = n < 2^64` (42 instructions). Preserves `xS`. -/
@[expose] def emitCVarStep : List (RAMInstr numRegs) :=
  [.const u1 8, .const u2 8, .bin .mul u1 u1 u2, .bin .add u1 u1 u1,
   .bin .mod xE xA u1, .bin .div xA xA u1,
   .const u5 1, .bin .sub u2 u5 xA, .bin .sub u2 u5 u2,
   .bin .mul u2 u2 u1, .bin .add xE xE u2, .copy xF xA]

@[expose] def emitCVarBody (oB : Nat) : List (RAMInstr numRegs) :=
  emitCVarStep ++ emitCByteReg (oB + 12) ++ [.const u4 0]

@[expose] def emitCVarLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xF u4) (oL + 38 + 2) :: (emitCVarBody (oL + 1) ++ [.jump oL])

@[expose] def emitCVar (o : Nat) : List (RAMInstr numRegs) :=
  [.const xF 1, .const u4 0] ++ emitCVarLoop (o + 2)

/-- Clamped `u32Fld tag xA` emitter (`xA < 2^32`, 77 instructions, preserves `xS` and `hp + 1..15`). -/
@[expose] def emitCU32Fld (tag : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  [.const u1 0] ++
    iteCode (.eq xA u1)
      ([.copy xF xA] ++ emitCLit tag (o + 3) ++ [.copy xA xF] ++ emitCVar (o + 34))
      []
      (o + 1)

/-- Clamped `i32Fld tag xA` emitter (`xA < 2^32`, 88 instructions, preserves `xS` and `hp + 1..15`). -/
@[expose] def emitCI32Fld (tag : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  [.const u1 0] ++
    iteCode (.eq xA u1)
      (sext32XACode ++ [.copy xF xA] ++ emitCLit tag (o + 14) ++ [.copy xA xF] ++
        emitCVar (o + 45))
      []
      (o + 1)

/-- Clamped 32-byte raw unframed emitter from `(xA, xS)` (`xS` advances by `256`, preserves `xA`
and all `hp + 1 .. 15`; 64 instructions). -/
@[expose] def emitCRaw32Body (oB : Nat) : List (RAMInstr numRegs) :=
  rdKCode 8 1 ++ [.copy xE u3] ++ emitCByteReg (oB + 28) ++
    [.const u4 8, .bin .add xS xS u4, .const u4 1, .bin .sub xF xF u4, .const u4 0]

@[expose] def emitCRaw32Loop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xF u4) (oL + 58 + 2) :: (emitCRaw32Body (oL + 1) ++ [.jump oL])

@[expose] def emitCRaw32 (o : Nat) : List (RAMInstr numRegs) :=
  const32 xF ++ [.const u4 0] ++ emitCRaw32Loop (o + 5)

/-- Clamped framed byte-slice emitter from `(xA, xS)` of byte length `xF = bs.length`
(`46` instructions): copies `k = min mem[hp] xF` 9-bit fields via `BitCopy.copyLoop` and sets
`mem[hp] := mem[hp] - k`. Preserves `hp + 1 .. 15`. -/
@[expose] def emitCFramedPrep : List (RAMInstr numRegs) :=
  [.load u1 regHp, .bin .sub u2 u1 xF, .bin .sub u3 u1 u2,
   .bin .sub u1 u1 u3, .store regHp u1,
   .const u4 9, .bin .mul u3 u3 u4, .bin .add xE xS u3]

@[expose] def emitCFramedBytes (o : Nat) : List (RAMInstr numRegs) :=
  emitCFramedPrep ++ copyLoop (o + 8)

/-- Clamped `K = k1 * k2` pad/truncate emitter (`bs.take K ++ replicate (K - bs.length) 0#8`)
from `PB` blob pointer in `u1` (`67` instructions). Preserves `hp + 1 .. 15`. -/
@[expose] def emitCPadBody (oB : Nat) : List (RAMInstr numRegs) :=
  [.load u2 xA, .const u4 1, .bin .sub u2 u2 u4] ++
    iteCode (.lt xS u2)
      [.const xE 0]
      ([.bin .add xA xA u4] ++ rdCode ++
        [.bin .sub xA xA u4, .const u4 1, .bin .shiftRight xE u3 u4,
         .const u4 9, .bin .add xS xS u4])
      (oB + 3) ++
    emitCByteReg (oB + 31) ++
    [.const u4 1, .bin .sub xF xF u4, .const u4 0]

@[expose] def emitCPadLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xF u4) (oL + 59 + 2) :: (emitCPadBody (oL + 1) ++ [.jump oL])

@[expose] def emitCPad (k1 k2 o : Nat) : List (RAMInstr numRegs) :=
  [.copy xA u1, .const xS 0, .const xF k1, .const u5 k2, .bin .mul xF xF u5, .const u4 0] ++
    emitCPadLoop (o + 6)

@[simp] theorem emitCByteWriteArm_length : emitCByteWriteArm.length = 21 := rfl
@[simp] theorem emitCByteReg_length (o : Nat) : (emitCByteReg o).length = 25 := rfl
@[simp] theorem emitCLit_length (b : BitVec 8) (o : Nat) : (emitCLit b o).length = 30 := rfl
@[simp] theorem emitCLit2_length (b1 b2 : BitVec 8) (o : Nat) :
    (emitCLit2 b1 b2 o).length = 60 := rfl
@[simp] theorem emitCLit3_length (b1 b2 b3 : BitVec 8) (o : Nat) :
    (emitCLit3 b1 b2 b3 o).length = 90 := rfl
@[simp] theorem emitCLit4_length (b1 b2 b3 b4 : BitVec 8) (o : Nat) :
    (emitCLit4 b1 b2 b3 b4 o).length = 120 := rfl
@[simp] theorem emitCVarStep_length : emitCVarStep.length = 12 := rfl
@[simp] theorem emitCVarBody_length (oB : Nat) : (emitCVarBody oB).length = 38 := rfl
@[simp] theorem emitCVarLoop_length (oL : Nat) : (emitCVarLoop oL).length = 40 := rfl
@[simp] theorem emitCVar_length (o : Nat) : (emitCVar o).length = 42 := rfl
@[simp] theorem emitCU32Fld_length (tag : BitVec 8) (o : Nat) :
    (emitCU32Fld tag o).length = 77 := rfl
@[simp] theorem emitCI32Fld_length (tag : BitVec 8) (o : Nat) :
    (emitCI32Fld tag o).length = 88 := rfl
@[simp] theorem emitCRaw32Body_length (oB : Nat) : (emitCRaw32Body oB).length = 58 := rfl
@[simp] theorem emitCRaw32Loop_length (oL : Nat) : (emitCRaw32Loop oL).length = 60 := rfl
@[simp] theorem emitCRaw32_length (o : Nat) : (emitCRaw32 o).length = 65 := rfl
@[simp] theorem emitCFramedPrep_length : emitCFramedPrep.length = 8 := rfl
@[simp] theorem emitCFramedBytes_length (o : Nat) : (emitCFramedBytes o).length = 46 := rfl
@[simp] theorem emitCPadBody_length (oB : Nat) : (emitCPadBody oB).length = 59 := rfl
@[simp] theorem emitCPadLoop_length (oL : Nat) : (emitCPadLoop oL).length = 61 := rfl
@[simp] theorem emitCPad_length (k1 k2 o : Nat) : (emitCPad k1 k2 o).length = 67 := rfl

end ClampedEmitters

/-! ## 6. Stage-(c) raw bit-stream copiers (`copyRaw256Code`, `copyNatCode`) and `SmallP` -/

section StageCCopiers

/-- Copy 256 raw bits (`8 × 32`-bit chunks) from `(xA, xS)` to `AppendSt17` (`58` instructions). -/
@[expose] def copyRaw256Body : List (RAMInstr numRegs) :=
  rdKCode 4 8 ++ (emitField32Code ++ (const32 u5 ++
    [.bin .add xS xS u5, .const u4 1, .bin .sub xF xF u4, .const u4 0]))

@[expose] def copyRaw256Loop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xF u4) (oL + 54 + 2) :: (copyRaw256Body ++ [.jump oL])

@[expose] def copyRaw256Code (o : Nat) : List (RAMInstr numRegs) :=
  [.const xF 8, .const u4 0] ++ copyRaw256Loop (o + 2)

/-- 16-pair even-bit mask `0x55555555` for `BitCodec.encode (n : Nat)` fast copying. -/
@[expose] def natMask16 : Nat := 0x55555555

@[expose] def loadNatMask16 : List (RAMInstr numRegs) :=
  [.const xF 5, .const u5 4, .bin .shiftLeft u1 xF u5, .bin .add xF xF u1,
   .const u5 8, .bin .shiftLeft u1 xF u5, .bin .add xF xF u1,
   .bin .add u5 u5 u5, .bin .shiftLeft u1 xF u5, .bin .add xF xF u1]

@[expose] def copyNatPre : List (RAMInstr numRegs) :=
  loadNatMask16 ++ (rdKCode 4 8 ++ [.bin .and u2 u3 xF])

@[expose] def copyNatFastBody : List (RAMInstr numRegs) :=
  emitField32Code ++ (const32 u5 ++ ([.bin .add xS xS u5] ++
    (rdKCode 4 8 ++ [.bin .and u2 u3 xF])))

@[expose] def copyNatFastLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.lt u2 xF) (oL + 52 + 2) :: (copyNatFastBody ++ [.jump oL])

@[expose] def copyNatTailProbe : List (RAMInstr numRegs) :=
  rdKCode 2 1 ++ [.const u4 0]

@[expose] def copyNatTailBody : List (RAMInstr numRegs) :=
  emitField17Code 2 ++ ([.const u4 2, .bin .add xS xS u4] ++ copyNatTailProbe)

@[expose] def copyNatTailLoop (oT : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u3 u4) (oT + 46 + 2) :: (copyNatTailBody ++ [.jump oT])

/-- Fast 16-pair + tail 1-pair `BitCodec.encode (n : Nat)` stream copier (`187` instructions). -/
@[expose] def copyNatCode (o : Nat) : List (RAMInstr numRegs) :=
  copyNatPre ++ (copyNatFastLoop (o + 38) ++ (copyNatTailProbe ++
    (copyNatTailLoop (o + 120) ++
      ([.const u3 0] ++ (emitField17Code 2 ++ [.const u4 2, .bin .add xS xS u4])))))

@[simp] theorem copyRaw256Body_length : copyRaw256Body.length = 54 := rfl
@[simp] theorem copyRaw256Loop_length (oL : Nat) : (copyRaw256Loop oL).length = 56 := rfl
@[simp] theorem copyRaw256Code_length (o : Nat) : (copyRaw256Code o).length = 58 := rfl
@[simp] theorem loadNatMask16_length : loadNatMask16.length = 10 := rfl
@[simp] theorem copyNatPre_length : copyNatPre.length = 38 := rfl
@[simp] theorem copyNatFastBody_length : copyNatFastBody.length = 52 := rfl
@[simp] theorem copyNatFastLoop_length (oL : Nat) : (copyNatFastLoop oL).length = 54 := rfl
@[simp] theorem copyNatTailProbe_length : copyNatTailProbe.length = 28 := rfl
@[simp] theorem copyNatTailBody_length : copyNatTailBody.length = 46 := rfl
@[simp] theorem copyNatTailLoop_length (oT : Nat) : (copyNatTailLoop oT).length = 48 := rfl
@[simp] theorem copyNatCode_length (o : Nat) : (copyNatCode o).length = 187 := by
  simp [copyNatCode]

/-! ### `SmallP N` lemmas (zero wide bits at `15 ≤ N`, `w ≤ N`) -/

section SmallPLemmas

theorem sp_ite {N : Nat} {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o : Nat}
    (he : SmallP N e) (ht : SmallP N t) (ho : o + (e.length + 2 + t.length) ≤ N) :
    SmallP N (iteCode cnd e t o) :=
  Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesIte.smallP_iteCode cnd e t o he ht ho

theorem sp_wrCode {N : Nat} (hN : 15 ≤ N) : SmallP N wrCode := by smallP_auto

theorem sp_rdCode {N : Nat} (hN : 15 ≤ N) : SmallP N rdCode := by smallP_auto

theorem sp_lebLen {N o : Nat} (hN : 15 ≤ N) (ho : o + 10 ≤ N) : SmallP N (lebLenCode o) := by
  smallP_auto

end SmallPLemmas

end StageCCopiers
end Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord

