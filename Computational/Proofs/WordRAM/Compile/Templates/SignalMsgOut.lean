/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineKeyDeserOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineWordOps2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.PreKeyParse  -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac

/-!
# Macro-free `SignalMessage` output materializer (`Templates/SignalMsgOut`, lane L1b)

Untrusted. Standalone relocatable Word-RAM output materializer `smOut w dst oOut` (`379`
instructions, `0` wide bits / `SmallP N` for `15 ≤ N, w ≤ N`) for `AtomicPureOp.signalMsgParse`
(`B 32 → .opt signalParsedT`), at `64 ≤ w`:

* Branching on `rAcc = ⟨11, by decide⟩`:
  - `rAcc = 0` (`smOut_none_det`, `7` steps, `+0` heap words): writes `mem[fp + dst] := 0`
    (`Repr … (.opt signalParsedT) none`);
  - `rAcc = 1` (`smOut_some_det`, `≤ 38 * (ctLen + pqLen + addrEff) + 2000` steps and heap words):
    reads the parser scratch slots in `mem[hp + 101 .. hp + 126]` without modifying `[hp, hp + 128)`,
    allocates all fixed scalar/product/option cells at `base = hp + 128 .. hp + 147`, unframes the
    32-byte `PublicKey` at `base + 20` via `DeconvLoop.deconvLoop` starting at bit offset
    `9 * (rkPos + 1)`, copies `ct`, `pq`, and (when `addrOk = 1`) `addr` via `BitCopy.copyLoop`,
    and stores `base` into `mem[fp + dst]`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.SignalMsgOut

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords)
open _root_.ReductionDsl (Sig Ty AtomicSort atomicSig B U8 U32 PK signalHdrT signalParsedT)
open _root_.CryptoGames.LibsignalSession (PublicKey)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries exec_queries)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append
  wideSum_of_smallP)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_loop det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc det_param)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (fits_of_le64 wordBlob_repr)
open Computational.Proofs.WordRAM.Compile.InlineKeyDeserOps (encode_pk_of_take32)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (shift_mask_full shift_mask_full_lt
  shift_one_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb unpackWords_eq_iff_sb
  testBit_false_of_lt_pow rdVal rdVal_lt rdVal_sb memW memW_other sb_memW_lt sb_memW_field
  memW_inv)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2
  u3 u4 u5 copyLoop rdCode wrCode rd_det wr_det Keep det_paramG fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (frameF frameF_length frameF_getElem
  wordsFor_le_self div_lt_wordsFor)
open Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop (dB deframe deframe_length dfixCode
  dstepCode dbodyCode deconvLoop dfix_det dstep_det dbodyG and_one_of_testBit encode_bytes_dB)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_take fl_drop wordsFor_eq
  SegSt seg_loop)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len enc_gD_fl enc_gD_last
  sb_blob_fl gD_take gD_drop blob_facts)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length)
open Computational.Proofs.WordRAM.Compile.Templates.PreKeyParse (det_seq_ex ite_else_blk
  ite_then_blk ite_true_ex ite_false_ex)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore (execs_avoidRegs execs_regOnly
  detParamEx detParamGuard)

/-! ## 1. Pure output value, slot layout, and representation helpers -/

/-- Branch register holding `1` on a valid `SignalMessage` parse and `0` on failure. -/
abbrev rAcc : Fin numRegs := ⟨11, by decide⟩

/-- Linear step and heap-headroom upper bound for `smOut`. -/
@[expose] def smOutBound (ctLen pqLen addrOk addrLen : Nat) : Nat :=
  38 * (ctLen + pqLen + if addrOk = 1 then addrLen else 0) + 2000

theorem smOutBound_le (ctLen pqLen addrOk addrLen : Nat) :
    smOutBound ctLen pqLen addrOk addrLen ≤
      42 * (ctLen + pqLen + if addrOk = 1 then addrLen else 0) + 10000 := by
  unfold smOutBound; omega

/-- Clamped `signalParsedT` output value matching `AtomicPureOp.signalMsgParse`. -/
@[expose] def smOutVal (ℓ : Nat) (Pt : Type) (body : List (BitVec 8))
    (ver : BitVec 8) (ctr prev : BitVec 32) (rkPos : Nat) (hrk : rkPos + 33 ≤ body.length)
    (ctPos ctLen pqPos pqLen addrOk addrPos addrLen : Nat) :
    (signalParsedT (ℓ := ℓ) (Pt := Pt)).denote :=
  let pk : PublicKey :=
    ⟨⟨(body.drop (rkPos + 1)).take 32, by rw [List.length_take, List.length_drop]; omega⟩⟩
  let ct := ((body.drop ctPos).take ctLen).take body.length
  let pq := ((body.drop pqPos).take pqLen).take body.length
  let addr? := (if addrOk = 1 then some ((body.drop addrPos).take addrLen) else none).map
    (·.take body.length)
  ((ver, (pk, (ctr, prev))), (ct, (pq, addr?)))

theorem smOutVal_unclamped (ℓ : Nat) (Pt : Type) (body : List (BitVec 8))
    (ver : BitVec 8) (ctr prev : BitVec 32) (rkPos : Nat) (hrk : rkPos + 33 ≤ body.length)
    (ctPos ctLen pqPos pqLen addrOk addrPos addrLen : Nat)
    (hct : ctPos + ctLen ≤ body.length)
    (hpq : pqPos + pqLen ≤ body.length)
    (haddr : addrOk = 1 → addrPos + addrLen ≤ body.length) :
    smOutVal ℓ Pt body ver ctr prev rkPos hrk ctPos ctLen pqPos pqLen addrOk addrPos addrLen =
      ((ver,
        (⟨⟨(body.drop (rkPos + 1)).take 32, by rw [List.length_take, List.length_drop]; omega⟩⟩,
         (ctr, prev))),
       ((body.drop ctPos).take ctLen,
        ((body.drop pqPos).take pqLen,
         if addrOk = 1 then some ((body.drop addrPos).take addrLen) else none))) := by
  unfold smOutVal
  have hct' : ((body.drop ctPos).take ctLen).take body.length = (body.drop ctPos).take ctLen :=
    List.take_of_length_le (by rw [List.length_take, List.length_drop]; omega)
  have hpq' : ((body.drop pqPos).take pqLen).take body.length = (body.drop pqPos).take pqLen :=
    List.take_of_length_le (by rw [List.length_take, List.length_drop]; omega)
  have haddr' :
      (if addrOk = 1 then some ((body.drop addrPos).take addrLen) else none).map
          (·.take body.length) =
        if addrOk = 1 then some ((body.drop addrPos).take addrLen) else none := by
    by_cases ha : addrOk = 1
    · have hal := haddr ha
      simp only [ha, ↓reduceIte, Option.map_some, Option.some.injEq]
      exact List.take_of_length_le (by rw [List.length_take, List.length_drop]; omega)
    · simp [ha]
  dsimp only
  rw [hct', hpq', haddr']

/-- Parser scratch-slot layout in `mem[hp + 101 .. hp + 126]` on `rAcc = 1`. -/
@[expose] def SmOutSlots (hp x : Nat) (ver : BitVec 8) (ctr prev : BitVec 32)
    (rkPos ctPos ctLen pqPos pqLen addrOk addrPos addrLen : Nat) (mem : Nat → Nat) : Prop :=
  mem (hp + 101) = ver.toNat ∧
  mem (hp + 103) = ctr.toNat ∧
  mem (hp + 105) = prev.toNat ∧
  mem (hp + 109) = rkPos ∧
  mem (hp + 118) = ctPos ∧
  mem (hp + 119) = ctLen ∧
  mem (hp + 121) = pqPos ∧
  mem (hp + 122) = pqLen ∧
  mem (hp + 123) = addrOk ∧
  mem (hp + 124) = addrPos ∧
  mem (hp + 125) = addrLen ∧
  mem (hp + 126) = x + 1

private theorem sb_slice_eq {w : Nat} (hw0 : 0 < w) {m0 : Nat → Nat} {hb hp x pos : Nat}
    {bs slice : List (BitVec 8)}
    (hBlob : BlobAt w m0 hb hp x (BitCodec.encode bs))
    (hle : pos + slice.length ≤ bs.length)
    (hslice : (bs.drop pos).take slice.length = slice)
    {i : Nat} (hi : i < 9 * slice.length) :
    sb w m0 (x + 1) (9 * pos + i) = (BitCodec.encode slice).getD i false := by
  rw [sb_blob_fl hw0 hBlob (9 * pos + i) (by omega),
    ← gD_drop, ← fl_drop, ← gD_take (n := 9 * slice.length) hi,
    ← fl_take, hslice, ← enc_gD_fl slice hi]

private theorem blobAt_mono_mem {w hb hp1 hp2 p : Nat} {m1 m2 : Nat → Nat} {bs : List Bool}
    (hw0 : 0 < w) (h : BlobAt w m1 hb hp1 p bs) (hhp : hp1 ≤ hp2)
    (heq : ∀ z, p ≤ z → z < hp1 → m2 z = m1 z) :
    BlobAt w m2 hb hp2 p bs := by
  obtain ⟨hm, hbp, hpl, hunp⟩ := h
  refine ⟨by rw [heq p le_rfl (by omega), hm], hbp, by omega, ?_⟩
  rw [unpackWords_eq_iff_sb hw0] at hunp ⊢
  intro i hi
  unfold sb
  have hilt : i / w < wordsFor w bs.length := div_lt_wordsFor hw0 hi
  have hiz : 0 ≤ i / w := Nat.zero_le _
  rw [heq (p + 1 + i / w) (by omega) (by omega)]
  exact hunp i hi

private theorem u8_repr {ℓ : Nat} {Pt : Type} [BitCodec Pt] {w hbase hp p : Nat}
    {mem : Nat → Nat} (hw : 64 ≤ w) (v : BitVec 8)
    (hp0 : 0 < p) (hbp : hbase ≤ p) (hp2 : p + 2 ≤ hp)
    (hm0 : mem p = 8) (hm1 : mem (p + 1) = v.toNat) :
    Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp mem U8 v p := by
  have henc : @sEnc (atomicSig ℓ Pt) _ .u8 v = BitCodec.encode (BitVec.ofNat 8 v.toNat) := by
    show BitCodec.encode v = BitCodec.encode (BitVec.ofNat 8 v.toNat)
    simp
  exact wordBlob_repr henc (by norm_num) (by omega) (fits_of_le64 hw (by norm_num))
    hp0 hbp hp2 hm0 hm1

private theorem u32_repr {ℓ : Nat} {Pt : Type} [BitCodec Pt] {w hbase hp p : Nat}
    {mem : Nat → Nat} (hw : 64 ≤ w) (v : BitVec 32)
    (hp0 : 0 < p) (hbp : hbase ≤ p) (hp2 : p + 2 ≤ hp)
    (hm0 : mem p = 32) (hm1 : mem (p + 1) = v.toNat) :
    Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp mem U32 v p := by
  have henc : @sEnc (atomicSig ℓ Pt) _ .u32 v = BitCodec.encode (BitVec.ofNat 32 v.toNat) := by
    show BitCodec.encode v = BitCodec.encode (BitVec.ofNat 32 v.toNat)
    simp
  exact wordBlob_repr henc (by norm_num) (by omega) (fits_of_le64 hw (by norm_num))
    hp0 hbp hp2 hm0 hm1

private theorem bytes_repr {ℓ : Nat} {Pt : Type} [BitCodec Pt] {w hbase hp p : Nat}
    {mem : Nat → Nat} (slice : List (BitVec 8))
    (hp0 : 0 < p) (hfL : Fits w (9 * slice.length + 1))
    (hBlob : BlobAt w mem hbase hp p (BitCodec.encode slice)) :
    Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp mem (B 32) slice p := by
  have henc : @sEnc (atomicSig ℓ Pt) _ (.bytes 32) slice = BitCodec.encode slice := rfl
  have hlen : (BitCodec.encode slice).length = 9 * slice.length + 1 := enc_len slice
  simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr, henc, hlen]
  exact ⟨hp0, hfL, hBlob⟩

private theorem repr_prod_mk {S : Sig} {w hb hp p x1 x2 : Nat}
    {enc : (b : S.Base) → S.den b → List Bool} {mem : Nat → Nat}
    {t u : Ty S} {a : t.denote} {b : u.denote}
    (h1 : Repr w enc hb hp mem t a x1)
    (h2 : Repr w enc hb hp mem u b x2)
    (hm1 : mem p = x1) (hm2 : mem (p + 1) = x2)
    (hp0 : 0 < p) (hbp : hb ≤ p) (hp2 : p + 2 ≤ hp) :
    Repr w enc hb hp mem (.prod t u) (a, b) p := by
  refine ⟨hp0, hbp, hp2, ?_, ?_⟩
  · rw [hm1]; exact h1
  · rw [hm2]; exact h2

/-! ## 2. Code blocks & `SmallP` (`0` wide bits) -/

/-- `none` arm (`4` instructions): writes `mem[fp + dst] := 0`. -/
@[expose] def smOutNone (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u4 0,
   .const u2 dst,
   .bin .add u2 regFp u2,
   .store u2 u4]

/-- Initialize `(xW, xMask, xE, xB, xF = hp + 128)` and write scalar blobs `ver`, `ctr`, `prev` at
`base + 14..19` (`40` instructions). -/
@[expose] def smInitScalars (w : Nat) : List (RAMInstr numRegs) :=
  [.const u5 1,
   .const xW w,
   .bin .sub u2 xW u5,
   .bin .shiftLeft xMask u5 u2,
   .bin .sub u3 xMask u5,
   .bin .add xMask xMask u3,
   .const u2 15,
   .bin .add u2 u2 u5,
   .bin .mul xE u2 u2,
   .bin .add xB xE xE,
   .bin .sub xB xB u5,
   .const u3 8,
   .bin .mul u2 u3 u2,
   .bin .add xF regHp u2,
   .const u1 10, .bin .mul u1 u1 u1, .bin .add u1 regHp u1,
   .bin .add u1 u1 u5, .load u2 u1,
   .const u4 14, .bin .add u4 xF u4, .store u4 u3,
   .bin .add u4 u4 u5, .store u4 u2,
   .const u2 4, .bin .mul u3 u3 u2,
   .const u2 2, .bin .add u1 u1 u2, .load u2 u1,
   .bin .add u4 u4 u5, .store u4 u3,
   .bin .add u4 u4 u5, .store u4 u2,
   .const u2 2, .bin .add u1 u1 u2, .load u2 u1,
   .bin .add u4 u4 u5, .store u4 u3,
   .bin .add u4 u4 u5, .store u4 u2]

/-- Write fixed constructor pointers at `base + 0..8, 10` (`36` instructions; leaves `u3 = base + 20`). -/
@[expose] def smInitPairs : List (RAMInstr numRegs) :=
  [.bin .add u2 xF u5, .store xF u2,
   .copy u1 u2, .const u2 3, .bin .add u2 xF u2, .store u1 u2,
   .bin .add u1 u1 u5, .const u2 9, .bin .add u2 xF u2, .store u1 u2,
   .bin .add u1 u1 u5, .const u2 14, .bin .add u2 xF u2, .store u1 u2,
   .bin .add u1 u1 u5, .const u2 5, .bin .add u2 xF u2, .store u1 u2,
   .bin .add u1 u1 u5, .bin .add u3 u4 u5, .store u1 u3,
   .bin .add u1 u1 u5, .const u2 7, .bin .add u2 xF u2, .store u1 u2,
   .bin .add u1 u1 u5, .const u2 3, .bin .sub u2 u4 u2, .store u1 u2,
   .bin .add u1 u1 u5, .bin .sub u2 u4 u5, .store u1 u2,
   .const u2 10, .bin .add u1 xF u2, .bin .add u2 u1 u5, .store u1 u2]

/-- Set up the `PK` blob header at `base + 20`, load `rkPos` (`hp + 109`) and `x + 1` (`hp + 126`),
and bump `regHp := base + 21 + wordsFor w 256` (`21` instructions). -/
@[expose] def smPkSetup : List (RAMInstr numRegs) :=
  [.store u3 xE, .bin .add xD u3 u5, .const xP 0, .store xD xP,
   .const u1 10, .bin .mul u1 u1 u1, .const u2 9, .bin .add u1 u1 u2, .bin .add u1 regHp u1,
   .load xS u1, .bin .add xS xS u5, .bin .mul xS xS u2,
   .const u2 15, .bin .add u1 u1 u2, .const u2 2, .bin .add u1 u1 u2, .load xA u1,
   .bin .sub u2 xE u5, .bin .div u2 u2 xW, .bin .add u2 u2 u5, .bin .add regHp xD u2]

/-- Slice prologue (`25` instructions): stores `regHp` into `mem[base + ptrOff]`, loads `x + 1` from
`(hp + 112) + 14`, `pos` from `(hp + 112) + offPos`, and `len` from `(hp + 112) + offLen`, and
initializes the fresh `B 32` blob header at `regHp`. -/
@[expose] def smSlicePre (offPos offLen ptrOff : Nat) : List (RAMInstr numRegs) :=
  [.const u1 ptrOff, .bin .add u1 xF u1, .store u1 regHp,
   .const u5 1, .const u2 15, .bin .sub u1 xF u2, .bin .sub u1 u1 u5,
   .const u2 14, .bin .add u2 u1 u2, .load xA u2,
   .const u2 offPos, .bin .add u2 u1 u2, .load xS u2,
   .const u2 offLen, .bin .add u2 u1 u2, .load u2 u2,
   .const u4 9, .bin .mul xS xS u4, .bin .mul u2 u2 u4, .bin .add xE xS u2,
   .bin .add u3 u2 u5, .store regHp u3, .bin .add xD regHp u5, .const xP 0, .store xD xP]

/-- Slice epilogue (`7` instructions): bumps `regHp` by `(Lb - 1) / w + 2`. -/
@[expose] def smSlicePost : List (RAMInstr numRegs) :=
  [.load u1 regHp,
   .const u2 1,
   .bin .sub u1 u1 u2,
   .bin .div u1 u1 xW,
   .bin .add regHp regHp u1,
   .bin .add regHp regHp u2,
   .bin .add regHp regHp u2]

/-- Allocate a byte slice from `(offPos, offLen)` and record its pointer in `mem[base + ptrOff]`
(`70` instructions). -/
@[expose] def smAllocSlice (offPos offLen ptrOff oA : Nat) : List (RAMInstr numRegs) :=
  smSlicePre offPos offLen ptrOff ++ (copyLoop (oA + 25) ++ smSlicePost)

/-- Load `u3 := mem[hp + 123]` (`addrOk`) and `u5 := 1` (`7` instructions). -/
@[expose] def smAddrCheck : List (RAMInstr numRegs) :=
  [.const u5 1, .const u2 15, .bin .sub u1 xF u2, .bin .sub u1 u1 u5,
   .const u2 11, .bin .add u1 u1 u2, .load u3 u1]

/-- `addrOk = 0` arm (`4` instructions): writes `mem[base + 12] := 0` (`none`). -/
@[expose] def smAddrNone : List (RAMInstr numRegs) :=
  [.const u4 0, .const u2 12, .bin .add u2 xF u2, .store u2 u4]

/-- Link `mem[base + 12] := base + 13` (`5` instructions). -/
@[expose] def smAddrLink : List (RAMInstr numRegs) :=
  [.const u2 13, .bin .add u3 xF u2, .const u2 12, .bin .add u2 xF u2, .store u2 u3]

/-- `addrOk = 1` arm (`75` instructions): allocates `addr` at `regHp`, stores its pointer in
`mem[base + 13]`, and links `mem[base + 12] := base + 13`. -/
@[expose] def smAddrSome (oAS : Nat) : List (RAMInstr numRegs) :=
  smAllocSlice 12 13 13 oAS ++ smAddrLink

/-- Optional `addresses` materializer (`88` instructions). -/
@[expose] def smAddrArm (oAddr : Nat) : List (RAMInstr numRegs) :=
  smAddrCheck ++ iteCode (.eq u3 u5) smAddrNone (smAddrSome (oAddr + 13)) (oAddr + 7)

/-- Store `base` (`xF`) into `mem[fp + dst]` (`3` instructions). -/
@[expose] def smFinish (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u2 dst, .bin .add u2 regFp u2, .store u2 xF]

/-- Full valid-parse materializer (`372` instructions). -/
@[expose] def smOutSome (w dst oS : Nat) : List (RAMInstr numRegs) :=
  smInitScalars w ++ smInitPairs ++ smPkSetup ++
    deconvLoop (oS + 97) ++
    smAllocSlice 6 7 9 (oS + 141) ++
    smAllocSlice 9 10 11 (oS + 211) ++
    smAddrArm (oS + 281) ++
    smFinish dst

/-- Complete relocatable `SignalMessage` output materializer (`379` instructions). -/
@[expose] def smOut (w dst oOut : Nat) : List (RAMInstr numRegs) :=
  [.const u4 1] ++ iteCode (.eq rAcc u4) (smOutNone dst) (smOutSome w dst (oOut + 7)) (oOut + 1)

@[simp] theorem smOutNone_length (dst : Nat) : (smOutNone dst).length = 4 := rfl
@[simp] theorem smInitScalars_length (w : Nat) : (smInitScalars w).length = 40 := rfl
@[simp] theorem smInitPairs_length : smInitPairs.length = 36 := rfl
@[simp] theorem smPkSetup_length : smPkSetup.length = 21 := rfl
@[simp] theorem smSlicePre_length (a b c : Nat) : (smSlicePre a b c).length = 25 := rfl
@[simp] theorem smSlicePost_length : smSlicePost.length = 7 := rfl
@[simp] theorem smAllocSlice_length (a b c oA : Nat) : (smAllocSlice a b c oA).length = 70 := rfl
@[simp] theorem smAddrCheck_length : smAddrCheck.length = 7 := rfl
@[simp] theorem smAddrNone_length : smAddrNone.length = 4 := rfl
@[simp] theorem smAddrLink_length : smAddrLink.length = 5 := rfl
@[simp] theorem smAddrSome_length (oAS : Nat) : (smAddrSome oAS).length = 75 := rfl
@[simp] theorem smAddrArm_length (oAddr : Nat) : (smAddrArm oAddr).length = 88 := by
  simp [smAddrArm]
@[simp] theorem smFinish_length (dst : Nat) : (smFinish dst).length = 3 := rfl
@[simp] theorem smOutSome_length (w dst oS : Nat) : (smOutSome w dst oS).length = 372 := by
  simp [smOutSome]
@[simp] theorem smOut_length (w dst oOut : Nat) : (smOut w dst oOut).length = 379 := by
  simp [smOut]

theorem sp_smOut {N w dst oOut : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hd : dst ≤ N)
    (ho : oOut + 379 ≤ N) : SmallP N (smOut w dst oOut) := by
  have hL1 : ∀ oL, oL + 38 ≤ N → SmallP N (copyLoop oL) := fun oL hoL => by
    smallP_auto [Computational.Proofs.WordRAM.Compile.Templates.BitCopy.bodyCode,
      Computational.Proofs.WordRAM.Compile.Templates.BitCopy.stepCode]
  have hL2 : ∀ oL, oL + 44 ≤ N → SmallP N (deconvLoop oL) := fun oL hoL => by smallP_auto
  smallP_auto [hL1, hL2]

theorem wideSum_smOut {N w dst oOut : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hd : dst ≤ N)
    (ho : oOut + 379 ≤ N) : wideSum N (smOut w dst oOut) = 0 :=
  wideSum_of_smallP hN (sp_smOut hN hwN hd ho)

/-! ## 3. Deterministic execution proofs -/

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private theorem blk_r {a b : List (RAMInstr numRegs)} {o : Nat} (k : Nat)
    (h : BlockAt p o (a ++ b)) (hk : a.length = k) : BlockAt p (o + k) b :=
  hk ▸ h.right

private theorem blk_at {b : List (RAMInstr numRegs)} {o1 o2 : Nat}
    (h : BlockAt p o1 b) (ho : o1 = o2) : BlockAt p o2 b :=
  ho ▸ h

/-- Fixed constructor and scalar cells in `mem[base .. base + 19]` (`base = hp + 128`). -/
@[expose] def FixedCells (base : Nat) (ver : BitVec 8) (ctr prev : BitVec 32)
    (mem : Nat → Nat) : Prop :=
  mem base = base + 1 ∧
  mem (base + 1) = base + 3 ∧ mem (base + 2) = base + 9 ∧
  mem (base + 3) = base + 14 ∧ mem (base + 4) = base + 5 ∧
  mem (base + 5) = base + 20 ∧ mem (base + 6) = base + 7 ∧
  mem (base + 7) = base + 16 ∧ mem (base + 8) = base + 18 ∧
  mem (base + 10) = base + 11 ∧
  mem (base + 14) = 8 ∧ mem (base + 15) = ver.toNat ∧
  mem (base + 16) = 32 ∧ mem (base + 17) = ctr.toNat ∧
  mem (base + 18) = 32 ∧ mem (base + 19) = prev.toNat

private theorem fixedCells_congr {base : Nat} {ver : BitVec 8} {ctr prev : BitVec 32}
    {m1 m2 : Nat → Nat} (h : FixedCells base ver ctr prev m1)
    (heq : ∀ j, j ≤ 19 → j ≠ 9 → j ≠ 11 → j ≠ 12 → j ≠ 13 → m2 (base + j) = m1 (base + j)) :
    FixedCells base ver ctr prev m2 := by
  have q (j : Nat) (h0 : j ≤ 19 := by decide) (h1 : j ≠ 9 := by decide) (h2 : j ≠ 11 := by decide)
      (h3 : j ≠ 12 := by decide) (h4 : j ≠ 13 := by decide) : m2 (base + j) = m1 (base + j) :=
    heq j h0 h1 h2 h3 h4
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e10, e14, e15, e16, e17, e18, e19⟩ := h
  have h0 : m2 base = m1 base := by simpa using q 0
  exact ⟨h0.trans e0, (q 1).trans e1, (q 2).trans e2, (q 3).trans e3,
    (q 4).trans e4, (q 5).trans e5, (q 6).trans e6, (q 7).trans e7, (q 8).trans e8,
    (q 10).trans e10, (q 14).trans e14, (q 15).trans e15, (q 16).trans e16, (q 17).trans e17,
    (q 18).trans e18, (q 19).trans e19⟩

/-- Register state `< 11` preserved across `deconvLoop`. -/
@[expose] def smPkRs (w fp hp1 base a : Nat) (i : Fin numRegs) : Nat :=
  if i = regHp then hp1 else if i = regFp then fp
  else if i = xW then w else if i = xMask then 2 ^ w - 1 else if i = xD then base + 21
  else if i = xA then a else if i = xE then 256 else if i = xB then 511
  else if i = xF then base else 0

/-- `deconvLoop` invariant starting at bit offset `9 * s0` (`s0 = rkPos + 1`), with `k` of `32`
bytes remaining. -/
@[expose] def SmPkInv (w a d s0 : Nat) (rest : List (BitVec 8)) (m_init : Nat → Nat)
    (rs : Fin numRegs → Nat) (q0 k : Nat) (c : RAMCfg numRegs) : Prop :=
  k ≤ 32 ∧ c.queries = q0 ∧
  c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xA = a ∧
  c.data.regs xD = d ∧ c.data.regs xE = 256 ∧ c.data.regs xB = 511 ∧
  c.data.regs xS = 9 * s0 + 9 * (32 - k) ∧ c.data.regs xP = 8 * (32 - k) ∧
  (∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xP → c.data.regs i = rs i) ∧
  (∀ y, y < d → c.data.mem y = m_init y) ∧
  (∀ t, t < 8 * (32 - k) → sb w c.data.mem d t = dB rest t) ∧
  c.data.mem (d + 8 * (32 - k) / w) < 2 ^ (8 * (32 - k) % w)

/-- Persistent register and below-`base` memory invariant across slice allocations. -/
@[expose] def SmSliceSt (w fp hp hpCur : Nat) (q0 : Nat) (m_entry : Nat → Nat)
    (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧
  c.data.regs regFp = fp ∧
  c.data.regs regHp = hpCur ∧
  c.data.regs xW = w ∧
  c.data.regs xMask = 2 ^ w - 1 ∧
  c.data.regs xB = 511 ∧
  c.data.regs xF = hp + 128 ∧
  (∀ addr, addr < hp + 128 → c.data.mem addr = m_entry addr)

theorem smSliceSt_goto {w fp hp hpCur q0 : Nat} {m_entry : Nat → Nat}
    (c : RAMCfg numRegs) (pc' : Nat) (h : SmSliceSt w fp hp hpCur q0 m_entry c) :
    SmSliceSt w fp hp hpCur q0 m_entry (goto c pc') :=
  h

private theorem self_eq_add_r (a b : Nat) : (a = a + b) ↔ b = 0 := by omega
private theorem add_eq_self_l (a b : Nat) : (a + b = a) ↔ b = 0 := by omega

set_option linter.unusedSimpArgs false in
theorem smInitScalars_det (o : Nat) (hb : BlockAt p o (smInitScalars w))
    (fp hp q0 : Nat) (ver : BitVec 8) (ctr prev : BitVec 32) (m_entry : Nat → Nat)
    (hw : 16 ≤ w) (hfh : Fits w (hp + 148))
    (h101 : m_entry (hp + 101) = ver.toNat)
    (h103 : m_entry (hp + 103) = ctr.toNat)
    (h105 : m_entry (hp + 105) = prev.toNat) :
    let base := hp + 128
    DetB (spec := spec) w M p o 40
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem = m_entry)
      (execs (smInitScalars w))
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp ∧
        c'.data.regs xW = w ∧ c'.data.regs xMask = 2 ^ w - 1 ∧
        c'.data.regs xE = 256 ∧ c'.data.regs xB = 511 ∧ c'.data.regs xF = base ∧
        c'.data.regs u5 = 1 ∧ c'.data.regs u4 = base + 19 ∧
        (∀ z, z < base → c'.data.mem z = m_entry z) ∧
        c'.data.mem (base + 14) = 8 ∧ c'.data.mem (base + 15) = ver.toNat ∧
        c'.data.mem (base + 16) = 32 ∧ c'.data.mem (base + 17) = ctr.toNat ∧
        c'.data.mem (base + 18) = 32 ∧ c'.data.mem (base + 19) = prev.toNat)
      40 := by
  intro base
  have hw1 : 1 ≤ w := by omega
  have hw_sub : w - 1 < w := by omega
  have hwfit : Fits w w := Nat.lt_two_pow_self
  have ha1 : hp + 100 + 1 = hp + 101 := by omega
  have ha3 : hp + 101 + 2 = hp + 103 := by omega
  have ha5 : hp + 103 + 2 = hp + 105 := by omega
  have hb15 : base + 14 + 1 = base + 15 := by omega
  have hb16 : base + 15 + 1 = base + 16 := by omega
  have hb17 : base + 16 + 1 = base + 17 := by omega
  have hb18 : base + 17 + 1 = base + 18 := by omega
  have hb19 : base + 18 + 1 = base + 19 := by omega
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (smInitScalars w) o hb).mono'
    (fun c ⟨_, _, hhp, hm⟩ => by
      det_simp [smInitScalars, hhp, hm, ha1, ha3, ha5, hb15, hb16, hb17, hb18]
      and_intros <;> first
        | exact hwfit
        | exact fits_mono hwfit (Nat.sub_le _ _)
        | exact shift_one_lt hw_sub
        | exact fits_mono (shift_one_lt hw_sub) (Nat.sub_le _ _)
        | exact shift_mask_full_lt hw1
        | (apply fits_two_pow_le hw; omega)
        | (apply fits_mono hfh; (try dsimp only [base]); omega))
    (fun c _ ⟨hq, hfp, hhp, hm⟩ _ => by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals det_simp [smInitScalars, Nat.add_assoc, Nat.add_left_cancel_iff,
        self_eq_add_r, add_eq_self_l, hq, hfp, hhp, hm, ha1, ha3, ha5, hb15, hb16, hb17, hb18, hb19, h101, h103, h105]
      · exact shift_mask_full hw1
      · dsimp only [base]
      · dsimp only [base]
      · intro z hz; simp (discharger := dsimp only [base] at *; omega) only [ite_eq_right]
      all_goals ((try dsimp only [base]); simp (discharger := omega) only [ite_eq_left, ite_eq_right]; try omega))
    le_rfl

set_option linter.unusedSimpArgs false in
theorem smInitPairs_det (o : Nat) (hb : BlockAt p o smInitPairs)
    (fp hp q0 : Nat) (ver : BitVec 8) (ctr prev : BitVec 32) (m_entry : Nat → Nat)
    (hw : 16 ≤ w) (hfh : Fits w (hp + 149)) :
    let base := hp + 128
    DetB (spec := spec) w M p o 36
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧
        c.data.regs xE = 256 ∧ c.data.regs xB = 511 ∧ c.data.regs xF = base ∧
        c.data.regs u5 = 1 ∧ c.data.regs u4 = base + 19 ∧
        (∀ z, z < base → c.data.mem z = m_entry z) ∧
        c.data.mem (base + 14) = 8 ∧ c.data.mem (base + 15) = ver.toNat ∧
        c.data.mem (base + 16) = 32 ∧ c.data.mem (base + 17) = ctr.toNat ∧
        c.data.mem (base + 18) = 32 ∧ c.data.mem (base + 19) = prev.toNat)
      (execs smInitPairs)
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp ∧
        c'.data.regs xW = w ∧ c'.data.regs xMask = 2 ^ w - 1 ∧
        c'.data.regs xE = 256 ∧ c'.data.regs xB = 511 ∧ c'.data.regs xF = base ∧
        c'.data.regs u5 = 1 ∧ c'.data.regs u3 = base + 20 ∧
        (∀ z, z < base → c'.data.mem z = m_entry z) ∧
        FixedCells base ver ctr prev c'.data.mem)
      36 := by
  intro base
  have hb2 : base + 1 + 1 = base + 2 := by omega
  have hb3 : base + 2 + 1 = base + 3 := by omega
  have hb4 : base + 3 + 1 = base + 4 := by omega
  have hb5 : base + 4 + 1 = base + 5 := by omega
  have hb6 : base + 5 + 1 = base + 6 := by omega
  have hb7 : base + 6 + 1 = base + 7 := by omega
  have hb8 : base + 7 + 1 = base + 8 := by omega
  have hb11 : base + 10 + 1 = base + 11 := by omega
  have hb16 : base + 19 - 3 = base + 16 := by omega
  have hb18 : base + 19 - 1 = base + 18 := by omega
  have hb20 : base + 19 + 1 = base + 20 := by omega
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) smInitPairs o hb).mono'
    (fun c ⟨_, _, _, _, _, _, _, hxF, hu5, hu4, _⟩ => by
      det_simp [smInitPairs, hxF, hu5, hu4, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb11, hb16, hb18, hb20]
      and_intros <;> (first | (apply fits_two_pow_le hw; omega) | (apply fits_mono hfh; (try dsimp only [base]); omega)))
    (fun c _ ⟨hq, hfp, hhp, hW, hM, hE, hB, hxF, hu5, hu4, hlow, hm14, hm15, hm16, hm17, hm18, hm19⟩ _ => by
      have hr := execs_avoidRegs [regFp, regHp, xW, xMask, xE, xB, xF, u5] smInitPairs c (by rfl)
      refine ⟨(execs_queries _ _).trans hq, (hr regFp (by decide)).trans hfp, (hr regHp (by decide)).trans hhp,
        (hr xW (by decide)).trans hW, (hr xMask (by decide)).trans hM, (hr xE (by decide)).trans hE,
        (hr xB (by decide)).trans hB, (hr xF (by decide)).trans hxF, (hr u5 (by decide)).trans hu5, ?_, ?_,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      all_goals det_simp [smInitPairs, Nat.add_assoc, Nat.add_left_cancel_iff, self_eq_add_r, add_eq_self_l,
        hxF, hu5, hu4, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb11, hb16, hb18, hb20,
        hm14, hm15, hm16, hm17, hm18, hm19]
      intro z hz; simp (discharger := dsimp only [base] at *; omega) only [ite_eq_right]; exact hlow z hz)
    le_rfl

set_option linter.unusedSimpArgs false in
theorem smPkSetup_det (o : Nat) (hb : BlockAt p o smPkSetup)
    (fp hp x rkPos q0 : Nat) (rest : List (BitVec 8))
    (ver : BitVec 8) (ctr prev : BitVec 32) (m_entry m_in : Nat → Nat)
    (hw : 16 ≤ w) (hfh : Fits w (hp + 150 + 255 / w))
    (hfRk : Fits w (9 * (rkPos + 1)))
    (h109 : m_entry (hp + 109) = rkPos)
    (h126 : m_entry (hp + 126) = x + 1) :
    let base := hp + 128
    let hp1 := base + 22 + 255 / w
    let m_pk0 := Function.update (Function.update m_in (base + 20) 256) (base + 21) 0
    DetB (spec := spec) w M p o 21
      (fun c => (c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧
        c.data.regs xE = 256 ∧ c.data.regs xB = 511 ∧ c.data.regs xF = base ∧
        c.data.regs u5 = 1 ∧ c.data.regs u3 = base + 20 ∧
        (∀ z, z < base → c.data.mem z = m_entry z) ∧
        FixedCells base ver ctr prev c.data.mem) ∧ c.data.mem = m_in)
      (execs smPkSetup)
      (fun _ c' => SmPkInv w (x + 1) (base + 21) (rkPos + 1) rest m_pk0
        (smPkRs w fp hp1 base (x + 1)) q0 32 c' ∧
        (∀ z, z < base → m_pk0 z = m_entry z) ∧
        FixedCells base ver ctr prev m_pk0 ∧
        m_pk0 (base + 20) = 256)
      21 := by
  intro base hp1 m_pk0
  have hz255 : 0 ≤ 255 / w := Nat.zero_le _
  have hd255 : 255 / w ≤ 255 := Nat.div_le_self _ _
  have ha109 : 100 + 9 + hp = hp + 109 := by omega
  have ha124 : hp + 109 + 15 = hp + 124 := by omega
  have ha126 : hp + 124 + 2 = hp + 126 := by omega
  have hb21 : base + 20 + 1 = base + 21 := by omega
  have hhp1_eq : base + 21 + (255 / w + 1) = hp1 := by dsimp only [hp1]; omega
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) smPkSetup o hb).mono'
    (fun c ⟨⟨_, _, hhp, hW, _, hE, _, _, hu5, hu3, hlow, _⟩, _⟩ => by
      have hm109 : c.data.mem (hp + 109) = rkPos := (hlow _ (by dsimp only [base]; omega)).trans h109
      det_simp [smPkSetup, hhp, hW, hE, hu5, hu3, hb21, ha109, ha124, ha126, hhp1_eq,
        show (256 - 1) / w = 255 / w from rfl,
        show hp + 109 ≠ base + 21 by dsimp only [base]; omega,
        show hp + 109 ≠ base + 20 by dsimp only [base]; omega, hm109]
      dsimp only [base, hp1] at *
      and_intros <;> (first | (apply fits_two_pow_le hw; omega) | (apply fits_mono hfRk; omega) | (apply fits_mono hfh; omega)))
    (fun c _ ⟨⟨hq, hfp, hhp, hW, hM, hE, hB, hxF, hu5, hu3, hlow, hfc⟩, hm⟩ _ => by
      have hm109 : m_in (hp + 109) = rkPos := (hm ▸ hlow _ (by dsimp only [base]; omega)).trans h109
      have hm126 : m_in (hp + 126) = x + 1 := (hm ▸ hlow _ (by dsimp only [base]; omega)).trans h126
      have hr := execs_avoidRegs [regFp, xW, xMask, xE, xB, xF] smPkSetup c (by rfl)
      have hrHp : (execs smPkSetup c).data.regs regHp = hp1 := by det_simp [smPkSetup, hW, hE, hu5, hu3, hb21, hhp1_eq]
      have hrA : (execs smPkSetup c).data.regs xA = x + 1 := by
        det_simp [smPkSetup, hhp, hm, hu5, hu3, hb21, ha109, ha124, ha126,
          show hp + 126 ≠ base + 21 by dsimp only [base]; omega, show hp + 126 ≠ base + 20 by dsimp only [base]; omega, hm126]
      have hrD : (execs smPkSetup c).data.regs xD = base + 21 := by det_simp [smPkSetup, hu5, hu3, hb21]
      refine ⟨⟨le_rfl, (execs_queries _ _).trans hq, (hr xW (by decide)).trans hW, (hr xMask (by decide)).trans hM,
          hrA, hrD, (hr xE (by decide)).trans hE, (hr xB (by decide)).trans hB, ?_, ?_, ?_, ?_, fun _ ht => by simp at ht, ?_⟩,
        fun z hz => by dsimp only [m_pk0]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), ← hm]; exact hlow z hz,
        fixedCells_congr (hm ▸ hfc) (fun j hj _ _ _ _ => by dsimp only [m_pk0]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]),
        by dsimp only [m_pk0]; rw [Function.update_of_ne (by omega), Function.update_self]⟩
      · det_simp [smPkSetup, hhp, hm, hu5, hu3, hb21, ha109,
          show hp + 109 ≠ base + 21 by dsimp only [base]; omega, show hp + 109 ≠ base + 20 by dsimp only [base]; omega, hm109]; omega
      · det_simp [smPkSetup, Nat.sub_self, Nat.mul_zero]
      · rintro ⟨k, hk⟩ hi h1 h2; simp only at hi; interval_cases k
        all_goals first
          | exact absurd rfl h1
          | exact absurd rfl h2
          | simpa [smPkRs, regHp, regFp, xW, xMask, xD, xA, xE, xB, xF] using hrHp
          | simpa [smPkRs, regHp, regFp, xW, xMask, xD, xA, xE, xB, xF] using (hr regFp (by decide)).trans hfp
          | simpa [smPkRs, regHp, regFp, xW, xMask, xD, xA, xE, xB, xF] using (hr xW (by decide)).trans hW
          | simpa [smPkRs, regHp, regFp, xW, xMask, xD, xA, xE, xB, xF] using (hr xMask (by decide)).trans hM
          | simpa [smPkRs, regHp, regFp, xW, xMask, xD, xA, xE, xB, xF] using hrD
          | simpa [smPkRs, regHp, regFp, xW, xMask, xD, xA, xE, xB, xF] using hrA
          | simpa [smPkRs, regHp, regFp, xW, xMask, xD, xA, xE, xB, xF] using (hr xE (by decide)).trans hE
          | simpa [smPkRs, regHp, regFp, xW, xMask, xD, xA, xE, xB, xF] using (hr xB (by decide)).trans hB
          | simpa [smPkRs, regHp, regFp, xW, xMask, xD, xA, xE, xB, xF] using (hr xF (by decide)).trans hxF
      · intro y _; det_simp [smPkSetup, m_pk0, hm, hE, hu5, hu3, hb21]
      · det_simp [smPkSetup, hu5, hu3, hb21, Nat.sub_self, Nat.mul_zero, Nat.zero_div, Nat.zero_mod, Nat.add_zero])
    le_rfl

theorem smPkDbody_det (oB : Nat) (hb : BlockAt p oB dbodyCode) (a d s0 : Nat)
    (rest : List (BitVec 8)) (m_init : Nat → Nat) (rs : Fin numRegs → Nat) (q0 k : Nat)
    (hw : 16 ≤ w) (hfS0 : Fits w (9 * s0 + 288))
    (hfa : Fits w (a + (9 * s0 + 288) / w + 1)) (hfd : Fits w (d + 256 / w + 1))
    (hsrc : ∀ t, t < 9 * s0 + 288 → a + t / w < d)
    (hfr : ∀ j, j < 32 → sb w m_init a (9 * s0 + 9 * j) = true)
    (hdat : ∀ j t, j < 32 → t < 8 → sb w m_init a (9 * s0 + 9 * j + 1 + t) = dB rest (8 * j + t)) :
    DetB (spec := spec) w M p oB 42 (SmPkInv w a d s0 rest m_init rs q0 (k + 1)) dbodyG
      (fun _ c' => SmPkInv w a d s0 rest m_init rs q0 k c') 42 := by
  have hw0 : 0 < w := by omega
  have hfP0 : Fits w 256 := fits_two_pow_le hw (by norm_num)
  have hbR : BlockAt p oB rdCode := hb.left.left.left
  have hbF : BlockAt p (oB + 19) dfixCode := by simpa using hb.left.left.right
  have hbW : BlockAt p (oB + 19 + 7) wrCode := by simpa using hb.left.right
  have hbS : BlockAt p (oB + 19 + 7 + 14) dstepCode := by simpa [dbodyCode] using hb.right
  refine det_paramG _ (fun c => c.data.mem)
    (fun m c => SmPkInv w a d s0 rest m_init rs q0 (k + 1) c ∧ c.data.mem = m)
    _ _ (fun c hc => ⟨hc, rfl⟩) (fun m => ?_)
  by_cases hk : k + 1 ≤ 32
  swap
  · exact (det_vac (spec := spec) (w := w) (M := M) (p := p) oB 42 42 dbodyG
      (fun _ _ => True)).mono' (fun c hc => hk hc.1.1) (fun _ _ hc _ => (hk hc.1.1).elim) le_rfl
  let j := 32 - (k + 1)
  have hj1 : 32 - k = j + 1 := by omega
  let S := 9 * s0 + 9 * j
  let P := 8 * j
  let g := rdVal w (m (a + S / w)) (m (a + S / w + 1)) (S % w) 9
  have hfS : Fits w S := fits_mono hfS0 (by dsimp only [S]; omega)
  have hfa' : Fits w (a + S / w + 1) := fits_mono hfa
    (by have := Nat.div_le_div_right (c := w) (show S ≤ 9 * s0 + 288 by dsimp only [S]; omega); omega)
  have hfP : Fits w P := fits_mono hfP0 (by omega)
  have hfd' : Fits w (d + P / w + 1) := fits_mono hfd
    (by have := Nat.div_le_div_right (c := w) (show P ≤ 256 by omega); omega)
  have hg9 : g < 2 ^ 9 := rdVal_lt _ _ _ 9 (by omega)
  let g' := (g >>> 1) * (g &&& 1)
  have hg' : g' < 2 ^ 8 := by
    have hsh : g >>> 1 < 2 ^ 8 := by rw [Nat.shiftRight_eq_div_pow]; omega
    exact lt_of_le_of_lt (le_trans (Nat.mul_le_mul_left _ Nat.and_le_right) (Nat.mul_one _).le) hsh
  have hR := (rd_det (spec := spec) (M := M) oB hbR a S hw hfa' hfS).mono'
    (Pre' := fun c => SmPkInv w a d s0 rest m_init rs q0 (k + 1) c ∧ c.data.mem = m)
    (Q' := fun c c' => (c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u3 = rdVal w (c.data.mem (a + S / w)) (c.data.mem (a + S / w + 1)) (S % w) 9) ∧
      SmPkInv w a d s0 rest m_init rs q0 (k + 1) c ∧ c.data.mem = m)
    (fun _ hc => ⟨hc.1.2.2.1, hc.1.2.2.2.1, hc.1.2.2.2.2.1, hc.1.2.2.2.2.2.2.2.2.1, hc.1.2.2.2.2.2.2.2.1⟩)
    (fun _ _ hc hq => ⟨hq, hc⟩) le_rfl
  have hRF := det_seq hR (dfix_det (spec := spec) (M := M) (p := p) (oB + 19) hbF g S hw hg9 (fits_mono hfS0 (by dsimp only [S]; omega)))
    (fun _ _ _ ⟨⟨_, _, hkeep, hu3⟩, hI, hm⟩ => ⟨by rw [hu3, hm], by rw [hkeep xS (by decide), hI.2.2.2.2.2.2.2.2.1]⟩)
  have hRFW := det_seq hRF (wr_det (spec := spec) (M := M) (oB + 19 + 7) hbW d P g' hw (lt_trans hg' (by norm_num)) hfd' hfP)
    (fun _ _ _ ⟨⟨⟨_, hm1, hk1, _⟩, hI, _⟩, ⟨_, hm2, _, hu3, hk2⟩⟩ =>
      ⟨by rw [hk2 xW (by decide) (by decide), hk1 xW (by decide)]; exact hI.2.2.1,
       by rw [hk2 xD (by decide) (by decide), hk1 xD (by decide)]; exact hI.2.2.2.2.2.1,
       by rw [hk2 xP (by decide) (by decide), hk1 xP (by decide)]; exact hI.2.2.2.2.2.2.2.2.2.1,
       hu3, by rw [hm2, hm1]; exact hI.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
  have hAll := det_seq hRFW (dstep_det (spec := spec) (M := M) (oB + 19 + 7 + 14) hbS P hw (fits_mono hfP0 (by dsimp only [P]; omega)))
    (fun _ _ _ ⟨⟨⟨⟨_, _, hk1, _⟩, hI, _⟩, ⟨_, _, _, _, hk2⟩⟩, ⟨_, _, hk3⟩⟩ => by
      rw [hk3 xP (by decide), hk2 xP (by decide) (by decide), hk1 xP (by decide)]; exact hI.2.2.2.2.2.2.2.2.2.1)
  refine hAll.mono' (fun _ h => h) (fun c _ _ ⟨⟨⟨⟨⟨hq1, hm1, hk1, _⟩, hI, hm⟩, ⟨hq2, hm2, hS2, _, hk2⟩⟩, ⟨hq3, hm3, hk3⟩⟩, ⟨hq4, hm4, hP4, hk4⟩⟩ _ => ?_) le_rfl
  obtain ⟨_, hq0, hW', hM', hA', hD', hE', hB', _, _, hrs, hlow, hcopy, hinv⟩ := hI
  set c3 := execs wrCode (execs dfixCode (execs rdCode c))
  have hregs : ∀ i : Fin numRegs, i.val < 11 → i ≠ xP → i ≠ xS → (execs dstepCode c3).data.regs i = c.data.regs i :=
    fun i hi h1 h2 => (hk4 i hi h1).trans ((hk3 i hi).trans ((hk2 i hi h2).trans (hk1 i hi)))
  have hmemB : (execs dstepCode c3).data.mem = memW w m d P g' := by rw [hm4, hm3, hm2, hm1, hm]
  have hlow' : ∀ y, y < d → m y = m_init y := fun y hy => hm ▸ hlow y hy
  have hinv' : m (d + P / w) < 2 ^ (P % w) := hm ▸ hinv
  have hzP := Nat.zero_le (P / w)
  have hbit : ∀ t, t < 9 → g.testBit t = sb w m_init a (S + t) := fun t ht => by
    show (rdVal w (m (a + S / w)) (m (a + S / w + 1)) (S % w) 9).testBit t = _
    rw [rdVal_sb hw0 m a S 9 t (by omega) ht]; unfold sb; rw [hlow' _ (hsrc _ (by dsimp only [S]; omega))]
  have hfix : g &&& 1 = 1 := by
    rw [and_one_of_testBit]; have h0 := hbit 0 (by omega)
    rw [show S + 0 = 9 * s0 + 9 * j by dsimp only [S]; omega, hfr j (by omega)] at h0; simp [h0]
  refine ⟨by omega, hq4.trans (hq3.trans (hq2.trans (hq1.trans hq0))),
    (hregs xW (by decide) (by decide) (by decide)).trans hW',
    (hregs xMask (by decide) (by decide) (by decide)).trans hM',
    (hregs xA (by decide) (by decide) (by decide)).trans hA',
    (hregs xD (by decide) (by decide) (by decide)).trans hD',
    (hregs xE (by decide) (by decide) (by decide)).trans hE',
    (hregs xB (by decide) (by decide) (by decide)).trans hB',
    by show (execs dstepCode c3).data.regs xS = _; rw [hk4 xS (by decide) (by decide), hk3 xS (by decide), hS2, hfix, hj1]; dsimp only [S]; omega,
    by show (execs dstepCode c3).data.regs xP = _; rw [hP4]; omega,
    fun i hi h1 h2 => (hregs i hi h2 h1).trans (hrs i hi h1 h2),
    fun y hy => by rw [hmemB, memW_other (w := w) m d P g' y (by omega) (by omega)]; exact hlow' y hy,
    fun t ht => by
      rw [hj1] at ht; rw [hmemB]; by_cases htt : t < P
      · rw [sb_memW_lt hw0 _ _ _ _ _ htt, ← hm]; exact hcopy t (by omega)
      · obtain ⟨t', rfl⟩ : ∃ t', t = P + t' := ⟨t - P, by omega⟩
        rw [sb_memW_field hw0 _ _ _ _ _ (by omega) hinv']
        show ((g >>> 1) * (g &&& 1)).testBit t' = _
        rw [hfix, Nat.mul_one, Nat.testBit_shiftRight, hbit (1 + t') (by omega),
          show S + (1 + t') = 9 * s0 + 9 * j + 1 + t' by dsimp only [S]; omega, hdat j t' (by omega) (by omega)],
    by rw [hmemB, show 8 * (32 - k) = P + 8 by omega]; exact memW_inv hw0 m d P g' 8 (by omega) hg' hinv'⟩

theorem smPkLoop_det (oL : Nat) (hb : BlockAt p oL (deconvLoop oL)) (a d s0 : Nat)
    (rest : List (BitVec 8)) (m_init : Nat → Nat) (rs : Fin numRegs → Nat) (q0 : Nat)
    (hw : 16 ≤ w) (hfS0 : Fits w (9 * s0 + 288))
    (hfa : Fits w (a + (9 * s0 + 288) / w + 1)) (hfd : Fits w (d + 256 / w + 1))
    (hsrc : ∀ t, t < 9 * s0 + 288 → a + t / w < d)
    (hfr : ∀ j, j < 32 → sb w m_init a (9 * s0 + 9 * j) = true)
    (hdat : ∀ j t, j < 32 → t < 8 → sb w m_init a (9 * s0 + 9 * j + 1 + t) = dB rest (8 * j + t)) :
    ∃ g, DetB (spec := spec) w M p oL 44 (SmPkInv w a d s0 rest m_init rs q0 32) g
      (fun _ c' => SmPkInv w a d s0 rest m_init rs q0 0 c') (32 * 44 + 1) := by
  have hb' : BlockAt p oL ([RAMInstr.branch (.eq xP xE) (oL + 42 + 2)] ++ (dbodyCode ++ [.jump oL])) := hb
  refine ⟨_, det_loop (spec := spec) (w := w) (M := M) (p := p) (.eq xP xE)
    (SmPkInv w a d s0 rest m_init rs q0) (gB := dbodyG) hb'.left.singleton
    (by simpa [dbodyCode] using hb'.right.right.singleton)
    (fun _ _ _ h => h)
    (fun _ _ h => by simp [condHolds, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1])
    (fun _ _ _ h => by simp [condHolds, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1]; omega)
    (fun k => smPkDbody_det (oL + 1) hb'.right.left a d s0 rest m_init rs q0 k hw hfS0 hfa hfd hsrc hfr hdat) 32⟩

private def smSliceRegs : List (Fin numRegs) := [regFp, regHp, xW, xMask, xB, xF]

private theorem smSliceSt_avoid {fp hp hpCur q0 : Nat} {m_entry : Nat → Nat}
    {code : List (RAMInstr numRegs)} {c : RAMCfg numRegs}
    (h : SmSliceSt w fp hp hpCur q0 m_entry c)
    (hav : AutoTemplatesCore.AvoidRegs smSliceRegs code = true)
    (hlow' : ∀ addr, addr < hp + 128 → (execs code c).data.mem addr = m_entry addr) :
    SmSliceSt w fp hp hpCur q0 m_entry (execs code c) := by
  have hr := execs_avoidRegs smSliceRegs code c hav
  obtain ⟨hq, hfp, hhp, hW, hM, hB, hxF, _⟩ := h
  exact ⟨(execs_queries _ _).trans hq, (hr regFp (by decide)).trans hfp, (hr regHp (by decide)).trans hhp,
    (hr xW (by decide)).trans hW, (hr xMask (by decide)).trans hM, (hr xB (by decide)).trans hB,
    (hr xF (by decide)).trans hxF, hlow'⟩

set_option linter.unusedSimpArgs false in
theorem smSlicePre_det (offPos offLen ptrOff oA : Nat)
    (hb : BlockAt p oA (smSlicePre offPos offLen ptrOff))
    (fp hp hpCur x pos len q0 : Nat) (m_entry m_in : Nat → Nat)
    (hw : 16 ≤ w) (hoffP : offPos ≤ 13) (hoffL : offLen ≤ 13) (hptr : ptrOff ≤ 13)
    (hhpCur : hp + 149 ≤ hpCur)
    (h126 : m_entry (hp + 126) = x + 1)
    (hPos : m_entry (hp + 112 + offPos) = pos)
    (hLen : m_entry (hp + 112 + offLen) = len)
    (hfh : Fits w (hpCur + 2))
    (hfSlice : Fits w (9 * pos + 9 * len + 1)) :
    let m_mid := Function.update m_in ((hp + 128) + ptrOff) hpCur
    DetB (spec := spec) w M p oA 25
      (fun c => SmSliceSt w fp hp hpCur q0 m_entry c ∧ c.data.mem = m_in)
      (execs (smSlicePre offPos offLen ptrOff))
      (fun _ c' =>
        SegSt w fp hpCur (9 * len + 1) m_mid q0 (fun _ => false) 0 c' ∧
        c'.data.regs xA = x + 1 ∧ c'.data.regs xS = 9 * pos ∧
        c'.data.regs xE = 9 * pos + 9 * len ∧ c'.data.regs xF = hp + 128)
      25 := by
  intro m_mid
  have h112 : hp + 128 - 15 - 1 = hp + 112 := by omega
  have ha126 : hp + 112 + 14 = hp + 126 := by omega
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (smSlicePre offPos offLen ptrOff) oA hb).mono'
    (fun c ⟨⟨_, _, hhp, _, _, _, hxF, hlow⟩, hm⟩ => by
      have hmPos : m_in (hp + 112 + offPos) = pos := (hm ▸ hlow _ (by omega)).trans hPos
      have hmLen : m_in (hp + 112 + offLen) = len := (hm ▸ hlow _ (by omega)).trans hLen
      det_simp [smSlicePre, hhp, hxF, hm, h112, ha126,
        show hp + 112 + offPos ≠ (hp + 128) + ptrOff by omega,
        show hp + 112 + offLen ≠ (hp + 128) + ptrOff by omega, hmPos, hmLen]
      and_intros <;> (first | (apply fits_two_pow_le hw; omega) | (apply fits_mono hfh; omega) | (apply fits_mono hfSlice; omega)))
    (fun c _ ⟨⟨hq, hfp, hhp, hW, hM, hB, hxF, hlow⟩, hm⟩ _ => by
      have hm126 : m_in (hp + 126) = x + 1 := (hm ▸ hlow _ (by omega)).trans h126
      have hmPos : m_in (hp + 112 + offPos) = pos := (hm ▸ hlow _ (by omega)).trans hPos
      have hmLen : m_in (hp + 112 + offLen) = len := (hm ▸ hlow _ (by omega)).trans hLen
      have hr := execs_avoidRegs smSliceRegs (smSlicePre offPos offLen ptrOff) c (by rfl)
      refine ⟨⟨(execs_queries _ _).trans hq, (hr regFp (by decide)).trans hfp, (hr regHp (by decide)).trans hhp,
          (hr xW (by decide)).trans hW, (hr xMask (by decide)).trans hM, (hr xB (by decide)).trans hB,
          ?_, ?_, ?_, ?_, fun _ hi => by omega, ?_⟩, ?_, ?_, ?_, (hr xF (by decide)).trans hxF⟩
      all_goals det_simp [smSlicePre, m_mid, hhp, hxF, hm, h112, ha126,
        show hp + 126 ≠ (hp + 128) + ptrOff by omega, show hp + 112 + offPos ≠ (hp + 128) + ptrOff by omega,
        show hp + 112 + offLen ≠ (hp + 128) + ptrOff by omega, hm126, hmPos, hmLen]
      · intro z hz; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right (by omega)]; omega
      · simp
      · omega
      · omega) le_rfl

set_option linter.unusedSimpArgs false in
theorem smSlicePost_det (oP : Nat) (hb : BlockAt p oP smSlicePost)
    (fp base hpCur Lb q0 : Nat) (hw : 16 ≤ w) (hL : 1 ≤ Lb)
    (hfLb : Fits w Lb) (hfh : Fits w (hpCur + (Lb - 1) / w + 2)) :
    DetB (spec := spec) w M p oP 7
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hpCur ∧
        c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 511 ∧
        c.data.regs xF = base ∧ c.data.mem hpCur = Lb)
      (execs smSlicePost)
      (fun c c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧
        c'.data.regs regHp = hpCur + (Lb - 1) / w + 2 ∧
        c'.data.regs xW = w ∧ c'.data.regs xMask = 2 ^ w - 1 ∧ c'.data.regs xB = 511 ∧
        c'.data.regs xF = base ∧ c'.data.mem = c.data.mem)
      7 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) smSlicePost oP hb).mono'
    (fun _ ⟨_, _, hhp, hW, _, _, _, hmL⟩ => by
      det_simp [smSlicePost, hhp, hW, hmL]
      and_intros <;> first
        | (apply fits_two_pow_le hw; omega)
        | exact fits_mono hfLb (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _))
        | (apply fits_mono hfLb; omega)
        | (apply fits_mono hfh; omega))
    (fun c _ ⟨hq, hfp, hhp, hW, hM, hB, hxF, hmL⟩ _ => by
      obtain ⟨hm, hr⟩ := execs_regOnly [regFp, xW, xMask, xB, xF] smSlicePost c (by rfl)
      exact ⟨(execs_queries _ _).trans hq, (hr regFp (by decide)).trans hfp,
        by det_simp [smSlicePost, hhp, hW, hmL], (hr xW (by decide)).trans hW,
        (hr xMask (by decide)).trans hM, (hr xB (by decide)).trans hB,
        (hr xF (by decide)).trans hxF, hm⟩) le_rfl

theorem smAllocSlice_det (offPos offLen ptrOff oA : Nat)
    (hb : BlockAt p oA (smAllocSlice offPos offLen ptrOff oA))
    (body : List (BitVec 8))
    (hb0 fp hp hpCur x pos len q0 : Nat) (m0 m_entry : Nat → Nat)
    (hw : 16 ≤ w) (hhb : hb0 ≤ hp) (hhpCur : hp + 149 ≤ hpCur)
    (hoffP : offPos ≤ 13) (hoffL : offLen ≤ 13) (hptr : ptrOff ≤ 13)
    (hlow0 : ∀ addr, addr < hp → m_entry addr = m0 addr)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode body))
    (h126 : m_entry (hp + 126) = x + 1)
    (hPos : m_entry (hp + 112 + offPos) = pos)
    (hLen : m_entry (hp + 112 + offLen) = len)
    (hle : pos + len ≤ body.length)
    (hfBody : Fits w (9 * body.length + 1))
    (hfh : Fits w (hpCur + (9 * len) / w + 2)) :
    let hpNext := hpCur + (9 * len) / w + 2
    let slice := (body.drop pos).take len
    ∃ g, DetB (spec := spec) w M p oA 70
      (SmSliceSt w fp hp hpCur q0 m_entry) g
      (fun c c' =>
        SmSliceSt w fp hp hpNext q0 m_entry c' ∧
        c'.data.mem ((hp + 128) + ptrOff) = hpCur ∧
        (∀ z, z < hpCur → z ≠ (hp + 128) + ptrOff → c'.data.mem z = c.data.mem z) ∧
        BlobAt w c'.data.mem hb0 hpNext hpCur (BitCodec.encode slice))
      (38 * len + 33) := by
  intro hpNext slice
  have hw0 : 0 < w := by omega
  have hsl_len : slice.length = len := by dsimp only [slice]; rw [List.length_take, List.length_drop]; omega
  obtain ⟨-, -, hxh⟩ := blob_facts hw0 hBlob
  have hz_src := Nat.zero_le (9 * body.length / w)
  have hz_dst := Nat.zero_le (9 * len / w)
  let Lb := 9 * len + 1
  refine det_param _ (fun c => c.data.mem) (fun m_in c => SmSliceSt w fp hp hpCur q0 m_entry c ∧ c.data.mem = m_in)
    _ (fun _ h => ⟨h, rfl⟩) (fun m_in => ?_)
  by_cases hV : ∀ z, z < hp + 128 → m_in z = m_entry z
  · let m_mid := Function.update m_in ((hp + 128) + ptrOff) hpCur
    have hsrc0 : ∀ i, i < 9 * pos + 9 * len → x + 1 + i / w < hp := fun i hi => by
      have : i / w ≤ 9 * body.length / w := Nat.div_le_div_right (by omega); omega
    have hPre := smSlicePre_det (spec := spec) (M := M) offPos offLen ptrOff oA hb.left fp hp hpCur
      x pos len q0 m_entry m_in hw hoffP hoffL hptr hhpCur h126 hPos hLen
      (fits_mono hfh (by omega)) (fits_mono hfBody (by omega))
    obtain ⟨gL, hLoop⟩ := seg_loop (spec := spec) (M := M) (oA + 25) hb.right.left fp hpCur Lb m_mid q0
      (fun _ => false) 0 (x + 1) (9 * pos) len (hp + 128) hw
      (fits_mono hfBody (by omega))
      (fits_mono hfh (by have : (9 * pos + 9 * len) / w ≤ 9 * body.length / w := Nat.div_le_div_right (by omega); omega))
      (fits_mono hfBody (by omega)) (fits_mono hfh (by rw [Nat.zero_add]; omega))
      (fun i hi => lt_of_lt_of_le (hsrc0 i hi) (by omega))
    have hPost := smSlicePost_det (spec := spec) (M := M) (oA + 25 + 38) hb.right.right fp (hp + 128)
      hpCur Lb q0 hw (by dsimp only [Lb]; omega) (fits_mono hfBody (by dsimp only [Lb]; omega))
      (by dsimp only [Lb]; simpa only [Nat.add_sub_cancel] using hfh)
    have hA2 := det_seq (det_seq hPre hLoop (fun _ _ _ h => h)) hPost
      (fun _ _ _ ⟨_, ⟨hq1, hF1, hH1, hW1, hM1, hB1, _, _, _, hhd1, _, _⟩, hxF1⟩ => ⟨hq1, hF1, hH1, hW1, hM1, hB1, hxF1, hhd1⟩)
    refine ⟨_, hA2.mono' (fun _ h => h) (fun c _ ⟨_, hcm⟩ ⟨⟨_, ⟨_, _, _, _, _, _, _, _, hlow1, hhd1, hbits1, hinv1⟩, _⟩,
      hq2, hF2, hH2, hW2, hM2, hB2, hxF2, hm2⟩ _ => ?_) (by omega)⟩
    have hlow_cur : ∀ z, z < hpCur → ((execs (smSlicePre offPos offLen ptrOff) c |> gL) |> execs smSlicePost).data.mem z = m_mid z :=
      fun z hz => by rw [hm2]; exact hlow1 z hz
    have hLb_enc : (BitCodec.encode slice).length = Lb := by rw [enc_len, hsl_len]
    have hwf : wordsFor w (BitCodec.encode slice).length = (9 * len) / w + 1 := by
      rw [hLb_enc, wordsFor_eq hw0 (by dsimp only [Lb]; omega)]; simp only [Lb, Nat.add_sub_cancel]
    refine ⟨⟨hq2, hF2, by dsimp only [Lb] at hH2; simpa only [Nat.add_sub_cancel] using hH2, hW2, hM2, hB2, hxF2,
        fun z hz => by rw [hlow_cur z (by omega)]; dsimp only [m_mid]; rw [Function.update_of_ne (by omega)]; exact hV z hz⟩,
      by rw [hlow_cur _ (by omega)]; exact Function.update_self ..,
      fun z hz hne => by rw [hcm, hlow_cur z hz]; exact Function.update_of_ne hne ..,
      ⟨by rw [hm2, hhd1, hLb_enc], by omega, by rw [hwf]; dsimp only [hpNext]; omega, ?_⟩⟩
    rw [unpackWords_eq_iff_sb hw0]; intro i hi; rw [hLb_enc] at hi
    rw [hm2, show (BitCodec.encode slice)[i]'(by rw [hLb_enc]; exact hi) = (BitCodec.encode slice).getD i false by
      simp [List.getD, List.getElem?_eq_getElem (by rw [hLb_enc]; exact hi)]]
    by_cases hi9 : i < 9 * len
    · have hb1 := hbits1 i (by omega); beta_reduce at hb1
      rw [hb1, ite_eq_right (Nat.not_lt_zero i), Nat.sub_zero]
      have hsbm : sb w m_mid (x + 1) (9 * pos + i) = sb w m0 (x + 1) (9 * pos + i) := by
        unfold sb; have hlt_hp := hsrc0 (9 * pos + i) (by omega); dsimp only [m_mid]
        rw [Function.update_of_ne (by omega), hV _ (by omega), hlow0 _ hlt_hp]
      rw [hsbm, sb_slice_eq hw0 hBlob (by rw [hsl_len]; exact hle) (by rw [hsl_len]) (by rw [hsl_len]; exact hi9)]
    · obtain rfl : i = 9 * len := by dsimp only [Lb] at hi; omega
      rw [show 9 * len = 9 * slice.length by rw [hsl_len], enc_gD_last slice]; unfold sb
      rw [Nat.zero_add] at hinv1; rw [hsl_len]; exact testBit_false_of_lt_pow hinv1 le_rfl
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) oA 70 _ id (fun _ _ => False)).mono'
      (fun _ ⟨hc, hm⟩ => hV (hm ▸ hc.2.2.2.2.2.2.2)) (fun _ _ _ h => h.elim) le_rfl⟩

set_option linter.unusedSimpArgs false in
private theorem smAddrCheck_det (o : Nat) (hb : BlockAt p o smAddrCheck)
    (fp hp hpCur addrOk q0 : Nat) (m_entry : Nat → Nat) (hw : 16 ≤ w)
    (hhpCur : hp + 149 ≤ hpCur) (hfh : Fits w hpCur) (h123 : m_entry (hp + 123) = addrOk) :
    DetB (spec := spec) w M p o 7 (SmSliceSt w fp hp hpCur q0 m_entry) (execs smAddrCheck)
      (fun c c' => (SmSliceSt w fp hp hpCur q0 m_entry c' ∧
        c'.data.regs u3 = addrOk ∧ c'.data.regs u5 = 1) ∧ c'.data.mem = c.data.mem) 7 :=
  have h123_eq : hp + 128 - 15 - 1 + 11 = hp + 123 := by omega
  (det_straight (spec := spec) (w := w) (M := M) (p := p) smAddrCheck o hb).mono'
    (fun _ ⟨_, _, _, _, _, _, hxF, _⟩ => by
      det_simp [smAddrCheck, hxF, h123_eq]
      and_intros <;> (first | (apply fits_two_pow_le hw; omega) | (apply fits_mono hfh; omega)))
    (fun c _ hc _ => by
      obtain ⟨hm, _⟩ := execs_regOnly smSliceRegs smAddrCheck c (by rfl)
      have hm123 : c.data.mem (hp + 123) = addrOk := (hc.2.2.2.2.2.2.2 _ (by omega)).trans h123
      exact ⟨⟨smSliceSt_avoid hc (by rfl) (by rw [hm]; exact hc.2.2.2.2.2.2.2),
        by det_simp [smAddrCheck, hc.2.2.2.2.2.2.1, h123_eq, hm123], by det_simp [smAddrCheck]⟩, hm⟩) le_rfl

set_option linter.unusedSimpArgs false in
private theorem smAddrNone_det (o : Nat) (hb : BlockAt p o smAddrNone)
    (fp hp hpCur q0 : Nat) (m_entry : Nat → Nat) (hw : 16 ≤ w)
    (hhpCur : hp + 149 ≤ hpCur) (hfh : Fits w hpCur) :
    DetB (spec := spec) w M p o 4 (SmSliceSt w fp hp hpCur q0 m_entry) (execs smAddrNone)
      (fun c c' => SmSliceSt w fp hp hpCur q0 m_entry c' ∧ c'.data.mem ((hp + 128) + 12) = 0 ∧
        (∀ z, z < hpCur → z ≠ (hp + 128) + 12 → c'.data.mem z = c.data.mem z)) 4 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) smAddrNone o hb).mono'
    (fun _ hc => by
      det_simp [smAddrNone, hc.2.2.2.2.2.2.1]
      and_intros <;> (first | (apply fits_two_pow_le hw; omega) | (apply fits_mono hfh; omega)))
    (fun c _ hc _ => ⟨smSliceSt_avoid hc (by rfl) (fun z hz => by
        det_simp [smAddrNone, hc.2.2.2.2.2.2.1]; rw [ite_eq_right (by omega)]; exact hc.2.2.2.2.2.2.2 z hz),
      by det_simp [smAddrNone, hc.2.2.2.2.2.2.1],
      fun z _ hne => by det_simp [smAddrNone, hc.2.2.2.2.2.2.1]; exact ite_eq_right hne⟩) le_rfl

set_option linter.unusedSimpArgs false in
private theorem smAddrLink_det (o : Nat) (hb : BlockAt p o smAddrLink)
    (fp hp hpNext q0 : Nat) (m_entry : Nat → Nat) (hw : 16 ≤ w)
    (hhpNext : hp + 149 ≤ hpNext) (hfh : Fits w hpNext) :
    DetB (spec := spec) w M p o 5 (SmSliceSt w fp hp hpNext q0 m_entry) (execs smAddrLink)
      (fun c c' => SmSliceSt w fp hp hpNext q0 m_entry c' ∧ c'.data.mem ((hp + 128) + 12) = (hp + 128) + 13 ∧
        (∀ z, z ≠ (hp + 128) + 12 → c'.data.mem z = c.data.mem z)) 5 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) smAddrLink o hb).mono'
    (fun _ hc => by
      det_simp [smAddrLink, hc.2.2.2.2.2.2.1]
      and_intros <;> (first | (apply fits_two_pow_le hw; omega) | (apply fits_mono hfh; omega)))
    (fun c _ hc _ => ⟨smSliceSt_avoid hc (by rfl) (fun z hz => by
        det_simp [smAddrLink, hc.2.2.2.2.2.2.1]; rw [ite_eq_right (by omega)]; exact hc.2.2.2.2.2.2.2 z hz),
      by det_simp [smAddrLink, hc.2.2.2.2.2.2.1],
      fun z hne => by det_simp [smAddrLink, hc.2.2.2.2.2.2.1]; exact ite_eq_right hne⟩) le_rfl

set_option linter.unusedSimpArgs false in
private theorem smFinish_det (dst o : Nat) (hb : BlockAt p o (smFinish dst))
    (fp hp hpEnd q0 : Nat) (hdst : fp + dst < hp) (hfh : Fits w hp) :
    DetB (spec := spec) w M p o 3
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hpEnd ∧ c.data.regs xF = hp + 128)
      (execs (smFinish dst))
      (fun c c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hpEnd ∧
        c'.data.mem (fp + dst) = hp + 128 ∧ (∀ z, z ≠ fp + dst → c'.data.mem z = c.data.mem z)) 3 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) (smFinish dst) o hb).mono'
    (fun _ ⟨_, hfp, _, _⟩ => by det_simp [smFinish, hfp]; exact ⟨fits_mono hfh (by omega), fits_mono hfh (by omega)⟩)
    (fun c _ ⟨hq, hfp, hhp, hxF⟩ _ => by
      have hr := execs_avoidRegs [regFp, regHp] (smFinish dst) c (by rfl)
      exact ⟨(execs_queries _ _).trans hq, (hr regFp (by decide)).trans hfp, (hr regHp (by decide)).trans hhp,
        by det_simp [smFinish, hfp, hxF], fun z hne => by det_simp [smFinish, hfp]; exact ite_eq_right hne⟩) le_rfl

set_option linter.unusedSimpArgs false in
private theorem smOutNone_blk_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (dst oN hb0 fp hp q0 : Nat) (m0 : Nat → Nat)
    (hb : BlockAt p oN (smOutNone dst)) (hdst : fp + dst < hp) (hfh : Fits w hp) :
    DetB (spec := spec) w M p oN 4
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        (∀ addr, addr < hp → c.data.mem addr = m0 addr))
      (execs (smOutNone dst))
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp ∧
        (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 (c'.data.regs regHp)
          c'.data.mem (.opt signalParsedT) none (c'.data.mem (fp + dst))) 4 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) (smOutNone dst) oN hb).mono'
    (fun _ ⟨_, hfp, _, _⟩ => by
      det_simp [smOutNone, hfp]; exact ⟨fits_mono hfh (by omega), fits_mono hfh (by omega), fits_mono hfh (by omega)⟩)
    (fun c _ ⟨hq, hfp, hhp, hlow⟩ _ => by
      have hr := execs_avoidRegs [regFp, regHp] (smOutNone dst) c (by rfl)
      exact ⟨(execs_queries _ _).trans hq, (hr regFp (by decide)).trans hfp, (hr regHp (by decide)).trans hhp,
        fun a ha hne => by det_simp [smOutNone, hfp]; rw [ite_eq_right hne]; exact hlow a ha,
        by det_simp [smOutNone, hfp]; rfl⟩) le_rfl

/-- **`rAcc = 0` specification of `smOut`**: writes `none` in `7` steps without advancing `regHp`. -/
theorem smOut_none_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (dst oOut hb0 fp hp q0 : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w)
    (hb : BlockAt p oOut (smOut w dst oOut)) (hdst : fp + dst < hp) (hfh : Fits w hp) :
    ∃ g, DetB (spec := spec) w M p oOut 379
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.regs rAcc = 0 ∧ (∀ addr, addr < hp → c.data.mem addr = m0 addr)) g
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp ∧
        (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 (c'.data.regs regHp)
          c'.data.mem (.opt signalParsedT) none (c'.data.mem (fp + dst))) 7 := by
  have hb0' : BlockAt p oOut ([RAMInstr.const u4 1] ++
      iteCode (.eq rAcc u4) (smOutNone dst) (smOutSome w dst (oOut + 7)) (oOut + 1)) := hb
  have h1 : ∃ g, DetB (spec := spec) w M p oOut 1
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.regs rAcc = 0 ∧ (∀ addr, addr < hp → c.data.mem addr = m0 addr)) g
      (fun _ c1 => c1.queries = q0 ∧ c1.data.regs regFp = fp ∧ c1.data.regs regHp = hp ∧
        c1.data.regs rAcc = 0 ∧ c1.data.regs u4 = 1 ∧ (∀ addr, addr < hp → c1.data.mem addr = m0 addr)) 1 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const u4 1] oOut hb0'.left).mono'
      (fun _ _ => ⟨fits_two_pow_le hw (by norm_num), trivial⟩)
      (fun c _ ⟨hq, hfp, hhp, hrA, hlow⟩ _ => by
        obtain ⟨hm, hr⟩ := execs_regOnly [regFp, regHp, rAcc] [.const u4 1] c (by rfl)
        exact ⟨(execs_queries _ _).trans hq, (hr regFp (by decide)).trans hfp, (hr regHp (by decide)).trans hhp,
          (hr rAcc (by decide)).trans hrA, by det_simp [], by rw [hm]; exact hlow⟩) le_rfl⟩
  exact det_seq_ex (o := oOut) (la := 1) (lb := 378) h1
    (ite_false_ex (.eq rAcc u4) (smOutNone dst) (smOutSome w dst (oOut + 7)) (oOut + 1) hb0'.right
      (fun _ _ h => h) ⟨_, smOutNone_blk_det (spec := spec) (M := M) ℓ Pt dst (oOut + 2) hb0 fp hp q0 m0
        (ite_else_blk hb0'.right) hdst hfh⟩
      (fun _ _ ⟨_, _, _, hrA, hu4, _⟩ => by simp [condHolds, hrA, hu4])
      (fun _ _ ⟨hq, hfp, hhp, _, _, hlow⟩ => ⟨hq, hfp, hhp, hlow⟩)
      (hoE := rfl) (hle := rfl) (hL := by simp only [smOutNone_length, smOutSome_length]) (ht := le_rfl)) (t := 7) le_rfl

private def SmMid (w hb0 hp hpCur : Nat) (ver : BitVec 8) (ctr prev : BitVec 32)
    (pk : PublicKey) (ct pq : List (BitVec 8)) (hp1 hp2 : Nat) (m : Nat → Nat) : Prop :=
  let base := hp + 128
  FixedCells base ver ctr prev m ∧ m (base + 9) = hp1 ∧ m (base + 11) = hp2 ∧
  BlobAt w m hb0 hpCur (base + 20) (BitCodec.encode pk) ∧
  BlobAt w m hb0 hpCur hp1 (BitCodec.encode ct) ∧
  BlobAt w m hb0 hpCur hp2 (BitCodec.encode pq)

private theorem smMid_mono {w hb0 hp hp1 hp2 hpCur hpNext : Nat} {ver : BitVec 8}
    {ctr prev : BitVec 32} {pk : PublicKey} {ct pq : List (BitVec 8)} {m1 m2 : Nat → Nat}
    (hw0 : 0 < w) (hhb : hb0 ≤ hp) (hhp1 : hp + 150 ≤ hp1) (hhp2 : hp1 + 2 ≤ hp2) (hhp3 : hp2 + 2 ≤ hpCur)
    (hge : hpCur ≤ hpNext) (h : SmMid w hb0 hp hpCur ver ctr prev pk ct pq hp1 hp2 m1)
    (hkeep : ∀ z, hb0 ≤ z → z < hpCur → z ≠ hp + 128 + 12 → z ≠ hp + 128 + 13 → m2 z = m1 z) :
    SmMid w hb0 hp hpNext ver ctr prev pk ct pq hp1 hp2 m2 := by
  obtain ⟨hfc, hm9, hm11, hPkB, hCtB, hPqB⟩ := h
  exact ⟨fixedCells_congr hfc (fun j hj _ _ h12 h13 => hkeep (hp + 128 + j) (by omega) (by omega) (by omega) (by omega)),
    (hkeep (hp + 128 + 9) (by omega) (by omega) (by omega) (by omega)).trans hm9,
    (hkeep (hp + 128 + 11) (by omega) (by omega) (by omega) (by omega)).trans hm11,
    blobAt_mono_mem hw0 hPkB hge (fun z hz1 hz2 => hkeep z (by omega) hz2 (by omega) (by omega)),
    blobAt_mono_mem hw0 hCtB hge (fun z hz1 hz2 => hkeep z (by omega) hz2 (by omega) (by omega)),
    blobAt_mono_mem hw0 hPqB hge (fun z hz1 hz2 => hkeep z (by omega) hz2 (by omega) (by omega))⟩

private theorem smPkBlock_det
    (body : List (BitVec 8)) (ver : BitVec 8) (ctr prev : BitVec 32)
    (rkPos : Nat) (hrk : rkPos + 33 ≤ body.length)
    (oS hb0 fp hp x q0 : Nat) (m0 m_entry : Nat → Nat) (hw : 64 ≤ w)
    (hbSc : BlockAt p oS (smInitScalars w)) (hbPr : BlockAt p (oS + 40) smInitPairs)
    (hbPkS : BlockAt p (oS + 76) smPkSetup) (hbPkL : BlockAt p (oS + 97) (deconvLoop (oS + 97)))
    (hhb : hb0 ≤ hp) (hlow0 : ∀ addr, addr < hp → m_entry addr = m0 addr)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode body))
    (hfBody : Fits w (9 * body.length + 1)) (hfh : Fits w (hp + 500))
    (h101 : m_entry (hp + 101) = ver.toNat) (h103 : m_entry (hp + 103) = ctr.toNat)
    (h105 : m_entry (hp + 105) = prev.toNat) (h109 : m_entry (hp + 109) = rkPos)
    (h126 : m_entry (hp + 126) = x + 1) :
    let base := hp + 128
    let hp1 := base + 22 + 255 / w
    let pk : PublicKey :=
      ⟨⟨(body.drop (rkPos + 1)).take 32, by rw [List.length_take, List.length_drop]; omega⟩⟩
    ∃ g, DetB (spec := spec) w M p oS 141
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m_entry) g
      (fun _ c' => SmSliceSt w fp hp hp1 q0 m_entry c' ∧
        FixedCells base ver ctr prev c'.data.mem ∧
        BlobAt w c'.data.mem hb0 hp1 (base + 20) (BitCodec.encode pk)) 1506 := by
  intro base hp1 pk
  have hw0 : 0 < w := by omega
  have hw16 : 16 ≤ w := by omega
  obtain ⟨_, -, hxh⟩ := blob_facts hw0 hBlob
  have hz_body := Nat.zero_le (9 * body.length / w)
  have hz255 := Nat.zero_le (255 / w)
  have hd255 : 255 / w ≤ 255 := Nat.div_le_self _ _
  let rest := (body.drop (rkPos + 1)).take 32
  have hrest32 : rest.length = 32 := by dsimp only [rest]; rw [List.length_take, List.length_drop]; omega
  have henc_pk : BitCodec.encode pk = deframe 32 rest := by
    have h1 := encode_pk_of_take32 rest (by rw [hrest32])
    rwa [show (⟨⟨rest.take 32, by simp [List.length_take, hrest32]⟩⟩ : PublicKey) = pk from
      congrArg (fun v => ({ bytes := v } : PublicKey)) (Subtype.ext (List.take_of_length_le (by rw [hrest32])))] at h1
  have sScPr := det_seq_ex (o := oS) (la := 40) (lb := 36)
    ⟨_, smInitScalars_det (spec := spec) (M := M) oS hbSc fp hp q0 ver ctr prev m_entry hw16 (fits_mono hfh (by omega)) h101 h103 h105⟩
    ⟨_, smInitPairs_det (spec := spec) (M := M) (oS + 40) hbPr fp hp q0 ver ctr prev m_entry hw16 (fits_mono hfh (by omega))⟩ (t := 76) le_rfl
  have sPk : ∃ g, DetB (spec := spec) w M p (oS + 76) 65
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧
        c.data.regs xE = 256 ∧ c.data.regs xB = 511 ∧ c.data.regs xF = base ∧
        c.data.regs u5 = 1 ∧ c.data.regs u3 = base + 20 ∧
        (∀ z, z < base → c.data.mem z = m_entry z) ∧
        FixedCells base ver ctr prev c.data.mem) g
      (fun _ c' => SmSliceSt w fp hp hp1 q0 m_entry c' ∧
        FixedCells base ver ctr prev c'.data.mem ∧
        BlobAt w c'.data.mem hb0 hp1 (base + 20) (BitCodec.encode pk)) 1430 := by
    refine detParamGuard (fun c => c.data.mem)
      (fun m_in => (∀ z, z < base → m_in z = m_entry z) ∧ FixedCells base ver ctr prev m_in)
      (fun _ hc => ⟨hc.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2⟩) (fun m_in ⟨hlow_m, _⟩ => ?_)
    let m_pk0 := Function.update (Function.update m_in (base + 20) 256) (base + 21) 0
    have hsrc_pk : ∀ t, t < 9 * (rkPos + 1) + 288 → x + 1 + t / w < hp := fun t ht => by
      have : t / w ≤ 9 * body.length / w := Nat.div_le_div_right (by omega); omega
    have hbits_pk : ∀ i (hi : i < 288), sb w m_pk0 (x + 1) (9 * (rkPos + 1) + i) =
        (frameF 32 (dB rest))[i]'(by rw [frameF_length]; omega) := fun i hi => by
      have hlt_hp := hsrc_pk (9 * (rkPos + 1) + i) (by omega)
      have hsb0 : sb w m_pk0 (x + 1) (9 * (rkPos + 1) + i) = sb w m0 (x + 1) (9 * (rkPos + 1) + i) := by
        unfold sb; dsimp only [m_pk0]
        rw [Function.update_of_ne (by dsimp only [base]; omega), Function.update_of_ne (by dsimp only [base]; omega),
          hlow_m _ (by dsimp only [base]; omega), hlow0 _ hlt_hp]
      rw [hsb0, sb_slice_eq hw0 hBlob (slice := rest) (by rw [hrest32]; omega) (by dsimp only [rest]; rw [hrest32]) (by rw [hrest32]; exact hi),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [enc_len, hrest32]; omega), Option.getD_some]
      simp only [show BitCodec.encode rest = frameF 32 (dB rest) by simpa only [hrest32] using encode_bytes_dB rest]
    have dPkS := smPkSetup_det (spec := spec) (M := M) (oS + 76) hbPkS fp hp x rkPos q0 rest
      ver ctr prev m_entry m_in hw16 (fits_mono hfh (by omega)) (fits_mono hfBody (by omega)) h109 h126
    obtain ⟨gPkL, dPkL⟩ := smPkLoop_det (spec := spec) (M := M) (oS + 97) hbPkL (x + 1)
      (base + 21) (rkPos + 1) rest m_pk0 (smPkRs w fp hp1 base (x + 1)) q0 hw16 (fits_mono hfBody (by omega))
      (fits_mono hfh (by have : (9 * (rkPos + 1) + 288) / w ≤ 9 * body.length / w := Nat.div_le_div_right (by omega); omega))
      (fits_mono hfh (by have := Nat.div_le_self 256 w; dsimp only [base]; omega))
      (fun t ht => lt_of_lt_of_le (hsrc_pk t ht) (by dsimp only [base]; omega))
      (fun j hj => by rw [hbits_pk (9 * j) (by omega), frameF_getElem]; simp [show 9 * j ≠ 9 * 32 by omega, show (9 * j) % 9 = 0 by omega])
      (fun j t hj ht => by
        rw [show 9 * (rkPos + 1) + 9 * j + 1 + t = 9 * (rkPos + 1) + (9 * j + 1 + t) by omega,
          hbits_pk (9 * j + 1 + t) (by omega), frameF_getElem]
        simp [show 9 * j + 1 + t ≠ 9 * 32 by omega, show (9 * j + 1 + t) % 9 = t + 1 by omega,
          show (9 * j + 1 + t) / 9 = j by omega, show 8 * j + (t + 1) - 1 = 8 * j + t by omega])
    refine ⟨_, (det_seq dPkS dPkL (fun _ _ _ hq => hq.1)).mono' (fun _ h => h)
      (fun _ _ _ ⟨⟨_, hlow_pk0, hfc_pk0, hm20⟩, _, hq', hW', hM', _, _, _, hB', _, _, hrs', hlow_d, hsb_d, _⟩ => ?_) (by omega)⟩
    have hwf256 : wordsFor w 256 = 255 / w + 1 := wordsFor_eq hw0 (by decide)
    refine ⟨⟨hq',
        by rw [hrs' regFp (by decide) (by decide) (by decide)]; simp +decide [smPkRs],
        by rw [hrs' regHp (by decide) (by decide) (by decide)]; simp +decide [smPkRs],
        hW', hM', hB',
        by rw [hrs' xF (by decide) (by decide) (by decide)]; rfl,
        fun z hz => (hlow_d z (by dsimp only [base] at hz ⊢; omega)).trans (hlow_pk0 z hz)⟩,
      fixedCells_congr hfc_pk0 (fun j hj _ _ _ _ => hlow_d (base + j) (by omega)), ?_⟩
    rw [henc_pk]
    refine ⟨by rw [hlow_d (base + 20) (by omega), deframe_length]; exact hm20, by dsimp only [base]; omega,
      by rw [deframe_length, hwf256]; dsimp only [hp1]; omega, ?_⟩
    rw [unpackWords_eq_iff_sb hw0]; intro i hi; rw [deframe_length] at hi
    rw [hsb_d i (by omega)]; simp only [deframe, List.getElem_ofFn]
  exact det_seq_ex (o := oS) (la := 76) (lb := 65) sScPr sPk (t := 1506) le_rfl

private theorem smAddrArm_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (body ct pq : List (BitVec 8)) (pk : PublicKey)
    (ver : BitVec 8) (ctr prev : BitVec 32) (addrOk addrPos addrLen : Nat)
    (haddrOk : addrOk = 0 ∨ addrOk = 1) (haddr : addrOk = 1 → addrPos + addrLen ≤ body.length)
    (oAd hb0 fp hp hp1 hp2 hp3 x q0 : Nat) (m0 m_entry : Nat → Nat) (hw : 64 ≤ w)
    (hbAd : BlockAt p oAd (smAddrArm oAd))
    (hhb : hb0 ≤ hp) (hhp1 : hp + 150 ≤ hp1) (hhp2 : hp1 + 2 ≤ hp2) (hhp3 : hp2 + 2 ≤ hp3)
    (hlow0 : ∀ addr, addr < hp → m_entry addr = m0 addr)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode body))
    (hfBody : Fits w (9 * body.length + 1))
    (hfh : Fits w (hp3 + if addrOk = 1 then (9 * addrLen) / w + 2 else 0))
    (h123 : m_entry (hp + 123) = addrOk) (h124 : m_entry (hp + 124) = addrPos)
    (h125 : m_entry (hp + 125) = addrLen) (h126 : m_entry (hp + 126) = x + 1) :
    let hp4 := hp3 + if addrOk = 1 then (9 * addrLen) / w + 2 else 0
    let addrOpt : Option (List (BitVec 8)) := if addrOk = 1 then some ((body.drop addrPos).take addrLen) else none
    ∃ g, DetB (spec := spec) w M p oAd 88
      (fun c => SmSliceSt w fp hp hp3 q0 m_entry c ∧ SmMid w hb0 hp hp3 ver ctr prev pk ct pq hp1 hp2 c.data.mem) g
      (fun _ c' => SmSliceSt w fp hp hp4 q0 m_entry c' ∧
        SmMid w hb0 hp hp4 ver ctr prev pk ct pq hp1 hp2 c'.data.mem ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 hp4 c'.data.mem
          (.opt (B 32)) addrOpt (c'.data.mem (hp + 128 + 12)))
      (38 * (if addrOk = 1 then addrLen else 0) + 47) := by
  intro hp4 addrOpt
  have hw0 : 0 < w := by omega
  have hw16 : 16 ≤ w := by omega
  have hz_ad := Nat.zero_le (9 * addrLen / w)
  have hbAd0 : BlockAt p oAd (smAddrCheck ++ iteCode (.eq u3 u5) smAddrNone (smAddrSome (oAd + 13)) (oAd + 7)) := hbAd
  let PreAd (c : RAMCfg numRegs) : Prop :=
    SmSliceSt w fp hp hp3 q0 m_entry c ∧ SmMid w hb0 hp hp3 ver ctr prev pk ct pq hp1 hp2 c.data.mem
  let PostAd (c' : RAMCfg numRegs) : Prop :=
    SmSliceSt w fp hp hp4 q0 m_entry c' ∧ SmMid w hb0 hp hp4 ver ctr prev pk ct pq hp1 hp2 c'.data.mem ∧
    Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 hp4 c'.data.mem (.opt (B 32)) addrOpt (c'.data.mem (hp + 128 + 12))
  have dChk : ∃ g, DetB (spec := spec) w M p oAd 7 PreAd g
      (fun _ c1 => PreAd c1 ∧ c1.data.regs u3 = addrOk ∧ c1.data.regs u5 = 1) 7 :=
    ⟨_, (smAddrCheck_det (spec := spec) (M := M) oAd hbAd0.left fp hp hp3 addrOk q0 m_entry hw16 (by omega)
      (fits_mono hfh (by split_ifs at * <;> omega)) h123).mono' (fun _ h => h.1)
      (fun _ _ ⟨_, hmid⟩ ⟨⟨hst, hu3, hu5⟩, hmem⟩ => ⟨⟨hst, hmem ▸ hmid⟩, hu3, hu5⟩) le_rfl⟩
  rcases haddrOk with ha0 | ha1
  · have hEN : ∃ g, DetB (spec := spec) w M p (oAd + 8) 4 PreAd g (fun _ c' => PostAd c') 4 := by
      dsimp only [PostAd]; rw [show hp4 = hp3 by simp [hp4, ha0], show addrOpt = none by simp [addrOpt, ha0]]
      exact ⟨_, (smAddrNone_det (spec := spec) (M := M) (oAd + 8) (ite_else_blk hbAd0.right) fp hp hp3 q0 m_entry hw16
        (by omega) (fits_mono hfh (by simp only [ha0, reduceCtorEq, ↓reduceIte] at hfh; omega))).mono'
        (fun _ h => h.1) (fun _ _ ⟨_, hmid⟩ ⟨hst, hm12, hkeep⟩ =>
          ⟨hst, smMid_mono hw0 hhb hhp1 hhp2 hhp3 le_rfl hmid (fun z _ hz h12 _ => hkeep z hz h12), hm12⟩) le_rfl⟩
    exact det_seq_ex (o := oAd) (la := 7) (lb := 81) dChk
      (ite_false_ex (.eq u3 u5) smAddrNone (smAddrSome (oAd + 13)) (oAd + 7) hbAd0.right
        (fun c pc' ⟨hst, hrest⟩ => ⟨smSliceSt_goto c pc' hst, hrest⟩) hEN
        (fun _ _ ⟨_, hu3, hu5⟩ => by simp [condHolds, hu3, hu5, ha0])
        (fun c _ ⟨⟨hst, hrest⟩, _, _⟩ => ⟨smSliceSt_goto c _ hst, hrest⟩)
        (hoE := rfl) (hle := rfl) (hL := by simp only [smAddrNone_length, smAddrSome_length]) (ht := le_rfl))
      (t := 38 * (if addrOk = 1 then addrLen else 0) + 47) (by simp [ha0])
  · let addrSl := (body.drop addrPos).take addrLen
    have had_le := haddr ha1
    have had_len : addrSl.length = addrLen := by dsimp only [addrSl]; rw [List.length_take, List.length_drop]; omega
    have hfh1 : Fits w (hp3 + (9 * addrLen) / w + 2) := fits_mono hfh (by simp only [ha1, ↓reduceIte]; omega)
    have hbAS : BlockAt p (oAd + 13) (smAddrSome (oAd + 13)) := ite_then_blk hbAd0.right (by simp)
    obtain ⟨gAdS, hAdS0⟩ := smAllocSlice_det (spec := spec) (M := M) 12 13 13 (oAd + 13) hbAS.left body
      hb0 fp hp hp3 x addrPos addrLen q0 m0 m_entry hw16 hhb (by omega) (by decide) (by decide) (by decide)
      hlow0 hBlob h126 (by simpa [show hp + 112 + 12 = hp + 124 by omega] using h124)
      (by simpa [show hp + 112 + 13 = hp + 125 by omega] using h125) had_le hfBody hfh1
    have hAdSeq := det_seq
      (hAdS0.mono' (Pre' := PreAd)
        (Q' := fun _ c1 => SmSliceSt w fp hp (hp3 + (9 * addrLen) / w + 2) q0 m_entry c1 ∧
          SmMid w hb0 hp (hp3 + (9 * addrLen) / w + 2) ver ctr prev pk ct pq hp1 hp2 c1.data.mem ∧
          c1.data.mem (hp + 128 + 13) = hp3 ∧
          BlobAt w c1.data.mem hb0 (hp3 + (9 * addrLen) / w + 2) hp3 (BitCodec.encode addrSl))
        (fun _ h => h.1)
        (fun _ _ ⟨_, hmid⟩ ⟨hst, hm13, hkeep, hAdB⟩ =>
          ⟨hst, smMid_mono hw0 hhb hhp1 hhp2 hhp3 (by omega) hmid (fun z _ hz _ h13 => hkeep z hz h13), hm13, hAdB⟩) le_rfl)
      (smAddrLink_det (spec := spec) (M := M) (oAd + 13 + 70) hbAS.right fp hp (hp3 + (9 * addrLen) / w + 2) q0 m_entry
        hw16 (by omega) hfh1) (fun _ _ _ h => h.1)
    have hTS : ∃ g, DetB (spec := spec) w M p (oAd + 13) 75 PreAd g (fun _ c' => PostAd c') (38 * addrLen + 38) := by
      dsimp only [PostAd]; rw [show hp4 = hp3 + (9 * addrLen) / w + 2 by simp [hp4, ha1]; omega,
        show addrOpt = some addrSl by simp [addrOpt, addrSl, ha1]]
      refine ⟨_, hAdSeq.mono' (fun _ h => h) (fun _ _ _ ⟨⟨_, hmid, hm13, hAdB⟩, hst, hm12, hkeep⟩ => ?_) (by omega)⟩
      refine ⟨hst, smMid_mono hw0 hhb hhp1 hhp2 (by omega) le_rfl hmid (fun z _ _ h12 _ => hkeep z h12), ?_⟩
      rw [hm12]; refine ⟨by omega, by omega, by omega, ?_⟩
      rw [(hkeep (hp + 128 + 13) (by omega)).trans hm13]
      exact bytes_repr addrSl (by omega) (fits_mono hfBody (by rw [had_len]; omega))
        (blobAt_mono_mem hw0 hAdB le_rfl (fun z hz1 _ => hkeep z (by omega)))
    exact det_seq_ex (o := oAd) (la := 7) (lb := 81) dChk
      (ite_true_ex (.eq u3 u5) smAddrNone (smAddrSome (oAd + 13)) (oAd + 7) hbAd0.right hTS
        (fun _ _ ⟨_, hu3, hu5⟩ => by simp [condHolds, hu3, hu5, ha1])
        (fun c _ ⟨⟨hst, hrest⟩, _, _⟩ => ⟨smSliceSt_goto c _ hst, hrest⟩)
        (hoT := by simp) (hlt := smAddrSome_length _) (hL := by simp only [smAddrNone_length, smAddrSome_length]) (ht := le_rfl))
      (t := 38 * (if addrOk = 1 then addrLen else 0) + 47) (by simp [ha1]; omega)

private theorem smParsed_repr (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (body : List (BitVec 8)) (ver : BitVec 8) (ctr prev : BitVec 32)
    (rkPos ctPos ctLen pqPos pqLen addrOk addrPos addrLen : Nat)
    (hrk : rkPos + 33 ≤ body.length) (hct : ctPos + ctLen ≤ body.length)
    (hpq : pqPos + pqLen ≤ body.length) (haddr : addrOk = 1 → addrPos + addrLen ≤ body.length)
    (hb0 hp hp1 hp2 hpEnd outPtr : Nat) (mem : Nat → Nat) (hw : 64 ≤ w)
    (hhb : hb0 ≤ hp) (hhp1 : hp + 150 ≤ hp1) (hhp2 : hp1 + 2 ≤ hp2) (hhp4 : hp2 + 2 ≤ hpEnd)
    (hfBody : Fits w (9 * body.length + 1))
    (hmid : SmMid w hb0 hp hpEnd ver ctr prev
      ⟨⟨(body.drop (rkPos + 1)).take 32, by rw [List.length_take, List.length_drop]; omega⟩⟩
      ((body.drop ctPos).take ctLen) ((body.drop pqPos).take pqLen) hp1 hp2 mem)
    (hAdR : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 hpEnd mem
      (.opt (B 32)) (if addrOk = 1 then some ((body.drop addrPos).take addrLen) else none) (mem (hp + 128 + 12)))
    (hOut : outPtr = hp + 128) :
    Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 hpEnd mem (.opt signalParsedT)
      (some (smOutVal ℓ Pt body ver ctr prev rkPos hrk ctPos ctLen pqPos pqLen addrOk addrPos addrLen)) outPtr := by
  subst hOut
  let base := hp + 128
  let pk : PublicKey := ⟨⟨(body.drop (rkPos + 1)).take 32, by clear hmid hAdR; rw [List.length_take, List.length_drop]; omega⟩⟩
  let ct := (body.drop ctPos).take ctLen
  let pq := (body.drop pqPos).take pqLen
  let rest := (body.drop (rkPos + 1)).take 32
  have hbnds : 16 ≤ w ∧ 0 < hp1 ∧ 0 < hp2 ∧ 9 * ct.length + 1 ≤ 9 * body.length + 1 ∧
      9 * pq.length + 1 ≤ 9 * body.length + 1 ∧ rest.length = 32 ∧
      0 < base + 20 ∧ (0 < base ∧ hb0 ≤ base ∧ base + 1 ≤ hpEnd) ∧
      (∀ j, j ≤ 18 → 0 < base + j ∧ hb0 ≤ base + j ∧ (base + j) + 2 ≤ hpEnd) := by
    clear hmid hAdR; dsimp only [base, ct, pq, rest]; simp only [List.length_take, List.length_drop]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ⟨by omega, by omega, by omega⟩,
      fun j hj => ⟨by omega, by omega, by omega⟩⟩
  obtain ⟨hw16, hp1_pos, hp2_pos, hct_fit, hpq_fit, hrest32, p20, ⟨p0, b0, u0⟩, hbj⟩ := hbnds
  have henc_pk : BitCodec.encode pk = deframe 32 rest := by
    have h1 := encode_pk_of_take32 rest (by rw [hrest32])
    rwa [show (⟨⟨rest.take 32, by simp [List.length_take, hrest32]⟩⟩ : PublicKey) = pk from
      congrArg (fun v => ({ bytes := v } : PublicKey)) (Subtype.ext (List.take_of_length_le (by rw [hrest32])))] at h1
  obtain ⟨⟨hm0_b, hm1_b, hm2_b, hm3_b, hm4_b, hm5_b, hm6_b, hm7_b, hm8_b, hm10_b,
    hm14_b, hm15_b, hm16_b, hm17_b, hm18_b, hm19_b⟩, hm9, hm11, hPkB, hCtB, hPqB⟩ := hmid
  have hVerR : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 hpEnd mem U8 ver (base + 14) :=
    u8_repr hw ver (hbj 14 (by decide)).1 (hbj 14 (by decide)).2.1 (hbj 14 (by decide)).2.2 hm14_b hm15_b
  have hCtrR : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 hpEnd mem U32 ctr (base + 16) :=
    u32_repr hw ctr (hbj 16 (by decide)).1 (hbj 16 (by decide)).2.1 (hbj 16 (by decide)).2.2 hm16_b hm17_b
  have hPrevR : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 hpEnd mem U32 prev (base + 18) :=
    u32_repr hw prev (hbj 18 (by decide)).1 (hbj 18 (by decide)).2.1 (hbj 18 (by decide)).2.2 hm18_b hm19_b
  have hPkR : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 hpEnd mem PK pk (base + 20) :=
    ⟨p20, by change Fits w (BitCodec.encode pk).length; rw [henc_pk, deframe_length]; exact fits_two_pow_le hw16 (by decide), hPkB⟩
  have hCtR : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 hpEnd mem (B 32) ct hp1 :=
    bytes_repr ct hp1_pos (fits_mono hfBody hct_fit) hCtB
  have hPqR : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 hpEnd mem (B 32) pq hp2 :=
    bytes_repr pq hp2_pos (fits_mono hfBody hpq_fit) hPqB
  have mkP {t u : Ty (atomicSig ℓ Pt)} {a : t.denote} {b : u.denote} {j x1 x2 : Nat}
      (h1 : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 hpEnd mem t a x1)
      (h2 : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 hpEnd mem u b x2)
      (hj : j ≤ 18) (hA : mem (base + j) = x1) (hB : mem (base + (j + 1)) = x2) :
      Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 hpEnd mem (.prod t u) (a, b) (base + j) :=
    repr_prod_mk h1 h2 hA (by simpa [Nat.add_assoc] using hB) (hbj j hj).1 (hbj j hj).2.1 (hbj j hj).2.2
  have hOptR : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 hpEnd mem (.opt signalParsedT)
      (some ((ver, (pk, (ctr, prev))), (ct, (pq, if addrOk = 1 then some ((body.drop addrPos).take addrLen) else none)))) base :=
    ⟨p0, b0, u0, by
      rw [hm0_b]
      exact mkP (mkP hVerR (mkP hPkR (mkP hCtrR hPrevR (by decide) hm7_b hm8_b) (by decide) hm5_b hm6_b) (by decide) hm3_b hm4_b)
        (mkP hCtR (mkP hPqR hAdR (by decide) hm11 rfl) (by decide) hm9 hm10_b) (by decide) hm1_b hm2_b⟩
  rw [smOutVal_unclamped ℓ Pt body ver ctr prev rkPos hrk ctPos ctLen pqPos pqLen addrOk addrPos addrLen hct hpq haddr]
  exact hOptR

/-- **`rAcc = 1` specification of `smOut`**: materializes `some (smOutVal …)` starting at
`hp + 128` without modifying `[hp, hp + 128)` while reading `SmOutSlots`. -/
theorem smOut_some_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (body : List (BitVec 8)) (ver : BitVec 8) (ctr prev : BitVec 32)
    (rkPos ctPos ctLen pqPos pqLen addrOk addrPos addrLen : Nat)
    (hrk : rkPos + 33 ≤ body.length) (hct : ctPos + ctLen ≤ body.length)
    (hpq : pqPos + pqLen ≤ body.length) (haddrOk : addrOk = 0 ∨ addrOk = 1)
    (haddr : addrOk = 1 → addrPos + addrLen ≤ body.length)
    (dst oOut hb0 fp hp x q0 : Nat) (m0 : Nat → Nat) (hw : 64 ≤ w)
    (hb : BlockAt p oOut (smOut w dst oOut))
    (hdst : fp + dst < hb0) (hhb : hb0 ≤ hp)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode body))
    (hfBody : Fits w (9 * body.length + 1))
    (hfit : Fits w (hp + smOutBound ctLen pqLen addrOk addrLen)) :
    ∃ g, DetB (spec := spec) w M p oOut 379
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.regs rAcc = 1 ∧ (∀ addr, addr < hp → c.data.mem addr = m0 addr) ∧
        SmOutSlots hp x ver ctr prev rkPos ctPos ctLen pqPos pqLen addrOk addrPos addrLen c.data.mem) g
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ hp ≤ c'.data.regs regHp ∧
        c'.data.regs regHp ≤ hp + smOutBound ctLen pqLen addrOk addrLen ∧
        (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 (c'.data.regs regHp)
          c'.data.mem (.opt signalParsedT)
          (some (smOutVal ℓ Pt body ver ctr prev rkPos hrk ctPos ctLen pqPos pqLen addrOk addrPos addrLen))
          (c'.data.mem (fp + dst)))
      (smOutBound ctLen pqLen addrOk addrLen) := by
  have hw0 : 0 < w := by omega
  have hw16 : 16 ≤ w := by omega
  have hb0' : BlockAt p oOut ([RAMInstr.const u4 1] ++
      iteCode (.eq rAcc u4) (smOutNone dst) (smOutSome w dst (oOut + 7)) (oOut + 1)) := hb
  have hbSome : BlockAt p (oOut + 7) (smOutSome w dst (oOut + 7)) := ite_then_blk hb0'.right (by simp)
  let oS := oOut + 7
  refine detParamGuard (fun c => c.data.mem)
    (fun m_entry => (∀ addr, addr < hp → m_entry addr = m0 addr) ∧
      SmOutSlots hp x ver ctr prev rkPos ctPos ctLen pqPos pqLen addrOk addrPos addrLen m_entry)
    (fun _ h => ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩)
    (fun m_entry ⟨hlow0, h101, h103, h105, h109, h118, h119, h121, h122, h123, h124, h125, h126⟩ => ?_)
  have hz255 := Nat.zero_le (255 / w)
  have hz_ct := Nat.zero_le (9 * ctLen / w)
  have hz_pq := Nat.zero_le (9 * pqLen / w)
  have hz_ad := Nat.zero_le (9 * addrLen / w)
  have hd255 : 255 / w ≤ 255 := Nat.div_le_self _ _
  have hd_ct : (9 * ctLen) / w ≤ 9 * ctLen := Nat.div_le_self _ _
  have hd_pq : (9 * pqLen) / w ≤ 9 * pqLen := Nat.div_le_self _ _
  have hd_ad : (9 * addrLen) / w ≤ 9 * addrLen := Nat.div_le_self _ _
  have hfit' : Fits w (hp + (38 * (ctLen + pqLen + if addrOk = 1 then addrLen else 0) + 2000)) := hfit
  let base := hp + 128
  let hp1 := base + 22 + 255 / w
  let hp2 := hp1 + (9 * ctLen) / w + 2
  let hp3 := hp2 + (9 * pqLen) / w + 2
  let hp4 := hp3 + if addrOk = 1 then (9 * addrLen) / w + 2 else 0
  let pk : PublicKey := ⟨⟨(body.drop (rkPos + 1)).take 32, by rw [List.length_take, List.length_drop]; omega⟩⟩
  let ct := (body.drop ctPos).take ctLen
  let pq := (body.drop pqPos).take pqLen
  have h0 : ∃ g, DetB (spec := spec) w M p oOut 1
      (fun c => (c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs rAcc = 1 ∧
        (∀ addr, addr < hp → c.data.mem addr = m0 addr) ∧
        SmOutSlots hp x ver ctr prev rkPos ctPos ctLen pqPos pqLen addrOk addrPos addrLen c.data.mem) ∧ c.data.mem = m_entry) g
      (fun _ c1 => c1.queries = q0 ∧ c1.data.regs regFp = fp ∧ c1.data.regs regHp = hp ∧
        c1.data.regs rAcc = 1 ∧ c1.data.regs u4 = 1 ∧ c1.data.mem = m_entry) 1 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const u4 1] oOut hb0'.left).mono'
      (fun _ _ => ⟨fits_two_pow_le hw16 (by omega), trivial⟩)
      (fun c _ ⟨⟨hq, hfp, hhp, hrA, _, _⟩, hm⟩ _ => by
        obtain ⟨hm', hr⟩ := execs_regOnly [regFp, regHp, rAcc] [.const u4 1] c (by rfl)
        exact ⟨(execs_queries _ _).trans hq, (hr regFp (by decide)).trans hfp, (hr regHp (by decide)).trans hhp,
          (hr rAcc (by decide)).trans hrA, by det_simp [], hm'.trans hm⟩) le_rfl⟩
  have s1 := smPkBlock_det (spec := spec) (M := M) body ver ctr prev rkPos hrk oS hb0 fp hp x q0 m0 m_entry hw
    hbSome.left.left.left.left.left.left.left hbSome.left.left.left.left.left.left.right
    (blk_at (blk_r 76 hbSome.left.left.left.left.left (by simp)) (by omega))
    (blk_at (blk_r 97 hbSome.left.left.left.left (by simp)) (by omega))
    hhb hlow0 hBlob hfBody (fits_mono hfit' (by omega)) h101 h103 h105 h109 h126
  obtain ⟨gCt, hCt0⟩ := smAllocSlice_det (spec := spec) (M := M) 6 7 9 (oS + 141)
    (blk_at (blk_r 141 hbSome.left.left.left (by simp)) (by omega)) body hb0 fp hp hp1 x ctPos ctLen q0 m0 m_entry
    hw16 hhb (by omega) (by decide) (by decide) (by decide) hlow0 hBlob h126
    (by simpa [show hp + 112 + 6 = hp + 118 by omega] using h118)
    (by simpa [show hp + 112 + 7 = hp + 119 by omega] using h119) hct hfBody (fits_mono hfit' (by omega))
  have s2 := det_seq_ex (o := oS) (la := 141) (lb := 70) s1
    ⟨gCt, hCt0.mono' (Pre' := fun c => SmSliceSt w fp hp hp1 q0 m_entry c ∧ FixedCells base ver ctr prev c.data.mem ∧
        BlobAt w c.data.mem hb0 hp1 (base + 20) (BitCodec.encode pk))
      (Q' := fun _ c' => SmSliceSt w fp hp hp2 q0 m_entry c' ∧ FixedCells base ver ctr prev c'.data.mem ∧
        c'.data.mem (base + 9) = hp1 ∧ BlobAt w c'.data.mem hb0 hp2 (base + 20) (BitCodec.encode pk) ∧
        BlobAt w c'.data.mem hb0 hp2 hp1 (BitCodec.encode ct))
      (fun _ h => h.1) (fun _ _ ⟨_, hfc, hPkB⟩ ⟨hst, hm9, hkeep, hCtB⟩ =>
        ⟨hst, fixedCells_congr hfc (fun j hj h9 _ _ _ => hkeep (base + j) (by omega) (by omega)), hm9,
         blobAt_mono_mem hw0 hPkB (by omega) (fun z hz1 hz2 => hkeep z hz2 (by omega)), hCtB⟩) le_rfl⟩
    (t := 38 * ctLen + 1539) (by omega)
  obtain ⟨gPq, hPq0⟩ := smAllocSlice_det (spec := spec) (M := M) 9 10 11 (oS + 211)
    (blk_at (blk_r 211 hbSome.left.left (by simp)) (by omega)) body hb0 fp hp hp2 x pqPos pqLen q0 m0 m_entry
    hw16 hhb (by omega) (by decide) (by decide) (by decide) hlow0 hBlob h126
    (by simpa [show hp + 112 + 9 = hp + 121 by omega] using h121)
    (by simpa [show hp + 112 + 10 = hp + 122 by omega] using h122) hpq hfBody (fits_mono hfit' (by omega))
  have s3 := det_seq_ex (o := oS) (la := 211) (lb := 70) s2
    ⟨gPq, hPq0.mono'
      (Pre' := fun c => SmSliceSt w fp hp hp2 q0 m_entry c ∧ FixedCells base ver ctr prev c.data.mem ∧
        c.data.mem (base + 9) = hp1 ∧ BlobAt w c.data.mem hb0 hp2 (base + 20) (BitCodec.encode pk) ∧
        BlobAt w c.data.mem hb0 hp2 hp1 (BitCodec.encode ct))
      (Q' := fun _ c' => SmSliceSt w fp hp hp3 q0 m_entry c' ∧ SmMid w hb0 hp hp3 ver ctr prev pk ct pq hp1 hp2 c'.data.mem)
      (fun _ h => h.1) (fun _ _ ⟨_, hfc, hm9, hPkB, hCtB⟩ ⟨hst, hm11, hkeep, hPqB⟩ =>
        ⟨hst, fixedCells_congr hfc (fun j hj _ h11 _ _ => hkeep (base + j) (by omega) (by omega)),
         (hkeep (base + 9) (by omega) (by omega)).trans hm9, hm11,
         blobAt_mono_mem hw0 hPkB (by omega) (fun z hz1 hz2 => hkeep z hz2 (by omega)),
         blobAt_mono_mem hw0 hCtB (by omega) (fun z hz1 hz2 => hkeep z hz2 (by omega)), hPqB⟩) le_rfl⟩
    (t := 38 * (ctLen + pqLen) + 1572) (by omega)
  have s4 := det_seq_ex (o := oS) (la := 281) (lb := 88) s3
    (smAddrArm_det (spec := spec) (M := M) ℓ Pt body ct pq pk ver ctr prev addrOk addrPos addrLen haddrOk haddr
      (oS + 281) hb0 fp hp hp1 hp2 hp3 x q0 m0 m_entry hw
      (blk_at (blk_r 281 hbSome.left (by simp)) (by omega)) hhb (by omega) (by omega) (by omega)
      hlow0 hBlob hfBody (fits_mono hfit' (by dsimp only [hp3, hp2, hp1, base]; split_ifs <;> omega))
      h123 h124 h125 h126)
    (t := 38 * (ctLen + pqLen + if addrOk = 1 then addrLen else 0) + 1619) (by omega)
  let PostFinal (c' : RAMCfg numRegs) : Prop :=
    c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ hp ≤ c'.data.regs regHp ∧
    c'.data.regs regHp ≤ hp + smOutBound ctLen pqLen addrOk addrLen ∧
    (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
    Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 (c'.data.regs regHp) c'.data.mem (.opt signalParsedT)
      (some (smOutVal ℓ Pt body ver ctr prev rkPos hrk ctPos ctLen pqPos pqLen addrOk addrPos addrLen))
      (c'.data.mem (fp + dst))
  have dFn : ∃ g, DetB (spec := spec) w M p (oS + 369) 3
      (fun c => SmSliceSt w fp hp hp4 q0 m_entry c ∧ SmMid w hb0 hp hp4 ver ctr prev pk ct pq hp1 hp2 c.data.mem ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 hp4 c.data.mem (.opt (B 32))
          (if addrOk = 1 then some ((body.drop addrPos).take addrLen) else none) (c.data.mem (base + 12))) g
      (fun _ c' => PostFinal c') 3 := by
    refine ⟨_, (smFinish_det (spec := spec) (M := M) dst (oS + 369) (blk_at (blk_r 369 hbSome (by simp)) (by omega))
      fp hp hp4 q0 (by omega) (fits_mono hfit' (by omega))).mono'
      (fun _ ⟨⟨hq, hfp, hhp, _, _, _, hxF, _⟩, _⟩ => ⟨hq, hfp, hhp, hxF⟩)
      (fun c _ ⟨⟨_, _, _, _, _, _, _, hlow_s⟩, hmid, hAdR⟩ ⟨hq', hfp', hhp', hmdst, hkeep⟩ => ?_) le_rfl⟩
    have hhp4_ge : hp2 + 2 ≤ hp4 := by dsimp only [hp4, hp3]; split_ifs <;> omega
    refine ⟨hq', hfp', by rw [hhp']; omega,
      by rw [hhp']; unfold smOutBound; dsimp only [hp4, hp3, hp2, hp1, base]; split_ifs <;> omega,
      fun a ha hne => by rw [hkeep a hne, hlow_s a (by omega), hlow0 a ha], ?_⟩
    rw [hhp']
    exact smParsed_repr ℓ Pt body ver ctr prev rkPos ctPos ctLen pqPos pqLen addrOk addrPos addrLen
      hrk hct hpq haddr hb0 hp hp1 hp2 hp4 _ _ hw hhb (by omega) (by omega) hhp4_ge hfBody
      (smMid_mono hw0 hhb (by omega) (by omega) hhp4_ge le_rfl hmid (fun z hzb _ _ _ => hkeep z (by clear hmid hAdR; omega)))
      (by rw [hkeep (base + 12) (by clear hmid hAdR; omega)]
          exact Computational.Proofs.WordRAM.Compile.Prims.Repr_stable w (@sEnc (atomicSig ℓ Pt) _)
            (fun z hz _ => hkeep z (by clear hmid hAdR; omega)) (.opt (B 32)) _ _ hAdR) hmdst
  exact det_seq_ex (o := oOut) (la := 1) (lb := 378) h0
    (ite_true_ex (.eq rAcc u4) (smOutNone dst) (smOutSome w dst (oOut + 7)) (oOut + 1) hb0'.right
      (det_seq_ex (o := oS) (la := 369) (lb := 3) s4 dFn
        (t := 38 * (ctLen + pqLen + if addrOk = 1 then addrLen else 0) + 1622) (by omega))
      (fun _ _ ⟨_, _, _, hrA, hu4, _⟩ => by simp [condHolds, hrA, hu4])
      (fun _ _ ⟨hq, hfp, hhp, _, _, hm⟩ => ⟨hq, hfp, hhp, hm⟩)
      (hoT := by dsimp only [oS]; simp) (hlt := smOutSome_length w dst (oOut + 7))
      (hL := by simp only [smOutNone_length, smOutSome_length]) (ht := le_rfl))
    (t := smOutBound ctLen pqLen addrOk addrLen) (by unfold smOutBound; omega)

end Det

end Computational.Proofs.WordRAM.Compile.Templates.SignalMsgOut
