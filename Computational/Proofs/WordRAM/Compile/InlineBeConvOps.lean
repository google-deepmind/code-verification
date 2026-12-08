/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineWordOps2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineConvOps  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-! # Inline big-endian `u32BeBytes` conversion entry (lane L1e) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineBeConvOps

open _root_.MainSecurity (BitCodec RAMInstr RAMCfg Fits bitsToNat)
open _root_.ReductionDsl (AtomicPureOp atomicSig atomicPureOps)
open Interface (numRegs regHp regFp)
open Prims (execs SafeAll safeAll_append execs_append loadSlot storeSlot loadOff storeOff alloc constR)
open Templates.Scalar (r2 r3 r4 r5)
open ExprCompile (Gen codeUn)
open MacroExt (opReq)
open MacroWord.Ser (sEnc)
open InlineOps (InlineOp InlineTbl)
open InlineTblBnd (TblBnd)
open InlineWordOps2 (fits_of_le64 wordsFor_one unpackWords_one wordBits_take_encode wordBlob_repr)
open InlineConvOps (unaryStraight_both)
open Templates.ConvFin (encode_bv_length)
open Touched.Basic (InlineOp.OKT InlineTbl.OKT InstrsTouchedBelow InstrTouchedBelow instrsTouchedBelow_append)
open RamSymExec.DetBT4 (fits_mono)

local notation "Cfg" => RAMCfg numRegs
local notation "Instr" => RAMInstr numRegs
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "rg" c:term:max r:term:max : term => `(($c).data.regs $r)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

local macro "be_simp" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp +decide only [List.cons_append, List.nil_append, loadSlot, storeSlot, loadOff, storeOff,
    alloc, constR, SafeAll, Prims.Safe, InstrsTouchedBelow, InstrTouchedBelow,
    execs, Prims.exec, _root_.MainSecurity.RAMData.set, _root_.MainSecurity.RAMBinOp.eval,
    Function.update_apply, ite_true, ite_false, true_and, and_true, $ls,*])

private def bePack (x : Nat) : Nat :=
  let x0 := x % 4294967296; let acc0 := 1 + 2 * (x0 % 256); let x1 := x0 / 256
  let acc1 := (1 + 2 * (x1 % 256)) + 512 * acc0; let x2 := x1 / 256
  let acc2 := (1 + 2 * (x2 % 256)) + 512 * acc1; let x3 := x2 / 256
  (1 + 2 * (x3 % 256)) + 512 * acc2

private theorem testBit_bitsToNat : ∀ (bs : List Bool) (i : Nat) (hi : i < bs.length), (bitsToNat bs).testBit i = bs[i]
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | b :: _, 0, _ => by simp only [bitsToNat, List.getElem_cons_zero, Nat.testBit_zero]; cases b <;> simp
  | b :: bs, j + 1, hi => by
    simp only [bitsToNat, List.getElem_cons_succ, Nat.testBit_succ]
    rw [show ((if b then 1 else 0) + 2 * bitsToNat bs) / 2 = bitsToNat bs by cases b <;> (simp; try omega)]
    exact testBit_bitsToNat bs j (by simp at hi; omega)

private theorem bitsToNat_append : ∀ (xs ys : List Bool), bitsToNat (xs ++ ys) = bitsToNat xs + 2 ^ xs.length * bitsToNat ys
  | [], _ => by simp [bitsToNat]
  | _ :: xs, ys => by simp only [List.cons_append, bitsToNat, List.length_cons, bitsToNat_append xs ys, Nat.pow_succ]; ring

private theorem bitsToNat_encode_bv {k : Nat} (v : BitVec k) : bitsToNat (BitCodec.encode v) = v.toNat :=
  Nat.eq_of_testBit_eq fun i => by
    by_cases hi : i < k
    · rw [testBit_bitsToNat _ i (by rw [encode_bv_length]; exact hi)]
      change (List.ofFn fun (j : Fin k) => v.getLsbD j.val)[i]'(by simp [hi]) = _; rw [List.getElem_ofFn]; rfl
    · have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := MainSecurity.BitCodecProofs.bitsToNat_lt_two_pow (BitCodec.encode v); rw [encode_bv_length] at this
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (lt_of_lt_of_le v.isLt hpow)]

theorem encode_bytes_length (l : List (BitVec 8)) : (BitCodec.encode l).length = 9 * l.length + 1 :=
  InlineWordOps.encode_bytes_length l

theorem toBEBytes4_eq (v : BitVec 32) :
    CryptoGames.HMAC.toBEBytes 4 v =
      [v.extractLsb' 24 8, v.extractLsb' 16 8, v.extractLsb' 8 8, v.extractLsb' 0 8] := by
  simp [CryptoGames.HMAC.toBEBytes, List.ofFn_succ]

private theorem encode_toBEBytes4 (v : BitVec 32) (x : Nat) (hx : x % 4294967296 = v.toNat) :
    BitCodec.encode (CryptoGames.HMAC.toBEBytes 4 v) = BitCodec.encode (BitVec.ofNat 37 (bePack x)) := by
  have hcons : ∀ (b : BitVec 8) (l : List (BitVec 8)),
      bitsToNat (BitCodec.encode (b :: l)) = (1 + 2 * b.toNat) + 512 * bitsToNat (BitCodec.encode l) := fun b l => by
    change 1 + 2 * bitsToNat (BitCodec.encode b ++ BitCodec.encode l) = _
    rw [bitsToNat_append, bitsToNat_encode_bv, encode_bv_length]; ring
  have hL : (BitCodec.encode (CryptoGames.HMAC.toBEBytes 4 v)).length = 37 := by rw [encode_bytes_length, toBEBytes4_eq]; rfl
  have hN : bitsToNat (BitCodec.encode (CryptoGames.HMAC.toBEBytes 4 v)) = bePack x := by
    rw [show bePack x = bePack (x % 4294967296) by simp [bePack], hx, toBEBytes4_eq, hcons, hcons, hcons, hcons]
    change _ + 512 * (_ + 512 * (_ + 512 * (_ + 512 * bitsToNat [false]))) = bePack v.toNat
    simp only [bitsToNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, bePack,
      Nat.mod_eq_of_lt v.isLt, Nat.pow_zero, Nat.div_one, Bool.false_eq_true, ↓reduceIte]
    rw [show (2 : Nat) ^ 8 = 256 by norm_num, show (2 : Nat) ^ 16 = 256 * 256 by norm_num,
      show (2 : Nat) ^ 24 = 256 * 256 * 256 by norm_num, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]; ring
  generalize hbs : BitCodec.encode (CryptoGames.HMAC.toBEBytes 4 v) = bs at hL hN ⊢
  rw [← hL, ← hN]; refine List.ext_getElem (by simp [BitCodec.encode]) fun i h1 h2 => ?_
  change bs[i] = (List.ofFn fun (j : Fin bs.length) => (BitVec.ofNat bs.length (bitsToNat bs)).getLsbD j.val)[i]'(by simpa using h2)
  rw [List.getElem_ofFn, BitVec.getLsbD_ofNat]; simp [h1, testBit_bitsToNat]

@[expose] def r6 : Fin numRegs := ⟨6, by decide⟩
@[expose] def r7 : Fin numRegs := ⟨7, by decide⟩
@[expose] def r8 : Fin numRegs := ⟨8, by decide⟩

@[expose] def beSetup : List Instr :=
  [.const r8 1, .const r4 2, .const r3 8, .bin .shiftLeft r6 r8 r3, .const r3 9,
   .bin .shiftLeft r7 r8 r3, .bin .mul r3 r6 r6, .bin .mul r3 r3 r3, .bin .mod r2 r2 r3]
@[expose] def beInit : List Instr :=
  [.bin .mod r5 r2 r6, .bin .mul r5 r4 r5, .bin .add r5 r8 r5, .bin .div r2 r2 r6]
@[expose] def beStep : List Instr :=
  [.bin .mod r3 r2 r6, .bin .mul r3 r4 r3, .bin .add r3 r8 r3, .bin .mul r5 r7 r5, .bin .add r5 r3 r5, .bin .div r2 r2 r6]
@[expose] def beInitBlk (dst : Nat) : List Instr := loadSlot r5 r4 (dst + 1) ++ loadOff r2 r5 r4 1 ++ beSetup ++ beInit
@[expose] def allocBox37 : List Instr := alloc r5 r4 2 ++ storeOff r5 r2 r4 1 ++ constR r2 37 ++ storeOff r5 r2 r4 0
@[expose] def beClose (dst : Nat) : List Instr := [.copy r2 r5] ++ allocBox37 ++ storeSlot r5 r4 dst
@[expose] def beConvFin (dst : Nat) : List Instr := beInitBlk dst ++ beStep ++ beStep ++ beStep ++ beClose dst

private theorem fits_lt_pow64 {w v : Nat} (hw : 64 ≤ w) (hv : v < 2 ^ 64) : Fits w v :=
  lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) hw)

private def BeMid (x acc fp hp : Nat) (m0 : Nat → Nat) (c : Cfg) : Prop :=
  rfp c = fp ∧ rhp c = hp ∧ mm c = m0 ∧ rg c r8 = 1 ∧ rg c r4 = 2 ∧ rg c r6 = 256 ∧ rg c r7 = 512 ∧ rg c r2 = x ∧ rg c r5 = acc

private theorem beStep_all {w B : Nat} (hw : 64 ≤ w) {x acc fp hp : Nat} {m0 : Nat → Nat} {c : Cfg}
    (hx : x < 2 ^ 32) (hacc : acc < 2 ^ 30) (h : BeMid x acc fp hp m0 c) :
    SafeAll w beStep c ∧ InstrsTouchedBelow B beStep c ∧
    BeMid (x / 256) ((1 + 2 * (x % 256)) + 512 * acc) fp hp m0 (execs beStep c) := by
  obtain ⟨hf, hh, hm, h8, h4, h6, h7, h2, h5⟩ := h
  be_simp [BeMid, beStep, hf, hh, hm, h8, h4, h6, h7, h2, h5]
  repeat (first | exact fits_lt_pow64 hw (by omega) | exact ⟨rfl, rfl⟩ | apply And.intro)

private theorem beClose_all {w : Nat} {dst fp hp v : Nat} {m0 : Nat → Nat} {c : Cfg}
    (hfit : Fits w (hp + 51)) (hfp : fp + dst < hp)
    (hf : rfp c = fp) (hh : rhp c = hp) (hm : mm c = m0) (h5 : rg c r5 = v) :
    SafeAll w (beClose dst) c ∧ InstrsTouchedBelow (hp + 51) (beClose dst) c ∧
    rfp (execs (beClose dst) c) = fp ∧ rhp (execs (beClose dst) c) = hp + 2 ∧
    mm (execs (beClose dst) c) = Function.update (Function.update (Function.update m0 (hp + 1) v) (hp + 0) 37) (fp + dst) hp := by
  be_simp [beClose, allocBox37, hf, hh, hm, h5]
  repeat (first | exact fits_mono hfit (by omega) | exact rfl | (apply And.intro; · omega) | apply And.intro | omega)

section Compile

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]
local notation "sE" => @sEnc (atomicSig ℓ Pt) _

@[expose] def codeBeConv (ga : Gen) (la : Nat) : Gen := codeUn ga la (fun _ dst _ => beConvFin dst)
@[expose] def u32BeBytesOp : InlineOp (atomicPureOps ℓ Pt) .u32BeBytes := ⟨codeBeConv, (· + 51), opReq, fun _ => 51⟩
@[expose] def atomicBeConvTbl (_w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .u32BeBytes => some (u32BeBytesOp ℓ Pt)
  | _ => none

private theorem u32BeBytesOp_both (w B : Nat) (hw : 64 ≤ w) :
    (u32BeBytesOp ℓ Pt).OK w sE B ∧ InlineOp.OKT w sE B (u32BeBytesOp ℓ Pt) :=
  unaryStraight_both (O := atomicPureOps ℓ Pt) (o := .u32BeBytes) (fun dst _ => beConvFin dst) 51
    (fun _ _ => rfl) (fun _ _ => by simp only [beConvFin, beInitBlk, beClose, allocBox37, Touched.Basic.isSimpleAll_append]; rfl)
    (fun _ => 51) (fun _ => le_rfl) fun dst room _ hb v c hrm ⟨hdr, hb0, hbh, hfit⟩ hrep => by
      set fp := rfp c with hfp; set hp := rhp c with hhp; set m0 := mm c with hm
      obtain ⟨-, -, -, -, hph, hunp⟩ := hrep; dsimp only [sEnc] at hph hunp
      rw [encode_bv_length, wordsFor_one (by norm_num) (by omega)] at hph
      rw [encode_bv_length, unpackWords_one m0 _ (by norm_num) (by omega), wordBits_take_encode (by omega)] at hunp
      set x := m0 (m0 (fp + (dst + 1)) + 1)
      have hmod : x % 4294967296 = v.toNat := by
        have h := congrArg bitsToNat hunp; rwa [bitsToNat_encode_bv, bitsToNat_encode_bv, BitVec.toNat_ofNat] at h
      set x0 := x % 4294967296; set acc0 := 1 + 2 * (x0 % 256); set x1 := x0 / 256
      have hI : SafeAll w (beInitBlk dst) c ∧ InstrsTouchedBelow (hp + 51) (beInitBlk dst) c ∧
          BeMid x1 acc0 fp hp m0 (execs (beInitBlk dst) c) := by
        be_simp [BeMid, beInitBlk, beSetup, beInit, ← hfp, ← hhp, ← hm]
        simp only [show (1 : Nat) <<< 8 = 256 by decide]
        repeat (first | exact fits_mono hfit (by omega) | exact fits_lt_pow64 hw (by omega) | exact rfl | (apply And.intro; · omega) | apply And.intro | omega)
      obtain ⟨hS1, hT1, hM1⟩ := beStep_all (B := hp + 51) hw (by omega) (by omega) hI.2.2
      obtain ⟨hS2, hT2, hM2⟩ := beStep_all (B := hp + 51) hw (by omega) (by omega) hM1
      obtain ⟨hS3, hT3, hf3, hh3, hm3, -, -, -, -, -, hr5⟩ := beStep_all (B := hp + 51) hw (by omega) (by omega) hM2
      obtain ⟨hSC, hTC, hfC, hhC, hmC⟩ := beClose_all (dst := dst) hfit (by omega) hf3 hh3 hm3 hr5
      rw [show beConvFin dst = (((beInitBlk dst ++ beStep) ++ beStep) ++ beStep) ++ beClose dst by simp [beConvFin, List.append_assoc]]
      simp only [safeAll_append, instrsTouchedBelow_append, execs_append, Compose.FinPost]
      refine ⟨⟨⟨⟨⟨hI.1, hS1⟩, hS2⟩, hS3⟩, hSC⟩, ⟨⟨⟨⟨hI.2.1, hT1⟩, hT2⟩, hT3⟩, hTC⟩,
        ⟨hfC.trans hfp, by rw [hhC]; omega, by rw [hhC]; omega,
         fun a ha hne => by rw [hmC]; simp only [Function.update_apply, show a ≠ fp + dst by omega, show a ≠ hp + 1 by omega, show a ≠ hp + 0 by omega, ↓reduceIte]; exact hm.symm ▸ rfl, ?_⟩⟩
      rw [hhC, hmC, ← hfp, Function.update_self]
      exact wordBlob_repr (encode_toBEBytes4 v x hmod) (by norm_num) (by omega) (fits_of_le64 hw (by norm_num))
        (by omega) hbh le_rfl (by simp [show hp ≠ fp + dst by omega]) (by simp [show hp + 1 ≠ fp + dst by omega]; rfl)

theorem atomicBeConvTbl_OK (w B : Nat) (hw : 64 ≤ w) : (atomicBeConvTbl ℓ Pt w).OK w sE B :=
  fun o _ h => by cases o with | u32BeBytes => cases h; exact (u32BeBytesOp_both ℓ Pt w B hw).1 | _ => cases h

theorem atomicBeConvTbl_OKT (w B : Nat) (hw : 64 ≤ w) : InlineTbl.OKT w sE B (atomicBeConvTbl ℓ Pt w) :=
  fun o _ h => by cases o with | u32BeBytes => cases h; exact (u32BeBytesOp_both ℓ Pt w B hw).2 | _ => cases h

omit [BitCodec Pt] in
theorem atomicBeConvTbl_covers_u32BeBytes (w : Nat) : (atomicBeConvTbl ℓ Pt w).Covers .u32BeBytes := Option.some_ne_none _

omit [BitCodec Pt] in
theorem atomicBeConvTbl_bnd16 (w : Nat) {N : Nat} (hN : 15 ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicBeConvTbl ℓ Pt w) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 51 N (fun _ => 16) :=
  TblBnd.of_entry fun o _ h => by
    cases o with
    | u32BeBytes =>
      cases h
      exact TblBnd.unEntry (fun _ => le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_right _ _)) (by omega) le_rfl
        fun _ _ _ hd _ => ⟨rfl, by beta_reduce; widesum_auto⟩
    | _ => cases h

end Compile
end Computational.Proofs.WordRAM.Compile.InlineBeConvOps
