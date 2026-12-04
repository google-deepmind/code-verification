/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineFinVal  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.ScalarWord  -- proof-setup: allow-public-import

/-!
# Inline one-word scalar arithmetic and conversion entries (lane L1b)

Untrusted. Inline (macro-free) table entries for the remaining 12 one-word fixed-width scalar
`AtomicPureOp`s at word size `64 ≤ w`, built on `Templates.ScalarWord`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineScalarOps

open _root_.MainSecurity (BitCodec RAMInstr RAMCfg Fits)
open _root_.ReductionDsl (Sig Ops Ty AtomicPureOp AtomicSort atomicSig atomicPureOps bits)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (SafeAll execs storeSlot loadSlot loadOff)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (r2 r3 r4 r5)
open Computational.Proofs.WordRAM.Compile.Templates.ScalarWord (q6 q7 q8 q9 q10 Body nilBody
  ltBody addBody subBody maskCode ld1Code ld2Code boxCode ld1_facts ld2_facts swStore_spec
  swBox_spec gen_sw Pres)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen codeUn)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (fits_of_le64 wordsFor_one
  unpackWords_one wordBits_take_encode wordBlob_repr encode_bitVec_length bits_8 bits_32 bits_64)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP GenW FinW genW_un
  wideSum_lit)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)

/-! ## 1. Finishers and generic inline entry -/

@[expose] def toNatFin (w L dst : Nat) : List (RAMInstr numRegs) :=
  ld1Code dst ++ maskCode L ++ (nilBody w L).ops ++ storeSlot r2 r4 dst

@[simp] theorem toNatFin_length (w L dst : Nat) : (toNatFin w L dst).length = 17 := rfl

@[expose] def ltFinW (w L dst : Nat) : List (RAMInstr numRegs) :=
  ld2Code dst ++ maskCode L ++ (ltBody w L).ops ++ storeSlot r2 r4 dst

@[simp] theorem ltFinW_length (w L dst : Nat) : (ltFinW w L dst).length = 28 := rfl

@[expose] def addFinW (w L dst : Nat) : List (RAMInstr numRegs) :=
  ld2Code dst ++ maskCode L ++ (addBody w L).ops ++ boxCode ++ storeSlot r5 r4 dst

@[simp] theorem addFinW_length (w L dst : Nat) : (addFinW w L dst).length = 42 := rfl

@[expose] def subFinW (w L dst : Nat) : List (RAMInstr numRegs) :=
  ld2Code dst ++ maskCode L ++ (subBody w L).ops ++ boxCode ++ storeSlot r5 r4 dst

@[simp] theorem subFinW_length (w L dst : Nat) : (subFinW w L dst).length = 42 := rfl

@[expose] def trunc8FinW (w dst : Nat) : List (RAMInstr numRegs) :=
  ld1Code dst ++ maskCode 8 ++ (nilBody w 8).ops ++ boxCode ++ storeSlot r5 r4 dst

@[simp] theorem trunc8FinW_length (w dst : Nat) : (trunc8FinW w dst).length = 24 := rfl

@[expose] def swOp {S : Sig} {O : Ops S} (o : O.Op) (F : Nat → List (RAMInstr numRegs))
    (K : Nat) : InlineOp O o where
  code := fun ga la => codeUn ga la (fun _ dst _ => F dst)
  len := fun la => la + K
  req := fun ra => max 2 (ra + 1)
  x := fun _ => K

/-! ## 2. Value lemmas and generic `gen_sw` obligations -/

theorem fits_le {w a b : Nat} (hab : a ≤ b) (hb : Fits w b) : Fits w a := by
  unfold Fits at *; omega

/-- Extracting the low `L` bits of a one-word blob whose sort encodes as `bv : BitVec L`. -/
theorem blob_word {S : Sig} {w L hb hp x : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {mem : Nat → Nat} {b : S.Base} {v : S.den b} {bv : BitVec L}
    (h0 : 0 < L) (hLw : L ≤ w) (henc : enc b v = BitCodec.encode bv)
    (h : Repr w enc hb hp mem (.base b) v x) :
    x + 2 ≤ hp ∧ bv.toNat = mem (x + 1) % 2 ^ L := by
  simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr, BlobAt, henc,
    encode_bitVec_length] at h
  obtain ⟨-, -, -, -, hxp, hunp⟩ := h
  rw [wordsFor_one h0 hLw] at hxp
  rw [unpackWords_one mem (x + 1) h0 hLw, wordBits_take_encode hLw (mem (x + 1))] at hunp
  have hbv : BitVec.ofNat L (mem (x + 1)) = bv :=
    (Computational.Proofs.MainSecurity.BitCodecProofs.BitCodec.embedding
      (Computational.Proofs.MainSecurity.BitCodecProofs.lawfulBitCodec_bitVec L)).inj' hunp
  exact ⟨by omega, by rw [← hbv, BitVec.toNat_ofNat]⟩

private theorem ld1_setup {S : Sig} {w L hb dst room K : Nat}
    {enc : (b : S.Base) → S.den b → List Bool} {b : S.Base} (bv : S.den b → BitVec L)
    (h0 : 0 < L) (hLw : L ≤ w) (henc : ∀ v, enc b v = BitCodec.encode (bv v))
    (c : RAMCfg numRegs) (v : S.den b) (hroom : 2 ≤ room)
    (hk : ∀ k, k < room → Fits w (dst + k) ∧ Fits w (c.data.regs regFp + (dst + k)))
    (hj : ∀ j, j ≤ K → Fits w (c.data.regs regHp + j))
    (hrep : Repr w enc hb (c.data.regs regHp) c.data.mem (.base b) v
      (c.data.mem (c.data.regs regFp + (dst + 1)))) :
    let x := c.data.mem (c.data.regs regFp + (dst + 1))
    Fits w dst ∧ Fits w (c.data.regs regFp + dst) ∧ (bv v).toNat = c.data.mem (x + 1) % 2 ^ L ∧
    SafeAll w (ld1Code dst) c ∧ (execs (ld1Code dst) c).data.regs r2 = c.data.mem (x + 1) ∧
    Pres c (execs (ld1Code dst) c) := by
  obtain ⟨hfd0, hfa0⟩ := hk 0 (by omega); simp only [Nat.add_zero] at hfd0 hfa0
  obtain ⟨hfd1, hfa1⟩ := hk 1 (by omega)
  have hhp : Fits w (c.data.regs regHp) := by simpa using hj 0 (Nat.zero_le _)
  obtain ⟨hx2, hval⟩ := blob_word h0 hLw (henc v) hrep
  obtain ⟨hld, hA, hpres⟩ := ld1_facts dst c hfd1 hfa1 (fits_le (by omega) hfd1) (fits_le (by omega) hhp)
  exact ⟨hfd0, hfa0, hval, hld, hA, hpres⟩

private theorem ld2_setup {S : Sig} {w L hb dst room K : Nat}
    {enc : (b : S.Base) → S.den b → List Bool} {b : S.Base} (bv : S.den b → BitVec L)
    (h0 : 0 < L) (hLw : L ≤ w) (henc : ∀ v, enc b v = BitCodec.encode (bv v))
    (c : RAMCfg numRegs) (v : S.den b × S.den b) (hroom : 2 ≤ room)
    (hk : ∀ k, k < room → Fits w (dst + k) ∧ Fits w (c.data.regs regFp + (dst + k)))
    (hj : ∀ j, j ≤ K → Fits w (c.data.regs regHp + j))
    (hrep : Repr w enc hb (c.data.regs regHp) c.data.mem (.prod (.base b) (.base b)) v
      (c.data.mem (c.data.regs regFp + (dst + 1)))) :
    let x := c.data.mem (c.data.regs regFp + (dst + 1))
    Fits w dst ∧ Fits w (c.data.regs regFp + dst) ∧ Fits w 1 ∧
    (bv v.1).toNat = c.data.mem (c.data.mem x + 1) % 2 ^ L ∧
    (bv v.2).toNat = c.data.mem (c.data.mem (x + 1) + 1) % 2 ^ L ∧
    SafeAll w (ld2Code dst) c ∧
    (execs (ld2Code dst) c).data.regs r2 = c.data.mem (c.data.mem x + 1) ∧
    (execs (ld2Code dst) c).data.regs r3 = c.data.mem (c.data.mem (x + 1) + 1) ∧
    Pres c (execs (ld2Code dst) c) := by
  obtain ⟨hfd0, hfa0⟩ := hk 0 (by omega); simp only [Nat.add_zero] at hfd0 hfa0
  obtain ⟨hfd1, hfa1⟩ := hk 1 (by omega)
  have hf1 : Fits w 1 := fits_le (by omega) hfd1
  have hhp : Fits w (c.data.regs regHp) := by simpa using hj 0 (Nat.zero_le _)
  obtain ⟨-, -, hx2, hrep1, hrep2⟩ := hrep
  obtain ⟨hpa2, hva⟩ := blob_word h0 hLw (henc v.1) hrep1
  obtain ⟨hpb2, hvb⟩ := blob_word h0 hLw (henc v.2) hrep2
  obtain ⟨hld, hA, hB, hpres⟩ := ld2_facts dst c hfd1 hfa1 (fits_le (by omega) hfd1) hf1
    (fits_le (by omega) hhp) (fits_le (by omega) hhp) (fits_le (by omega) hhp) (fits_le (by omega) hhp)
  exact ⟨hfd0, hfa0, hf1, hva, hvb, hld, hA, hB, hpres⟩

private theorem ld1_store_hF {S : Sig} {w L : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {b : S.Base} (bv : S.den b → BitVec L) (h0 : 0 < L) (hLw : L ≤ w)
    (henc : ∀ v, enc b v = BitCodec.encode (bv v))
    (hb dst room : Nat) (c : RAMCfg numRegs) (v : S.den b) (out : Nat)
    (hout : out = (bv v).toNat) (hroom : 2 ≤ room)
    (hk : ∀ k, k < room → Fits w (dst + k) ∧ Fits w (c.data.regs regFp + (dst + k)))
    (hj : ∀ j, j ≤ 17 → Fits w (c.data.regs regHp + j)) (_hb0 : 0 < hb)
    (_hfb : c.data.regs regFp + dst + room ≤ hb) (_hbh : hb ≤ c.data.regs regHp)
    (hrep : Repr w enc hb (c.data.regs regHp) c.data.mem (.base b) v
      (c.data.mem (c.data.regs regFp + (dst + 1)))) :
    SafeAll w (toNatFin w L dst) c ∧
    FinPost w enc .nat hb dst 17 out c (execs (toNatFin w L dst) c) := by
  obtain ⟨hfd0, hfa0, hval, hld, hA, hpres⟩ := ld1_setup bv h0 hLw henc c v hroom hk hj hrep
  have houtF : Fits w out := by
    have := (bv v).isLt; have : (2 : Nat) ^ L ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hLw
    unfold Fits; omega
  exact swStore_spec (enc := enc) (t := .nat) (ld1Code dst) L (nilBody w L) hb dst out c
    _ _ h0 hLw hld hA rfl hpres hfd0 hfa0 trivial (fun _ _ => ⟨by rw [hout, hval], houtF⟩)

private theorem ld2_lt_hF {S : Sig} {w L : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {b : S.Base} (bv : S.den b → BitVec L) (h0 : 0 < L) (hLw : L ≤ w)
    (henc : ∀ v, enc b v = BitCodec.encode (bv v))
    (hb dst room : Nat) (c : RAMCfg numRegs) (v : S.den b × S.den b) (out : Bool)
    (hout : out = decide (bv v.1 < bv v.2)) (hroom : 2 ≤ room)
    (hk : ∀ k, k < room → Fits w (dst + k) ∧ Fits w (c.data.regs regFp + (dst + k)))
    (hj : ∀ j, j ≤ 28 → Fits w (c.data.regs regHp + j)) (_hb0 : 0 < hb)
    (_hfb : c.data.regs regFp + dst + room ≤ hb) (_hbh : hb ≤ c.data.regs regHp)
    (hrep : Repr w enc hb (c.data.regs regHp) c.data.mem (.prod (.base b) (.base b)) v
      (c.data.mem (c.data.regs regFp + (dst + 1)))) :
    SafeAll w (ltFinW w L dst) c ∧
    FinPost w enc .bool hb dst 28 out c (execs (ltFinW w L dst) c) := by
  obtain ⟨hfd0, hfa0, hf1, hva, hvb, hld, hA, hB, hpres⟩ := ld2_setup bv h0 hLw henc c v hroom hk hj hrep
  have hmodB : Fits w (c.data.mem (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1) + 1) % 2 ^ L) := by
    have := Nat.mod_lt (c.data.mem (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1) + 1)) (Nat.two_pow_pos L)
    have : (2 : Nat) ^ L ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hLw
    unfold Fits; omega
  exact swStore_spec (enc := enc) (t := .bool) (ld2Code dst) L (ltBody w L) hb dst out c
    _ _ h0 hLw hld hA hB hpres hfd0 hfa0 ⟨hmodB, hf1⟩
    (fun _ _ => by simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr, hout, BitVec.lt_def, hva, hvb, decide_eq_true_eq])

private theorem ld2_box_hF {S : Sig} {w L : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {b : S.Base} {P : Nat → Nat → Prop} {f : Nat → Nat → Nat} (body : Body w L P f)
    (F : Nat → List (RAMInstr numRegs))
    (hF_def : ∀ dst, F dst = ld2Code dst ++ maskCode L ++ body.ops ++ boxCode ++ storeSlot r5 r4 dst)
    (hK : ∀ dst, (F dst).length = 42) (hw : 64 ≤ w) (h0 : 0 < L) (hL64 : L ≤ 64)
    (hP : ∀ x y, x < 2 ^ L → y < 2 ^ L → P x y) (bv : S.den b → BitVec L)
    (henc : ∀ v, enc b v = BitCodec.encode (bv v))
    (hb dst room : Nat) (c : RAMCfg numRegs) (v : S.den b × S.den b) (out : S.den b)
    (hout : enc b out = BitCodec.encode (BitVec.ofNat L (f (bv v.1).toNat (bv v.2).toNat)))
    (hroom : 2 ≤ room)
    (hk : ∀ k, k < room → Fits w (dst + k) ∧ Fits w (c.data.regs regFp + (dst + k)))
    (hj : ∀ j, j ≤ 42 → Fits w (c.data.regs regHp + j)) (hb0 : 0 < hb)
    (hfb : c.data.regs regFp + dst + room ≤ hb) (hbh : hb ≤ c.data.regs regHp)
    (hrep : Repr w enc hb (c.data.regs regHp) c.data.mem (.prod (.base b) (.base b)) v
      (c.data.mem (c.data.regs regFp + (dst + 1)))) :
    SafeAll w (F dst) c ∧ FinPost w enc (.base b) hb dst 42 out c (execs (F dst) c) := by
  have hLw : L ≤ w := by omega
  obtain ⟨hfd0, hfa0, -, hva, hvb, hld, hA, hB, hpres⟩ := ld2_setup bv h0 hLw henc c v hroom hk hj hrep
  have hspec := swBox_spec (enc := enc) (t := .base b) (ld2Code dst) L body hb dst out c
    _ _ h0 hLw hld hA hB hpres hfd0 hfa0 (hj 2 (by omega)) hb0 hbh (by omega)
    (hP _ _ (Nat.mod_lt _ (Nat.two_pow_pos L)) (Nat.mod_lt _ (Nat.two_pow_pos L)))
    (fun hp' mem' p hp0 hbp hp2 hL hm1 => by
      rw [← hva, ← hvb] at hm1
      exact wordBlob_repr hout h0 hLw (fits_of_le64 hw hL64) hp0 hbp hp2 hL hm1)
  rw [← hF_def dst, hK dst] at hspec; exact hspec

private theorem ld1_box8_hF {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {b cSort : S.Base} (hw : 64 ≤ w)
    (bv : S.den b → BitVec 64) (henc : ∀ v, enc b v = BitCodec.encode (bv v))
    (hb dst room : Nat) (c : RAMCfg numRegs) (v : S.den b) (out : S.den cSort)
    (hout : enc cSort out = BitCodec.encode ((bv v).truncate 8)) (hroom : 2 ≤ room)
    (hk : ∀ k, k < room → Fits w (dst + k) ∧ Fits w (c.data.regs regFp + (dst + k)))
    (hj : ∀ j, j ≤ 24 → Fits w (c.data.regs regHp + j)) (hb0 : 0 < hb)
    (hfb : c.data.regs regFp + dst + room ≤ hb) (hbh : hb ≤ c.data.regs regHp)
    (hrep : Repr w enc hb (c.data.regs regHp) c.data.mem (.base b) v
      (c.data.mem (c.data.regs regFp + (dst + 1)))) :
    SafeAll w (trunc8FinW w dst) c ∧
    FinPost w enc (.base cSort) hb dst 24 out c (execs (trunc8FinW w dst) c) := by
  obtain ⟨hfd0, hfa0, hval, hld, hA, hpres⟩ := ld1_setup bv (by norm_num) hw henc c v hroom hk hj hrep
  have htr : (bv v).truncate 8 = BitVec.ofNat 8 (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1) % 2 ^ 8) := by
    apply BitVec.eq_of_toNat_eq
    change ((bv v).setWidth 8).toNat = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hval, Nat.mod_mod_of_dvd _ ⟨2 ^ 56, by norm_num⟩, Nat.mod_mod]
  exact swBox_spec (enc := enc) (t := .base cSort) (ld1Code dst) 8 (nilBody w 8) hb dst out c
    _ _ (by norm_num) (by omega) hld hA rfl hpres hfd0 hfa0 (hj 2 (by omega)) hb0 hbh (by omega) trivial
    (fun hp' mem' p hp0 hbp hp2 hL hm1 =>
      wordBlob_repr (hout.trans (congrArg BitCodec.encode htr)) (by norm_num) (by omega)
        (fits_of_le64 hw (by norm_num)) hp0 hbp hp2 hL hm1)

private theorem bv_add_eq {L : Nat} (a b : BitVec L) :
    BitCodec.encode (a + b) = BitCodec.encode (BitVec.ofNat L ((a.toNat + b.toNat) % 2 ^ L)) := by
  congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem bv_sub_eq {L : Nat} (a b : BitVec L) :
    BitCodec.encode (a - b) = BitCodec.encode (BitVec.ofNat L ((2 ^ L - b.toNat + a.toNat) % 2 ^ L)) := by
  congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]

private theorem addSub_side {w L : Nat} (h0 : 0 < L) (hLw : L ≤ w) (x y : Nat)
    (hx : x < 2 ^ L) (hy : y < 2 ^ L) : x < 2 ^ L ∧ y < 2 ^ L ∧ 2 ≤ 2 ^ L ∧ 2 ^ L ≤ 2 ^ w :=
  ⟨hx, hy, Nat.le_self_pow (by omega) 2, Nat.pow_le_pow_right (by norm_num) hLw⟩

/-! ## 3. Code width (`FinW N ... K 2 16`) -/

private def maskTail : List (RAMInstr numRegs) :=
  [.bin .sub q8 q7 q6, .bin .shiftLeft q9 q6 q8,
    .bin .sub q10 q9 q6, .bin .add q10 q10 q9, .bin .and r2 r2 q10, .bin .and r3 r3 q10]

private theorem finW_sw {N K L : Nat} (hN : 15 ≤ N) (hbits : 2 * bits L + 2 ≤ 16)
    (F pre post : Nat → List (RAMInstr numRegs))
    (hlen : ∀ dst, (F dst).length = K)
    (hsplit : ∀ dst, F dst = pre dst ++ [.const q7 L, .const q6 1] ++ post dst)
    (hpre : ∀ dst, dst + 2 ≤ N → SmallP N (pre dst)) (hpost : ∀ dst, dst + 2 ≤ N → SmallP N (post dst)) :
    FinW N (fun _ dst _ => F dst) K 2 16 := by
  intro _ dst _ hd _
  refine ⟨hlen dst, le_trans ?_ hbits⟩
  beta_reduce; rw [hsplit dst]
  exact wideSum_lit hN q7 L (hpre dst hd) (by simp only [SmallF]; omega) (hpost dst hd)

private theorem smallP_ld1 {N dst : Nat} (hN : 15 ≤ N) (hd : dst + 2 ≤ N) : SmallP N (ld1Code dst) := by
  simp only [ld1Code, loadSlot, loadOff, List.cons_append, List.nil_append, SmallP, SmallF, true_and, and_true]; omega

private theorem smallP_ld2 {N dst : Nat} (hN : 15 ≤ N) (hd : dst + 2 ≤ N) : SmallP N (ld2Code dst) := by
  simp only [ld2Code, loadSlot, loadOff, List.cons_append, List.nil_append, SmallP, SmallF, true_and, and_true]; omega

private theorem finW_toNat {N : Nat} (hN : 15 ≤ N) (w L : Nat) (hbits : 2 * bits L + 2 ≤ 16) :
    FinW N (fun _ dst _ => toNatFin w L dst) 17 2 16 :=
  finW_sw hN hbits _ ld1Code (fun dst => maskTail ++ storeSlot r2 r4 dst) (toNatFin_length w L)
    (fun _ => by simp [toNatFin, maskCode, maskTail, nilBody, List.append_assoc]) (fun _ hd => smallP_ld1 hN hd)
    (fun _ hd => by simp only [maskTail, storeSlot, List.cons_append, List.nil_append, SmallP, SmallF, true_and, and_true]; omega)
private theorem finW_lt {N : Nat} (hN : 15 ≤ N) (w L : Nat) (hbits : 2 * bits L + 2 ≤ 16) :
    FinW N (fun _ dst _ => ltFinW w L dst) 28 2 16 :=
  finW_sw hN hbits _ ld2Code (fun dst => maskTail ++ (ltBody w L).ops ++ storeSlot r2 r4 dst) (ltFinW_length w L)
    (fun _ => by simp [ltFinW, maskCode, maskTail, List.append_assoc]) (fun _ hd => smallP_ld2 hN hd)
    (fun _ hd => by simp only [maskTail, ltBody, storeSlot, List.cons_append, List.nil_append, SmallP, SmallF, true_and, and_true]; omega)
private theorem finW_add {N : Nat} (hN : 15 ≤ N) (w L : Nat) (hbits : 2 * bits L + 2 ≤ 16) :
    FinW N (fun _ dst _ => addFinW w L dst) 42 2 16 :=
  finW_sw hN hbits _ ld2Code (fun dst => maskTail ++ (addBody w L).ops ++ boxCode ++ storeSlot r5 r4 dst) (addFinW_length w L)
    (fun _ => by simp [addFinW, maskCode, maskTail, List.append_assoc]) (fun _ hd => smallP_ld2 hN hd)
    (fun _ hd => by simp only [maskTail, addBody, boxCode, storeSlot, List.cons_append, List.nil_append, SmallP, SmallF, true_and, and_true]; omega)
private theorem finW_sub {N : Nat} (hN : 15 ≤ N) (w L : Nat) (hbits : 2 * bits L + 2 ≤ 16) :
    FinW N (fun _ dst _ => subFinW w L dst) 42 2 16 :=
  finW_sw hN hbits _ ld2Code (fun dst => maskTail ++ (subBody w L).ops ++ boxCode ++ storeSlot r5 r4 dst) (subFinW_length w L)
    (fun _ => by simp [subFinW, maskCode, maskTail, List.append_assoc]) (fun _ hd => smallP_ld2 hN hd)
    (fun _ hd => by simp only [maskTail, subBody, boxCode, storeSlot, List.cons_append, List.nil_append, SmallP, SmallF, true_and, and_true]; omega)
private theorem finW_trunc8 {N : Nat} (hN : 15 ≤ N) (w : Nat) :
    FinW N (fun _ dst _ => trunc8FinW w dst) 24 2 16 :=
  finW_sw hN (by rw [bits_8]; omega) _ ld1Code (fun dst => maskTail ++ boxCode ++ storeSlot r5 r4 dst) (trunc8FinW_length w)
    (fun _ => by simp [trunc8FinW, maskCode, maskTail, nilBody, List.append_assoc]) (fun _ hd => smallP_ld1 hN hd)
    (fun _ hd => by simp only [maskTail, boxCode, storeSlot, List.cons_append, List.nil_append, SmallP, SmallF, true_and, and_true]; omega)

section Table

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

@[expose] def atomicScalarWordTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .pu32ToNat => some (swOp (O := atomicPureOps ℓ Pt) .pu32ToNat (toNatFin w 32) 17)
  | .u8ToNat => some (swOp (O := atomicPureOps ℓ Pt) .u8ToNat (toNatFin w 8) 17)
  | .u8Lt => some (swOp (O := atomicPureOps ℓ Pt) .u8Lt (ltFinW w 8) 28)
  | .u32ToNat => some (swOp (O := atomicPureOps ℓ Pt) .u32ToNat (toNatFin w 32) 17)
  | .u32Lt => some (swOp (O := atomicPureOps ℓ Pt) .u32Lt (ltFinW w 32) 28)
  | .u32Add => some (swOp (O := atomicPureOps ℓ Pt) .u32Add (addFinW w 32) 42)
  | .u32Sub => some (swOp (O := atomicPureOps ℓ Pt) .u32Sub (subFinW w 32) 42)
  | .u64ToNat => some (swOp (O := atomicPureOps ℓ Pt) .u64ToNat (toNatFin w 64) 17)
  | .u64Lt => some (swOp (O := atomicPureOps ℓ Pt) .u64Lt (ltFinW w 64) 28)
  | .u64Add => some (swOp (O := atomicPureOps ℓ Pt) .u64Add (addFinW w 64) 42)
  | .u64Sub => some (swOp (O := atomicPureOps ℓ Pt) .u64Sub (subFinW w 64) 42)
  | .u64Trunc8 => some (swOp (O := atomicPureOps ℓ Pt) .u64Trunc8 (trunc8FinW w) 24)
  | _ => none

theorem atomicScalarWordTbl_OK (w B : Nat) (hw : 64 ≤ w) :
    (atomicScalarWordTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B := by
  intro o io h
  unfold atomicScalarWordTbl at h; split at h <;> cases h
  · exact fun _ _ => gen_sw (O := atomicPureOps ℓ Pt) .pu32ToNat _ 17 (toNatFin_length w 32) (fun _ _ _ _ v => ld1_store_hF (S := atomicSig ℓ Pt) (b := .pu32) UInt32.toBitVec (by decide) (by omega) (fun _ => rfl) _ _ _ _ v v.toNat rfl)
  · exact fun _ _ => gen_sw (O := atomicPureOps ℓ Pt) .u8ToNat _ 17 (toNatFin_length w 8) (fun _ _ _ _ v => ld1_store_hF (S := atomicSig ℓ Pt) (b := .u8) id (by decide) (by omega) (fun _ => rfl) _ _ _ _ v v.toNat rfl)
  · exact fun _ _ => gen_sw (O := atomicPureOps ℓ Pt) .u8Lt _ 28 (ltFinW_length w 8) (fun _ _ _ _ v => ld2_lt_hF (S := atomicSig ℓ Pt) (b := .u8) id (by decide) (by omega) (fun _ => rfl) _ _ _ _ v (decide (v.1 < v.2)) rfl)
  · exact fun _ _ => gen_sw (O := atomicPureOps ℓ Pt) .u32ToNat _ 17 (toNatFin_length w 32) (fun _ _ _ _ v => ld1_store_hF (S := atomicSig ℓ Pt) (b := .u32) id (by decide) (by omega) (fun _ => rfl) _ _ _ _ v v.toNat rfl)
  · exact fun _ _ => gen_sw (O := atomicPureOps ℓ Pt) .u32Lt _ 28 (ltFinW_length w 32) (fun _ _ _ _ v => ld2_lt_hF (S := atomicSig ℓ Pt) (b := .u32) id (by decide) (by omega) (fun _ => rfl) _ _ _ _ v (decide (v.1 < v.2)) rfl)
  · exact fun _ _ => gen_sw (O := atomicPureOps ℓ Pt) .u32Add _ 42 (addFinW_length w 32) (fun _ _ _ _ v => ld2_box_hF (S := atomicSig ℓ Pt) (b := .u32) (addBody w 32) _ (fun _ => rfl) (addFinW_length w 32) hw (by decide) (by decide) (addSub_side (by decide) (by omega)) id (fun _ => rfl) _ _ _ _ v (v.1 + v.2) (bv_add_eq v.1 v.2))
  · exact fun _ _ => gen_sw (O := atomicPureOps ℓ Pt) .u32Sub _ 42 (subFinW_length w 32) (fun _ _ _ _ v => ld2_box_hF (S := atomicSig ℓ Pt) (b := .u32) (subBody w 32) _ (fun _ => rfl) (subFinW_length w 32) hw (by decide) (by decide) (addSub_side (by decide) (by omega)) id (fun _ => rfl) _ _ _ _ v (v.1 - v.2) (bv_sub_eq v.1 v.2))
  · exact fun _ _ => gen_sw (O := atomicPureOps ℓ Pt) .u64ToNat _ 17 (toNatFin_length w 64) (fun _ _ _ _ v => ld1_store_hF (S := atomicSig ℓ Pt) (b := .u64) id (by decide) (by omega) (fun _ => rfl) _ _ _ _ v v.toNat rfl)
  · exact fun _ _ => gen_sw (O := atomicPureOps ℓ Pt) .u64Lt _ 28 (ltFinW_length w 64) (fun _ _ _ _ v => ld2_lt_hF (S := atomicSig ℓ Pt) (b := .u64) id (by decide) (by omega) (fun _ => rfl) _ _ _ _ v (decide (v.1 < v.2)) rfl)
  · exact fun _ _ => gen_sw (O := atomicPureOps ℓ Pt) .u64Add _ 42 (addFinW_length w 64) (fun _ _ _ _ v => ld2_box_hF (S := atomicSig ℓ Pt) (b := .u64) (addBody w 64) _ (fun _ => rfl) (addFinW_length w 64) hw (by decide) (by decide) (addSub_side (by decide) (by omega)) id (fun _ => rfl) _ _ _ _ v (v.1 + v.2) (bv_add_eq v.1 v.2))
  · exact fun _ _ => gen_sw (O := atomicPureOps ℓ Pt) .u64Sub _ 42 (subFinW_length w 64) (fun _ _ _ _ v => ld2_box_hF (S := atomicSig ℓ Pt) (b := .u64) (subBody w 64) _ (fun _ => rfl) (subFinW_length w 64) hw (by decide) (by decide) (addSub_side (by decide) (by omega)) id (fun _ => rfl) _ _ _ _ v (v.1 - v.2) (bv_sub_eq v.1 v.2))
  · exact fun _ _ => gen_sw (O := atomicPureOps ℓ Pt) .u64Trunc8 _ 24 (trunc8FinW_length w) (fun _ _ _ _ v => ld1_box8_hF (S := atomicSig ℓ Pt) (b := .u64) (cSort := .u8) hw id (fun _ => rfl) _ _ _ _ v (v.truncate 8) rfl)

omit [BitCodec Pt] in
theorem atomicScalarWordTbl_covers (w : Nat) {o : AtomicPureOp}
    (h : o = .pu32ToNat ∨ o = .u8ToNat ∨ o = .u8Lt ∨ o = .u32ToNat ∨ o = .u32Lt ∨ o = .u32Add ∨
      o = .u32Sub ∨ o = .u64ToNat ∨ o = .u64Lt ∨ o = .u64Add ∨ o = .u64Sub ∨ o = .u64Trunc8) :
    (atomicScalarWordTbl ℓ Pt w).Covers o := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [InlineTbl.Covers, atomicScalarWordTbl]

omit [BitCodec Pt] in
private theorem atomicScalarWordTbl_info (w : Nat) {N : Nat} (hN : 15 ≤ N) {o : AtomicPureOp}
    {io : InlineOp (atomicPureOps ℓ Pt) o} (h : atomicScalarWordTbl ℓ Pt w o = some io) :
    ∃ (body : Nat → List (RAMInstr numRegs)) (k : Nat),
      io = swOp (O := atomicPureOps ℓ Pt) o body k ∧
      k ≤ 1377 * (atomicPureOps ℓ Pt).cost o ∧ k ≤ 48 ∧ FinW N (fun _ dst _ => body dst) k 2 16 := by
  unfold atomicScalarWordTbl at h; split at h <;> cases h
  · exact ⟨_, 17, rfl, by simp [AtomicPureOp.cost], by omega, finW_toNat hN w 32 (by rw [bits_32]; omega)⟩
  · exact ⟨_, 17, rfl, by simp [AtomicPureOp.cost], by omega, finW_toNat hN w 8 (by rw [bits_8]; omega)⟩
  · exact ⟨_, 28, rfl, by simp [AtomicPureOp.cost], by omega, finW_lt hN w 8 (by rw [bits_8]; omega)⟩
  · exact ⟨_, 17, rfl, by simp [AtomicPureOp.cost], by omega, finW_toNat hN w 32 (by rw [bits_32]; omega)⟩
  · exact ⟨_, 28, rfl, by simp [AtomicPureOp.cost], by omega, finW_lt hN w 32 (by rw [bits_32]; omega)⟩
  · exact ⟨_, 42, rfl, by simp [AtomicPureOp.cost], by omega, finW_add hN w 32 (by rw [bits_32]; omega)⟩
  · exact ⟨_, 42, rfl, by simp [AtomicPureOp.cost], by omega, finW_sub hN w 32 (by rw [bits_32]; omega)⟩
  · exact ⟨_, 17, rfl, by simp [AtomicPureOp.cost], by omega, finW_toNat hN w 64 (by rw [bits_64])⟩
  · exact ⟨_, 28, rfl, by simp [AtomicPureOp.cost], by omega, finW_lt hN w 64 (by rw [bits_64])⟩
  · exact ⟨_, 42, rfl, by simp [AtomicPureOp.cost], by omega, finW_add hN w 64 (by rw [bits_64])⟩
  · exact ⟨_, 42, rfl, by simp [AtomicPureOp.cost], by omega, finW_sub hN w 64 (by rw [bits_64])⟩
  · exact ⟨_, 24, rfl, by simp [AtomicPureOp.cost], by omega, finW_trunc8 hN w⟩

omit [BitCodec Pt] in
theorem atomicScalarWordTbl_bnd (w : Nat) {N : Nat} (hN : 15 ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicScalarWordTbl ℓ Pt w) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 48 N (fun _ => 16) where
  x_le o io h v := let ⟨_, _, hio, hk, _, _⟩ := atomicScalarWordTbl_info ℓ Pt w hN h; hio ▸ le_trans hk (Nat.le_add_right _ _)
  req_le o io h ra := let ⟨_, _, hio, _, _, _⟩ := atomicScalarWordTbl_info ℓ Pt w hN h; hio ▸ by show max 2 (ra + 1) ≤ ra + 7; omega
  len_le o io h la := let ⟨_, _, hio, _, hl, _⟩ := atomicScalarWordTbl_info ℓ Pt w hN h; hio ▸ by show la + _ ≤ la + 48; omega
  genW o io h ga la ra La hA := let ⟨_, _, hio, _, _, hfw⟩ := atomicScalarWordTbl_info ℓ Pt w hN h; hio ▸ by rw [Nat.add_comm]; exact genW_un hA hfw le_rfl

end Table

end Computational.Proofs.WordRAM.Compile.InlineScalarOps
