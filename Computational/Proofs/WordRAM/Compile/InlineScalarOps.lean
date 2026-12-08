/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineFinVal  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineConvOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.UnaryWord  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-! # Inline one-word scalar arithmetic and conversion entries (lane L1b) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineScalarOps

open _root_.MainSecurity (BitCodec RAMInstr RAMCfg Fits)
open _root_.ReductionDsl (Sig Ops AtomicPureOp AtomicSort atomicSig atomicPureOps)
open Interface (numRegs regHp regFp Repr BlobAt)
open Prims (execs storeSlot)
open Templates.Scalar (r2 r4 r5)
open Templates.UnaryWord (Body nilBody ltBody addBody subBody maskCode ld1Code ld2Code boxCode
  ld1_facts ld2_facts swStore_spec swBox_spec)
open ExprCompile (codeUn)
open InlineOps (InlineOp InlineTbl)
open InlineTblBnd (TblBnd)
open InlineConvOps (unaryStraight_both)
open InlineWordOps2 (fits_of_le64 wordsFor_one unpackWords_one wordBits_take_encode wordBlob_repr encode_bitVec_length)
open CodeSizeCompile (genW_un)
open MacroWord.Ser (sEnc)
open Touched.Basic (InstrsTouchedBelow InlineOp.OKT InlineTbl.OKT)

local notation "Cfg" => RAMCfg numRegs
local notation "Instr" => RAMInstr numRegs
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

@[expose] def swFin (ld body post : List Instr) (L : Nat) : List Instr := ld ++ maskCode L ++ body ++ post
@[expose] def swOp {S : Sig} {O : Ops S} (o : O.Op) (F : Nat → List Instr) (K : Nat) : InlineOp O o :=
  ⟨fun ga la => codeUn ga la (fun _ dst _ => F dst), (· + K), fun ra => max 2 (ra + 1), fun _ => K⟩

theorem fits_le {w a b : Nat} (hab : a ≤ b) (hb : Fits w b) : Fits w a := by unfold Fits at *; omega

theorem blob_word {S : Sig} {w L hb hp x : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {mem : Nat → Nat} {b : S.Base} {v : S.den b} {bv : BitVec L} (h0 : 0 < L) (hLw : L ≤ w)
    (henc : enc b v = BitCodec.encode bv) (h : Repr w enc hb hp mem (.base b) v x) :
    x + 2 ≤ hp ∧ bv.toNat = mem (x + 1) % 2 ^ L := by
  simp only [Interface.Repr, BlobAt, henc, encode_bitVec_length] at h
  obtain ⟨-, -, -, -, hxp, hunp⟩ := h; rw [wordsFor_one h0 hLw] at hxp
  rw [unpackWords_one mem (x + 1) h0 hLw, wordBits_take_encode hLw (mem (x + 1))] at hunp
  have hbv : BitVec.ofNat L (mem (x + 1)) = bv :=
    (MainSecurity.BitCodecProofs.BitCodec.embedding (MainSecurity.BitCodecProofs.lawfulBitCodec_bitVec L)).inj' hunp
  exact ⟨by omega, by rw [← hbv, BitVec.toNat_ofNat]⟩

section Table

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]
local notation "sE" => @sEnc (atomicSig ℓ Pt) _

@[expose] def atomicScalarWordTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .pu32ToNat => some (swOp (O := atomicPureOps ℓ Pt) .pu32ToNat (fun dst => swFin (ld1Code dst) (nilBody w 32).ops (storeSlot r2 r4 dst) 32) 17)
  | .u8ToNat => some (swOp (O := atomicPureOps ℓ Pt) .u8ToNat (fun dst => swFin (ld1Code dst) (nilBody w 8).ops (storeSlot r2 r4 dst) 8) 17)
  | .u8Lt => some (swOp (O := atomicPureOps ℓ Pt) .u8Lt (fun dst => swFin (ld2Code dst) (ltBody w 8).ops (storeSlot r2 r4 dst) 8) 28)
  | .u32ToNat => some (swOp (O := atomicPureOps ℓ Pt) .u32ToNat (fun dst => swFin (ld1Code dst) (nilBody w 32).ops (storeSlot r2 r4 dst) 32) 17)
  | .u32Lt => some (swOp (O := atomicPureOps ℓ Pt) .u32Lt (fun dst => swFin (ld2Code dst) (ltBody w 32).ops (storeSlot r2 r4 dst) 32) 28)
  | .u32Add => some (swOp (O := atomicPureOps ℓ Pt) .u32Add (fun dst => swFin (ld2Code dst) (addBody w 32).ops (boxCode ++ storeSlot r5 r4 dst) 32) 42)
  | .u32Sub => some (swOp (O := atomicPureOps ℓ Pt) .u32Sub (fun dst => swFin (ld2Code dst) (subBody w 32).ops (boxCode ++ storeSlot r5 r4 dst) 32) 42)
  | .u64ToNat => some (swOp (O := atomicPureOps ℓ Pt) .u64ToNat (fun dst => swFin (ld1Code dst) (nilBody w 64).ops (storeSlot r2 r4 dst) 64) 17)
  | .u64Lt => some (swOp (O := atomicPureOps ℓ Pt) .u64Lt (fun dst => swFin (ld2Code dst) (ltBody w 64).ops (storeSlot r2 r4 dst) 64) 28)
  | .u64Add => some (swOp (O := atomicPureOps ℓ Pt) .u64Add (fun dst => swFin (ld2Code dst) (addBody w 64).ops (boxCode ++ storeSlot r5 r4 dst) 64) 42)
  | .u64Sub => some (swOp (O := atomicPureOps ℓ Pt) .u64Sub (fun dst => swFin (ld2Code dst) (subBody w 64).ops (boxCode ++ storeSlot r5 r4 dst) 64) 42)
  | .u64Trunc8 => some (swOp (O := atomicPureOps ℓ Pt) .u64Trunc8 (fun dst => swFin (ld1Code dst) (nilBody w 8).ops (boxCode ++ storeSlot r5 r4 dst) 8) 24)
  | _ => none

private theorem sw_toNat_core {w L : Nat} {b : AtomicSort} (bv : (atomicSig ℓ Pt).den b → BitVec L)
    (h0 : 0 < L) (hLw : L ≤ w) (henc : ∀ v, sE b v = BitCodec.encode (bv v))
    (dst room _oF hb : Nat) (v : (atomicSig ℓ Pt).den b) (c : Cfg) (hrm : 2 ≤ room)
    (hInv : rfp c + dst + room ≤ hb ∧ 0 < hb ∧ hb ≤ rhp c ∧ Fits w (rhp c + 17))
    (hrep : Repr w sE hb (rhp c) (mm c) (.base b) v (mm c (rfp c + (dst + 1)))) :
    let F := swFin (ld1Code dst) (nilBody w L).ops (storeSlot r2 r4 dst) L
    Prims.SafeAll w F c ∧ InstrsTouchedBelow (rhp c + 17) F c ∧ Compose.FinPost w sE .nat hb dst 17 (bv v).toNat c (execs F c) := by
  obtain ⟨hdr, _, hbh, hfit⟩ := hInv; obtain ⟨hx2, hval⟩ := blob_word h0 hLw (henc v) hrep
  obtain ⟨hld, hldT, hA, hpres⟩ := ld1_facts (K := 17) dst c (by omega) hfit (by omega) (by omega)
  have hfn : Fits w (bv v).toNat := by have := (bv v).isLt; have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hLw; unfold Fits; omega
  exact swStore_spec (enc := sE) (t := .nat) (ld1Code dst) L (nilBody w L) hb dst 17 (bv v).toNat c _ _
    h0 hLw hld hldT hA rfl hpres hfit (by omega) trivial (fun _ _ => ⟨hval.symm, hfn⟩)

private theorem sw_lt_core {w L : Nat} {b : AtomicSort} (bv : (atomicSig ℓ Pt).den b → BitVec L)
    (h0 : 0 < L) (hLw : L ≤ w) (henc : ∀ v, sE b v = BitCodec.encode (bv v))
    (dst room _oF hb : Nat) (v : (atomicSig ℓ Pt).den b × (atomicSig ℓ Pt).den b) (c : Cfg) (hrm : 2 ≤ room)
    (hInv : rfp c + dst + room ≤ hb ∧ 0 < hb ∧ hb ≤ rhp c ∧ Fits w (rhp c + 28))
    (hrep : Repr w sE hb (rhp c) (mm c) (.prod (.base b) (.base b)) v (mm c (rfp c + (dst + 1)))) :
    let F := swFin (ld2Code dst) (ltBody w L).ops (storeSlot r2 r4 dst) L
    Prims.SafeAll w F c ∧ InstrsTouchedBelow (rhp c + 28) F c ∧ Compose.FinPost w sE .bool hb dst 28 (decide (bv v.1 < bv v.2)) c (execs F c) := by
  obtain ⟨hdr, _, hbh, hfit⟩ := hInv; obtain ⟨-, -, hx2, hr1, hr2⟩ := hrep
  obtain ⟨hpa2, hva⟩ := blob_word h0 hLw (henc v.1) hr1; obtain ⟨hpb2, hvb⟩ := blob_word h0 hLw (henc v.2) hr2
  obtain ⟨hld, hldT, hA, hB, hpres⟩ := ld2_facts (K := 28) dst c (by omega) hfit (by omega) (by omega) (by omega) (by omega)
  have hmodB : Fits w (mm c (mm c (mm c (rfp c + (dst + 1)) + 1) + 1) % 2 ^ L) := by
    have := Nat.mod_lt (mm c (mm c (mm c (rfp c + (dst + 1)) + 1) + 1)) (Nat.two_pow_pos L)
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hLw; unfold Fits; omega
  exact swStore_spec (enc := sE) (t := .bool) (ld2Code dst) L (ltBody w L) hb dst 28 (decide (bv v.1 < bv v.2)) c _ _
    h0 hLw hld hldT hA hB hpres hfit (by omega) ⟨hmodB, fits_le (by omega) hfit⟩
    (fun _ _ => by simp only [Interface.Repr, BitVec.lt_def, ← hva, ← hvb, decide_eq_true_eq])

private theorem sw_arith_core {w L : Nat} {P : Nat → Nat → Prop} {f : Nat → Nat → Nat}
    {b : AtomicSort} (bd : Body w L P f) (bv : (atomicSig ℓ Pt).den b → BitVec L)
    (op : (atomicSig ℓ Pt).den b → (atomicSig ℓ Pt).den b → (atomicSig ℓ Pt).den b)
    (hw : 64 ≤ w) (h0 : 0 < L) (hLw : L ≤ w) (hL64 : L ≤ 64) (hlen : bd.ops.length = 9)
    (henc : ∀ v, sE b v = BitCodec.encode (bv v)) (hside : ∀ x y, x < 2 ^ L → y < 2 ^ L → P x y)
    (hop : ∀ x y, sE b (op x y) = BitCodec.encode (BitVec.ofNat L (f (bv x).toNat (bv y).toNat)))
    (dst room _oF hb : Nat) (v : (atomicSig ℓ Pt).den b × (atomicSig ℓ Pt).den b) (c : Cfg) (hrm : 2 ≤ room)
    (hInv : rfp c + dst + room ≤ hb ∧ 0 < hb ∧ hb ≤ rhp c ∧ Fits w (rhp c + 42))
    (hrep : Repr w sE hb (rhp c) (mm c) (.prod (.base b) (.base b)) v (mm c (rfp c + (dst + 1)))) :
    let F := swFin (ld2Code dst) bd.ops (boxCode ++ storeSlot r5 r4 dst) L
    Prims.SafeAll w F c ∧ InstrsTouchedBelow (rhp c + 42) F c ∧ Compose.FinPost w sE (.base b) hb dst 42 (op v.1 v.2) c (execs F c) := by
  obtain ⟨hdr, hb0, hbh, hfit⟩ := hInv; obtain ⟨-, -, hx2, hr1, hr2⟩ := hrep
  obtain ⟨hpa2, hva⟩ := blob_word h0 hLw (henc v.1) hr1; obtain ⟨hpb2, hvb⟩ := blob_word h0 hLw (henc v.2) hr2
  obtain ⟨hld, hldT, hA, hB, hpres⟩ := ld2_facts (K := 42) dst c (by omega) hfit (by omega) (by omega) (by omega) (by omega)
  have heq : swFin (ld2Code dst) bd.ops (boxCode ++ storeSlot r5 r4 dst) L =
      ld2Code dst ++ maskCode L ++ bd.ops ++ boxCode ++ storeSlot r5 r4 dst := by simp only [swFin, List.append_assoc]
  have hlen' : (ld2Code dst ++ maskCode L ++ bd.ops ++ boxCode ++ storeSlot r5 r4 dst).length = 42 := by
    simp only [List.length_append, hlen, ld2Code, Prims.loadSlot, Prims.loadOff, maskCode, boxCode, storeSlot]; rfl
  have hsp := swBox_spec (enc := sE) (t := .base b) (ld2Code dst) L bd hb dst 42 (op v.1 v.2) c _ _
    h0 hLw hld hldT hA hB hpres hfit (by omega) (by omega) hb0 hbh (by omega)
    (hside _ _ (Nat.mod_lt _ (Nat.two_pow_pos L)) (Nat.mod_lt _ (Nat.two_pow_pos L)))
    (fun _ _ _ hp0 hbp hp2 hL hm1 => by rw [← hva, ← hvb] at hm1; exact wordBlob_repr (hop v.1 v.2) h0 hLw (fits_of_le64 hw hL64) hp0 hbp hp2 hL hm1)
  dsimp only at hsp; rw [hlen'] at hsp; exact heq.symm ▸ hsp

private theorem atomicScalarWordTbl_entry_both (w B : Nat) (hw : 64 ≤ w) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicScalarWordTbl ℓ Pt w o = some io) :
    io.OK w sE B ∧ InlineOp.OKT w sE B io := by
  have hside : ∀ L, 0 < L → L ≤ w → ∀ x y, x < 2 ^ L → y < 2 ^ L → x < 2 ^ L ∧ y < 2 ^ L ∧ 2 ≤ 2 ^ L ∧ 2 ^ L ≤ 2 ^ w :=
    fun L h0 hLw _ _ hx hy => ⟨hx, hy, Nat.le_self_pow (by omega) 2, Nat.pow_le_pow_right (by norm_num) hLw⟩
  have hadd : ∀ {L} (x y : BitVec L), BitCodec.encode (x + y) = BitCodec.encode (BitVec.ofNat L ((x.toNat + y.toNat) % 2 ^ L)) :=
    fun x y => congrArg BitCodec.encode (BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]))
  have hsub : ∀ {L} (x y : BitVec L), BitCodec.encode (x - y) = BitCodec.encode (BitVec.ofNat L ((2 ^ L - y.toNat + x.toNat) % 2 ^ L)) :=
    fun x y => congrArg BitCodec.encode (BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_sub, BitVec.toNat_ofNat]))
  let mk {o : AtomicPureOp} (F : Nat → List Instr) (K : Nat) (hl : ∀ d, (F d).length = K) (hs : ∀ d, Touched.Basic.isSimpleAll (F d) = true) :=
    unaryStraight_both (O := atomicPureOps ℓ Pt) (enc := sE) (w := w) (B := B) (o := o) (fun d _ => F d) K (fun d _ => hl d) (fun d _ => hs d) (fun _ => K) (fun _ => le_rfl)
  cases o with
  | pu32ToNat => cases h; exact mk _ 17 (fun _ => rfl) (fun _ => rfl) (sw_toNat_core ℓ Pt (L := 32) (b := .pu32) UInt32.toBitVec (by decide) (by omega) (fun _ => rfl))
  | u8ToNat => cases h; exact mk _ 17 (fun _ => rfl) (fun _ => rfl) (sw_toNat_core ℓ Pt (L := 8) (b := .u8) id (by decide) (by omega) (fun _ => rfl))
  | u8Lt => cases h; exact mk _ 28 (fun _ => rfl) (fun _ => rfl) (sw_lt_core ℓ Pt (L := 8) (b := .u8) id (by decide) (by omega) (fun _ => rfl))
  | u32ToNat => cases h; exact mk _ 17 (fun _ => rfl) (fun _ => rfl) (sw_toNat_core ℓ Pt (L := 32) (b := .u32) id (by decide) (by omega) (fun _ => rfl))
  | u32Lt => cases h; exact mk _ 28 (fun _ => rfl) (fun _ => rfl) (sw_lt_core ℓ Pt (L := 32) (b := .u32) id (by decide) (by omega) (fun _ => rfl))
  | u32Add => cases h; exact mk _ 42 (fun _ => rfl) (fun _ => rfl) (sw_arith_core ℓ Pt (b := .u32) (addBody w 32) id (· + ·) hw (by decide) (by omega) (by decide) rfl (fun _ => rfl) (hside 32 (by decide) (by omega)) hadd)
  | u32Sub => cases h; exact mk _ 42 (fun _ => rfl) (fun _ => rfl) (sw_arith_core ℓ Pt (b := .u32) (subBody w 32) id (· - ·) hw (by decide) (by omega) (by decide) rfl (fun _ => rfl) (hside 32 (by decide) (by omega)) hsub)
  | u64ToNat => cases h; exact mk _ 17 (fun _ => rfl) (fun _ => rfl) (sw_toNat_core ℓ Pt (L := 64) (b := .u64) id (by decide) hw (fun _ => rfl))
  | u64Lt => cases h; exact mk _ 28 (fun _ => rfl) (fun _ => rfl) (sw_lt_core ℓ Pt (L := 64) (b := .u64) id (by decide) hw (fun _ => rfl))
  | u64Add => cases h; exact mk _ 42 (fun _ => rfl) (fun _ => rfl) (sw_arith_core ℓ Pt (b := .u64) (addBody w 64) id (· + ·) hw (by decide) hw (by decide) rfl (fun _ => rfl) (hside 64 (by decide) hw) hadd)
  | u64Sub => cases h; exact mk _ 42 (fun _ => rfl) (fun _ => rfl) (sw_arith_core ℓ Pt (b := .u64) (subBody w 64) id (· - ·) hw (by decide) hw (by decide) rfl (fun _ => rfl) (hside 64 (by decide) hw) hsub)
  | u64Trunc8 =>
    cases h; exact mk _ 24 (fun _ => rfl) (fun _ => rfl) fun dst room _ hb v c hrm ⟨hdr, hb0, hbh, hfit⟩ hrep => by
      obtain ⟨hx2, hval⟩ := blob_word (bv := v) (by decide) hw rfl hrep
      obtain ⟨hld, hldT, hA, hpres⟩ := ld1_facts (K := 24) dst c (by omega) hfit (by omega) (by omega)
      have ht : v.truncate 8 = BitVec.ofNat 8 (mm c (mm c (rfp c + (dst + 1)) + 1) % 2 ^ 8) :=
        BitVec.eq_of_toNat_eq (by
          change (v.setWidth 8).toNat = _
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hval, Nat.mod_mod_of_dvd _ ⟨2 ^ 56, by norm_num⟩, Nat.mod_mod])
      have heq : swFin (ld1Code dst) (nilBody w 8).ops (boxCode ++ storeSlot r5 r4 dst) 8 =
          ld1Code dst ++ maskCode 8 ++ (nilBody w 8).ops ++ boxCode ++ storeSlot r5 r4 dst := by simp only [swFin, List.append_assoc]
      exact heq ▸ swBox_spec (enc := sE) (t := .base .u8) (ld1Code dst) 8 (nilBody w 8) hb dst 24 (v.truncate 8) c _ _
        (by norm_num) (by omega) hld hldT hA rfl hpres hfit (by omega) (by omega) hb0 hbh (by omega) trivial
        (fun _ _ _ hp0 hbp hp2 hL hm1 => wordBlob_repr (congrArg BitCodec.encode ht) (by norm_num) (by omega) (fits_of_le64 hw (by norm_num)) hp0 hbp hp2 hL hm1)
  | _ => cases h

theorem atomicScalarWordTbl_OK (w B : Nat) (hw : 64 ≤ w) : (atomicScalarWordTbl ℓ Pt w).OK w sE B :=
  fun o io h => (atomicScalarWordTbl_entry_both ℓ Pt w B hw o io h).1
theorem atomicScalarWordTbl_OKT (w B : Nat) (hw : 64 ≤ w) : InlineTbl.OKT w sE B (atomicScalarWordTbl ℓ Pt w) :=
  fun o io h => (atomicScalarWordTbl_entry_both ℓ Pt w B hw o io h).2

omit [BitCodec Pt] in
theorem atomicScalarWordTbl_covers (w : Nat) {o : AtomicPureOp}
    (h : o = .pu32ToNat ∨ o = .u8ToNat ∨ o = .u8Lt ∨ o = .u32ToNat ∨ o = .u32Lt ∨ o = .u32Add ∨
      o = .u32Sub ∨ o = .u64ToNat ∨ o = .u64Lt ∨ o = .u64Add ∨ o = .u64Sub ∨ o = .u64Trunc8) :
    (atomicScalarWordTbl ℓ Pt w).Covers o := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Option.some_ne_none _

omit [BitCodec Pt] in
theorem atomicScalarWordTbl_bnd (w : Nat) {N : Nat} (hN : 15 ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicScalarWordTbl ℓ Pt w) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 48 N (fun _ => 16) :=
  TblBnd.of_entry fun o _ h => by
    cases o with
    | pu32ToNat | u8ToNat | u8Lt | u32ToNat | u32Lt | u32Add | u32Sub | u64ToNat | u64Lt | u64Add | u64Sub | u64Trunc8 =>
      cases h
      exact ⟨fun _ => le_trans (by simp [swOp, AtomicPureOp.cost]) (Nat.le_add_right _ _),
        fun ra => by show max 2 (ra + 1) ≤ ra + 7; omega, fun la => by show la + _ ≤ la + 48; omega,
        fun ga la ra La hA => by
          rw [Nat.add_comm]; dsimp only [swOp]
          exact genW_un (rf := 2) hA (fun _ _ _ hd _ => ⟨rfl, by beta_reduce; dsimp only [nilBody, ltBody, addBody, subBody]; widesum_auto⟩) le_rfl⟩
    | _ => cases h

end Table
end Computational.Proofs.WordRAM.Compile.InlineScalarOps
