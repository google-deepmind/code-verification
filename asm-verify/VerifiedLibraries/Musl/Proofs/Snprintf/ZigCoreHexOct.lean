/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreEnv
public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreEpilogue

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.StackFrame
import ProofLib.Core.BV.Solve

/-!
# Hexadecimal (`%x`/`%X`), Pointer (`%p`), & Octal (`%o`) Arms of Zig/Musl `printf_core`
(`VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreHexOct`)

Verifies the `%x`, `%X`, `%p`, and `%o` conversion arms of Zig 0.17.1 / musl 1.2.5 `printf_core`
on ProofLib V5 `MidProg` (`CoreWpBlk`), discharging each arm through `core_num_epilogue_ok` at
`bNumEpilogue` (`b215`, `0x0e9c`) and reclaiming `[ab 0 + 384]` via `coreArg_downgrade`:
- `core_arm_hex_ok`: `bArmHex` (`b152`, `0x0988`) for `%x` and `%X` across all integer lengths,
  flags (including `#` `0x`/`0X` alt-form), width, and precision.
- `core_arm_ptr_ok`: `bArmPtr` (`b151`, `0x0974`) for `%p` (both `prec = none` and `prec = some p`,
  both `NULL` and nonzero pointers), falling through into `bArmHex`.
- `core_arm_oct_ok`: `bArmOct` (`b129`, `0x086c`) for `%o` across all integer lengths, flags
  (including `#` alt-form on zero and nonzero values with `prec = none`/`some 0`/`some p`),
  width, and precision.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Snprintf.Zig

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.ZigSnprintfPrintfCoreV4

local macro "anyWpBlk" onExit:term:arg ext:term:arg ab:term:arg post:term:arg blk:term:arg args:term:arg : term =>
  `(wpBlockTerm (progArch arm64V4Arch .erased printfCoreProg $ext { tlsBase := 0#64 } (fun o _ => $onExit o))
      .erased $ext { tlsBase := 0#64 } zigPrintfCore_l2 $ab $post $post (fun o _ => $onExit o) $blk $args)

/-! ## 1. Public Entry Argument Builders (`bArmHex`, `bArmPtr`, `bArmOct`) -/

public section

/-- Exact 11-value argument list for `bArmHex` (`b152`, `off=0x0988`, `%x` / `%X`). -/
@[expose] def coreArmHexArgs (cnt : Nat) (fAddr sPtr fp : BitVec 64) (v8 : BitVec 128)
    (cntRem : BitVec 64) (flNorm : FmtFlags) (xp : Bool) (convByte : BitVec 8)
    (w : Nat) (pVal : BitVec 32) : List Val :=
  [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr, Val.int .w64 sPtr, Val.int .w64 fp,
   Val.v128 v8, Val.int .w64 cntRem, Val.int .w64 (flNorm.toMask.zeroExtend 64),
   Val.int .w64 (if xp then 1#64 else 0#64), Val.int .w64 (convByte.zeroExtend 64),
   Val.int .w64 (BitVec.ofNat 64 w), Val.int .w64 (pVal.zeroExtend 64)]

/-- Exact 10-value argument list for `bArmPtr` (`b151`, `off=0x0974`, `%p`). -/
@[expose] def coreArmPtrArgs (cnt : Nat) (fAddr sPtr fp : BitVec 64) (v8 : BitVec 128)
    (cntRem : BitVec 64) (flNorm : FmtFlags) (xp : Bool)
    (w : Nat) (pVal : BitVec 32) : List Val :=
  [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr, Val.int .w64 sPtr, Val.int .w64 fp,
   Val.v128 v8, Val.int .w64 cntRem, Val.int .w64 (flNorm.toMask.zeroExtend 64),
   Val.int .w64 (if xp then 1#64 else 0#64),
   Val.int .w64 (BitVec.ofNat 64 w), Val.int .w64 (pVal.zeroExtend 64)]

/-- Exact 10-value argument list for `bArmOct` (`b129`, `off=0x086c`, `%o`). -/
@[expose] def coreArmOctArgs (cnt : Nat) (fAddr sPtr fp : BitVec 64) (v8 : BitVec 128)
    (cntRem : BitVec 64) (flNorm : FmtFlags) (xp : Bool)
    (w : Nat) (pVal : BitVec 32) : List Val :=
  [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr, Val.int .w64 sPtr, Val.int .w64 fp,
   Val.v128 v8, Val.int .w64 cntRem, Val.int .w64 (flNorm.toMask.zeroExtend 64),
   Val.int .w64 (if xp then 1#64 else 0#64),
   Val.int .w64 (BitVec.ofNat 64 w), Val.int .w64 (pVal.zeroExtend 64)]

end

/-! ## 2. Private Pure Arithmetic, `.rodata` Slice, & Backward-Buffer Helpers -/

private theorem fmtFlags_norm_id (fl : FmtFlags) (hFl : fl.leftAdj = true → fl.zeroPad = false) :
    (if fl.leftAdj then { fl with zeroPad := false } else fl) = fl := by
  cases fl with
  | mk l a z p s =>
    cases l
    · rfl
    · have hz := hFl rfl; subst hz; rfl

private theorem fmtFlags_altForm_ne_zero (fl : FmtFlags) :
    ((fl.toMask.zeroExtend 64 &&& 8#64) != 0#64) = fl.altForm := by
  cases fl; cases ‹_› <;> cases ‹_› <;> cases ‹_› <;> cases ‹_› <;> cases ‹_› <;> decide

private theorem fmtFlags_altForm_eq_zero (fl : FmtFlags) :
    ((fl.toMask.zeroExtend 64 &&& 8#64) == 0#64) = !fl.altForm := by
  cases fl; cases ‹_› <;> cases ‹_› <;> cases ‹_› <;> cases ‹_› <;> cases ‹_› <;> decide

private theorem fmtFlags_or_altForm (fl : FmtFlags) :
    (fl.toMask ||| 8#32) = ({ fl with altForm := true } : FmtFlags).toMask := by
  cases fl; cases ‹_› <;> cases ‹_› <;> cases ‹_› <;> cases ‹_› <;> cases ‹_› <;> decide

private theorem bv32_msb_true_ne_zero {v : BitVec 32} (hmsb : v.msb = true) : v ≠ 0#32 := by
  intro h; subst h; simp at hmsb

private theorem bv32_ofNat_lt_msb_false {n : Nat} (hn : n < 2 ^ 31) : (BitVec.ofNat 32 n).msb = false := by
  rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact decide_eq_false (by omega)

private theorem bv32_ofNat_lt_toNat {n : Nat} (hn : n < 2 ^ 31) : (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem bv32_ofNat_lt_eq_zero_iff {n : Nat} (hn : n < 2 ^ 31) : (BitVec.ofNat 32 n = 0#32) ↔ n = 0 :=
  ⟨fun h => by have := congrArg BitVec.toNat h; rwa [bv32_ofNat_lt_toNat hn] at this, fun h => by subst h; rfl⟩

private theorem prec_to_pValid {prec : Option Nat} {pVal : BitVec 32}
    (hPrec : (prec = none → pVal.msb = true) ∧ (∀ pNat, prec = some pNat → pVal = BitVec.ofNat 32 pNat ∧ pNat < 2 ^ 31))
    (hXp : prec.isSome = true) : pVal.toNat < 2 ^ 31 := by
  cases prec with
  | none => simp at hXp
  | some pNat => rcases hPrec.2 pNat rfl with ⟨rfl, hlt⟩; rw [bv32_ofNat_lt_toNat hlt]; exact hlt

private theorem numEpiloguePrec_eq_std (nz : Bool) (prec : Option Nat) (pVal : BitVec 32)
    (hPrec : (prec = none → pVal.msb = true) ∧ (∀ pNat, prec = some pNat → pVal = BitVec.ofNat 32 pNat ∧ pNat < 2 ^ 31))
    (bodyLen : Nat) :
    numEpiloguePrec nz pVal bodyLen =
      if (!nz) ∧ prec = some 0 then 0 else max (prec.getD 0) (bodyLen + if !nz then 1 else 0) := by
  unfold numEpiloguePrec; cases prec with
  | none => have hmsb := hPrec.1 rfl; cases nz <;> simp [hmsb, bv32_msb_true_ne_zero hmsb]
  | some pNat =>
    rcases hPrec.2 pNat rfl with ⟨rfl, hlt⟩
    cases nz <;> simp [bv32_ofNat_lt_msb_false hlt, bv32_ofNat_lt_toNat hlt, bv32_ofNat_lt_eq_zero_iff hlt]

private theorem ptsTo_xdigit_byte (base x : BitVec 64) :
    ptsTo base .discarded zigXdigitsAtom.bytes ⊢
      ptsTo (base + (x &&& 15#64)) .discarded [hexDigitByte false (x.toNat % 16)] := by
  have hidx : (x &&& 15#64).toNat < zigXdigitsAtom.bytes.length := by rw [zigXdigitsAtom_bytes_length, bv_and15_toNat]; omega
  rw [AtomSep.ptsTo_split_byte hidx (by rw [zigXdigitsAtom_bytes_length]; decide),
    BitVec.ofNat_toNat, BitVec.setWidth_eq, zigXdigits_getElem_bv]
  exact Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)

private theorem ptsTo_lStr_hex (base : BitVec 64) (lower : Bool) :
    ptsTo base .discarded zigLStrAtom.bytes ⊢
      ptsTo (base + if lower then 7#64 else 5#64) .discarded [0x30#8, if lower then 0x78#8 else 0x58#8] := by
  cases lower
  · rw [AtomSep.ptsTo_split_at (addr := base) (n := 5) (by rw [zigLStrAtom_bytes_length]; decide) (by rw [zigLStrAtom_bytes_length]; decide),
      show BitVec.ofNat 64 5 = 5#64 from rfl,
      AtomSep.ptsTo_split_at (addr := base + 5#64) (n := 2) (by simp [zigLStrAtom_bytes_length]) (by simp [zigLStrAtom_bytes_length]),
      zigLStr_slice_hexUpper]
    simp only [Bool.false_eq_true, ↓reduceIte]; exact Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)
  · rw [AtomSep.ptsTo_split_at (addr := base) (n := 7) (by rw [zigLStrAtom_bytes_length]; decide) (by rw [zigLStrAtom_bytes_length]; decide),
      show BitVec.ofNat 64 7 = 7#64 from rfl,
      AtomSep.ptsTo_split_at (addr := base + 7#64) (n := 2) (by simp [zigLStrAtom_bytes_length]) (by simp [zigLStrAtom_bytes_length]),
      zigLStr_slice_hexLower]
    simp only [↓reduceIte]; exact Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)

private theorem buf_carve_tail_byte (base : BitVec 64) (k : Nat) (hk : k < 24) :
    ptsToUninit (base + 360#64) (24 - k) ⊢
      ptsToUninit (base + 360#64) (24 - (k + 1)) ∗ ptsToUninit (base + BitVec.ofNat 64 (384 - (k + 1))) 1 := by
  rw [show 24 - k = (24 - (k + 1)) + 1 by omega, AtomSep.ptsToUninit_split (base + 360#64) (24 - (k + 1)) 1 (by omega)]
  have haddr : (base + 360#64) + BitVec.ofNat 64 (24 - (k + 1)) = base + BitVec.ofNat 64 (384 - (k + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [haddr]; exact Entails.refl _

private theorem buf_step_addr_eq (base : BitVec 64) (k : Nat) (hk : k < 24) :
    (base + BitVec.ofNat 64 (384 - k)) + 0xffffffffffffffff#64 = base + BitVec.ofNat 64 (384 - (k + 1)) := by
  have h1 : BitVec.ofNat 64 (384 - k) = BitVec.ofNat 64 (384 - (k + 1)) + 1#64 := by rw [← BitVec.ofNat_add]; congr 1; omega
  rw [BitVec.add_assoc, h1, BitVec.add_assoc, show (1#64 : BitVec 64) + 0xffffffffffffffff#64 = 0#64 from rfl, BitVec.add_zero]

private theorem buf_sub_len_eq (base : BitVec 64) (k : Nat) (hk : k ≤ 24) :
    (base + 384#64) - (base + BitVec.ofNat 64 (384 - k)) = BitVec.ofNat 64 k := by
  have h1 : (384#64 : BitVec 64) = BitVec.ofNat 64 (384 - k) + BitVec.ofNat 64 k := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel (by omega : k ≤ 384)]
  rw [h1, ← BitVec.add_assoc]; bv_omega

private theorem buf_cons_byte (base : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8)) (h : bs.length < 24) :
    (ptsTo (base + BitVec.ofNat 64 (384 - (bs.length + 1))) .full [b] ∗
     ptsTo (base + BitVec.ofNat 64 (384 - bs.length)) .full bs) ⊢
      ptsTo (base + BitVec.ofNat 64 (384 - (bs.length + 1))) .full (b :: bs) := by
  have haddr : (base + BitVec.ofNat 64 (384 - (bs.length + 1))) + 1#64 = base + BitVec.ofNat 64 (384 - bs.length) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have happ := AtomSep.ptsTo_append (addr := base + BitVec.ofNat 64 (384 - (bs.length + 1)))
    (dq := .full) (bs1 := [b]) (bs2 := bs) (by simp; omega)
  simp only [List.singleton_append, List.length_singleton, haddr] at happ; rw [happ]; exact Entails.refl _

private theorem coreArg_downgrade_drop (base u : BitVec 64) (D F : SepProp) :
    (D ∗ (ptsToU64 (base + 384#64) .full u ∗ F)) ⊢ |==> (ptsToUninit (base + 384#64) 8 ∗ F) :=
  Entails.trans (sepConj_elim_right _ _)
    (Entails.trans (sepConj_mono (coreArg_downgrade base u) (Entails.refl _)) (bupd_frame_r _ _))

private theorem xdigit_or_lower_bv32 (x : BitVec 64) (lower : Bool) :
    ((hexDigitByte false (x.toNat % 16)).zeroExtend 32 ||| (if lower then 0x20#64 else 0#64).truncate 32).truncate 8 =
      hexDigitByte lower (x.toNat % 16) := by
  rw [← xdigit_or_lower (Nat.mod_lt _ (by decide)) lower]
  apply BitVec.eq_of_getLsbD_eq; intro i hi; cases lower <;> simp [hi]

private theorem oct_bfxil_byte (x : BitVec 64) :
    (bvInsertBits 0 3 48#32 (x.truncate 32)).truncate 8 = BitVec.ofNat 8 (48 + x.toNat % 8) := by
  unfold bvInsertBits; dsimp only
  rw [show (48#32 &&& ~~~(BitVec.ofNat 32 (2 ^ 3 - 1) <<< 0)) = 48#32 from by decide,
    show BitVec.ofNat 32 (2 ^ 3 - 1) = 7#32 from by decide, BitVec.shiftLeft_zero]
  apply BitVec.eq_of_toNat_eq
  have h7 : (x.truncate 32 &&& 7#32).toNat = x.toNat % 8 := by
    rw [show (x.truncate 32 &&& 7#32) = (x &&& 7#64).truncate 32 by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi],
      BitVec.toNat_setWidth, bv_and7_toNat]; exact Nat.mod_eq_of_lt (by omega)
  have hand0 : (48#32 &&& (x.truncate 32 &&& 7#32)) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h3 : i < 3
    · have : (48#32 : BitVec 32).getLsbD i = false := by revert i h3; decide
      simp [this]
    · have : (7#32 : BitVec 32).getLsbD i = false := by revert i hi h3; decide
      simp [this]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand0, BitVec.toNat_setWidth, BitVec.toNat_add, h7]
  simp only [BitVec.toNat_ofNat]; omega

private theorem fmtHexDigitsRaw_pos_len (lower : Bool) {u : BitVec 64} (hne : u ≠ 0#64) :
    0 < (fmtHexDigitsRaw lower u.toNat).length := by
  rw [fmtHexDigitsRaw_pos_step lower (Nat.pos_of_ne_zero fun h => hne (BitVec.eq_of_toNat_eq h)) u.isLt,
    List.length_append, List.length_singleton]; omega

private theorem fmtOctDigitsRaw_pos_len {u : BitVec 64} (hne : u ≠ 0#64) :
    0 < (fmtOctDigitsRaw u.toNat).length := by
  rw [fmtOctDigitsRaw_pos_step (Nat.pos_of_ne_zero fun h => hne (BitVec.eq_of_toNat_eq h)) u.isLt,
    List.length_append, List.length_singleton]; omega

private theorem bv64_slt_sext32_of_prec {k : Nat} (hk : k ≤ 22) {prec : Option Nat} {pVal : BitVec 32}
    (hPrec : (prec = none → pVal.msb = true) ∧ (∀ pNat, prec = some pNat → pVal = BitVec.ofNat 32 pNat ∧ pNat < 2 ^ 31)) :
    BitVec.slt (BitVec.ofNat 64 k) (pVal.signExtend 64) = match prec with | none => false | some pNat => decide (k < pNat) := by
  cases prec with
  | none =>
    rw [BitVec.slt, BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_eq_toNat_cond]
    have hneg : pVal.toInt < 0 := BitVec.toInt_neg_of_msb_true (hPrec.1 rfl)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), show 2 * k < 2 ^ 64 by omega, ↓reduceIte]
    exact decide_eq_false (by omega)
  | some pNat =>
    rcases hPrec.2 pNat rfl with ⟨rfl, hlt⟩
    have hsext : (BitVec.ofNat 32 pNat).signExtend 64 = BitVec.ofNat 64 pNat := by
      rw [BitVec.signExtend_eq_setWidth_of_msb_false (bv32_ofNat_lt_msb_false hlt)]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : pNat < 2 ^ 32), Nat.mod_eq_of_lt (by omega : pNat < 2 ^ 64)]
    rw [hsext, BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : pNat < 2 ^ 64),
      show 2 * k < 2 ^ 64 by omega, show 2 * pNat < 2 ^ 64 by omega, ↓reduceIte]
    exact decide_eq_decide.mpr Int.ofNat_lt

private theorem fmtDirectiveBytes_hex_eq (flNorm : FmtFlags) (wNat : Nat) (prec : Option Nat)
    (len : FmtLength) (lower : Bool) (arg : FmtArg) (pVal : BitVec 32)
    (hFl : flNorm.leftAdj = true → flNorm.zeroPad = false)
    (hPrec : (prec = none → pVal.msb = true) ∧ (∀ pNat, prec = some pNat → pVal = BitVec.ofNat 32 pNat ∧ pNat < 2 ^ 31)) :
    fmtPadAssemble (if prec.isSome then { flNorm with zeroPad := false } else flNorm) wNat
      (numEpiloguePrec (decide (len.narrowUnsigned arg.asInt64 ≠ 0#64)) pVal
        (fmtHexDigitsRaw lower (len.narrowUnsigned arg.asInt64).toNat).length)
      (if len.narrowUnsigned arg.asInt64 != 0#64 && flNorm.altForm then [0x30#8, if lower then 0x78#8 else 0x58#8] else [])
      (fmtHexDigitsRaw lower (len.narrowUnsigned arg.asInt64).toNat) =
    fmtDirectiveBytes flNorm wNat prec len (if lower then .x else .X) arg := by
  have hN := fmtFlags_norm_id flNorm hFl
  have hP := numEpiloguePrec_eq_std (decide (len.narrowUnsigned arg.asInt64 ≠ 0#64)) prec pVal hPrec
    (fmtHexDigitsRaw lower (len.narrowUnsigned arg.asInt64).toNat).length
  unfold fmtDirectiveBytes; dsimp only; rw [hN, hP]
  cases lower <;> cases prec <;> by_cases hu0 : len.narrowUnsigned arg.asInt64 = 0#64 <;> (simp [hu0, bne_iff_ne]; try rfl)

private theorem ptrPrec_eq (prec : Option Nat) (pVal : BitVec 32)
    (hPrec : (prec = none → pVal.msb = true) ∧ (∀ pNat, prec = some pNat → pVal = BitVec.ofNat 32 pNat ∧ pNat < 2 ^ 31))
    (nz : Bool) (bodyLen : Nat) :
    numEpiloguePrec nz (if BitVec.ult 16#32 pVal then pVal else 16#32) bodyLen =
      max (match prec with | none => 0 | some pNat => max pNat 16) (bodyLen + if !nz then 1 else 0) := by
  unfold numEpiloguePrec; cases prec with
  | none =>
    have hmsb := hPrec.1 rfl
    have hge : 2 ^ 31 ≤ pVal.toNat := by rw [BitVec.msb_eq_decide] at hmsb; exact of_decide_eq_true hmsb
    have hhi : BitVec.ult 16#32 pVal = true := by rw [BitVec.ult]; simp only [BitVec.toNat_ofNat]; exact decide_eq_true (by omega)
    cases nz <;> simp [hhi, hmsb, bv32_msb_true_ne_zero hmsb]
  | some pNat =>
    rcases hPrec.2 pNat rfl with ⟨rfl, hlt⟩
    have hult : BitVec.ult 16#32 (BitVec.ofNat 32 pNat) = decide (16 < pNat) := by rw [BitVec.ult, bv32_ofNat_lt_toNat hlt]; rfl
    by_cases hgt : 16 < pNat
    · have hhi : BitVec.ult 16#32 (BitVec.ofNat 32 pNat) = true := by rw [hult]; exact decide_eq_true hgt
      have hne : BitVec.ofNat 32 pNat ≠ 0#32 := fun h => by have := (bv32_ofNat_lt_eq_zero_iff hlt).mp h; omega
      cases nz <;> simp [hhi, bv32_ofNat_lt_msb_false hlt, bv32_ofNat_lt_toNat hlt, hne, show max pNat 16 = pNat by omega]
    · have hlo : BitVec.ult 16#32 (BitVec.ofNat 32 pNat) = false := by rw [hult]; exact decide_eq_false hgt
      cases nz <;> simp [hlo, show (16#32 : BitVec 32) ≠ 0#32 by decide, show (16#32 : BitVec 32).msb = false by decide,
        show max pNat 16 = 16 by omega]

private theorem fmtDirectiveBytes_ptr_eq (flNorm : FmtFlags) (wNat : Nat) (prec : Option Nat)
    (len : FmtLength) (arg : FmtArg) (pVal : BitVec 32)
    (hFl : flNorm.leftAdj = true → flNorm.zeroPad = false)
    (hPrec : (prec = none → pVal.msb = true) ∧ (∀ pNat, prec = some pNat → pVal = BitVec.ofNat 32 pNat ∧ pNat < 2 ^ 31)) :
    fmtPadAssemble (if prec.isSome then { ({ flNorm with altForm := true } : FmtFlags) with zeroPad := false }
        else { flNorm with altForm := true }) wNat
      (numEpiloguePrec (decide (arg.asInt64 ≠ 0#64)) (if BitVec.ult 16#32 pVal then pVal else 16#32)
        (fmtHexDigitsRaw true arg.asInt64.toNat).length)
      (if arg.asInt64 != 0#64 && ({ flNorm with altForm := true } : FmtFlags).altForm then [0x30#8, 0x78#8] else [])
      (fmtHexDigitsRaw true arg.asInt64.toNat) = fmtDirectiveBytes flNorm wNat prec len .p arg := by
  have hFlEq : ∀ p pfx d,
      fmtPadAssemble (if prec.isSome then { ({ flNorm with altForm := true } : FmtFlags) with zeroPad := false }
        else { flNorm with altForm := true }) wNat p pfx d =
      fmtPadAssemble (if prec.isSome then { flNorm with zeroPad := false } else flNorm) wNat p pfx d := fun _ _ _ => by cases prec.isSome <;> rfl
  rw [hFlEq, ptrPrec_eq prec pVal hPrec]; unfold fmtDirectiveBytes; dsimp only; rw [fmtFlags_norm_id flNorm hFl]
  cases prec <;> by_cases hu0 : arg.asInt64 = 0#64 <;> simp [hu0, bne_iff_ne]

private theorem fmtDirectiveBytes_oct_noAlt_eq (flNorm : FmtFlags) (wNat : Nat) (prec : Option Nat)
    (len : FmtLength) (arg : FmtArg) (pVal : BitVec 32)
    (hFl : flNorm.leftAdj = true → flNorm.zeroPad = false) (hAltF : flNorm.altForm = false)
    (hPrec : (prec = none → pVal.msb = true) ∧ (∀ pNat, prec = some pNat → pVal = BitVec.ofNat 32 pNat ∧ pNat < 2 ^ 31)) :
    fmtPadAssemble (if prec.isSome then { flNorm with zeroPad := false } else flNorm) wNat
      (numEpiloguePrec (decide (len.narrowUnsigned arg.asInt64 ≠ 0#64)) pVal
        (fmtOctDigitsRaw (len.narrowUnsigned arg.asInt64).toNat).length)
      [] (fmtOctDigitsRaw (len.narrowUnsigned arg.asInt64).toNat) = fmtDirectiveBytes flNorm wNat prec len .o arg := by
  unfold fmtDirectiveBytes; dsimp only
  rw [fmtFlags_norm_id flNorm hFl, numEpiloguePrec_eq_std _ prec pVal hPrec]
  simp only [hAltF, Bool.false_eq_true, ↓reduceIte]
  cases prec with
  | none => by_cases hu0 : len.narrowUnsigned arg.asInt64 = 0#64 <;> simp [hu0]
  | some pNat =>
    by_cases hp0 : pNat = 0
    · subst hp0; by_cases hu0 : len.narrowUnsigned arg.asInt64 = 0#64 <;> simp [hu0]
    · by_cases hu0 : len.narrowUnsigned arg.asInt64 = 0#64 <;> simp [hp0, hu0]

private theorem fmtDirectiveBytes_oct_alt_eq (flNorm : FmtFlags) (wNat : Nat) (prec : Option Nat)
    (len : FmtLength) (arg : FmtArg) (pNatFin : Nat)
    (hFl : flNorm.leftAdj = true → flNorm.zeroPad = false) (hAltT : flNorm.altForm = true) (hFinLt : pNatFin < 2 ^ 31)
    (hFinEq : pNatFin = max (prec.getD 0) ((fmtOctDigitsRaw (len.narrowUnsigned arg.asInt64).toNat).length + 1)) :
    fmtPadAssemble (if prec.isSome then { flNorm with zeroPad := false } else flNorm) wNat
      (numEpiloguePrec (decide (len.narrowUnsigned arg.asInt64 ≠ 0#64)) (BitVec.ofNat 32 pNatFin)
        (fmtOctDigitsRaw (len.narrowUnsigned arg.asInt64).toNat).length)
      [] (fmtOctDigitsRaw (len.narrowUnsigned arg.asInt64).toNat) = fmtDirectiveBytes flNorm wNat prec len .o arg := by
  have hne : BitVec.ofNat 32 pNatFin ≠ 0#32 := fun h => by have := (bv32_ofNat_lt_eq_zero_iff hFinLt).mp h; omega
  unfold fmtDirectiveBytes; dsimp only; rw [fmtFlags_norm_id flNorm hFl]
  simp only [hAltT, ↓reduceIte, numEpiloguePrec, bv32_ofNat_lt_msb_false hFinLt, bv32_ofNat_lt_toNat hFinLt, hne,
    and_false, Bool.false_eq_true]
  congr 1; by_cases hu0 : len.narrowUnsigned arg.asInt64 = 0#64 <;> (simp [hu0] at hFinEq ⊢; omega)

/-! ## 3. Hexadecimal (`%x` / `%X`) & Pointer (`%p`) Arms (`bArmHex`, `bArmPtr`) -/

private theorem core_hex_loop_ok
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {sc : SnStreamCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {cnt wNat : Nat} {sPtr fp cntRem : BitVec 64} {v8 : BitVec 128}
    {flNorm : FmtFlags} {xp lower : Bool} {pVal : BitVec 32} {F : SepProp}
    (cur : BitVec 64) (hCurNe : cur ≠ 0#64) (written : List (BitVec 8))
    (hLenLe : (fmtHexDigitsRaw lower cur.toNat).length + written.length ≤ 24)
    (hAfter : let full := fmtHexDigitsRaw lower cur.toNat ++ written
      (ptsToUninit (ab 0 + 360#64) (24 - full.length) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (384 - full.length)) .full full ∗
       ptsTo (ext.symAddr symXdigits) .discarded zigXdigitsAtom.bytes ∗ F) ⊢
      anyWpBlk onExit ext ab post 155
        [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr, Val.int .w64 fp, Val.v128 v8,
         Val.int .w64 cntRem, Val.int .w64 (ab 0 + BitVec.ofNat 64 (384 - full.length)),
         Val.int .w64 (flNorm.toMask.zeroExtend 64), Val.int .w64 (if xp then 1#64 else 0#64),
         Val.int .w64 (if lower then 0x78#64 else 0x58#64), Val.int .w64 (BitVec.ofNat 64 wNat), Val.int .w64 (pVal.zeroExtend 64)]) :
    (ptsToUninit (ab 0 + 360#64) (24 - written.length) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (384 - written.length)) .full written ∗
     ptsTo (ext.symAddr symXdigits) .discarded zigXdigitsAtom.bytes ∗ F) ⊢
    anyWpBlk onExit ext ab post 154
      [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr, Val.int .w64 fp, Val.v128 v8,
       Val.int .w64 cntRem, Val.int .w64 cur, Val.int .w64 (ab 0 + BitVec.ofNat 64 (384 - written.length)),
       Val.int .w64 (flNorm.toMask.zeroExtend 64), Val.int .w64 (if lower then 0x20#64 else 0#64),
       Val.int .w64 (if xp then 1#64 else 0#64), Val.int .w64 (ext.symAddr symXdigits),
       Val.int .w64 (if lower then 0x78#64 else 0x58#64), Val.int .w64 (BitVec.ofNat 64 wNat), Val.int .w64 (pVal.zeroExtend 64)] := by
  let P := fun (n : Nat) (args : List Val) =>
    ∃ₛ cur' : BitVec 64, ∃ₛ wr : List (BitVec 8),
      ⌜cur'.toNat = n ∧ cur' ≠ 0#64 ∧ (fmtHexDigitsRaw lower cur'.toNat).length + wr.length ≤ 24 ∧
       fmtHexDigitsRaw lower cur'.toNat ++ wr = fmtHexDigitsRaw lower cur.toNat ++ written ∧
       args = [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr, Val.int .w64 fp, Val.v128 v8,
         Val.int .w64 cntRem, Val.int .w64 cur', Val.int .w64 (ab 0 + BitVec.ofNat 64 (384 - wr.length)),
         Val.int .w64 (flNorm.toMask.zeroExtend 64), Val.int .w64 (if lower then 0x20#64 else 0#64),
         Val.int .w64 (if xp then 1#64 else 0#64), Val.int .w64 (ext.symAddr symXdigits),
         Val.int .w64 (if lower then 0x78#64 else 0x58#64), Val.int .w64 (BitVec.ofNat 64 wNat), Val.int .w64 (pVal.zeroExtend 64)]⌝ ∗
      ptsToUninit (ab 0 + 360#64) (24 - wr.length) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (384 - wr.length)) .full wr ∗
      ptsTo (ext.symAddr symXdigits) .discarded zigXdigitsAtom.bytes ∗ F
  refine Entails.trans ?_ (wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased printfCoreProg
      ext { tlsBase := 0#64 } (fun o _ => onExit o)) 154 P ?_ cur.toNat _)
  · refine Entails.trans ?_ (sepExists_intro _ cur)
    refine Entails.trans ?_ (sepExists_intro _ written)
    exact pure_sepConj_intro_left ⟨rfl, hCurNe, hLenLe, rfl, rfl⟩ (Entails.refl _)
  · intro n args ih
    refine sepExists_elim fun cur' => sepExists_elim fun wr => pure_sepConj_elim_left fun ⟨hn, hne, hle, hacc, hargs⟩ => ?_
    subst hargs
    have hpos : 0 < cur'.toNat := Nat.pos_of_ne_zero fun h => hne (BitVec.eq_of_toNat_eq h)
    have hstep := fmtHexDigitsRaw_pos_step lower hpos cur'.isLt
    have hwrLt : wr.length < 24 := by rw [hstep, List.length_append, List.length_singleton] at hle; omega
    have hDupX : ptsTo (ext.symAddr symXdigits) .discarded zigXdigitsAtom.bytes ⊢
        ptsTo (ext.symAddr symXdigits + (cur' &&& 15#64)) .discarded [hexDigitByte false (cur'.toNat % 16)] ∗
        ptsTo (ext.symAddr symXdigits) .discarded zigXdigitsAtom.bytes :=
      Entails.trans (by rw [← pers_dup]; exact Entails.refl _) (sepConj_mono (ptsTo_xdigit_byte _ cur') (Entails.refl _))
    refine Entails.trans (sepConj_mono (buf_carve_tail_byte (ab 0) wr.length hwrLt)
      (sepConj_mono (Entails.refl _) (sepConj_mono hDupX (Entails.refl _)))) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (ext.symAddr symXdigits + (cur' &&& 15#64)) .discarded [hexDigitByte false (cur'.toNat % 16)] ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (384 - (wr.length + 1))) 1 ∗ ptsToUninit (ab 0 + 360#64) (24 - (wr.length + 1)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (384 - wr.length)) .full wr ∗ ptsTo (ext.symAddr symXdigits) .discarded zigXdigitsAtom.bytes ∗ F) ?_
    prog_enter; prog_steps_block
    rw [xdigit_or_lower_bv32 cur' lower, buf_step_addr_eq (ab 0) wr.length hwrLt]
    let b := hexDigitByte lower (cur'.toNat % 16)
    have hLenCons : wr.length + 1 = (b :: wr).length := rfl
    have hMerge :
        (ptsTo (ab 0 + BitVec.ofNat 64 (384 - (wr.length + 1))) .full [b] ∗
         ptsTo (ext.symAddr symXdigits + (cur' &&& 15#64)) .discarded [hexDigitByte false (cur'.toNat % 16)] ∗
         ptsToUninit (ab 0 + 360#64) (24 - (wr.length + 1)) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (384 - wr.length)) .full wr ∗
         ptsTo (ext.symAddr symXdigits) .discarded zigXdigitsAtom.bytes ∗ F) ⊢
        (ptsToUninit (ab 0 + 360#64) (24 - (b :: wr).length) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (384 - (b :: wr).length)) .full (b :: wr) ∗
         ptsTo (ext.symAddr symXdigits) .discarded zigXdigitsAtom.bytes ∗ F) := by
      simp only [List.length_cons]
      refine Entails.trans (by sep_perm : _ ⊢
        ptsTo (ext.symAddr symXdigits + (cur' &&& 15#64)) .discarded [hexDigitByte false (cur'.toNat % 16)] ∗
        ptsToUninit (ab 0 + 360#64) (24 - (wr.length + 1)) ∗
        (ptsTo (ab 0 + BitVec.ofNat 64 (384 - (wr.length + 1))) .full [b] ∗ ptsTo (ab 0 + BitVec.ofNat 64 (384 - wr.length)) .full wr) ∗
        ptsTo (ext.symAddr symXdigits) .discarded zigXdigitsAtom.bytes ∗ F) ?_
      exact Entails.trans (sepConj_elim_right _ _)
        (sepConj_mono (Entails.refl _) (sepConj_mono (buf_cons_byte (ab 0) b wr hwrLt) (Entails.refl _)))
    refine Entails.trans hMerge ?_; rw [hLenCons]
    split
    · rename_i hnext
      have hne' : (cur' >>> 4) ≠ 0#64 := by simpa using hnext
      have hlt' : (cur' >>> 4).toNat < n := by rw [bv_shr4_toNat, ← hn]; omega
      have hacc' : fmtHexDigitsRaw lower (cur' >>> 4).toNat ++ (b :: wr) = fmtHexDigitsRaw lower cur.toNat ++ written := by
        rw [bv_shr4_toNat, ← List.singleton_append, ← List.append_assoc, ← hstep, hacc]
      have hle' : (fmtHexDigitsRaw lower (cur' >>> 4).toNat).length + (b :: wr).length ≤ 24 := by
        rw [bv_shr4_toNat]; simp only [List.length_cons]; rw [hstep, List.length_append, List.length_singleton] at hle; omega
      refine Entails.trans ?_ (ih (cur' >>> 4).toNat _ hlt')
      refine Entails.trans ?_ (sepExists_intro _ (cur' >>> 4))
      refine Entails.trans ?_ (sepExists_intro _ (b :: wr))
      exact pure_sepConj_intro_left ⟨rfl, hne', hle', hacc', rfl⟩ (Entails.refl _)
    · rename_i hzero
      have hdiv0 : cur'.toNat / 16 = 0 := by have := congrArg BitVec.toNat (by simpa using hzero : (cur' >>> 4) = 0#64); rwa [bv_shr4_toNat] at this
      rw [show b :: wr = fmtHexDigitsRaw lower cur.toNat ++ written by
        rw [← hacc, hstep, hdiv0, fmtHexDigitsRaw_zero, List.nil_append, List.singleton_append]]
      exact hAfter

/-- Shared `%x` / `%X` / `%p` core from `bArmHex` (`b152`, `0x0988`) to `bLoop` (`b1`). -/
private theorem core_arm_hex_raw_ok
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {sc : SnStreamCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {cnt wNat : Nat} {sPtr fp cntRem u : BitVec 64} {v8 : BitVec 128} {td : Bool} {acc : List (BitVec 8)}
    {flNorm : FmtFlags} {xp lower : Bool} {pVal : BitVec 32} {F : SepProp}
    (hFwritex : ∀ srcAddr dq td acc srcBytes,
      ext.calls symFwritex 1 (coreFwritexV4Spec sc (srcAddr, dq, td, acc, srcBytes)))
    (hPad : ∀ td acc c w l fl, ext.calls symPad 9 (corePadV4Spec sc (td, acc, c, w, l, fl)))
    (hFl : flNorm.leftAdj = true → flNorm.zeroPad = false) (hPValid : xp = true → pVal.toNat < 2 ^ 31)
    (hAb0NoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64) (hLStrVa : (ext.symAddr symLStr).toNat + 10 ≤ 2 ^ 64)
    (hCntLt : cnt < 2 ^ 31) (hCntRem : cntRem = BitVec.ofNat 64 (0x7fffffff - cnt)) (hWLt : wNat < 2 ^ 31)
    (hNoOvf : let digs := fmtHexDigitsRaw lower u.toNat
      let pfx : List (BitVec 8) := if u != 0#64 && flNorm.altForm then [0x30#8, if lower then 0x78#8 else 0x58#8] else []
      cnt + (fmtPadAssemble (if xp then { flNorm with zeroPad := false } else flNorm) wNat
        (numEpiloguePrec (decide (u ≠ 0#64)) pVal digs.length) pfx digs).length < 2 ^ 31)
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 → let digs := fmtHexDigitsRaw lower u.toNat
      let pfx : List (BitVec 8) := if u != 0#64 && flNorm.altForm then [0x30#8, if lower then 0x78#8 else 0x58#8] else []
      let flEff := if xp then { flNorm with zeroPad := false } else flNorm
      let pRes := numEpiloguePrec (decide (u ≠ 0#64)) pVal digs.length
      (sc.fileOwn true (acc ++ fmtPadAssemble flEff wNat pRes pfx digs) ∗
       ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
       ptsToUninit (ab 0 + 360#64) 24 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗ F) ⊢
      anyWpBlk onExit ext ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr (fmtPadAssemble flEff wNat pRes pfx digs).length fp v8')) :
    (sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
     ptsToUninit (ab 0 + 360#64) 24 ∗ ptsToU64 (ab 0 + 384#64) .full u ∗
     ptsTo (ext.symAddr symXdigits) .discarded zigXdigitsAtom.bytes ∗ ptsTo (ext.symAddr symLStr) .discarded zigLStrAtom.bytes ∗ F) ⊢
    anyWpBlk onExit ext ab post bArmHex
      (coreArmHexArgs cnt sc.fAddr sPtr fp v8 cntRem flNorm xp (if lower then 0x78#8 else 0x58#8) wNat pVal) := by
  let digs := fmtHexDigitsRaw lower u.toNat
  have hBodyLe24 : digs.length ≤ 24 := Nat.le_trans (fmtHexDigitsRaw_length_u64 lower u.toNat) (by decide)
  have hFinish : ∀ (nzVal pfxPtr : BitVec 64) (pfx : List (BitVec 8)) (D : SepProp),
      ((nzVal = 0#64 → digs = []) ∧ (nzVal ≠ 0#64 → 0 < digs.length)) →
      decide (nzVal ≠ 0#64) = decide (u ≠ 0#64) →
      pfx = (if u != 0#64 && flNorm.altForm then [0x30#8, if lower then 0x78#8 else 0x58#8] else []) →
      pfxPtr.toNat + pfx.length ≤ 2 ^ 64 → pfx.length < 2 ^ 31 →
      (sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
       ptsToUninit (ab 0 + 360#64) (24 - digs.length) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (384 - digs.length)) .full digs ∗
       ptsTo pfxPtr .discarded pfx ∗ ptsToU64 (ab 0 + 384#64) .full u ∗ D ∗ F) ⊢
      anyWpBlk onExit ext ab post bNumEpilogue
        (coreNumEpilogueArgs cnt sc.fAddr sPtr fp v8 cntRem nzVal
          (ab 0 + BitVec.ofNat 64 (384 - digs.length)) flNorm xp pfxPtr pfx.length wNat pVal) := by
    intro nzVal pfxPtr pfx D hNz hNzEq hPfxEq hPfxVa hPfxLt
    refine Entails.trans (by sep_perm) (core_num_epilogue_any_ok
      (sc := sc) (ab := ab) (post := post) (onExit := onExit) (ext := ext)
      (cnt := cnt) (wNat := wNat) (sPtr := sPtr) (fp := fp) (cntRem := cntRem) (v8 := v8) (td := td) (acc := acc)
      (nzVal := nzVal) (bodyPtr := ab 0 + BitVec.ofNat 64 (384 - digs.length)) (prefixPtr := pfxPtr)
      (prefixBytes := pfx) (bodyBytes := digs) (prefixDq := .discarded) (flNorm := flNorm) (xp := xp) (pVal := pVal)
      (F := ptsToU64 (ab 0 + 384#64) .full u ∗ D ∗ F) (F' := ptsToUninit (ab 0 + 384#64) 8 ∗ F)
      hFwritex hPad hFl hPValid hNz hBodyLe24 rfl hAb0NoWrap hPfxVa hCntLt hCntRem hWLt hPfxLt
      (by rw [hNzEq, hPfxEq]; exact hNoOvf)
      (Entails.trans (by sep_perm) (coreArg_downgrade_drop (ab 0) u (ptsTo pfxPtr .discarded pfx ∗ D) F))
      (fun v8' hV8' => by refine Entails.trans (by sep_perm) ?_; rw [hNzEq, hPfxEq]; exact hLoop v8' hV8'))
  unfold coreArmHexArgs; rw [show (if lower then 0x78#8 else 0x58#8).zeroExtend 64 = (if lower then 0x78#64 else 0x58#64) by cases lower <;> rfl]
  prog_enter; prog_steps_block
  split
  · rename_i hu0
    have hEq0 : u = 0#64 := by simpa using hu0
    prog_steps_block; prog_steps_block; prog_steps_block
    have hDigs0 : digs = [] := by dsimp only [digs]; rw [hEq0]; exact fmtHexDigitsRaw_zero lower
    have hFin := hFinish 0#64 (ext.symAddr symLStr) []
      (ptsTo (ext.symAddr symXdigits) .discarded zigXdigitsAtom.bytes ∗ ptsTo (ext.symAddr symLStr) .discarded zigLStrAtom.bytes)
      ⟨fun _ => hDigs0, fun h => absurd rfl h⟩ (by simp [hEq0]) (by simp [hEq0])
      (by have := (ext.symAddr symLStr).isLt; simp; omega) (by decide)
    simp only [hDigs0, List.length_nil, Nat.sub_zero, ptsTo_nil] at hFin
    rw [hEq0] at hFin ⊢; exact Entails.trans (by sep_perm) hFin
  · rename_i huNe0
    have hNe0 : u ≠ 0#64 := by simpa using huNe0
    prog_steps_block
    rw [show (((if lower then 0x78#64 else 0x58#64).truncate 32) &&& 0x20#32).zeroExtend 64 = (if lower then 0x20#64 else 0#64) by cases lower <;> decide]
    have hAfterLoop :
        (ptsToUninit (ab 0 + 360#64) (24 - digs.length) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (384 - digs.length)) .full digs ∗
         ptsTo (ext.symAddr symXdigits) .discarded zigXdigitsAtom.bytes ∗
         (sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
          ptsToU64 (ab 0 + 384#64) .full u ∗ ptsTo (ext.symAddr symLStr) .discarded zigLStrAtom.bytes ∗ F)) ⊢
        anyWpBlk onExit ext ab post 155
          [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr, Val.int .w64 fp, Val.v128 v8,
           Val.int .w64 cntRem, Val.int .w64 (ab 0 + BitVec.ofNat 64 (384 - digs.length)),
           Val.int .w64 (flNorm.toMask.zeroExtend 64), Val.int .w64 (if xp then 1#64 else 0#64),
           Val.int .w64 (if lower then 0x78#64 else 0x58#64), Val.int .w64 (BitVec.ofNat 64 wNat), Val.int .w64 (pVal.zeroExtend 64)] := by
      prog_enter; prog_steps_block; rw [fmtFlags_altForm_ne_zero flNorm]
      split
      · rename_i hAlt
        prog_steps_block; prog_steps_block
        rw [show (((if lower then 0x78#64 else 0x58#64).truncate 32) >>> 4).zeroExtend 64 = (if lower then 7#64 else 5#64) by cases lower <;> decide]
        let pfx := [0x30#8, if lower then 0x78#8 else 0x58#8]
        let pfxPtr := ext.symAddr symLStr + if lower then 7#64 else 5#64
        have hPfxVa : pfxPtr.toNat + pfx.length ≤ 2 ^ 64 := by
          dsimp only [pfxPtr, pfx]; cases lower <;> (simp only [List.length_cons, List.length_nil, BitVec.toNat_add, BitVec.toNat_ofNat, ↓reduceIte, Bool.false_eq_true]; omega)
        have hFin := hFinish 1#64 pfxPtr pfx (ptsTo (ext.symAddr symXdigits) .discarded zigXdigitsAtom.bytes)
          ⟨fun h => absurd h (by decide), fun _ => fmtHexDigitsRaw_pos_len lower hNe0⟩
          (by simp [hNe0]) (by simp [hNe0, hAlt, pfx]) hPfxVa (by simp [pfx])
        refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ext.symAddr symLStr) .discarded zigLStrAtom.bytes ∗
          (sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
           ptsToUninit (ab 0 + 360#64) (24 - digs.length) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (384 - digs.length)) .full digs ∗
           ptsToU64 (ab 0 + 384#64) .full u ∗ ptsTo (ext.symAddr symXdigits) .discarded zigXdigitsAtom.bytes ∗ F)) ?_
        exact Entails.trans (sepConj_mono (ptsTo_lStr_hex (ext.symAddr symLStr) lower) (Entails.refl _)) (Entails.trans (by sep_perm) hFin)
      · rename_i hNoAlt
        have hAltF : flNorm.altForm = false := by cases h : flNorm.altForm <;> simp_all
        prog_steps_block; prog_steps_block
        have hFin := hFinish 1#64 (ext.symAddr symLStr) []
          (ptsTo (ext.symAddr symXdigits) .discarded zigXdigitsAtom.bytes ∗ ptsTo (ext.symAddr symLStr) .discarded zigLStrAtom.bytes)
          ⟨fun h => absurd h (by decide), fun _ => fmtHexDigitsRaw_pos_len lower hNe0⟩
          (by simp [hNe0]) (by simp [hAltF]) (by have := (ext.symAddr symLStr).isLt; simp; omega) (by decide)
        rw [ptsTo_nil] at hFin; exact Entails.trans (by sep_perm) hFin
    refine Entails.trans ?_ (core_hex_loop_ok u hNe0 [] (by simpa using hBodyLe24) (by simpa using hAfterLoop))
    simp only [List.length_nil, Nat.sub_zero, ptsTo_nil]; sep_perm

public section

/-- `Arm64EnvCtx`-polymorphic `%x` / `%X` conversion arm from `bArmHex` (`b152`, `0x0988`) through
    `bNumEpilogue` back to `bLoop` (`b1`), handling all integer lengths, flags (including `#`
    `0x`/`0X`), width, and precision, and reclaiming `[ab 0 + 384]`. -/
theorem core_arm_hex_any_ok
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {sc : SnStreamCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {cnt wNat : Nat} {sPtr fp cntRem : BitVec 64} {v8 : BitVec 128} {td : Bool} {acc : List (BitVec 8)}
    {flNorm : FmtFlags} {prec : Option Nat} {len : FmtLength} {conv : FmtConv} {arg : FmtArg}
    {xp : Bool} {pVal : BitVec 32} {F : SepProp}
    (hFwritex : ∀ srcAddr dq td acc srcBytes,
      ext.calls symFwritex 1 (coreFwritexV4Spec sc (srcAddr, dq, td, acc, srcBytes)))
    (hPad : ∀ td acc c w l fl, ext.calls symPad 9 (corePadV4Spec sc (td, acc, c, w, l, fl)))
    (hConv : conv = .x ∨ conv = .X)
    (hFl : flNorm.leftAdj = true → flNorm.zeroPad = false) (hXp : xp = prec.isSome)
    (hPrec : (prec = none → pVal.msb = true) ∧ (∀ pNat, prec = some pNat → pVal = BitVec.ofNat 32 pNat ∧ pNat < 2 ^ 31))
    (hAb0NoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64) (hLStrVa : (ext.symAddr symLStr).toNat + 10 ≤ 2 ^ 64)
    (hCntLt : cnt < 2 ^ 31) (hCntRem : cntRem = BitVec.ofNat 64 (0x7fffffff - cnt)) (hWLt : wNat < 2 ^ 31)
    (hNoOvf : cnt + (fmtDirectiveBytes flNorm wNat prec len conv arg).length < 2 ^ 31)
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (sc.fileOwn true (acc ++ fmtDirectiveBytes flNorm wNat prec len conv arg) ∗
       ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
       ptsToUninit (ab 0 + 360#64) 24 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗ F) ⊢
      anyWpBlk onExit ext ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr (fmtDirectiveBytes flNorm wNat prec len conv arg).length fp v8')) :
    (sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
     ptsToUninit (ab 0 + 360#64) 24 ∗ ptsToU64 (ab 0 + 384#64) .full (len.narrowUnsigned arg.asInt64) ∗
     ptsTo (ext.symAddr symXdigits) .discarded zigXdigitsAtom.bytes ∗ ptsTo (ext.symAddr symLStr) .discarded zigLStrAtom.bytes ∗ F) ⊢
    anyWpBlk onExit ext ab post bArmHex
      (coreArmHexArgs cnt sc.fAddr sPtr fp v8 cntRem flNorm xp conv.toByte wNat pVal) := by
  subst hXp; have hPVal := prec_to_pValid hPrec
  rcases hConv with rfl | rfl
  · have hOut := fmtDirectiveBytes_hex_eq flNorm wNat prec len true arg pVal hFl hPrec
    exact core_arm_hex_raw_ok (ext := ext) (lower := true) hFwritex hPad hFl hPVal hAb0NoWrap hLStrVa hCntLt hCntRem hWLt
      (by dsimp only; rw [hOut]; exact hNoOvf) (fun v8' hV8' => by dsimp only; rw [hOut]; exact hLoop v8' hV8')
  · have hOut := fmtDirectiveBytes_hex_eq flNorm wNat prec len false arg pVal hFl hPrec
    exact core_arm_hex_raw_ok (ext := ext) (lower := false) hFwritex hPad hFl hPVal hAb0NoWrap hLStrVa hCntLt hCntRem hWLt
      (by dsimp only; rw [hOut]; exact hNoOvf) (fun v8' hV8' => by dsimp only; rw [hOut]; exact hLoop v8' hV8')

/-- Verified `%x` / `%X` conversion arm from `bArmHex` (`b152`, `0x0988`) through `bNumEpilogue`
    back to `bLoop` (`b1`), handling all integer lengths, flags (including `#` `0x`/`0X`), width,
    and precision, and reclaiming `[ab 0 + 384]`. -/
theorem core_arm_hex_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaListCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {cnt wNat : Nat} {sPtr fp cntRem : BitVec 64} {v8 : BitVec 128} {td : Bool} {acc : List (BitVec 8)}
    {flNorm : FmtFlags} {prec : Option Nat} {len : FmtLength} {conv : FmtConv} {arg : FmtArg}
    {xp : Bool} {pVal : BitVec 32} {F : SepProp}
    (hConv : conv = .x ∨ conv = .X)
    (hFl : flNorm.leftAdj = true → flNorm.zeroPad = false) (hXp : xp = prec.isSome)
    (hPrec : (prec = none → pVal.msb = true) ∧ (∀ pNat, prec = some pNat → pVal = BitVec.ofNat 32 pNat ∧ pNat < 2 ^ 31))
    (hAb0NoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64) (hLStrVa : (symAddr symLStr).toNat + 10 ≤ 2 ^ 64)
    (hCntLt : cnt < 2 ^ 31) (hCntRem : cntRem = BitVec.ofNat 64 (0x7fffffff - cnt)) (hWLt : wNat < 2 ^ 31)
    (hNoOvf : cnt + (fmtDirectiveBytes flNorm wNat prec len conv arg).length < 2 ^ 31)
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (sc.fileOwn true (acc ++ fmtDirectiveBytes flNorm wNat prec len conv arg) ∗
       ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
       ptsToUninit (ab 0 + 360#64) 24 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗ F) ⊢
      CoreWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr (fmtDirectiveBytes flNorm wNat prec len conv arg).length fp v8')) :
    (sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
     ptsToUninit (ab 0 + 360#64) 24 ∗ ptsToU64 (ab 0 + 384#64) .full (len.narrowUnsigned arg.asInt64) ∗
     ptsTo (symAddr symXdigits) .discarded zigXdigitsAtom.bytes ∗ ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes ∗ F) ⊢
    CoreWpBlk onExit symAddr sc vc ab post bArmHex
      (coreArmHexArgs cnt sc.fAddr sPtr fp v8 cntRem flNorm xp conv.toByte wNat pVal) :=
  core_arm_hex_any_ok (ext := printfCoreEnvCtx symAddr sc vc)
    (printfCoreEnvCtx_calls_fwritex symAddr sc vc) (printfCoreEnvCtx_calls_pad symAddr sc vc)
    hConv hFl hXp hPrec hAb0NoWrap hLStrVa hCntLt hCntRem hWLt hNoOvf hLoop

/-- `Arm64EnvCtx`-polymorphic `%p` conversion arm from `bArmPtr` (`b151`, `0x0974`) falling through
    into `bArmHex` and `bNumEpilogue` back to `bLoop` (`b1`), handling both `prec = none` and
    `prec = some pNat` and both `NULL` and nonzero pointers, and reclaiming `[ab 0 + 384]`. -/
theorem core_arm_ptr_any_ok
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {sc : SnStreamCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {cnt wNat : Nat} {sPtr fp cntRem : BitVec 64} {v8 : BitVec 128} {td : Bool} {acc : List (BitVec 8)}
    {flNorm : FmtFlags} {prec : Option Nat} {len : FmtLength} {arg : FmtArg}
    {xp : Bool} {pVal : BitVec 32} {F : SepProp}
    (hFwritex : ∀ srcAddr dq td acc srcBytes,
      ext.calls symFwritex 1 (coreFwritexV4Spec sc (srcAddr, dq, td, acc, srcBytes)))
    (hPad : ∀ td acc c w l fl, ext.calls symPad 9 (corePadV4Spec sc (td, acc, c, w, l, fl)))
    (hFl : flNorm.leftAdj = true → flNorm.zeroPad = false) (hXp : xp = prec.isSome)
    (hPrec : (prec = none → pVal.msb = true) ∧ (∀ pNat, prec = some pNat → pVal = BitVec.ofNat 32 pNat ∧ pNat < 2 ^ 31))
    (hAb0NoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64) (hLStrVa : (ext.symAddr symLStr).toNat + 10 ≤ 2 ^ 64)
    (hCntLt : cnt < 2 ^ 31) (hCntRem : cntRem = BitVec.ofNat 64 (0x7fffffff - cnt)) (hWLt : wNat < 2 ^ 31)
    (hNoOvf : cnt + (fmtDirectiveBytes flNorm wNat prec len .p arg).length < 2 ^ 31)
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (sc.fileOwn true (acc ++ fmtDirectiveBytes flNorm wNat prec len .p arg) ∗
       ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
       ptsToUninit (ab 0 + 360#64) 24 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗ F) ⊢
      anyWpBlk onExit ext ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr (fmtDirectiveBytes flNorm wNat prec len .p arg).length fp v8')) :
    (sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
     ptsToUninit (ab 0 + 360#64) 24 ∗ ptsToU64 (ab 0 + 384#64) .full arg.asInt64 ∗
     ptsTo (ext.symAddr symXdigits) .discarded zigXdigitsAtom.bytes ∗ ptsTo (ext.symAddr symLStr) .discarded zigLStrAtom.bytes ∗ F) ⊢
    anyWpBlk onExit ext ab post bArmPtr
      (coreArmPtrArgs cnt sc.fAddr sPtr fp v8 cntRem flNorm xp wNat pVal) := by
  subst hXp; unfold coreArmPtrArgs; prog_enter; prog_steps_block; rw [fmtFlags_or_altForm flNorm]
  let pVal' : BitVec 32 := if BitVec.ult 16#32 pVal then pVal else 16#32
  have hPVal' : prec.isSome = true → pVal'.toNat < 2 ^ 31 := fun hSome => by
    cases prec with
    | none => simp at hSome
    | some pNat =>
      rcases hPrec.2 pNat rfl with ⟨rfl, hlt⟩; dsimp only [pVal']
      split
      · rw [bv32_ofNat_lt_toNat hlt]; exact hlt
      · decide
  have hOut := fmtDirectiveBytes_ptr_eq flNorm wNat prec len arg pVal hFl hPrec; dsimp only at hOut
  exact core_arm_hex_raw_ok (ext := ext) (u := arg.asInt64) (flNorm := { flNorm with altForm := true })
    (xp := prec.isSome) (lower := true) (pVal := pVal') hFwritex hPad (fun hl => hFl hl) hPVal' hAb0NoWrap hLStrVa hCntLt hCntRem hWLt
    (by dsimp only [pVal']; simp only [↓reduceIte]; rw [hOut]; exact hNoOvf)
    (fun v8' hV8' => by dsimp only [pVal']; simp only [↓reduceIte]; rw [hOut]; exact hLoop v8' hV8')

/-- Verified `%p` conversion arm from `bArmPtr` (`b151`, `0x0974`) falling through into `bArmHex`
    and `bNumEpilogue` back to `bLoop` (`b1`), handling both `prec = none` and `prec = some pNat`
    and both `NULL` and nonzero pointers, and reclaiming `[ab 0 + 384]`. -/
theorem core_arm_ptr_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaListCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {cnt wNat : Nat} {sPtr fp cntRem : BitVec 64} {v8 : BitVec 128} {td : Bool} {acc : List (BitVec 8)}
    {flNorm : FmtFlags} {prec : Option Nat} {len : FmtLength} {arg : FmtArg}
    {xp : Bool} {pVal : BitVec 32} {F : SepProp}
    (hFl : flNorm.leftAdj = true → flNorm.zeroPad = false) (hXp : xp = prec.isSome)
    (hPrec : (prec = none → pVal.msb = true) ∧ (∀ pNat, prec = some pNat → pVal = BitVec.ofNat 32 pNat ∧ pNat < 2 ^ 31))
    (hAb0NoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64) (hLStrVa : (symAddr symLStr).toNat + 10 ≤ 2 ^ 64)
    (hCntLt : cnt < 2 ^ 31) (hCntRem : cntRem = BitVec.ofNat 64 (0x7fffffff - cnt)) (hWLt : wNat < 2 ^ 31)
    (hNoOvf : cnt + (fmtDirectiveBytes flNorm wNat prec len .p arg).length < 2 ^ 31)
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (sc.fileOwn true (acc ++ fmtDirectiveBytes flNorm wNat prec len .p arg) ∗
       ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
       ptsToUninit (ab 0 + 360#64) 24 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗ F) ⊢
      CoreWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr (fmtDirectiveBytes flNorm wNat prec len .p arg).length fp v8')) :
    (sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
     ptsToUninit (ab 0 + 360#64) 24 ∗ ptsToU64 (ab 0 + 384#64) .full arg.asInt64 ∗
     ptsTo (symAddr symXdigits) .discarded zigXdigitsAtom.bytes ∗ ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes ∗ F) ⊢
    CoreWpBlk onExit symAddr sc vc ab post bArmPtr
      (coreArmPtrArgs cnt sc.fAddr sPtr fp v8 cntRem flNorm xp wNat pVal) :=
  core_arm_ptr_any_ok (ext := printfCoreEnvCtx symAddr sc vc)
    (printfCoreEnvCtx_calls_fwritex symAddr sc vc) (printfCoreEnvCtx_calls_pad symAddr sc vc)
    hFl hXp hPrec hAb0NoWrap hLStrVa hCntLt hCntRem hWLt hNoOvf hLoop

end

/-! ## 4. Octal (`%o`) Arm (`bArmOct`: `b129` → `b131` → `b132..b134` → `bNumEpilogue`) -/

private theorem core_oct_loop_ok
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {sc : SnStreamCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {cnt wNat : Nat} {sPtr fp cntRem nzVal : BitVec 64} {v8 : BitVec 128}
    {flNorm : FmtFlags} {xp : Bool} {pVal : BitVec 32} {F : SepProp}
    (cur : BitVec 64) (hCurNe : cur ≠ 0#64) (written : List (BitVec 8))
    (hLenLe : (fmtOctDigitsRaw cur.toNat).length + written.length ≤ 24)
    (hAfter : let full := fmtOctDigitsRaw cur.toNat ++ written
      (ptsToUninit (ab 0 + 360#64) (24 - full.length) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (384 - full.length)) .full full ∗ F) ⊢
      anyWpBlk onExit ext ab post 132
        [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr, Val.int .w64 fp, Val.v128 v8,
         Val.int .w64 cntRem, Val.int .w64 nzVal, Val.int .w64 (ab 0 + BitVec.ofNat 64 (384 - full.length)),
         Val.int .w64 (flNorm.toMask.zeroExtend 64), Val.int .w64 (if xp then 1#64 else 0#64),
         Val.int .w64 (BitVec.ofNat 64 wNat), Val.int .w64 (pVal.zeroExtend 64)]) :
    (ptsToUninit (ab 0 + 360#64) (24 - written.length) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (384 - written.length)) .full written ∗ F) ⊢
    anyWpBlk onExit ext ab post 131
      [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr, Val.int .w64 fp, Val.v128 v8,
       Val.int .w64 cntRem, Val.int .w64 nzVal, Val.int .w64 (ab 0 + BitVec.ofNat 64 (384 - written.length)),
       Val.int .w64 (flNorm.toMask.zeroExtend 64), Val.int .w64 cur, Val.int .w64 (if xp then 1#64 else 0#64),
       Val.int .w64 (BitVec.ofNat 64 wNat), Val.int .w64 (pVal.zeroExtend 64)] := by
  let P := fun (n : Nat) (args : List Val) =>
    ∃ₛ cur' : BitVec 64, ∃ₛ wr : List (BitVec 8),
      ⌜cur'.toNat = n ∧ cur' ≠ 0#64 ∧ (fmtOctDigitsRaw cur'.toNat).length + wr.length ≤ 24 ∧
       fmtOctDigitsRaw cur'.toNat ++ wr = fmtOctDigitsRaw cur.toNat ++ written ∧
       args = [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr, Val.int .w64 fp, Val.v128 v8,
         Val.int .w64 cntRem, Val.int .w64 nzVal, Val.int .w64 (ab 0 + BitVec.ofNat 64 (384 - wr.length)),
         Val.int .w64 (flNorm.toMask.zeroExtend 64), Val.int .w64 cur', Val.int .w64 (if xp then 1#64 else 0#64),
         Val.int .w64 (BitVec.ofNat 64 wNat), Val.int .w64 (pVal.zeroExtend 64)]⌝ ∗
      ptsToUninit (ab 0 + 360#64) (24 - wr.length) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (384 - wr.length)) .full wr ∗ F
  refine Entails.trans ?_ (wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased printfCoreProg
      ext { tlsBase := 0#64 } (fun o _ => onExit o)) 131 P ?_ cur.toNat _)
  · refine Entails.trans ?_ (sepExists_intro _ cur)
    refine Entails.trans ?_ (sepExists_intro _ written)
    exact pure_sepConj_intro_left ⟨rfl, hCurNe, hLenLe, rfl, rfl⟩ (Entails.refl _)
  · intro n args ih
    refine sepExists_elim fun cur' => sepExists_elim fun wr => pure_sepConj_elim_left fun ⟨hn, hne, hle, hacc, hargs⟩ => ?_
    subst hargs
    have hpos : 0 < cur'.toNat := Nat.pos_of_ne_zero fun h => hne (BitVec.eq_of_toNat_eq h)
    have hstep := fmtOctDigitsRaw_pos_step hpos cur'.isLt
    have hwrLt : wr.length < 24 := by rw [hstep, List.length_append, List.length_singleton] at hle; omega
    refine Entails.trans (sepConj_mono (buf_carve_tail_byte (ab 0) wr.length hwrLt) (Entails.refl _)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit (ab 0 + BitVec.ofNat 64 (384 - (wr.length + 1))) 1 ∗ ptsToUninit (ab 0 + 360#64) (24 - (wr.length + 1)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (384 - wr.length)) .full wr ∗ F) ?_
    prog_enter; prog_steps_block
    rw [oct_bfxil_byte cur', buf_step_addr_eq (ab 0) wr.length hwrLt]
    let b := BitVec.ofNat 8 (48 + cur'.toNat % 8)
    have hLenCons : wr.length + 1 = (b :: wr).length := rfl
    have hMerge :
        (ptsTo (ab 0 + BitVec.ofNat 64 (384 - (wr.length + 1))) .full [b] ∗
         ptsToUninit (ab 0 + 360#64) (24 - (wr.length + 1)) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (384 - wr.length)) .full wr ∗ F) ⊢
        (ptsToUninit (ab 0 + 360#64) (24 - (b :: wr).length) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (384 - (b :: wr).length)) .full (b :: wr) ∗ F) := by
      simp only [List.length_cons]
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 360#64) (24 - (wr.length + 1)) ∗
        (ptsTo (ab 0 + BitVec.ofNat 64 (384 - (wr.length + 1))) .full [b] ∗ ptsTo (ab 0 + BitVec.ofNat 64 (384 - wr.length)) .full wr) ∗ F) ?_
      exact sepConj_mono (Entails.refl _) (sepConj_mono (buf_cons_byte (ab 0) b wr hwrLt) (Entails.refl _))
    refine Entails.trans hMerge ?_; rw [hLenCons]
    split
    · rename_i hnext
      have hne' : (cur' >>> 3) ≠ 0#64 := by simpa using hnext
      have hlt' : (cur' >>> 3).toNat < n := by rw [bv_shr3_toNat, ← hn]; omega
      have hacc' : fmtOctDigitsRaw (cur' >>> 3).toNat ++ (b :: wr) = fmtOctDigitsRaw cur.toNat ++ written := by
        rw [bv_shr3_toNat, ← List.singleton_append, ← List.append_assoc, ← hstep, hacc]
      have hle' : (fmtOctDigitsRaw (cur' >>> 3).toNat).length + (b :: wr).length ≤ 24 := by
        rw [bv_shr3_toNat]; simp only [List.length_cons]; rw [hstep, List.length_append, List.length_singleton] at hle; omega
      refine Entails.trans ?_ (ih (cur' >>> 3).toNat _ hlt')
      refine Entails.trans ?_ (sepExists_intro _ (cur' >>> 3))
      refine Entails.trans ?_ (sepExists_intro _ (b :: wr))
      exact pure_sepConj_intro_left ⟨rfl, hne', hle', hacc', rfl⟩ (Entails.refl _)
    · rename_i hzero
      have hdiv0 : cur'.toNat / 8 = 0 := by have := congrArg BitVec.toNat (by simpa using hzero : (cur' >>> 3) = 0#64); rwa [bv_shr3_toNat] at this
      rw [show b :: wr = fmtOctDigitsRaw cur.toNat ++ written by
        rw [← hacc, hstep, hdiv0, fmtOctDigitsRaw_zero, List.nil_append, List.singleton_append]]
      exact hAfter

private theorem core_oct_post_ok
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {sc : SnStreamCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {cnt wNat : Nat} {sPtr fp cntRem u : BitVec 64} {v8 : BitVec 128} {td : Bool} {acc : List (BitVec 8)}
    {flNorm : FmtFlags} {prec : Option Nat} {len : FmtLength} {arg : FmtArg} {pVal : BitVec 32} {F : SepProp}
    (hFwritex : ∀ srcAddr dq td acc srcBytes,
      ext.calls symFwritex 1 (coreFwritexV4Spec sc (srcAddr, dq, td, acc, srcBytes)))
    (hPad : ∀ td acc c w l fl, ext.calls symPad 9 (corePadV4Spec sc (td, acc, c, w, l, fl)))
    (hu : u = len.narrowUnsigned arg.asInt64) (hFl : flNorm.leftAdj = true → flNorm.zeroPad = false)
    (hPrec : (prec = none → pVal.msb = true) ∧ (∀ pNat, prec = some pNat → pVal = BitVec.ofNat 32 pNat ∧ pNat < 2 ^ 31))
    (hAb0NoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hCntLt : cnt < 2 ^ 31) (hCntRem : cntRem = BitVec.ofNat 64 (0x7fffffff - cnt)) (hWLt : wNat < 2 ^ 31)
    (hNoOvf : cnt + (fmtDirectiveBytes flNorm wNat prec len .o arg).length < 2 ^ 31)
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (sc.fileOwn true (acc ++ fmtDirectiveBytes flNorm wNat prec len .o arg) ∗
       ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
       ptsToUninit (ab 0 + 360#64) 24 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗ F) ⊢
      anyWpBlk onExit ext ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr (fmtDirectiveBytes flNorm wNat prec len .o arg).length fp v8')) :
    let digs := fmtOctDigitsRaw u.toNat
    (sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
     ptsToUninit (ab 0 + 360#64) (24 - digs.length) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (384 - digs.length)) .full digs ∗
     ptsToU64 (ab 0 + 384#64) .full u ∗ F) ⊢
    anyWpBlk onExit ext ab post 132
      [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr, Val.int .w64 fp, Val.v128 v8,
       Val.int .w64 cntRem, Val.int .w64 u, Val.int .w64 (ab 0 + BitVec.ofNat 64 (384 - digs.length)),
       Val.int .w64 (flNorm.toMask.zeroExtend 64), Val.int .w64 (if prec.isSome then 1#64 else 0#64),
       Val.int .w64 (BitVec.ofNat 64 wNat), Val.int .w64 (pVal.zeroExtend 64)] := by
  subst hu; let u := len.narrowUnsigned arg.asInt64; let digs := fmtOctDigitsRaw u.toNat
  have hDigsLe22 : digs.length ≤ 22 := fmtOctDigitsRaw_length_u64 u.toNat
  have hDigsLe24 : digs.length ≤ 24 := Nat.le_trans hDigsLe22 (by decide)
  have hNzBody : (u = 0#64 → digs = []) ∧ (u ≠ 0#64 → 0 < digs.length) :=
    ⟨fun h => by dsimp only [digs]; rw [h]; exact fmtOctDigitsRaw_zero, fun h => fmtOctDigitsRaw_pos_len h⟩
  have hFinish : ∀ (pFin : BitVec 32), (prec.isSome = true → pFin.toNat < 2 ^ 31) →
      fmtPadAssemble (if prec.isSome then { flNorm with zeroPad := false } else flNorm) wNat
        (numEpiloguePrec (decide (u ≠ 0#64)) pFin digs.length) [] digs = fmtDirectiveBytes flNorm wNat prec len .o arg →
      (sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
       ptsToUninit (ab 0 + 360#64) (24 - digs.length) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (384 - digs.length)) .full digs ∗
       ptsToU64 (ab 0 + 384#64) .full u ∗ F) ⊢
      anyWpBlk onExit ext ab post 159
        [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr, Val.int .w64 fp, Val.v128 v8,
         Val.int .w64 cntRem, Val.int .w64 u, Val.int .w64 (ab 0 + BitVec.ofNat 64 (384 - digs.length)),
         Val.int .w64 (flNorm.toMask.zeroExtend 64), Val.int .w64 (if prec.isSome then 1#64 else 0#64), Val.int .w64 0#64,
         Val.int .w64 (BitVec.ofNat 64 wNat), Val.int .w64 (pFin.zeroExtend 64)] := by
    intro pFin hPV hOut; prog_enter; prog_steps_block
    have hEpi := core_num_epilogue_any_ok
      (sc := sc) (ab := ab) (post := post) (onExit := onExit) (ext := ext)
      (cnt := cnt) (wNat := wNat) (sPtr := sPtr) (fp := fp) (cntRem := cntRem) (v8 := v8) (td := td) (acc := acc)
      (nzVal := u) (bodyPtr := ab 0 + BitVec.ofNat 64 (384 - digs.length)) (prefixPtr := ext.symAddr symLStr)
      (prefixBytes := []) (bodyBytes := digs) (prefixDq := .discarded) (flNorm := flNorm) (xp := prec.isSome) (pVal := pFin)
      (F := ptsToU64 (ab 0 + 384#64) .full u ∗ F) (F' := ptsToUninit (ab 0 + 384#64) 8 ∗ F)
      hFwritex hPad hFl hPV hNzBody hDigsLe24 rfl hAb0NoWrap (by have := (ext.symAddr symLStr).isLt; simp; omega) hCntLt hCntRem hWLt (by decide)
      (by simpa only [hOut] using hNoOvf)
      (coreArg_downgrade_drop (ab 0) u (ptsTo (ext.symAddr symLStr) .discarded []) F)
      (fun v8' hV8' => by refine Entails.trans (by sep_perm) ?_; simpa only [hOut] using hLoop v8' hV8')
    refine Entails.trans ?_ hEpi; rw [ptsTo_nil]; sep_perm
  dsimp only; prog_enter; prog_steps_block; rw [fmtFlags_altForm_eq_zero flNorm]
  split
  · rename_i hNoAlt
    have hAltF : flNorm.altForm = false := by cases h : flNorm.altForm <;> simp_all
    prog_steps_block
    exact hFinish pVal (prec_to_pValid hPrec) (fmtDirectiveBytes_oct_noAlt_eq flNorm wNat prec len arg pVal hFl hAltF hPrec)
  · rename_i hAltNeg
    have hAltT : flNorm.altForm = true := by cases h : flNorm.altForm <;> simp_all
    prog_steps_block
    rw [buf_sub_len_eq (ab 0) digs.length hDigsLe24, bv64_slt_sext32_of_prec hDigsLe22 hPrec]
    have hAdd1 : ((BitVec.ofNat 64 digs.length).truncate 32 + 1#32).zeroExtend 64 = (BitVec.ofNat 32 (digs.length + 1)).zeroExtend 64 := by
      congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have hd1Lt : digs.length + 1 < 2 ^ 31 := by omega
    cases prec with
    | none =>
      simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block; rw [hAdd1]
      exact hFinish (BitVec.ofNat 32 (digs.length + 1)) (fun h => by simp at h)
        (fmtDirectiveBytes_oct_alt_eq flNorm wNat none len arg (digs.length + 1) hFl hAltT hd1Lt (by dsimp only [digs, u]; simp))
    | some pNat =>
      rcases hPrec.2 pNat rfl with ⟨rfl, hplt⟩
      by_cases hltNat : digs.length < pNat
      · simp only [hltNat, decide_true, ↓reduceIte]; prog_steps_block
        exact hFinish (BitVec.ofNat 32 pNat) (fun _ => by rw [bv32_ofNat_lt_toNat hplt]; exact hplt)
          (fmtDirectiveBytes_oct_alt_eq flNorm wNat (some pNat) len arg pNat hFl hAltT hplt (by dsimp only [digs, u] at hltNat ⊢; simp; omega))
      · simp only [hltNat, decide_false, Bool.false_eq_true, ↓reduceIte]; prog_steps_block; rw [hAdd1]
        exact hFinish (BitVec.ofNat 32 (digs.length + 1)) (fun _ => by rw [bv32_ofNat_lt_toNat hd1Lt]; exact hd1Lt)
          (fmtDirectiveBytes_oct_alt_eq flNorm wNat (some pNat) len arg (digs.length + 1) hFl hAltT hd1Lt
            (by dsimp only [digs, u] at hltNat ⊢; simp; omega))

public section

/-- `Arm64EnvCtx`-polymorphic `%o` conversion arm from `bArmOct` (`b129`, `0x086c`) through
    `bNumEpilogue` back to `bLoop` (`b1`), handling all integer lengths, flags (including `#`
    alt-form on zero and nonzero values with `prec = none`/`some 0`/`some pNat`), width, and
    precision, and reclaiming `[ab 0 + 384]`. -/
theorem core_arm_oct_any_ok
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {sc : SnStreamCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {cnt wNat : Nat} {sPtr fp cntRem : BitVec 64} {v8 : BitVec 128} {td : Bool} {acc : List (BitVec 8)}
    {flNorm : FmtFlags} {prec : Option Nat} {len : FmtLength} {arg : FmtArg}
    {xp : Bool} {pVal : BitVec 32} {F : SepProp}
    (hFwritex : ∀ srcAddr dq td acc srcBytes,
      ext.calls symFwritex 1 (coreFwritexV4Spec sc (srcAddr, dq, td, acc, srcBytes)))
    (hPad : ∀ td acc c w l fl, ext.calls symPad 9 (corePadV4Spec sc (td, acc, c, w, l, fl)))
    (hFl : flNorm.leftAdj = true → flNorm.zeroPad = false) (hXp : xp = prec.isSome)
    (hPrec : (prec = none → pVal.msb = true) ∧ (∀ pNat, prec = some pNat → pVal = BitVec.ofNat 32 pNat ∧ pNat < 2 ^ 31))
    (hAb0NoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hCntLt : cnt < 2 ^ 31) (hCntRem : cntRem = BitVec.ofNat 64 (0x7fffffff - cnt)) (hWLt : wNat < 2 ^ 31)
    (hNoOvf : cnt + (fmtDirectiveBytes flNorm wNat prec len .o arg).length < 2 ^ 31)
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (sc.fileOwn true (acc ++ fmtDirectiveBytes flNorm wNat prec len .o arg) ∗
       ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
       ptsToUninit (ab 0 + 360#64) 24 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗ F) ⊢
      anyWpBlk onExit ext ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr (fmtDirectiveBytes flNorm wNat prec len .o arg).length fp v8')) :
    (sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
     ptsToUninit (ab 0 + 360#64) 24 ∗ ptsToU64 (ab 0 + 384#64) .full (len.narrowUnsigned arg.asInt64) ∗ F) ⊢
    anyWpBlk onExit ext ab post bArmOct
      (coreArmOctArgs cnt sc.fAddr sPtr fp v8 cntRem flNorm xp wNat pVal) := by
  subst hXp; unfold coreArmOctArgs; prog_enter; prog_steps_block
  let u := len.narrowUnsigned arg.asInt64
  split
  · rename_i hu0
    have hEq0 : u = 0#64 := by simpa using hu0
    have hPost := core_oct_post_ok (ext := ext) (u := u) (v8 := v8) (td := td) hFwritex hPad rfl hFl hPrec hAb0NoWrap hCntLt hCntRem hWLt hNoOvf hLoop
    have hDigs0 : fmtOctDigitsRaw u.toNat = [] := by rw [hEq0]; exact fmtOctDigitsRaw_zero
    simp only [hDigs0, List.length_nil, Nat.sub_zero, ptsTo_nil] at hPost
    exact Entails.trans (by sep_perm) hPost
  · rename_i huNe0
    have hNe0 : u ≠ 0#64 := by simpa using huNe0
    prog_steps_block
    have hLe24 : (fmtOctDigitsRaw u.toNat).length ≤ 24 := Nat.le_trans (fmtOctDigitsRaw_length_u64 u.toNat) (by decide)
    have hPost := core_oct_post_ok (ext := ext) (u := u) (v8 := v8) (td := td) hFwritex hPad rfl hFl hPrec hAb0NoWrap hCntLt hCntRem hWLt hNoOvf hLoop
    refine Entails.trans ?_ (core_oct_loop_ok (ext := ext) (nzVal := u) (flNorm := flNorm) (xp := prec.isSome) (pVal := pVal)
      (F := sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
            ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToU64 (ab 0 + 384#64) .full u ∗ F)
      u hNe0 [] (by simpa using hLe24) (by simpa only [List.append_nil] using Entails.trans (by sep_perm) hPost))
    simp only [List.length_nil, Nat.sub_zero, ptsTo_nil]; sep_perm

/-- Verified `%o` conversion arm from `bArmOct` (`b129`, `0x086c`) through `bNumEpilogue` back to
    `bLoop` (`b1`), handling all integer lengths, flags (including `#` alt-form on zero and nonzero
    values with `prec = none`/`some 0`/`some pNat`), width, and precision, and reclaiming
    `[ab 0 + 384]`. -/
theorem core_arm_oct_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaListCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {cnt wNat : Nat} {sPtr fp cntRem : BitVec 64} {v8 : BitVec 128} {td : Bool} {acc : List (BitVec 8)}
    {flNorm : FmtFlags} {prec : Option Nat} {len : FmtLength} {arg : FmtArg}
    {xp : Bool} {pVal : BitVec 32} {F : SepProp}
    (hFl : flNorm.leftAdj = true → flNorm.zeroPad = false) (hXp : xp = prec.isSome)
    (hPrec : (prec = none → pVal.msb = true) ∧ (∀ pNat, prec = some pNat → pVal = BitVec.ofNat 32 pNat ∧ pNat < 2 ^ 31))
    (hAb0NoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hCntLt : cnt < 2 ^ 31) (hCntRem : cntRem = BitVec.ofNat 64 (0x7fffffff - cnt)) (hWLt : wNat < 2 ^ 31)
    (hNoOvf : cnt + (fmtDirectiveBytes flNorm wNat prec len .o arg).length < 2 ^ 31)
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (sc.fileOwn true (acc ++ fmtDirectiveBytes flNorm wNat prec len .o arg) ∗
       ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
       ptsToUninit (ab 0 + 360#64) 24 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗ F) ⊢
      CoreWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr (fmtDirectiveBytes flNorm wNat prec len .o arg).length fp v8')) :
    (sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
     ptsToUninit (ab 0 + 360#64) 24 ∗ ptsToU64 (ab 0 + 384#64) .full (len.narrowUnsigned arg.asInt64) ∗ F) ⊢
    CoreWpBlk onExit symAddr sc vc ab post bArmOct
      (coreArmOctArgs cnt sc.fAddr sPtr fp v8 cntRem flNorm xp wNat pVal) :=
  core_arm_oct_any_ok (ext := printfCoreEnvCtx symAddr sc vc)
    (printfCoreEnvCtx_calls_fwritex symAddr sc vc) (printfCoreEnvCtx_calls_pad symAddr sc vc)
    hFl hXp hPrec hAb0NoWrap hCntLt hCntRem hWLt hNoOvf hLoop

end

end VerifiedLibraries.Musl.Snprintf.Zig
