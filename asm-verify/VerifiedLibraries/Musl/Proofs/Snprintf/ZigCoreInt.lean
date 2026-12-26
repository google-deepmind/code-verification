/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreEnv

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.StackFrame
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreEpilogue

/-!
# `%d` / `%i` / `%u` Decimal Formatting Arms for Zig/Musl `printf_core`
(`VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreInt`)

Verifies the shared decimal `fmt_u` loop and the `%d`/`%i`/`%u` arms of Zig 0.17.1 /
musl 1.2.5 `printf_core` (`zigPrintfCoreAtom`) on ProofLib V5 `MidProg` (`CoreWpBlk`):
- `core_fmt_u_nz_ok`: non-zero decimal loop (`bFmtUNz = 211`, `0x0e6c` → `b212` → `b213` → `bNumEpilogue`).
- `core_fmt_u_loop_ok`: shared decimal `fmt_u` (`bFmtU = 210`, `0x0e68` → `b211`/`b214` → `bNumEpilogue`),
  handling `0#64` (`[]`), arbitrary `u : BitVec 64` (up to `UINT64_MAX`), and `INT64_MIN` magnitude `2^63`.
- `core_arm_int_ok`: `%d` / `%i` arm (`bArmInt = 94`, `0x056c`) → `-`/`+`/` `/empty prefix
  → `core_fmt_u_nz_ok`/`core_fmt_u_loop_ok` → `core_num_epilogue_ok` → `bLoop`, matching `fmtDirectiveBytes`.
- `core_arm_uint_ok`: `%u` arm (`bArmUint = 160`, `0x09dc`) → empty prefix → `core_fmt_u_loop_ok`
  → `core_num_epilogue_ok` → `bLoop`, matching `fmtDirectiveBytes`.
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

/-! ## 1. Block IDs & Exact Entry Argument Lists -/

/-- Shared decimal `fmt_u` `cbz` entry (`0x0e68`), non-zero loop entry (`0x0e6c`),
    and `umulh` div-by-10 loop body (`0x0e70`). -/
@[expose] public def bFmtU     : BlockId := 210
@[expose] public def bFmtUNz   : BlockId := 211
@[expose] public def bFmtULoop : BlockId := 212

/-- Exact 15-value entry argument list for `bFmtU` (`b210`) and `bFmtUNz` (`b211`). -/
@[expose] public def coreFmtUArgs (cnt : Nat) (fAddr sPtr fp : BitVec 64) (v8 : BitVec 128)
    (cntRem u : BitVec 64) (flNorm : FmtFlags) (xp : Bool)
    (prefixPtr : BitVec 64) (pl w : Nat) (pVal : BitVec 32) : List Val :=
  [Val.int .w64 coreMagic10, Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr,
   Val.int .w64 sPtr, Val.int .w64 fp, Val.v128 v8, Val.int .w64 cntRem, Val.int .w64 u,
   Val.int .w64 (flNorm.toMask.zeroExtend 64), Val.int .w64 (if xp then 1#64 else 0#64),
   Val.int .w64 prefixPtr, Val.int .w64 10#64, Val.int .w64 (BitVec.ofNat 64 pl),
   Val.int .w64 (BitVec.ofNat 64 w), Val.int .w64 (pVal.zeroExtend 64)]

/-- Exact 11-value entry argument list for `bArmInt` (`b94`, `0x056c`) and `bArmUint` (`b160`, `0x09dc`),
    matching `bSwitch` (`b93`) jump-table targets `17` (`.d`), `22` (`.i`), and `34` (`.u`). -/
@[expose] public def coreArmDecArgs (cnt : Nat) (fAddr sPtr fp : BitVec 64) (v8 : BitVec 128)
    (cntRem : BitVec 64) (flNorm : FmtFlags) (xp : Bool) (w : Nat) (pVal : BitVec 32) : List Val :=
  [Val.int .w64 coreMagic10, Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr,
   Val.int .w64 sPtr, Val.int .w64 fp, Val.v128 v8, Val.int .w64 cntRem,
   Val.int .w64 (flNorm.toMask.zeroExtend 64), Val.int .w64 (if xp then 1#64 else 0#64),
   Val.int .w64 (BitVec.ofNat 64 w), Val.int .w64 (pVal.zeroExtend 64)]

/-! ## 2. Pure Arithmetic, Buffer Pointer, Flag, & `fmtDirectiveBytes` Lemmas -/

private theorem progArch_symAddr_eq (P : MidProg) (ext : Arm64EnvCtx)
    (onExit : ProcessOutcome → Prop) (s : SymId) :
    (progArch arm64V4Arch .erased P ext {} (fun o _ => onExit o)).symAddr ext s = ext.symAddr s := rfl

private theorem printfCoreEnvCtx_symAddr (symAddr : SymId → BitVec 64)
    (sc : SnStreamCfg) (vc : VaListCfg) (s : SymId) :
    (printfCoreEnvCtx symAddr sc vc).symAddr s = symAddr s := rfl

private theorem umulh_coreMagic10_shr3 (u : BitVec 64) :
    evalBinOp .mulhU .w64 u coreMagic10 >>> 3 = BitVec.ofNat 64 (u.toNat / 10) := by
  change (BitVec.ofNat 64 ((u.toNat * coreMagic10.toNat) / 2 ^ 64)) >>> 3 = _
  have hEq : BitVec.setWidth 64 ((BitVec.setWidth 128 u * BitVec.ofNat 128 0xcccccccccccccccd) >>> 64) =
      BitVec.ofNat 64 ((u.toNat * coreMagic10.toNat) / 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    have hlt : (u.toNat * coreMagic10.toNat) / 2 ^ 64 < 2 ^ 64 :=
      Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt u.isLt coreMagic10.isLt)
    have hsw : BitVec.setWidth 128 coreMagic10 = BitVec.ofNat 128 0xcccccccccccccccd := rfl
    rw [← hsw, umulh64_toNat u coreMagic10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [← hEq, bv_umulh_div10_bv u]

private theorem bv32_rem10_or_ascii_trunc8 (u : BitVec 64) :
    ((u.truncate 32 - (BitVec.ofNat 64 (u.toNat / 10)).truncate 32 * 10#32) |||
      0x30#32).truncate 8 = BitVec.ofNat 8 (48 + u.toNat % 10) := by
  have hAdd : (BitVec.ofNat 64 (u.toNat / 10)).truncate 32 * 10#32 + BitVec.ofNat 32 (u.toNat % 10) =
      u.truncate 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show u.toNat / 10 < 2 ^ 64 by have := u.isLt; omega),
      ← Nat.mul_mod, ← Nat.add_mod, Nat.div_add_mod']
  have hSub : u.truncate 32 - (BitVec.ofNat 64 (u.toNat / 10)).truncate 32 * 10#32 =
      BitVec.ofNat 32 (u.toNat % 10) := by rw [← hAdd, BitVec.add_comm, BitVec.add_sub_cancel]
  rw [hSub]
  have hCases : u.toNat % 10 = 0 ∨ u.toNat % 10 = 1 ∨ u.toNat % 10 = 2 ∨ u.toNat % 10 = 3 ∨
      u.toNat % 10 = 4 ∨ u.toNat % 10 = 5 ∨ u.toNat % 10 = 6 ∨ u.toNat % 10 = 7 ∨
      u.toNat % 10 = 8 ∨ u.toNat % 10 = 9 := by omega
  rcases hCases with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> rfl

private theorem bv64_buf_step (base : BitVec 64) {k : Nat} (hk : k < 24) :
    (base + BitVec.ofNat 64 (384 - k)) + 0xffffffffffffffff#64 = base + BitVec.ofNat 64 (384 - (k + 1)) := by
  have h1 : BitVec.ofNat 64 (384 - k) = BitVec.ofNat 64 (384 - (k + 1)) + 1#64 := by
    rw [show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]; congr 1; omega
  have h0 : 1#64 + 0xffffffffffffffff#64 = 0#64 := rfl
  rw [h1, BitVec.add_assoc, BitVec.add_assoc, h0, BitVec.add_zero]

private theorem bv64_buf_split_addr (base : BitVec 64) {k : Nat} (hk : k < 24) :
    (base + 360#64) + BitVec.ofNat 64 (24 - (k + 1)) = base + BitVec.ofNat 64 (384 - (k + 1)) := by
  rw [BitVec.add_assoc, show (360#64) = BitVec.ofNat 64 360 from rfl, ← BitVec.ofNat_add]; congr 2; omega

private theorem bv64_buf_adj (base : BitVec 64) {k : Nat} (hk : k < 24) :
    (base + BitVec.ofNat 64 (384 - (k + 1))) + BitVec.ofNat 64 1 = base + BitVec.ofNat 64 (384 - k) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega

private theorem fmtDecDigitsRaw_pos_length {n : Nat} (hpos : 0 < n) (hlt : n < 10 ^ 20) :
    0 < (fmtDecDigitsRaw n).length := by rw [fmtDecDigitsRaw_pos_step hpos hlt]; simp

private theorem bv64_msb_and_ne_zero (x : BitVec 64) :
    ((x &&& 0x8000000000000000#64) != 0#64) = x.msb := by
  have hMask : (0x8000000000000000#64) = BitVec.twoPow 64 63 := rfl
  rw [hMask]
  cases h : x.msb
  · have h63 : x.getLsbD 63 = false := by simpa [BitVec.msb_eq_getLsbD_last] using h
    have hz : x &&& BitVec.twoPow 64 63 = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_twoPow]
      by_cases hEq : 63 = i
      · subst hEq; simp only [decide_true, Bool.and_true]; simpa [BitVec.getLsbD_eq_getElem] using h63
      · simp [hEq]
    simp [hz]
  · have h63 : x.getLsbD 63 = true := by simpa [BitVec.msb_eq_getLsbD_last] using h
    have hne : x &&& BitVec.twoPow 64 63 ≠ 0#64 := fun h0 => by
      have hBit := congrArg (fun v => v.getLsbD 63) h0
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_twoPow, h63] at hBit
      simp at hBit
    simp [hne]

private theorem bv64_neg_ne_zero_of_msb {x : BitVec 64} (hmsb : x.msb = true) : (0#64 - x) ≠ 0#64 := by
  have hge : 2 ^ 63 ≤ x.toNat := by rw [BitVec.msb_eq_decide] at hmsb; exact of_decide_eq_true hmsb
  have hlt := x.isLt
  intro hEq; have h0 := congrArg BitVec.toNat hEq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at h0; omega

private theorem fmtFlags_test_plus (fl : FmtFlags) :
    ((fl.toMask.zeroExtend 64 &&& 0x0000000000000800#64) != 0#64) = fl.plusSign := by
  rcases fl with ⟨a, b, c, d, e⟩; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

private theorem fmtFlags_test_space_and1 (fl : FmtFlags) :
    (fl.toMask &&& 0x00000001#32) = if fl.spaceSign then 1#32 else 0#32 := by
  rcases fl with ⟨a, b, c, d, e⟩; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

private theorem ptsTo_lStr_slice (base : BitVec 64) (off len : Nat)
    (hBound : off + len ≤ zigLStrAtom.bytes.length) :
    ptsTo base .discarded zigLStrAtom.bytes ⊢
      ptsTo (base + BitVec.ofNat 64 off) .discarded ((zigLStrAtom.bytes.drop off).take len) := by
  have hParts : zigLStrAtom.bytes =
      zigLStrAtom.bytes.take off ++ (zigLStrAtom.bytes.drop off).take len ++ zigLStrAtom.bytes.drop (off + len) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hLen10 : (zigLStrAtom.bytes.take off).length + ((zigLStrAtom.bytes.drop off).take len).length +
      (zigLStrAtom.bytes.drop (off + len)).length ≤ 2 ^ 64 := by have := zigLStrAtom_bytes_length; simp; omega
  have hTakeLen : (zigLStrAtom.bytes.take off).length = off := by simp; omega
  have hSplit : ptsTo base .discarded zigLStrAtom.bytes =
      (ptsTo base .discarded (zigLStrAtom.bytes.take off) ∗
       ptsTo (base + BitVec.ofNat 64 off) .discarded ((zigLStrAtom.bytes.drop off).take len) ∗
       ptsTo (base + BitVec.ofNat 64 (off + ((zigLStrAtom.bytes.drop off).take len).length))
         .discarded (zigLStrAtom.bytes.drop (off + len))) := by
    have h0 := AtomSep.ptsTo_split3 (addr := base) (dq := .discarded) hLen10
    rw [← hParts, hTakeLen] at h0; exact h0
  rw [hSplit]
  exact Entails.trans (sepConj_mono (affine_elim _) (sepConj_mono (Entails.refl _) (affine_elim _))) (by sep_perm)

private theorem fmtFlags_norm_idem (flNorm : FmtFlags)
    (hFl : flNorm.leftAdj = true → flNorm.zeroPad = false) :
    (if flNorm.leftAdj then { flNorm with zeroPad := false } else flNorm) = flNorm := by
  rcases flNorm with ⟨l, a, z, p, s⟩; cases l
  · rfl
  · simp only [↓reduceIte]; have hz := hFl rfl; subst hz; rfl

private theorem numEpiloguePrec_eq_fmt (u : BitVec 64) (prec : Option Nat) (xp : Bool) (pVal : BitVec 32)
    (hPrec : match prec with
      | none => xp = false ∧ pVal.msb = true
      | some pNat => xp = true ∧ pNat < 2 ^ 31 ∧ pVal = BitVec.ofNat 32 pNat) (digsLen : Nat) :
    numEpiloguePrec (decide ((if u = 0#64 then 0#64 else 1#64) ≠ 0#64)) pVal digsLen =
      (if u.toNat = 0 ∧ prec = some 0 then 0
       else max (prec.getD 0) (digsLen + if u.toNat = 0 then 1 else 0)) := by
  have huEq : (u = 0#64) ↔ (u.toNat = 0) :=
    ⟨fun h => by subst h; rfl, fun h => BitVec.eq_of_toNat_eq (by simpa using h)⟩
  cases prec with
  | none =>
    rcases hPrec with ⟨_, hMsb⟩
    have hPNe0 : pVal ≠ 0#32 := fun h0 => by subst h0; simp at hMsb
    unfold numEpiloguePrec
    by_cases hu : u = 0#64
    · simp [hu, hMsb, hPNe0]
    · simp [hu, mt huEq.mpr hu, hMsb]
  | some pNat =>
    rcases hPrec with ⟨_, hPLt, hPVal⟩
    have hPToNat : pVal.toNat = pNat := by rw [hPVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hPMsb : pVal.msb = false := by rw [BitVec.msb_eq_decide, hPToNat]; exact decide_eq_false (by omega)
    have hPZero : (pVal = 0#32) ↔ pNat = 0 :=
      ⟨fun h => by rw [← hPToNat, h]; rfl, fun h => by rw [hPVal, h]⟩
    unfold numEpiloguePrec
    by_cases hu : u = 0#64
    · by_cases hp0 : pNat = 0
      · simp [hu, hp0, hPZero.mpr hp0]
      · simp [hu, hp0, mt hPZero.mp hp0, hPMsb, hPToNat]
    · simp [hu, mt huEq.mpr hu, hPMsb, hPToNat]

private theorem fmtDirectiveBytes_int_eq (flNorm : FmtFlags)
    (hFl : flNorm.leftAdj = true → flNorm.zeroPad = false) (wNat : Nat) (prec : Option Nat)
    (xp : Bool) (pVal : BitVec 32)
    (hPrec : match prec with
      | none => xp = false ∧ pVal.msb = true
      | some pNat => xp = true ∧ pNat < 2 ^ 31 ∧ pVal = BitVec.ofNat 32 pNat)
    (len : FmtLength) (conv : FmtConv) (hConv : conv = .d ∨ conv = .i)
    (arg : FmtArg) (argVal : BitVec 64) (hArg : argVal = len.narrowSigned arg.asInt64) :
    let u : BitVec 64 := if argVal.msb then -argVal else argVal
    let digs := fmtDecDigitsRaw u.toNat
    let pfx : List (BitVec 8) :=
      if argVal.msb then [0x2d#8] else if flNorm.plusSign then [0x2b#8]
      else if flNorm.spaceSign then [0x20#8] else []
    let flEff := if xp then { flNorm with zeroPad := false } else flNorm
    let nzVal : BitVec 64 := if u = 0#64 then 0#64 else 1#64
    fmtPadAssemble flEff wNat (numEpiloguePrec (decide (nzVal ≠ 0#64)) pVal digs.length) pfx digs =
      fmtDirectiveBytes flNorm wNat prec len conv arg := by
  have hXp : xp = prec.isSome := by cases prec <;> exact hPrec.1
  have hNorm := fmtFlags_norm_idem flNorm hFl
  have hMag : (if argVal.msb = true then (-argVal).toNat else argVal.toNat) =
      (if argVal.msb = true then -argVal else argVal).toNat := by cases argVal.msb <;> rfl
  rcases hConv with rfl | rfl <;>
  · unfold fmtDirectiveBytes; dsimp only
    rw [hNorm, ← hArg, ← hXp, hMag,
      numEpiloguePrec_eq_fmt (if argVal.msb = true then -argVal else argVal) prec xp pVal hPrec]

private theorem fmtDirectiveBytes_uint_eq (flNorm : FmtFlags)
    (hFl : flNorm.leftAdj = true → flNorm.zeroPad = false) (wNat : Nat) (prec : Option Nat)
    (xp : Bool) (pVal : BitVec 32)
    (hPrec : match prec with
      | none => xp = false ∧ pVal.msb = true
      | some pNat => xp = true ∧ pNat < 2 ^ 31 ∧ pVal = BitVec.ofNat 32 pNat)
    (len : FmtLength) (arg : FmtArg) (argVal : BitVec 64)
    (hArg : argVal = len.narrowUnsigned arg.asInt64) :
    let digs := fmtDecDigitsRaw argVal.toNat
    let flEff := if xp then { flNorm with zeroPad := false } else flNorm
    let nzVal : BitVec 64 := if argVal = 0#64 then 0#64 else 1#64
    fmtPadAssemble flEff wNat (numEpiloguePrec (decide (nzVal ≠ 0#64)) pVal digs.length) [] digs =
      fmtDirectiveBytes flNorm wNat prec len .u arg := by
  have hXp : xp = prec.isSome := by cases prec <;> exact hPrec.1
  have hNorm := fmtFlags_norm_idem flNorm hFl
  unfold fmtDirectiveBytes; dsimp only
  rw [hNorm, ← hArg, ← hXp, numEpiloguePrec_eq_fmt argVal prec xp pVal hPrec]
  have huEq : (argVal = 0#64) ↔ (argVal.toNat = 0) :=
    ⟨fun h => by subst h; rfl, fun h => BitVec.eq_of_toNat_eq (by simpa using h)⟩
  by_cases hu : argVal = 0#64
  · simp [hu]
  · simp [hu, mt huEq.mpr hu]

/-- Normalizing `LEFT_ADJ` (`zeroPad := false`) leaves `fmtDirectiveBytes` unchanged. -/
public theorem fmtDirectiveBytes_normFlags (fl0 : FmtFlags) (w : Nat) (prec : Option Nat)
    (len : FmtLength) (conv : FmtConv) (arg : FmtArg) :
    fmtDirectiveBytes (if fl0.leftAdj then { fl0 with zeroPad := false } else fl0)
      w prec len conv arg = fmtDirectiveBytes fl0 w prec len conv arg := by
  unfold fmtDirectiveBytes
  have hIdem : (if (if fl0.leftAdj then { fl0 with zeroPad := false } else fl0).leftAdj
      then { (if fl0.leftAdj then { fl0 with zeroPad := false } else fl0) with zeroPad := false }
      else (if fl0.leftAdj then { fl0 with zeroPad := false } else fl0)) =
      (if fl0.leftAdj then { fl0 with zeroPad := false } else fl0) := by
    rcases fl0 with ⟨l, a, z, p, s⟩; cases l <;> rfl
  simp only [hIdem]

/-! ## 3. Shared Decimal `fmt_u` Loop (`b210`..`b214` → `b215`) -/

private def coreFmtULoopArgs (cnt : Nat) (fAddr sPtr fp : BitVec 64) (v8 : BitVec 128)
    (cntRem u curPtr : BitVec 64) (flNorm : FmtFlags) (xp : Bool)
    (prefixPtr : BitVec 64) (pl w : Nat) (pVal : BitVec 32) : List Val :=
  [Val.int .w64 coreMagic10, Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr,
   Val.int .w64 sPtr, Val.int .w64 fp, Val.v128 v8, Val.int .w64 cntRem, Val.int .w64 u,
   Val.int .w64 curPtr, Val.int .w64 (flNorm.toMask.zeroExtend 64),
   Val.int .w64 (if xp then 1#64 else 0#64), Val.int .w64 prefixPtr, Val.int .w64 10#64,
   Val.int .w64 (BitVec.ofNat 64 pl), Val.int .w64 (BitVec.ofNat 64 w), Val.int .w64 (pVal.zeroExtend 64)]

private theorem core_fmt_u_body_ok
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {cnt pl w : Nat}
    {fAddr sPtr fp cntRem prefixPtr : BitVec 64} {v8 : BitVec 128} {flNorm : FmtFlags}
    {xp : Bool} {pVal : BitVec 32} {F : SepProp} (n : Nat) :
    ∀ (u : BitVec 64) (accDigs : List (BitVec 8)),
      u.toNat = n → 0 < u.toNat → (fmtDecDigitsRaw u.toNat).length + accDigs.length ≤ 24 →
      ((ptsToUninit (ab 0 + 360#64) (24 - ((fmtDecDigitsRaw u.toNat).length + accDigs.length)) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (384 - ((fmtDecDigitsRaw u.toNat).length + accDigs.length)))
          .full (fmtDecDigitsRaw u.toNat ++ accDigs) ∗ F) ⊢
        anyWpBlk onExit ext ab post bNumEpilogue
          (coreNumEpilogueArgs cnt fAddr sPtr fp v8 cntRem 1#64
            (ab 0 + BitVec.ofNat 64 (384 - ((fmtDecDigitsRaw u.toNat).length + accDigs.length)))
            flNorm xp prefixPtr pl w pVal)) →
      (ptsToUninit (ab 0 + 360#64) (24 - accDigs.length) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (384 - accDigs.length)) .full accDigs ∗ F) ⊢
      anyWpBlk onExit ext ab post bFmtULoop
        (coreFmtULoopArgs cnt fAddr sPtr fp v8 cntRem u
          (ab 0 + BitVec.ofNat 64 (384 - accDigs.length)) flNorm xp prefixPtr pl w pVal) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u accDigs huN hPos hLen hEpi
    have hLt20 : u.toNat < 10 ^ 20 := Nat.lt_trans u.isLt (by decide)
    have hDigsStep := fmtDecDigitsRaw_pos_step hPos hLt20
    have hDigsPos : 0 < (fmtDecDigitsRaw u.toNat).length := fmtDecDigitsRaw_pos_length hPos hLt20
    have hAccLt : accDigs.length < 24 := by omega
    have hSplitUninit : ptsToUninit (ab 0 + 360#64) (24 - accDigs.length) ⊢
        ptsToUninit (ab 0 + 360#64) (24 - (accDigs.length + 1)) ∗
        ptsToUninit (ab 0 + BitVec.ofNat 64 (384 - (accDigs.length + 1))) 1 :=
      spatial_ptsToUninit_carve_prefix rfl (bv64_buf_split_addr (ab 0) hAccLt) (by omega) (by omega)
    refine Entails.trans (sepConj_mono hSplitUninit (Entails.refl _)) ?_
    unfold bFmtULoop coreFmtULoopArgs
    prog_enter; prog_pure_n 14
    rw [bv64_buf_step (ab 0) hAccLt]
    prog_store; prog_pure
    rw [umulh_coreMagic10_shr3 u, bv32_rem10_or_ascii_trunc8 u]
    dsimp only [Val.encodeLE, Val.asInt, ↓reduceDIte, wpOps]
    refine wpTerm_condBr_erased_eq
      (A := progArch arm64V4Arch .erased printfCoreProg ext {} (fun o _ => onExit o))
      (cond := (9#64).ult u) (inst := inferInstance)
      (tVals := coreFmtULoopArgs cnt fAddr sPtr fp v8 cntRem (BitVec.ofNat 64 (u.toNat / 10))
        (ab 0 + BitVec.ofNat 64 (384 - (accDigs.length + 1))) flNorm xp prefixPtr pl w pVal)
      (fVals := [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr, Val.int .w64 sPtr,
        Val.int .w64 fp, Val.v128 v8, Val.int .w64 cntRem,
        Val.int .w64 (ab 0 + BitVec.ofNat 64 (384 - (accDigs.length + 1))),
        Val.int .w64 (flNorm.toMask.zeroExtend 64), Val.int .w64 (if xp then 1#64 else 0#64),
        Val.int .w64 prefixPtr, Val.int .w64 (BitVec.ofNat 64 pl), Val.int .w64 (BitVec.ofNat 64 w),
        Val.int .w64 (pVal.zeroExtend 64)]) rfl rfl rfl rfl rfl ?_
    let ch : BitVec 8 := BitVec.ofNat 8 (48 + u.toNat % 10)
    have hCoal :
        (ptsTo (ab 0 + BitVec.ofNat 64 (384 - (accDigs.length + 1))) .full [ch] ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (384 - accDigs.length)) .full accDigs) ⊢
        ptsTo (ab 0 + BitVec.ofNat 64 (384 - (accDigs.length + 1))) .full (ch :: accDigs) := by
      simpa using ptsTo_coalesce_entails (dq := .full) (bs1 := [ch]) (bs2 := accDigs) (bv64_buf_adj (ab 0) hAccLt)
    have hPack :
        (ptsTo (ab 0 + BitVec.ofNat 64 (384 - (accDigs.length + 1))) .full [ch] ∗
         ptsToUninit (ab 0 + 360#64) (24 - (accDigs.length + 1)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (384 - accDigs.length)) .full accDigs ∗ F) ⊢
        (ptsToUninit (ab 0 + 360#64) (24 - (accDigs.length + 1)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (384 - (accDigs.length + 1))) .full (ch :: accDigs) ∗ F) :=
      Entails.trans (by sep_perm) (sepConj_mono (Entails.refl _) (sepConj_mono hCoal (Entails.refl _)))
    by_cases hGt : (9#64).ult u = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hGt)]
      have hGtNat : 9 < u.toNat := by simpa [BitVec.ult] using hGt
      have hQToNat : (BitVec.ofNat 64 (u.toNat / 10)).toNat = u.toNat / 10 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := u.isLt; omega)]
      have hLenStep : (fmtDecDigitsRaw (u.toNat / 10)).length + (ch :: accDigs).length =
          (fmtDecDigitsRaw u.toNat).length + accDigs.length := by rw [hDigsStep]; simp; omega
      have hAppStep : fmtDecDigitsRaw (u.toNat / 10) ++ (ch :: accDigs) =
          fmtDecDigitsRaw u.toNat ++ accDigs := by rw [hDigsStep, List.append_assoc]; rfl
      have hNext := ih (u.toNat / 10) (by omega) (BitVec.ofNat 64 (u.toNat / 10)) (ch :: accDigs)
        hQToNat (by omega) (by rw [hQToNat, hLenStep]; exact hLen)
        (by rw [hQToNat, hLenStep, hAppStep]; exact hEpi)
      simp only [List.length_cons] at hNext
      exact Entails.trans hPack hNext
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hGt)]
      have hLeNat : u.toNat ≤ 9 := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hGt; omega
      have hDigsSingle : fmtDecDigitsRaw u.toNat = [ch] := by
        rw [hDigsStep, show u.toNat / 10 = 0 by omega, fmtDecDigitsRaw_zero]; rfl
      have hLen1 : (fmtDecDigitsRaw u.toNat).length + accDigs.length = accDigs.length + 1 := by
        rw [hDigsSingle]; simp; omega
      have hApp1 : fmtDecDigitsRaw u.toNat ++ accDigs = ch :: accDigs := by rw [hDigsSingle]; rfl
      prog_steps_block
      exact Entails.trans hPack (by rw [hLen1, hApp1] at hEpi; exact hEpi)

private theorem core_fmt_u_nz_any_ok
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {cnt pl w : Nat}
    {fAddr sPtr fp cntRem u prefixPtr : BitVec 64} {v8 : BitVec 128} {flNorm : FmtFlags}
    {xp : Bool} {pVal : BitVec 32} {F : SepProp} (hNe : u ≠ 0#64)
    (hEpilogue :
      let digs := fmtDecDigitsRaw u.toNat
      (ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 360#64) (24 - digs.length) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (384 - digs.length)) .full digs ∗ F) ⊢
      anyWpBlk onExit ext ab post bNumEpilogue
        (coreNumEpilogueArgs cnt fAddr sPtr fp v8 cntRem 1#64
          (ab 0 + BitVec.ofNat 64 (384 - digs.length)) flNorm xp prefixPtr pl w pVal)) :
    (ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 360#64) 24 ∗ F) ⊢
    anyWpBlk onExit ext ab post bFmtUNz
      (coreFmtUArgs cnt fAddr sPtr fp v8 cntRem u flNorm xp prefixPtr pl w pVal) := by
  have hPos : 0 < u.toNat := Nat.pos_of_ne_zero fun h0 => hNe (BitVec.eq_of_toNat_eq (by simpa using h0))
  have hLen24 : (fmtDecDigitsRaw u.toNat).length + ([] : List (BitVec 8)).length ≤ 24 := by
    have := fmtDecDigitsRaw_length_le u.toNat; simp; omega
  unfold bFmtUNz coreFmtUArgs; prog_steps_block
  have hBody := core_fmt_u_body_ok (onExit := onExit) (ext := ext)
    (ab := ab) (post := post) (cnt := cnt) (pl := pl) (w := w) (fAddr := fAddr) (sPtr := sPtr)
    (fp := fp) (cntRem := cntRem) (prefixPtr := prefixPtr) (v8 := v8) (flNorm := flNorm)
    (xp := xp) (pVal := pVal) (F := ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ F)
    u.toNat u [] rfl hPos hLen24
    (by dsimp only at hEpilogue; simp only [List.length_nil, Nat.add_zero, List.append_nil]
        exact Entails.trans (by sep_perm) hEpilogue)
  have hNil : emp ⊢ ptsTo (ab 0 + BitVec.ofNat 64 (384 - 0)) .full [] := by rw [ptsTo_nil]; exact Entails.refl _
  exact Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono hNil (Entails.refl _))) hBody)

/-- Non-zero decimal formatting loop from `bFmtUNz` (`b211`, `0x0e6c`) through `b212`/`b213` to
    `bNumEpilogue` (`b215`): writes `fmtDecDigitsRaw u.toNat` backward into
    `[ab 0 + (384 - digs.length) .. ab 0 + 384)` and enters `bNumEpilogue` with `nzVal = 1#64`. -/
public theorem core_fmt_u_nz_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaListCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {cnt pl w : Nat}
    {fAddr sPtr fp cntRem u prefixPtr : BitVec 64} {v8 : BitVec 128} {flNorm : FmtFlags}
    {xp : Bool} {pVal : BitVec 32} {F : SepProp} (hNe : u ≠ 0#64)
    (hEpilogue :
      let digs := fmtDecDigitsRaw u.toNat
      (ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 360#64) (24 - digs.length) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (384 - digs.length)) .full digs ∗ F) ⊢
      CoreWpBlk onExit symAddr sc vc ab post bNumEpilogue
        (coreNumEpilogueArgs cnt fAddr sPtr fp v8 cntRem 1#64
          (ab 0 + BitVec.ofNat 64 (384 - digs.length)) flNorm xp prefixPtr pl w pVal)) :
    (ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 360#64) 24 ∗ F) ⊢
    CoreWpBlk onExit symAddr sc vc ab post bFmtUNz
      (coreFmtUArgs cnt fAddr sPtr fp v8 cntRem u flNorm xp prefixPtr pl w pVal) :=
  core_fmt_u_nz_any_ok (ext := printfCoreEnvCtx symAddr sc vc) hNe hEpilogue

private theorem core_fmt_u_loop_any_ok
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {cnt pl w : Nat}
    {fAddr sPtr fp cntRem u prefixPtr : BitVec 64} {v8 : BitVec 128} {flNorm : FmtFlags}
    {xp : Bool} {pVal : BitVec 32} {F : SepProp}
    (hEpilogue :
      let digs := fmtDecDigitsRaw u.toNat
      let nzVal : BitVec 64 := if u = 0#64 then 0#64 else 1#64
      (ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 360#64) (24 - digs.length) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (384 - digs.length)) .full digs ∗ F) ⊢
      anyWpBlk onExit ext ab post bNumEpilogue
        (coreNumEpilogueArgs cnt fAddr sPtr fp v8 cntRem nzVal
          (ab 0 + BitVec.ofNat 64 (384 - digs.length)) flNorm xp prefixPtr pl w pVal)) :
    (ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 360#64) 24 ∗ F) ⊢
    anyWpBlk onExit ext ab post bFmtU
      (coreFmtUArgs cnt fAddr sPtr fp v8 cntRem u flNorm xp prefixPtr pl w pVal) := by
  unfold bFmtU coreFmtUArgs; prog_steps_block; prog_branch
  · rename_i hEq
    have hu0 : u = 0#64 := eq_of_beq hEq
    subst hu0; prog_steps_block; dsimp only at hEpilogue
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, fmtDecDigitsRaw_zero, List.length_nil,
      Nat.sub_zero, ↓reduceIte, ptsTo_nil] at hEpilogue
    exact Entails.trans (by sep_perm) hEpilogue
  · rename_i hNe
    have huNe : u ≠ 0#64 := fun h => hNe (by simp [h])
    have hEpiNz := hEpilogue; dsimp only at hEpiNz; simp only [huNe, ↓reduceIte] at hEpiNz
    exact core_fmt_u_nz_any_ok huNe hEpiNz

/-- Shared decimal `fmt_u` loop (`bFmtU = 210`, `0x0e68` → `b211`..`b214` → `bNumEpilogue`):
    formats any `u : BitVec 64` (including `0#64` → `[]`, `UINT64_MAX`, and `INT64_MIN` magnitude
    `2^63`) as `fmtDecDigitsRaw u.toNat` in `[ab 0 + (384 - digs.length) .. ab 0 + 384)` and enters
    `bNumEpilogue` (`b215`) with `nzVal = if u = 0#64 then 0#64 else 1#64`. -/
public theorem core_fmt_u_loop_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaListCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {cnt pl w : Nat}
    {fAddr sPtr fp cntRem u prefixPtr : BitVec 64} {v8 : BitVec 128} {flNorm : FmtFlags}
    {xp : Bool} {pVal : BitVec 32} {F : SepProp}
    (hEpilogue :
      let digs := fmtDecDigitsRaw u.toNat
      let nzVal : BitVec 64 := if u = 0#64 then 0#64 else 1#64
      (ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 360#64) (24 - digs.length) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (384 - digs.length)) .full digs ∗ F) ⊢
      CoreWpBlk onExit symAddr sc vc ab post bNumEpilogue
        (coreNumEpilogueArgs cnt fAddr sPtr fp v8 cntRem nzVal
          (ab 0 + BitVec.ofNat 64 (384 - digs.length)) flNorm xp prefixPtr pl w pVal)) :
    (ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 360#64) 24 ∗ F) ⊢
    CoreWpBlk onExit symAddr sc vc ab post bFmtU
      (coreFmtUArgs cnt fAddr sPtr fp v8 cntRem u flNorm xp prefixPtr pl w pVal) :=
  core_fmt_u_loop_any_ok (ext := printfCoreEnvCtx symAddr sc vc) hEpilogue

/-! ## 4. Shared Epilogue Handoff Helpers -/

private theorem core_fmt_u_epilogue_handoff
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {sc : SnStreamCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {cnt wNat : Nat}
    {sPtr fp cntRem u argSlotVal prefixPtr : BitVec 64} {v8 : BitVec 128} {td : Bool}
    {acc prefixBytes : List (BitVec 8)} {flNorm : FmtFlags} {xp : Bool} {pVal : BitVec 32} {F : SepProp}
    (hFwritex : ∀ srcAddr dq td acc srcBytes,
      ext.calls symFwritex 1 (coreFwritexV4Spec sc (srcAddr, dq, td, acc, srcBytes)))
    (hPad : ∀ td acc c w l fl, ext.calls symPad 9 (corePadV4Spec sc (td, acc, c, w, l, fl)))
    (hFl : flNorm.leftAdj = true → flNorm.zeroPad = false) (hPValid : xp = true → pVal.toNat < 2 ^ 31)
    (hAb0NoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64) (hPfxVa : prefixPtr.toNat + prefixBytes.length ≤ 2 ^ 64)
    (hCntLt : cnt < 2 ^ 31) (hCntRem : cntRem = BitVec.ofNat 64 (0x7fffffff - cnt))
    (hWLt : wNat < 2 ^ 31) (hPfxLt : prefixBytes.length < 2 ^ 31)
    (hNoOvf :
      let digs := fmtDecDigitsRaw u.toNat
      let nzVal : BitVec 64 := if u = 0#64 then 0#64 else 1#64
      cnt + (fmtPadAssemble (if xp then { flNorm with zeroPad := false } else flNorm)
        wNat (numEpiloguePrec (decide (nzVal ≠ 0#64)) pVal digs.length) prefixBytes digs).length < 2 ^ 31)
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      let digs := fmtDecDigitsRaw u.toNat
      let nzVal : BitVec 64 := if u = 0#64 then 0#64 else 1#64
      let flEff := if xp then { flNorm with zeroPad := false } else flNorm
      let pRes := numEpiloguePrec (decide (nzVal ≠ 0#64)) pVal digs.length
      (sc.fileOwn true (acc ++ fmtPadAssemble flEff wNat pRes prefixBytes digs) ∗
       ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
       ptsToUninit (ab 0 + 360#64) 24 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗ F) ⊢
      anyWpBlk onExit ext ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr (fmtPadAssemble flEff wNat pRes prefixBytes digs).length fp v8')) :
    let digs := fmtDecDigitsRaw u.toNat
    let nzVal : BitVec 64 := if u = 0#64 then 0#64 else 1#64
    (ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 360#64) (24 - digs.length) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (384 - digs.length)) .full digs ∗
     (sc.fileOwn td acc ∗ ptsToUninit (ab 0 + 104#64) 4 ∗ ptsTo prefixPtr .discarded prefixBytes ∗
      ptsToU64 (ab 0 + 384#64) .full argSlotVal ∗ F)) ⊢
    anyWpBlk onExit ext ab post bNumEpilogue
      (coreNumEpilogueArgs cnt sc.fAddr sPtr fp v8 cntRem nzVal
        (ab 0 + BitVec.ofNat 64 (384 - digs.length)) flNorm xp prefixPtr prefixBytes.length wNat pVal) := by
  dsimp only
  have hNzBody :
      ((if u = 0#64 then 0#64 else 1#64) = 0#64 → fmtDecDigitsRaw u.toNat = []) ∧
      ((if u = 0#64 then 0#64 else 1#64) ≠ 0#64 → 0 < (fmtDecDigitsRaw u.toNat).length) := by
    by_cases hu : u = 0#64
    · subst hu; simp [fmtDecDigitsRaw_zero]
    · have hPos : 0 < u.toNat := Nat.pos_of_ne_zero fun h0 => hu (BitVec.eq_of_toNat_eq (by simpa using h0))
      simp [hu, fmtDecDigitsRaw_pos_length hPos (Nat.lt_trans u.isLt (by decide))]
  have hAfterF :
      (ptsTo prefixPtr .discarded prefixBytes ∗ (ptsToU64 (ab 0 + 384#64) .full argSlotVal ∗ F)) ⊢
      |==> (ptsToUninit (ab 0 + 384#64) 8 ∗ F) :=
    Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_mono (coreArg_downgrade (ab 0) argSlotVal) (Entails.refl _)) (bupd_frame_r _ _))
  exact Entails.trans (by sep_perm) (core_num_epilogue_any_ok (ext := ext) (td := td) (acc := acc)
    (F := ptsToU64 (ab 0 + 384#64) .full argSlotVal ∗ F) (F' := ptsToUninit (ab 0 + 384#64) 8 ∗ F)
    hFwritex hPad hFl hPValid hNzBody (Nat.le_trans (fmtDecDigitsRaw_length_le u.toNat) (by decide))
    rfl hAb0NoWrap hPfxVa hCntLt hCntRem hWLt hPfxLt hNoOvf hAfterF
    (fun v8' hV8' => Entails.trans (by sep_perm) (hLoop v8' hV8')))

private theorem core_fmt_u_finish
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {sc : SnStreamCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {cnt wNat : Nat}
    {sPtr fp cntRem u prefixPtr : BitVec 64} {v8 : BitVec 128} (td : Bool)
    {acc prefixBytes out : List (BitVec 8)} {flNorm : FmtFlags} {xp : Bool} {pVal : BitVec 32} {F : SepProp}
    (hFwritex : ∀ srcAddr dq td acc srcBytes,
      ext.calls symFwritex 1 (coreFwritexV4Spec sc (srcAddr, dq, td, acc, srcBytes)))
    (hPad : ∀ td acc c w l fl, ext.calls symPad 9 (corePadV4Spec sc (td, acc, c, w, l, fl)))
    (hFl : flNorm.leftAdj = true → flNorm.zeroPad = false) (hPValid : xp = true → pVal.toNat < 2 ^ 31)
    (hAb0NoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64) (hPfxVa : prefixPtr.toNat + prefixBytes.length ≤ 2 ^ 64)
    (hCntLt : cnt < 2 ^ 31) (hCntRem : cntRem = BitVec.ofNat 64 (0x7fffffff - cnt))
    (hWLt : wNat < 2 ^ 31) (hPfxLt : prefixBytes.length < 2 ^ 31)
    (hOutEq :
      let digs := fmtDecDigitsRaw u.toNat
      let nzVal : BitVec 64 := if u = 0#64 then 0#64 else 1#64
      fmtPadAssemble (if xp then { flNorm with zeroPad := false } else flNorm)
        wNat (numEpiloguePrec (decide (nzVal ≠ 0#64)) pVal digs.length) prefixBytes digs = out)
    (hNoOvf : cnt + out.length < 2 ^ 31)
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (sc.fileOwn true (acc ++ out) ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
       ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
       ptsToUninit (ab 0 + 384#64) 8 ∗ F) ⊢
      anyWpBlk onExit ext ab post bLoop (coreLoopArgs cnt sc.fAddr sPtr out.length fp v8')) :
    (sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
     ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
     ptsTo prefixPtr .discarded prefixBytes ∗ ptsToU64 (ab 0 + 384#64) .full u ∗ F) ⊢
    anyWpBlk onExit ext ab post bFmtU
      (coreFmtUArgs cnt sc.fAddr sPtr fp v8 cntRem u flNorm xp prefixPtr prefixBytes.length wNat pVal) :=
  Entails.trans (by sep_perm) (core_fmt_u_loop_any_ok (ext := ext)
    (F := sc.fileOwn td acc ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
          ptsTo prefixPtr .discarded prefixBytes ∗ ptsToU64 (ab 0 + 384#64) .full u ∗ F)
    (core_fmt_u_epilogue_handoff hFwritex hPad hFl hPValid hAb0NoWrap hPfxVa hCntLt hCntRem hWLt hPfxLt
      (by dsimp only at hOutEq ⊢; rw [hOutEq]; exact hNoOvf)
      (fun v8' hV8' => by dsimp only at hOutEq ⊢; rw [hOutEq]; exact hLoop v8' hV8')))

private theorem hPValid_of_hPrec {prec : Option Nat} {xp : Bool} {pVal : BitVec 32}
    (hPrec : match prec with
      | none => xp = false ∧ pVal.msb = true
      | some pNat => xp = true ∧ pNat < 2 ^ 31 ∧ pVal = BitVec.ofNat 32 pNat) :
    xp = true → pVal.toNat < 2 ^ 31 := by
  intro hXp; cases prec with
  | none => exact absurd hXp (by simp [hPrec.1])
  | some pNat => rcases hPrec with ⟨_, hLt, hEq⟩; rw [hEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hLt

/-! ## 5. `%d` / `%i` Arm (`core_arm_int_any_ok` / `core_arm_int_ok`, `bArmInt = 94`) -/

/-- `Arm64EnvCtx`-polymorphic `%d` / `%i` arm of `printf_core` from `bArmInt` (`b94`, `0x056c`)
    through `b187`/`b95`/`b96`/`b209` → `b210`..`b214` → `bNumEpilogue` (`b215`) back to `bLoop`
    (`b1`). Handles signed values (including `INT64_MIN` and all `%hhd`/`%hd`/`%d`/`%ld`/`%lld`/
    `%zd`/`%jd`/`%td` narrowings), `-`/`+`/` `/empty sign prefixes from `symLStr`, and
    precision/width padding, reclaiming `[ab 0 + 384]` back to `ptsToUninit` and matching
    `fmtDirectiveBytes`. -/
public theorem core_arm_int_any_ok
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {sc : SnStreamCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {cnt wNat : Nat}
    {sPtr fp cntRem argVal : BitVec 64} {v8 : BitVec 128} {td : Bool} {acc : List (BitVec 8)}
    {flNorm : FmtFlags} {prec : Option Nat} {xp : Bool} {pVal : BitVec 32}
    {len : FmtLength} {conv : FmtConv} {arg : FmtArg} {F : SepProp}
    (hFwritex : ∀ srcAddr dq td acc srcBytes,
      ext.calls symFwritex 1 (coreFwritexV4Spec sc (srcAddr, dq, td, acc, srcBytes)))
    (hPad : ∀ td acc c w l fl, ext.calls symPad 9 (corePadV4Spec sc (td, acc, c, w, l, fl)))
    (hConv : conv = .d ∨ conv = .i) (hArg : argVal = len.narrowSigned arg.asInt64)
    (hFl : flNorm.leftAdj = true → flNorm.zeroPad = false)
    (hPrec : match prec with
      | none => xp = false ∧ pVal.msb = true
      | some pNat => xp = true ∧ pNat < 2 ^ 31 ∧ pVal = BitVec.ofNat 32 pNat)
    (hLStr1 : ext.symAddr symLStr1 = ext.symAddr symLStr + 1#64)
    (hLStrVa : (ext.symAddr symLStr).toNat + 3 ≤ 2 ^ 64)
    (hAb0NoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hCntLt : cnt < 2 ^ 31) (hCntRem : cntRem = BitVec.ofNat 64 (0x7fffffff - cnt)) (hWLt : wNat < 2 ^ 31)
    (hNoOvf : cnt + (fmtDirectiveBytes flNorm wNat prec len conv arg).length < 2 ^ 31)
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      let out := fmtDirectiveBytes flNorm wNat prec len conv arg
      (sc.fileOwn true (acc ++ out) ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
       ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
       ptsToUninit (ab 0 + 384#64) 8 ∗ F) ⊢
      anyWpBlk onExit ext ab post bLoop (coreLoopArgs cnt sc.fAddr sPtr out.length fp v8')) :
    (ptsTo (ext.symAddr symLStr) .discarded zigLStrAtom.bytes ∗ sc.fileOwn td acc ∗
     ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
     ptsToUninit (ab 0 + 360#64) 24 ∗ ptsToU64 (ab 0 + 384#64) .full argVal ∗ F) ⊢
    anyWpBlk onExit ext ab post bArmInt
      (coreArmDecArgs cnt sc.fAddr sPtr fp v8 cntRem flNorm xp wNat pVal) := by
  have hPValid := hPValid_of_hPrec hPrec
  have hOutEq := fmtDirectiveBytes_int_eq flNorm hFl wNat prec xp pVal hPrec len conv hConv arg argVal hArg
  dsimp only at hOutEq
  have hSlice := fun off b (hB : off + 1 ≤ zigLStrAtom.bytes.length)
      (hS : (zigLStrAtom.bytes.drop off).take 1 = [b]) => by
    have h := ptsTo_lStr_slice (ext.symAddr symLStr) off 1 hB; rw [hS] at h; exact h
  unfold bArmInt coreArmDecArgs
  prog_steps_block; rw [bv64_msb_and_ne_zero argVal]; prog_branch
  · rename_i hMsb
    have hNegNe : (-argVal) ≠ 0#64 := by rw [← BitVec.zero_sub]; exact bv64_neg_ne_zero_of_msb hMsb
    simp only [hMsb, ↓reduceIte] at hOutEq
    prog_steps_block; rw [progArch_symAddr_eq, BitVec.zero_sub]
    have hHand := core_fmt_u_epilogue_handoff (ext := ext) (u := -argVal) (argSlotVal := -argVal)
      (prefixPtr := ext.symAddr symLStr) (prefixBytes := [0x2d#8]) (td := td) (v8 := v8)
      hFwritex hPad hFl hPValid hAb0NoWrap (by simp; omega) hCntLt hCntRem hWLt (by decide)
      (by dsimp only; rw [hOutEq]; exact hNoOvf)
      (fun v8' hV8' => by dsimp only; rw [hOutEq]; exact hLoop v8' hV8')
    dsimp only at hHand; simp only [hNegNe, ↓reduceIte] at hHand
    have hMin : ptsTo (ext.symAddr symLStr) .discarded zigLStrAtom.bytes ⊢ ptsTo (ext.symAddr symLStr) .discarded [0x2d#8] := by
      simpa using hSlice 0 0x2d#8 (by rw [zigLStrAtom_bytes_length]; decide) zigLStr_slice_minus
    refine Entails.trans ?_ (core_fmt_u_nz_any_ok (ext := ext) (prefixPtr := ext.symAddr symLStr) (pl := 1) hNegNe hHand)
    exact Entails.trans (by sep_perm) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono hMin (Entails.refl _))))))
  · rename_i hNotMsb
    have hMsbF : argVal.msb = false := by cases h : argVal.msb <;> simp_all
    simp only [hMsbF, Bool.false_eq_true, ↓reduceIte] at hOutEq
    prog_steps_block; rw [fmtFlags_test_plus flNorm]; prog_branch
    · rename_i hPlus
      rw [show (if flNorm.plusSign = true then [0x2b#8] else if flNorm.spaceSign = true then [0x20#8] else []) =
        [0x2b#8] by simp [hPlus]] at hOutEq
      have hPfxVa : (ext.symAddr symLStr + 1#64).toNat + ([0x2b#8] : List (BitVec 8)).length ≤ 2 ^ 64 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_singleton]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      prog_steps_block
      rw [progArch_symAddr_eq, show ext.symAddr 35 = ext.symAddr symLStr + 1#64 from hLStr1]
      have hPl := hSlice 1 0x2b#8 (by rw [zigLStrAtom_bytes_length]; decide) zigLStr_slice_plus
      refine Entails.trans ?_ (core_fmt_u_finish td (ext := ext) (prefixPtr := ext.symAddr symLStr + 1#64)
        (prefixBytes := [0x2b#8]) hFwritex hPad hFl hPValid hAb0NoWrap hPfxVa hCntLt hCntRem hWLt (by decide) hOutEq hNoOvf hLoop)
      exact Entails.trans (by sep_perm) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
        (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono hPl (Entails.refl _))))))
    · rename_i hNotPlus
      have hPlusF : flNorm.plusSign = false := by cases h : flNorm.plusSign <;> simp_all
      prog_steps_block; rw [progArch_symAddr_eq, fmtFlags_test_space_and1 flNorm]
      cases hSp : flNorm.spaceSign
      · rw [show (if flNorm.plusSign = true then [0x2b#8] else if flNorm.spaceSign = true then [0x20#8] else []) =
          [] by simp [hPlusF, hSp]] at hOutEq
        simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        refine Entails.trans ?_ (core_fmt_u_finish td (ext := ext) (prefixPtr := ext.symAddr symLStr) (prefixBytes := [])
          hFwritex hPad hFl hPValid hAb0NoWrap (by simp; omega) hCntLt hCntRem hWLt (by decide) hOutEq hNoOvf hLoop)
        rw [ptsTo_nil]; exact Entails.trans (sepConj_elim_right _ _) (by sep_perm)
      · rw [show (if flNorm.plusSign = true then [0x2b#8] else if flNorm.spaceSign = true then [0x20#8] else []) =
          [0x20#8] by simp [hPlusF, hSp]] at hOutEq
        simp only [↓reduceIte, show (1#32 == 0#32) = false by decide, Bool.false_eq_true]
        have hPfxVa : (ext.symAddr symLStr + 2#64).toNat + ([0x20#8] : List (BitVec 8)).length ≤ 2 ^ 64 := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_singleton]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hSpP := hSlice 2 0x20#8 (by rw [zigLStrAtom_bytes_length]; decide) zigLStr_slice_space
        refine Entails.trans ?_ (core_fmt_u_finish td (ext := ext) (prefixPtr := ext.symAddr symLStr + 2#64)
          (prefixBytes := [0x20#8]) hFwritex hPad hFl hPValid hAb0NoWrap hPfxVa hCntLt hCntRem hWLt (by decide) hOutEq hNoOvf hLoop)
        exact Entails.trans (by sep_perm) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
          (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono hSpP (Entails.refl _))))))

/-- Verified `%d` / `%i` arm of `printf_core` from `bArmInt` (`b94`, `0x056c`) through
    `b187`/`b95`/`b96`/`b209` → `b210`..`b214` → `bNumEpilogue` (`b215`) back to `bLoop` (`b1`).
    Handles signed values (including `INT64_MIN` and all `%hhd`/`%hd`/`%d`/`%ld`/`%lld`/`%zd`/`%jd`/`%td`
    narrowings), `-`/`+`/` `/empty sign prefixes from `symLStr`, and precision/width padding,
    reclaiming `[ab 0 + 384]` back to `ptsToUninit` and matching `fmtDirectiveBytes`. -/
public theorem core_arm_int_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaListCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {cnt wNat : Nat}
    {sPtr fp cntRem argVal : BitVec 64} {v8 : BitVec 128} {td : Bool} {acc : List (BitVec 8)}
    {flNorm : FmtFlags} {prec : Option Nat} {xp : Bool} {pVal : BitVec 32}
    {len : FmtLength} {conv : FmtConv} {arg : FmtArg} {F : SepProp}
    (hConv : conv = .d ∨ conv = .i) (hArg : argVal = len.narrowSigned arg.asInt64)
    (hFl : flNorm.leftAdj = true → flNorm.zeroPad = false)
    (hPrec : match prec with
      | none => xp = false ∧ pVal.msb = true
      | some pNat => xp = true ∧ pNat < 2 ^ 31 ∧ pVal = BitVec.ofNat 32 pNat)
    (hLStr1 : symAddr symLStr1 = symAddr symLStr + 1#64)
    (hLStrVa : (symAddr symLStr).toNat + 3 ≤ 2 ^ 64)
    (hAb0NoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hCntLt : cnt < 2 ^ 31) (hCntRem : cntRem = BitVec.ofNat 64 (0x7fffffff - cnt)) (hWLt : wNat < 2 ^ 31)
    (hNoOvf : cnt + (fmtDirectiveBytes flNorm wNat prec len conv arg).length < 2 ^ 31)
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      let out := fmtDirectiveBytes flNorm wNat prec len conv arg
      (sc.fileOwn true (acc ++ out) ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
       ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
       ptsToUninit (ab 0 + 384#64) 8 ∗ F) ⊢
      CoreWpBlk onExit symAddr sc vc ab post bLoop (coreLoopArgs cnt sc.fAddr sPtr out.length fp v8')) :
    (ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes ∗ sc.fileOwn td acc ∗
     ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
     ptsToUninit (ab 0 + 360#64) 24 ∗ ptsToU64 (ab 0 + 384#64) .full argVal ∗ F) ⊢
    CoreWpBlk onExit symAddr sc vc ab post bArmInt
      (coreArmDecArgs cnt sc.fAddr sPtr fp v8 cntRem flNorm xp wNat pVal) :=
  core_arm_int_any_ok (ext := printfCoreEnvCtx symAddr sc vc)
    (printfCoreEnvCtx_calls_fwritex symAddr sc vc) (printfCoreEnvCtx_calls_pad symAddr sc vc)
    hConv hArg hFl hPrec hLStr1 hLStrVa hAb0NoWrap hCntLt hCntRem hWLt hNoOvf hLoop

/-! ## 6. `%u` Arm (`core_arm_uint_any_ok` / `core_arm_uint_ok`, `bArmUint = 160`) -/

/-- `Arm64EnvCtx`-polymorphic `%u` arm of `printf_core` from `bArmUint` (`b160`, `0x09dc`) through
    `b210`..`b214` → `bNumEpilogue` (`b215`) back to `bLoop` (`b1`).
    Handles all unsigned values (including `0`, `UINT64_MAX`, and all `%hhu`/`%hu`/`%u`/`%lu`/
    `%llu`/`%zu`/`%ju`/`%tu` narrowings), empty prefix, and precision/width padding, reclaiming
    `[ab 0 + 384]` back to `ptsToUninit` and matching `fmtDirectiveBytes`. -/
public theorem core_arm_uint_any_ok
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {sc : SnStreamCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {cnt wNat : Nat}
    {sPtr fp cntRem argVal : BitVec 64} {v8 : BitVec 128} {td : Bool} {acc : List (BitVec 8)}
    {flNorm : FmtFlags} {prec : Option Nat} {xp : Bool} {pVal : BitVec 32}
    {len : FmtLength} {arg : FmtArg} {F : SepProp}
    (hFwritex : ∀ srcAddr dq td acc srcBytes,
      ext.calls symFwritex 1 (coreFwritexV4Spec sc (srcAddr, dq, td, acc, srcBytes)))
    (hPad : ∀ td acc c w l fl, ext.calls symPad 9 (corePadV4Spec sc (td, acc, c, w, l, fl)))
    (hArg : argVal = len.narrowUnsigned arg.asInt64)
    (hFl : flNorm.leftAdj = true → flNorm.zeroPad = false)
    (hPrec : match prec with
      | none => xp = false ∧ pVal.msb = true
      | some pNat => xp = true ∧ pNat < 2 ^ 31 ∧ pVal = BitVec.ofNat 32 pNat)
    (hAb0NoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hCntLt : cnt < 2 ^ 31) (hCntRem : cntRem = BitVec.ofNat 64 (0x7fffffff - cnt)) (hWLt : wNat < 2 ^ 31)
    (hNoOvf : cnt + (fmtDirectiveBytes flNorm wNat prec len .u arg).length < 2 ^ 31)
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      let out := fmtDirectiveBytes flNorm wNat prec len .u arg
      (sc.fileOwn true (acc ++ out) ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
       ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
       ptsToUninit (ab 0 + 384#64) 8 ∗ F) ⊢
      anyWpBlk onExit ext ab post bLoop (coreLoopArgs cnt sc.fAddr sPtr out.length fp v8')) :
    (sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
     ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
     ptsToU64 (ab 0 + 384#64) .full argVal ∗ F) ⊢
    anyWpBlk onExit ext ab post bArmUint
      (coreArmDecArgs cnt sc.fAddr sPtr fp v8 cntRem flNorm xp wNat pVal) := by
  have hPValid := hPValid_of_hPrec hPrec
  have hOutEq := fmtDirectiveBytes_uint_eq flNorm hFl wNat prec xp pVal hPrec len arg argVal hArg
  dsimp only at hOutEq
  unfold bArmUint coreArmDecArgs
  prog_steps_block; rw [progArch_symAddr_eq]
  refine Entails.trans ?_ (core_fmt_u_finish td (ext := ext) (prefixPtr := ext.symAddr symLStr) (prefixBytes := [])
    hFwritex hPad hFl hPValid hAb0NoWrap (by simp; have := (ext.symAddr symLStr).isLt; omega)
    hCntLt hCntRem hWLt (by decide) hOutEq hNoOvf hLoop)
  rw [ptsTo_nil]; sep_perm

/-- Verified `%u` arm of `printf_core` from `bArmUint` (`b160`, `0x09dc`) through
    `b210`..`b214` → `bNumEpilogue` (`b215`) back to `bLoop` (`b1`).
    Handles all unsigned values (including `0`, `UINT64_MAX`, and all `%hhu`/`%hu`/`%u`/`%lu`/`%llu`/`%zu`/`%ju`/`%tu`
    narrowings), empty prefix, and precision/width padding, reclaiming `[ab 0 + 384]` back to
    `ptsToUninit` and matching `fmtDirectiveBytes`. -/
public theorem core_arm_uint_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaListCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {cnt wNat : Nat}
    {sPtr fp cntRem argVal : BitVec 64} {v8 : BitVec 128} {td : Bool} {acc : List (BitVec 8)}
    {flNorm : FmtFlags} {prec : Option Nat} {xp : Bool} {pVal : BitVec 32}
    {len : FmtLength} {arg : FmtArg} {F : SepProp}
    (hArg : argVal = len.narrowUnsigned arg.asInt64)
    (hFl : flNorm.leftAdj = true → flNorm.zeroPad = false)
    (hPrec : match prec with
      | none => xp = false ∧ pVal.msb = true
      | some pNat => xp = true ∧ pNat < 2 ^ 31 ∧ pVal = BitVec.ofNat 32 pNat)
    (hAb0NoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hCntLt : cnt < 2 ^ 31) (hCntRem : cntRem = BitVec.ofNat 64 (0x7fffffff - cnt)) (hWLt : wNat < 2 ^ 31)
    (hNoOvf : cnt + (fmtDirectiveBytes flNorm wNat prec len .u arg).length < 2 ^ 31)
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      let out := fmtDirectiveBytes flNorm wNat prec len .u arg
      (sc.fileOwn true (acc ++ out) ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
       ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
       ptsToUninit (ab 0 + 384#64) 8 ∗ F) ⊢
      CoreWpBlk onExit symAddr sc vc ab post bLoop (coreLoopArgs cnt sc.fAddr sPtr out.length fp v8')) :
    (sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
     ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
     ptsToU64 (ab 0 + 384#64) .full argVal ∗ F) ⊢
    CoreWpBlk onExit symAddr sc vc ab post bArmUint
      (coreArmDecArgs cnt sc.fAddr sPtr fp v8 cntRem flNorm xp wNat pVal) :=
  core_arm_uint_any_ok (ext := printfCoreEnvCtx symAddr sc vc)
    (printfCoreEnvCtx_calls_fwritex symAddr sc vc) (printfCoreEnvCtx_calls_pad symAddr sc vc)
    hArg hFl hPrec hAb0NoWrap hCntLt hCntRem hWLt hNoOvf hLoop

end VerifiedLibraries.Musl.Snprintf.Zig
