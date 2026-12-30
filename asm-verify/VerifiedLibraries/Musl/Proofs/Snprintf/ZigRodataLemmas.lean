/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigAtoms
public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigFloatRodataAtoms
public import VerifiedLibraries.Musl.Proofs.Pure.SnprintfFmt
import ProofLib.Arm64.Object.PlacementTransport

/-!
# Pure `.rodata` Lookup & Table Lemmas for Zig 0.17.1 / Musl 1.2.5 `printf_core`

Fast, kernel-friendly byte/slice lookups and `RODataAtomLoaded` separation-logic projections for
`zigStatesAtom`, `zigXdigitsAtom`, `zigLStrAtom`, `zigNullStrAtom`, `zigCst16Off{0,10,20,30}Atom`,
`zigPrintfCoreTabAtom`, `zigPopArgTabAtom`, the 6 float-arm `.rodata` string atoms
(`zigFloatPrefixStrAtom`, `zigInf{Lower,Upper}StrAtom`, `zigNan{Lower,Upper}StrAtom`,
`zigDotStrAtom`), and `FLAGMASK` (`0x00012889`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Snprintf.Zig

open AtomSep AtomSep.ObjLink VerifiedLibraries.Musl.Pure

private theorem rodata_slice {atom : ObjDataAtom} {pl : LinkPlacement} {off len : Nat}
    (hnorel : atom.relocs = []) (hlen : atom.bytes.length = atom.size) (hsub : off + len ≤ atom.size) :
    RODataAtomLoaded atom pl ⊢
      ptsTo (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded ((atom.bytes.drop off).take len) :=
  RODataAtomLoaded.to_ptsTo_slice hnorel hlen hsub

private theorem rodata_full {atom : ObjDataAtom} {pl : LinkPlacement}
    (hnorel : atom.relocs = []) (hlen : atom.bytes.length = atom.size) :
    RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  have h := rodata_slice (atom := atom) (pl := pl) (off := 0) (len := atom.size) hnorel hlen (by omega)
  rw [BitVec.add_zero, List.drop_zero, List.take_of_length_le (Nat.le_of_eq hlen)] at h; exact h

private theorem ptsTo_subslice {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off len : Nat} (hsub : off + len ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64 := by decide) :
    ptsTo base dq bs ⊢ ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) := by
  rw [ptsTo_split_three_eq hsub h64]; sep_perm

private theorem drop_take_one_eq_getElem {α : Type} {xs : List α} {i : Nat} (hi : i < xs.length) :
    (xs.drop i).take 1 = [xs[i]] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons _ _ ih => cases i with | zero => rfl | succ k => exact ih (by simpa using hi)

private def checkNatLt (p : Nat → Bool) : Nat → Bool
  | 0 => true | n + 1 => p n && checkNatLt p n

private theorem checkNatLt_spec (p : Nat → Bool) :
    ∀ (n : Nat), checkNatLt p n = true → ∀ i < n, p i = true
  | 0, _, _, hi => by omega
  | n + 1, h, i, hi => by
    simp only [checkNatLt, Bool.and_eq_true] at h
    by_cases heq : i = n
    · subst heq; exact h.1
    · exact checkNatLt_spec p n h.2 i (by omega)

/-! ## 1. `ZigSnprintfCtx` `.rodata` Projections -/

public theorem zigSnprintfCtx_states (pl : LinkPlacement) : ZigSnprintfCtx pl ⊢ RODataAtomLoaded zigStatesAtom pl := by unfold ZigSnprintfCtx; sep_perm
public theorem zigSnprintfCtx_printfCoreTab (pl : LinkPlacement) : ZigSnprintfCtx pl ⊢ RODataAtomLoaded zigPrintfCoreTabAtom pl := by unfold ZigSnprintfCtx; sep_perm
public theorem zigSnprintfCtx_popArgTab (pl : LinkPlacement) : ZigSnprintfCtx pl ⊢ RODataAtomLoaded zigPopArgTabAtom pl := by unfold ZigSnprintfCtx; sep_perm
public theorem zigSnprintfCtx_xdigits (pl : LinkPlacement) : ZigSnprintfCtx pl ⊢ RODataAtomLoaded zigXdigitsAtom pl := by unfold ZigSnprintfCtx; sep_perm
public theorem zigSnprintfCtx_lStr (pl : LinkPlacement) : ZigSnprintfCtx pl ⊢ RODataAtomLoaded zigLStrAtom pl := by unfold ZigSnprintfCtx; sep_perm
public theorem zigSnprintfCtx_nullStr (pl : LinkPlacement) : ZigSnprintfCtx pl ⊢ RODataAtomLoaded zigNullStrAtom pl := by unfold ZigSnprintfCtx; sep_perm
public theorem zigSnprintfCtx_cst16Off0 (pl : LinkPlacement) : ZigSnprintfCtx pl ⊢ RODataAtomLoaded zigCst16Off0Atom pl := by unfold ZigSnprintfCtx; sep_perm
public theorem zigSnprintfCtx_cst16Off10 (pl : LinkPlacement) : ZigSnprintfCtx pl ⊢ RODataAtomLoaded zigCst16Off10Atom pl := by unfold ZigSnprintfCtx; sep_perm
public theorem zigSnprintfCtx_cst16Off20 (pl : LinkPlacement) : ZigSnprintfCtx pl ⊢ RODataAtomLoaded zigCst16Off20Atom pl := by unfold ZigSnprintfCtx; sep_perm
public theorem zigSnprintfCtx_cst16Off30 (pl : LinkPlacement) : ZigSnprintfCtx pl ⊢ RODataAtomLoaded zigCst16Off30Atom pl := by unfold ZigSnprintfCtx; sep_perm

/-! ## 2. Flag Bitmask (`FLAGMASK = 0x00012889`, `+0x160..+0x238`) -/

@[expose] public def zigFlagMask : BitVec 32 := 0x00012889#32

private def isFlagByte (b : BitVec 8) : Bool :=
  b == 0x20#8 || b == 0x23#8 || b == 0x27#8 || b == 0x2b#8 || b == 0x2d#8 || b == 0x30#8

private theorem zigFlagMask_check_all :
    checkNatLt (fun n =>
      let b : BitVec 8 := BitVec.ofNat 8 n
      let d := b.zeroExtend 32 - 0x20#32
      ((d.toNat < 32) && (((1#32 <<< d) &&& zigFlagMask) != 0#32)) == isFlagByte b) 256 = true := by
  decide +kernel

public theorem zigFlagMask_test_iff (b : BitVec 8) :
    ((b.zeroExtend 32 - 0x20#32) < 0x20#32 ∧
      ((1#32 <<< (b.zeroExtend 32 - 0x20#32)) &&& zigFlagMask) ≠ 0#32) ↔
      (b = 0x20#8 ∨ b = 0x23#8 ∨ b = 0x27#8 ∨ b = 0x2b#8 ∨ b = 0x2d#8 ∨ b = 0x30#8) := by
  have h := checkNatLt_spec _ 256 zigFlagMask_check_all b.toNat b.isLt
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, beq_iff_eq] at h
  have hiff : (decide ((b.zeroExtend 32 - 0x20#32).toNat < 32) &&
               (((1#32 <<< (b.zeroExtend 32 - 0x20#32)) &&& zigFlagMask) != 0#32)) = true ↔
              isFlagByte b = true := by rw [h]
  simpa [isFlagByte, BitVec.lt_def, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, or_assoc] using hiff

public theorem zigFlagMask_bit_space : (1#32 <<< (0x20#32 - 0x20#32)) = 0x00000001#32 := rfl
public theorem zigFlagMask_bit_alt   : (1#32 <<< (0x23#32 - 0x20#32)) = 0x00000008#32 := rfl
public theorem zigFlagMask_bit_plus  : (1#32 <<< (0x2b#32 - 0x20#32)) = 0x00000800#32 := rfl
public theorem zigFlagMask_bit_left  : (1#32 <<< (0x2d#32 - 0x20#32)) = 0x00002000#32 := rfl
public theorem zigFlagMask_bit_zero  : (1#32 <<< (0x30#32 - 0x20#32)) = 0x00010000#32 := rfl

/-! ## 3. `.rodata.states` (`zigStatesAtom`, `8 × 58 = 464` bytes, `+0x48c..+0x4c8`) -/

public abbrev argPtr    : BitVec 8 := 9#8
public abbrev argInt    : BitVec 8 := 10#8
public abbrev argUint   : BitVec 8 := 11#8
public abbrev argUllong : BitVec 8 := 12#8
public abbrev argLong   : BitVec 8 := 13#8
public abbrev argUlong  : BitVec 8 := 14#8
public abbrev argShort  : BitVec 8 := 15#8
public abbrev argUshort : BitVec 8 := 16#8
public abbrev argChar   : BitVec 8 := 17#8
public abbrev argUchar  : BitVec 8 := 18#8
public abbrev argLlong  : BitVec 8 := 19#8
public abbrev argSizet  : BitVec 8 := 20#8
public abbrev argImax   : BitVec 8 := 21#8
public abbrev argUmax   : BitVec 8 := 22#8
public abbrev argPdiff  : BitVec 8 := 23#8
public abbrev argUiptr  : BitVec 8 := 24#8
public abbrev argDbl    : BitVec 8 := 25#8
public abbrev argLdbl   : BitVec 8 := 26#8
public abbrev argNoarg  : BitVec 8 := 27#8

@[expose] public def zigStatesModelNat (st col : Nat) : Nat :=
  match st with
  | 0 =>
    cond (col == 0 || col == 4 || col == 5 || col == 6 || col == 32 || col == 36 || col == 37 || col == 38) 25 <|
    cond (col == 2 || col == 23 || col == 46 || col == 52 || col == 55) 11 <|
    cond (col == 34 || col == 35 || col == 40) 10 <| cond (col == 18 || col == 45 || col == 50) 9 <|
    cond (col == 11) 5 <| cond (col == 39) 3 <| cond (col == 41) 7 <| cond (col == 43) 1 <|
    cond (col == 44) 27 <| cond (col == 47) 24 <| cond (col == 51 || col == 57) 6 0
  | 1 =>
    cond (col == 0 || col == 4 || col == 5 || col == 6 || col == 32 || col == 36 || col == 37 || col == 38) 25 <|
    cond (col == 23 || col == 46 || col == 52 || col == 55) 14 <| cond (col == 34) 11 <|
    cond (col == 35 || col == 40) 13 <| cond (col == 43) 2 <| cond (col == 45 || col == 50) 9 0
  | 2 => cond (col == 23 || col == 46 || col == 52 || col == 55) 12 <| cond (col == 35 || col == 40) 19 <| cond (col == 45) 9 0
  | 3 => cond (col == 23 || col == 46 || col == 52 || col == 55) 16 <| cond (col == 35 || col == 40) 15 <| cond (col == 39) 4 <| cond (col == 45) 9 0
  | 4 => cond (col == 23 || col == 46 || col == 52 || col == 55) 18 <| cond (col == 35 || col == 40) 17 <| cond (col == 45) 9 0
  | 5 => cond (col == 0 || col == 4 || col == 5 || col == 6 || col == 32 || col == 36 || col == 37 || col == 38) 26 <| cond (col == 45) 9 0
  | 6 => cond (col == 23 || col == 46 || col == 52 || col == 55) 20 <| cond (col == 35 || col == 40) 23 <| cond (col == 45) 9 0
  | 7 => cond (col == 23 || col == 46 || col == 52 || col == 55) 22 <| cond (col == 35 || col == 40) 21 <| cond (col == 45) 9 0
  | _ => 0

/-- Closed-form transition function for all `8 × 58` entries of `zigStatesAtom` (`col = c - 'A'`). -/
@[expose] public def zigStatesModel (st col : Nat) : BitVec 8 := BitVec.ofNat 8 (zigStatesModelNat st col)

/-- Terminal musl `ArgType` byte produced by `zigStatesAtom[len.stateIdx][conv - 'A']`. -/
@[expose] public def zigConvArgType (len : FmtLength) (conv : FmtConv) : BitVec 8 :=
  match conv with
  | .d | .i => match len with
    | .none => argInt | .l => argLong | .ll => argLlong | .h => argShort
    | .hh => argChar | .z => argPdiff | .t => argPdiff | .j => argImax | .L => 0#8
  | .u | .x | .X | .o => match len with
    | .none => argUint | .l => argUlong | .ll => argUllong | .h => argUshort
    | .hh => argUchar | .z => argSizet | .t => argSizet | .j => argUmax | .L => 0#8
  | .p => match len with | .none => argUiptr | _ => 0#8
  | .s => match len with | .none | .l => argPtr | _ => 0#8
  | .c => match len with | .none => argInt | .l => argUint | _ => 0#8
  | .e | .E | .f | .F | .g | .G => match len with
    | .none | .l => argDbl | .L => argLdbl | _ => 0#8
  | .percent => 0#8

public theorem zigStatesAtom_bytes_length : zigStatesAtom.bytes.length = 464 := by decide +kernel
public theorem zigStates_idx_lt {i : Nat} (h : i < 464) : i < zigStatesAtom.bytes.length := by
  rw [zigStatesAtom_bytes_length]; exact h

private def checkStatesRow (st : Nat) : Nat → List (BitVec 8) → Bool
  | 0, _ => true
  | r + 1, b :: rest => (b.toNat == zigStatesModelNat st (57 - r)) && checkStatesRow st r rest
  | _ + 1, [] => false

private def checkStatesRows : Nat → List (BitVec 8) → Bool
  | 0, _ => true
  | s + 1, xs => checkStatesRow (7 - s) 58 xs && checkStatesRows s (xs.drop 58)

private theorem checkStatesRow_spec (st : Nat) :
    ∀ (r : Nat) (xs : List (BitVec 8)), r ≤ 58 → checkStatesRow st r xs = true →
      ∀ (i : Nat), i < r → ∀ (hxs : i < xs.length), xs[i].toNat = zigStatesModelNat st (58 - r + i)
  | 0, _, _, _, _, hi, _ => by omega
  | _ + 1, [], _, h, _, _, _ => by simp [checkStatesRow] at h
  | r + 1, _ :: _, hr, h, 0, _, _ => by
    simp only [checkStatesRow, Bool.and_eq_true, beq_iff_eq] at h
    have heq : 58 - (r + 1) + 0 = 57 - r := by omega
    simpa [heq] using h.1
  | r + 1, _ :: rest, hr, h, i + 1, hi, hxs => by
    simp only [checkStatesRow, Bool.and_eq_true] at h
    have ih := checkStatesRow_spec st r rest (by omega) h.2 i (by omega) (by simpa using hxs)
    have heq : 58 - r + i = 58 - (r + 1) + (i + 1) := by omega
    simpa [heq] using ih

private theorem checkStatesRows_spec :
    ∀ (s : Nat) (xs : List (BitVec 8)), s ≤ 8 → checkStatesRows s xs = true →
      ∀ (st col : Nat), 8 - s ≤ st → st < 8 → col < 58 →
        ∀ (hxs : (st - (8 - s)) * 58 + col < xs.length),
          xs[(st - (8 - s)) * 58 + col].toNat = zigStatesModelNat st col
  | 0, _, _, _, _, _, h1, h2, _, _ => by omega
  | s + 1, xs, hs, h, st, col, h1, h2, hcol, hxs => by
    simp only [checkStatesRows, Bool.and_eq_true] at h
    by_cases hst : st = 7 - s
    · subst hst
      have h0 : (7 - s - (8 - (s + 1))) * 58 + col = col := by omega
      simpa [h0] using checkStatesRow_spec (7 - s) 58 xs (by omega) h.1 col hcol (by omega)
    · have ih := checkStatesRows_spec s (xs.drop 58) (by omega) h.2 st col (by omega) h2 hcol (by
        rw [List.length_drop]; omega)
      rw [List.getElem_drop] at ih
      have hidx : 58 + ((st - (8 - s)) * 58 + col) = (st - (8 - (s + 1))) * 58 + col := by omega
      simpa [hidx] using ih

set_option maxRecDepth 2000 in
private theorem zigStates_check_model : checkStatesRows 8 zigStatesAtom.bytes = true := by decide +kernel

/-- Exact O(1)-usable lookup theorem for ALL `464 = 8 × 58` entries of `zigStatesAtom.bytes`. -/
public theorem zigStates_lookup_eq (st col : Nat) (hst : st < 8) (hcol : col < 58) :
    zigStatesAtom.bytes[st * 58 + col]'(zigStates_idx_lt (by omega)) = zigStatesModel st col := by
  have h := checkStatesRows_spec 8 zigStatesAtom.bytes (by omega) zigStates_check_model
    st col (by omega) hst hcol (zigStates_idx_lt (by omega))
  have hlt : zigStatesModelNat st col < 256 := by
    have : (zigStatesAtom.bytes[st * 58 + col]'(zigStates_idx_lt (by omega))).toNat < 256 := BitVec.isLt _
    simpa using h ▸ this
  apply BitVec.eq_of_toNat_eq
  simpa [zigStatesModel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using h

/-- Address algebra matching `umaddl x10, w1, w18, x17; add x9, x10, x9; ldurb w1, [x9, #-0x41]`. -/
public theorem zigStates_addr_eq (base : BitVec 64) (st : Nat) (c : BitVec 8) (hc : 0x41 ≤ c.toNat) :
    (base + BitVec.ofNat 64 (st * 58) + c.zeroExtend 64) + (-0x41#64) =
      base + BitVec.ofNat 64 (st * 58 + (c.toNat - 0x41)) := by
  have hsub : c.zeroExtend 64 + (-0x41#64) = BitVec.ofNat 64 (c.toNat - 0x41) := by
    rw [← BitVec.sub_eq_add_neg]
    apply BitVec.eq_of_toNat_eq
    have hc2 : c.toNat < 256 := c.isLt
    have hze : (c.zeroExtend 64).toNat = c.toNat := by simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
    simp only [BitVec.toNat_sub, hze, BitVec.toNat_ofNat]; omega
  rw [BitVec.add_assoc, BitVec.add_assoc, hsub, ← BitVec.ofNat_add]

public theorem zigStates_char_range_iff (c : BitVec 8) :
    (0x41 ≤ c.toNat ∧ c.toNat ≤ 0x7a) ↔ (c.zeroExtend 32 - 0x41#32) < 0x3a#32 := by
  have hc : c.toNat < 256 := c.isLt
  have hze : (c.zeroExtend 32).toNat = c.toNat := by simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
  simp only [BitVec.lt_def, BitVec.toNat_sub, hze, BitVec.toNat_ofNat]; omega

public theorem zigStates_loop_test_iff (v : BitVec 8) :
    (((v.zeroExtend 32 - 1#32) &&& 0xff#32) < 8#32) ↔ (1 ≤ v.toNat ∧ v.toNat ≤ 8) := by
  have hv : v.toNat < 256 := v.isLt
  have hze : (v.zeroExtend 32).toNat = v.toNat := by simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
  have hand : ((v.zeroExtend 32 - 1#32) &&& 0xff#32).toNat = (v.zeroExtend 32 - 1#32).toNat % 256 := by
    rw [BitVec.toNat_and]; change _ &&& (2 ^ 8 - 1) = _; rw [Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.lt_def, hand, BitVec.toNat_sub, hze, BitVec.toNat_ofNat]; omega

/-- Exact `zigStatesAtom` transitions for all 8 length-modifier steps (`1..7`) and `'m'` (`27`). -/
public theorem zigStates_lookup_l  : zigStatesAtom.bytes[0 * 58 + (0x6c - 0x41)]'(zigStates_idx_lt (by decide)) = 1#8 := zigStates_lookup_eq 0 (0x6c - 0x41) (by decide) (by decide)
public theorem zigStates_lookup_ll : zigStatesAtom.bytes[1 * 58 + (0x6c - 0x41)]'(zigStates_idx_lt (by decide)) = 2#8 := zigStates_lookup_eq 1 (0x6c - 0x41) (by decide) (by decide)
public theorem zigStates_lookup_h  : zigStatesAtom.bytes[0 * 58 + (0x68 - 0x41)]'(zigStates_idx_lt (by decide)) = 3#8 := zigStates_lookup_eq 0 (0x68 - 0x41) (by decide) (by decide)
public theorem zigStates_lookup_hh : zigStatesAtom.bytes[3 * 58 + (0x68 - 0x41)]'(zigStates_idx_lt (by decide)) = 4#8 := zigStates_lookup_eq 3 (0x68 - 0x41) (by decide) (by decide)
public theorem zigStates_lookup_L  : zigStatesAtom.bytes[0 * 58 + (0x4c - 0x41)]'(zigStates_idx_lt (by decide)) = 5#8 := zigStates_lookup_eq 0 (0x4c - 0x41) (by decide) (by decide)
public theorem zigStates_lookup_t  : zigStatesAtom.bytes[0 * 58 + (0x74 - 0x41)]'(zigStates_idx_lt (by decide)) = 6#8 := zigStates_lookup_eq 0 (0x74 - 0x41) (by decide) (by decide)
public theorem zigStates_lookup_z  : zigStatesAtom.bytes[0 * 58 + (0x7a - 0x41)]'(zigStates_idx_lt (by decide)) = 6#8 := zigStates_lookup_eq 0 (0x7a - 0x41) (by decide) (by decide)
public theorem zigStates_lookup_j  : zigStatesAtom.bytes[0 * 58 + (0x6a - 0x41)]'(zigStates_idx_lt (by decide)) = 7#8 := zigStates_lookup_eq 0 (0x6a - 0x41) (by decide) (by decide)
public theorem zigStates_lookup_m  : zigStatesAtom.bytes[0 * 58 + (0x6d - 0x41)]'(zigStates_idx_lt (by decide)) = argNoarg := zigStates_lookup_eq 0 (0x6d - 0x41) (by decide) (by decide)

/-! ### Decimal-Float `zigStatesModel` Lookups (`e`/`E`/`f`/`F`/`g`/`G` under `none`, `l`, `L`) -/

public theorem zigStatesModel_none_e : zigStatesModel 0 (0x65 - 0x41) = argDbl := rfl
public theorem zigStatesModel_none_E : zigStatesModel 0 (0x45 - 0x41) = argDbl := rfl
public theorem zigStatesModel_none_f : zigStatesModel 0 (0x66 - 0x41) = argDbl := rfl
public theorem zigStatesModel_none_F : zigStatesModel 0 (0x46 - 0x41) = argDbl := rfl
public theorem zigStatesModel_none_g : zigStatesModel 0 (0x67 - 0x41) = argDbl := rfl
public theorem zigStatesModel_none_G : zigStatesModel 0 (0x47 - 0x41) = argDbl := rfl

public theorem zigStatesModel_l_e : zigStatesModel 1 (0x65 - 0x41) = argDbl := rfl
public theorem zigStatesModel_l_E : zigStatesModel 1 (0x45 - 0x41) = argDbl := rfl
public theorem zigStatesModel_l_f : zigStatesModel 1 (0x66 - 0x41) = argDbl := rfl
public theorem zigStatesModel_l_F : zigStatesModel 1 (0x46 - 0x41) = argDbl := rfl
public theorem zigStatesModel_l_g : zigStatesModel 1 (0x67 - 0x41) = argDbl := rfl
public theorem zigStatesModel_l_G : zigStatesModel 1 (0x47 - 0x41) = argDbl := rfl

public theorem zigStatesModel_L_e : zigStatesModel 5 (0x65 - 0x41) = argLdbl := rfl
public theorem zigStatesModel_L_E : zigStatesModel 5 (0x45 - 0x41) = argLdbl := rfl
public theorem zigStatesModel_L_f : zigStatesModel 5 (0x66 - 0x41) = argLdbl := rfl
public theorem zigStatesModel_L_F : zigStatesModel 5 (0x46 - 0x41) = argLdbl := rfl
public theorem zigStatesModel_L_g : zigStatesModel 5 (0x67 - 0x41) = argLdbl := rfl
public theorem zigStatesModel_L_G : zigStatesModel 5 (0x47 - 0x41) = argLdbl := rfl

public theorem zigStatesModel_decFloat_none {c : BitVec 8}
    (hc : c = 0x65#8 ∨ c = 0x45#8 ∨ c = 0x66#8 ∨ c = 0x46#8 ∨ c = 0x67#8 ∨ c = 0x47#8) :
    zigStatesModel 0 (c.toNat - 0x41) = argDbl := by
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

public theorem zigStatesModel_decFloat_l {c : BitVec 8}
    (hc : c = 0x65#8 ∨ c = 0x45#8 ∨ c = 0x66#8 ∨ c = 0x46#8 ∨ c = 0x67#8 ∨ c = 0x47#8) :
    zigStatesModel 1 (c.toNat - 0x41) = argDbl := by
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

public theorem zigStatesModel_decFloat_L {c : BitVec 8}
    (hc : c = 0x65#8 ∨ c = 0x45#8 ∨ c = 0x66#8 ∨ c = 0x46#8 ∨ c = 0x67#8 ∨ c = 0x47#8) :
    zigStatesModel 5 (c.toNat - 0x41) = argLdbl := by
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private def isLengthModPair (st col : Nat) : Bool :=
  (st == 0 && (col == 11 || col == 39 || col == 41 || col == 43 || col == 51 || col == 57)) ||
  (st == 1 && col == 43) || (st == 3 && col == 39)

private def modelPropsAt (st col : Nat) : Bool :=
  let v := zigStatesModelNat st col
  ((1 <= v && v <= 8) == isLengthModPair st col) &&
  (v == 0 || (1 <= v && v <= 7) || (9 <= v && v <= 27))

private theorem zigStates_model_props_check :
    checkNatLt (fun st => checkNatLt (modelPropsAt st) 58) 8 = true := by decide +kernel

private theorem modelPropsAt_true (st col : Nat) (hst : st < 8) (hcol : col < 58) :
    modelPropsAt st col = true :=
  checkNatLt_spec _ 58 (checkNatLt_spec _ 8 zigStates_model_props_check st hst) col hcol

/-- Complete characterization of which `(st, col)` entries transition to a modifier state (`1..8`). -/
public theorem zigStates_is_lengthMod_iff (st col : Nat) (hst : st < 8) (hcol : col < 58) :
    (let v := zigStatesAtom.bytes[st * 58 + col]'(zigStates_idx_lt (by omega))
     1 ≤ v.toNat ∧ v.toNat ≤ 8) ↔
      ((st = 0 ∧ (col = 11 ∨ col = 39 ∨ col = 41 ∨ col = 43 ∨ col = 51 ∨ col = 57)) ∨
       (st = 1 ∧ col = 43) ∨ (st = 3 ∧ col = 39)) := by
  have hp := modelPropsAt_true st col hst hcol
  simp only [modelPropsAt, Bool.and_eq_true, beq_iff_eq] at hp
  have hlt : zigStatesModelNat st col < 256 := by
    have := hp.2; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this; omega
  rw [zigStates_lookup_eq st col hst hcol]
  simp only [zigStatesModel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hiff : (1 <= zigStatesModelNat st col && zigStatesModelNat st col <= 8) = true ↔ isLengthModPair st col = true := by rw [hp.1]
  simpa [isLengthModPair, Bool.and_eq_true, Bool.or_eq_true, or_assoc] using hiff

/-- Every entry of `zigStatesAtom` is `0`, a modifier state `1..7`, or a terminal `ArgType` `9..27`. -/
public theorem zigStates_value_range (st col : Nat) (hst : st < 8) (hcol : col < 58) :
    let v := zigStatesAtom.bytes[st * 58 + col]'(zigStates_idx_lt (by omega))
    v.toNat = 0 ∨ (1 ≤ v.toNat ∧ v.toNat ≤ 7) ∨ (9 ≤ v.toNat ∧ v.toNat ≤ 27) := by
  have hp := modelPropsAt_true st col hst hcol
  simp only [modelPropsAt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  rw [zigStates_lookup_eq st col hst hcol]
  simp only [zigStatesModel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : zigStatesModelNat st col < 256)]
  omega

public theorem zigConv_byte_range (conv : FmtConv) (hnp : conv ≠ .percent) :
    0x41 ≤ conv.toByte.toNat ∧ conv.toByte.toNat ≤ 0x7a := by cases conv <;> simp_all [FmtConv.toByte]
public theorem zigStates_conv_idx_lt (len : FmtLength) (conv : FmtConv) (hnp : conv ≠ .percent) :
    len.stateIdx * 58 + (conv.toByte.toNat - 0x41) < zigStatesAtom.bytes.length := by
  rw [zigStatesAtom_bytes_length]; cases len <;> cases conv <;> simp_all [FmtLength.stateIdx, FmtConv.toByte]
public theorem zigConvArgType_eq_states (len : FmtLength) (conv : FmtConv) (hnp : conv ≠ .percent) :
    zigStatesModel len.stateIdx (conv.toByte.toNat - 0x41) = zigConvArgType len conv := by
  cases len <;> cases conv <;> first | exact absurd rfl hnp | rfl
public theorem zigStates_lookup_conv (len : FmtLength) (conv : FmtConv) (hnp : conv ≠ .percent) :
    zigStatesAtom.bytes[len.stateIdx * 58 + (conv.toByte.toNat - 0x41)]'(zigStates_conv_idx_lt len conv hnp) =
      zigConvArgType len conv := by
  have hst : len.stateIdx < 8 := by cases len <;> decide
  have hcol : conv.toByte.toNat - 0x41 < 58 := by have := zigConv_byte_range conv hnp; omega
  rw [zigStates_lookup_eq len.stateIdx (conv.toByte.toNat - 0x41) hst hcol]
  exact zigConvArgType_eq_states len conv hnp
public theorem zigConvArgType_range (len : FmtLength) (conv : FmtConv) :
    zigConvArgType len conv = 0#8 ∨ (9 ≤ (zigConvArgType len conv).toNat ∧ (zigConvArgType len conv).toNat ≤ 27) := by
  cases len <;> cases conv <;> decide
public theorem zigStates_ptsTo_full (pl : LinkPlacement) :
    RODataAtomLoaded zigStatesAtom pl ⊢ ptsTo (pl.atomAddr zigStatesAtomId) .discarded zigStatesAtom.bytes :=
  rodata_full rfl zigStatesAtom_bytes_length
public theorem zigStates_ptsTo_byte (pl : LinkPlacement) (st col : Nat) (hst : st < 8) (hcol : col < 58) :
    RODataAtomLoaded zigStatesAtom pl ⊢
      ptsTo (pl.atomAddr zigStatesAtomId + BitVec.ofNat 64 (st * 58 + col)) .discarded [zigStatesModel st col] := by
  have h := rodata_slice (atom := zigStatesAtom) (pl := pl) (off := st * 58 + col) (len := 1)
    rfl zigStatesAtom_bytes_length (by show st * 58 + col + 1 ≤ 464; omega)
  rwa [drop_take_one_eq_getElem (zigStates_idx_lt (by omega)), zigStates_lookup_eq st col hst hcol] at h
public theorem zigStates_ptsTo_conv (pl : LinkPlacement) (len : FmtLength) (conv : FmtConv) (hnp : conv ≠ .percent) :
    RODataAtomLoaded zigStatesAtom pl ⊢
      ptsTo (pl.atomAddr zigStatesAtomId + BitVec.ofNat 64 (len.stateIdx * 58 + (conv.toByte.toNat - 0x41)))
        .discarded [zigConvArgType len conv] := by
  have hst : len.stateIdx < 8 := by cases len <;> decide
  have hcol : conv.toByte.toNat - 0x41 < 58 := by have := zigConv_byte_range conv hnp; omega
  have h := zigStates_ptsTo_byte pl len.stateIdx (conv.toByte.toNat - 0x41) hst hcol
  have hm : zigStatesModel len.stateIdx (conv.toByte.toNat - 0x41) = zigConvArgType len conv := by
    cases len <;> cases conv <;> first | exact absurd rfl hnp | rfl
  rwa [hm] at h

/-! ## 4. `.rodata.cst16.off40` (`zigXdigitsAtom`, `"0123456789ABCDEF"`, `16` bytes) -/

public theorem zigXdigitsAtom_bytes_length : zigXdigitsAtom.bytes.length = 16 := rfl
public theorem zigXdigits_getElem (d : Nat) (hd : d < 16) : zigXdigitsAtom.bytes[d] = hexDigitByte false d := by
  match d with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15 => rfl | d + 16 => omega
public theorem zigXdigits_getElem_bv (x : BitVec 64) :
    zigXdigitsAtom.bytes[(x &&& 15#64).toNat]'(by rw [zigXdigitsAtom_bytes_length, bv_and15_toNat]; omega) =
      hexDigitByte false (x.toNat % 16) :=
  (zigXdigits_getElem (x &&& 15#64).toNat (by rw [bv_and15_toNat]; omega)).trans
    (congrArg (hexDigitByte false) (bv_and15_toNat x))
public theorem zigXdigits_or_lower (d : Nat) (hd : d < 16) (lower : Bool) :
    (zigXdigitsAtom.bytes[d] ||| (if lower then 0x20#8 else 0x00#8)) = hexDigitByte lower d := by
  rw [zigXdigits_getElem d hd]; exact xdigit_or_lower hd lower
public theorem zigXdigits_drop_take_one (d : Nat) (hd : d < 16) :
    (zigXdigitsAtom.bytes.drop d).take 1 = [hexDigitByte false d] := by
  rw [drop_take_one_eq_getElem hd, zigXdigits_getElem d hd]
public theorem zigXdigits_ptsTo_full (pl : LinkPlacement) :
    RODataAtomLoaded zigXdigitsAtom pl ⊢ ptsTo (pl.atomAddr zigXdigitsAtomId) .discarded zigXdigitsAtom.bytes :=
  rodata_full rfl rfl
public theorem zigXdigits_ptsTo_byte (pl : LinkPlacement) (d : Nat) (hd : d < 16) :
    RODataAtomLoaded zigXdigitsAtom pl ⊢ ptsTo (pl.atomAddr zigXdigitsAtomId + BitVec.ofNat 64 d) .discarded [hexDigitByte false d] := by
  have h := rodata_slice (atom := zigXdigitsAtom) (pl := pl) (off := d) (len := 1) rfl rfl (by show d + 1 ≤ 16; omega)
  rwa [zigXdigits_drop_take_one d hd] at h
public theorem zigXdigits_ptsTo_bv (pl : LinkPlacement) (x : BitVec 64) :
    RODataAtomLoaded zigXdigitsAtom pl ⊢ ptsTo (pl.atomAddr zigXdigitsAtomId + (x &&& 15#64)) .discarded [hexDigitByte false (x.toNat % 16)] := by
  have heq : x &&& 15#64 = BitVec.ofNat 64 (x.toNat % 16) := by
    apply BitVec.eq_of_toNat_eq; rw [bv_and15_toNat, BitVec.toNat_ofNat]; omega
  rw [heq]; exact zigXdigits_ptsTo_byte pl (x.toNat % 16) (Nat.mod_lt _ (by decide))

/-! ## 5. `.rodata.str1.1.off0` (`zigLStrAtom`, `"-+   0X0x\0"`, `10` bytes) -/

public theorem zigLStrAtom_bytes_length : zigLStrAtom.bytes.length = 10 := rfl
public theorem zigLStr_slice_empty    : (zigLStrAtom.bytes.drop 0).take 0 = [] := rfl
public theorem zigLStr_slice_minus    : (zigLStrAtom.bytes.drop 0).take 1 = [0x2d#8] := rfl
public theorem zigLStr_slice_plus     : (zigLStrAtom.bytes.drop 1).take 1 = [0x2b#8] := rfl
public theorem zigLStr_slice_space    : (zigLStrAtom.bytes.drop 2).take 1 = [0x20#8] := rfl
public theorem zigLStr_slice_hexUpper : (zigLStrAtom.bytes.drop 5).take 2 = [0x30#8, 0x58#8] := rfl
public theorem zigLStr_slice_hexLower : (zigLStrAtom.bytes.drop 7).take 2 = [0x30#8, 0x78#8] := rfl
public theorem zigLStr_slice_zero5    : (zigLStrAtom.bytes.drop 5).take 1 = [0x30#8] := rfl
public theorem zigLStr_slice_zero7    : (zigLStrAtom.bytes.drop 7).take 1 = [0x30#8] := rfl
public theorem zigLStr_hex_shift_upper : (0x58#32 >>> 4) = 5#32 := rfl
public theorem zigLStr_hex_shift_lower : (0x78#32 >>> 4) = 7#32 := rfl

public theorem zigLStr_ptsTo_full (pl : LinkPlacement) : RODataAtomLoaded zigLStrAtom pl ⊢ ptsTo (pl.atomAddr zigLStrAtomId) .discarded zigLStrAtom.bytes := rodata_full rfl rfl
public theorem zigLStr_ptsTo_minus (pl : LinkPlacement) : RODataAtomLoaded zigLStrAtom pl ⊢ ptsTo (pl.atomAddr zigLStrAtomId) .discarded [0x2d#8] := by
  have h := rodata_slice (atom := zigLStrAtom) (pl := pl) (off := 0) (len := 1) rfl rfl (by decide)
  rw [BitVec.add_zero, zigLStr_slice_minus] at h; exact h
public theorem zigLStr_ptsTo_plus (pl : LinkPlacement) : RODataAtomLoaded zigLStrAtom pl ⊢ ptsTo (pl.atomAddr zigLStrAtomId + 1#64) .discarded [0x2b#8] := rodata_slice (atom := zigLStrAtom) (pl := pl) (off := 1) (len := 1) rfl rfl (by decide)
public theorem zigLStr_ptsTo_space (pl : LinkPlacement) : RODataAtomLoaded zigLStrAtom pl ⊢ ptsTo (pl.atomAddr zigLStrAtomId + 2#64) .discarded [0x20#8] := rodata_slice (atom := zigLStrAtom) (pl := pl) (off := 2) (len := 1) rfl rfl (by decide)
public theorem zigLStr_ptsTo_hexUpper (pl : LinkPlacement) : RODataAtomLoaded zigLStrAtom pl ⊢ ptsTo (pl.atomAddr zigLStrAtomId + 5#64) .discarded [0x30#8, 0x58#8] := rodata_slice (atom := zigLStrAtom) (pl := pl) (off := 5) (len := 2) rfl rfl (by decide)
public theorem zigLStr_ptsTo_hexLower (pl : LinkPlacement) : RODataAtomLoaded zigLStrAtom pl ⊢ ptsTo (pl.atomAddr zigLStrAtomId + 7#64) .discarded [0x30#8, 0x78#8] := rodata_slice (atom := zigLStrAtom) (pl := pl) (off := 7) (len := 2) rfl rfl (by decide)
public theorem zigLStr_ptsTo_zero5 (pl : LinkPlacement) : RODataAtomLoaded zigLStrAtom pl ⊢ ptsTo (pl.atomAddr zigLStrAtomId + 5#64) .discarded [0x30#8] := rodata_slice (atom := zigLStrAtom) (pl := pl) (off := 5) (len := 1) rfl rfl (by decide)
public theorem zigLStr_ptsTo_zero7 (pl : LinkPlacement) : RODataAtomLoaded zigLStrAtom pl ⊢ ptsTo (pl.atomAddr zigLStrAtomId + 7#64) .discarded [0x30#8] := rodata_slice (atom := zigLStrAtom) (pl := pl) (off := 7) (len := 1) rfl rfl (by decide)

/-! ## 6. `.rodata.str1.1.offa` (`zigNullStrAtom`, `"(null)\0"`, `7` bytes) -/

public theorem zigNullStrAtom_bytes : zigNullStrAtom.bytes = nullStrBytes ++ [0#8] := rfl
public theorem zigNullStrAtom_bytes_length : zigNullStrAtom.bytes.length = 7 := rfl
public theorem zigNullStrAtom_take6 : zigNullStrAtom.bytes.take 6 = nullStrBytes := rfl
public theorem zigNullStrAtom_nul_at_6 : zigNullStrAtom.bytes[6] = 0#8 := rfl
public theorem nullStrBytes_length : nullStrBytes.length = 6 := rfl
public theorem nullStrBytes_no_nul : 0#8 ∉ nullStrBytes := by decide
public theorem zigNullStrAtom_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded zigNullStrAtom pl ⊢ ptsTo (pl.atomAddr zigNullStrAtomId) .discarded (nullStrBytes ++ [0#8]) :=
  rodata_full rfl rfl
public theorem zigNullStrAtom_ptsTo_take (pl : LinkPlacement) (k : Nat) (hk : k ≤ 6) :
    RODataAtomLoaded zigNullStrAtom pl ⊢ ptsTo (pl.atomAddr zigNullStrAtomId) .discarded (nullStrBytes.take k) := by
  have h := rodata_slice (atom := zigNullStrAtom) (pl := pl) (off := 0) (len := k) rfl rfl (by show 0 + k ≤ 7; omega)
  have htake : (zigNullStrAtom.bytes.drop 0).take k = nullStrBytes.take k := by
    rw [List.drop_zero, zigNullStrAtom_bytes, List.take_append_of_le_length (by simpa using hk)]
  rw [BitVec.add_zero, htake] at h; exact h
public theorem zigNullStrAtom_ptsTo_nul (pl : LinkPlacement) :
    RODataAtomLoaded zigNullStrAtom pl ⊢ ptsTo (pl.atomAddr zigNullStrAtomId + 6#64) .discarded [0#8] :=
  rodata_slice (atom := zigNullStrAtom) (pl := pl) (off := 6) (len := 1) rfl rfl (by decide)

/-! ## 7. Prologue `.rodata.cst16.off{0,10,20,30}` (`16` bytes each, `+0x54..+0xb0`) -/

@[expose] public def zigCst16Off0Val  : BitVec 128 := 0x00000000000000000000000000000000#128
@[expose] public def zigCst16Off10Val : BitVec 128 := 0x0000000100000001000000010000000a#128
@[expose] public def zigCst16Off20Val : BitVec 128 := 0x00000003000000020000000100000000#128
@[expose] public def zigCst16Off30Val : BitVec 128 := 0x3f8f0000000000000000000000000000#128

public theorem zigCst16Off0_bytes  : zigCst16Off0Atom.bytes  = AsmCore.leBytes128 zigCst16Off0Val  := rfl
public theorem zigCst16Off10_bytes : zigCst16Off10Atom.bytes = AsmCore.leBytes128 zigCst16Off10Val := rfl
public theorem zigCst16Off20_bytes : zigCst16Off20Atom.bytes = AsmCore.leBytes128 zigCst16Off20Val := rfl
public theorem zigCst16Off30_bytes : zigCst16Off30Atom.bytes = AsmCore.leBytes128 zigCst16Off30Val := rfl

public theorem zigCst16Off0_lo_hi  : zigCst16Off0Val.extractLsb' 0 64 = 0x0000000000000000#64 ∧ zigCst16Off0Val.extractLsb' 64 64 = 0x0000000000000000#64 := ⟨rfl, rfl⟩
public theorem zigCst16Off10_lo_hi : zigCst16Off10Val.extractLsb' 0 64 = 0x000000010000000a#64 ∧ zigCst16Off10Val.extractLsb' 64 64 = 0x0000000100000001#64 := ⟨rfl, rfl⟩
public theorem zigCst16Off20_lo_hi : zigCst16Off20Val.extractLsb' 0 64 = 0x0000000100000000#64 ∧ zigCst16Off20Val.extractLsb' 64 64 = 0x0000000300000002#64 := ⟨rfl, rfl⟩
public theorem zigCst16Off30_lo_hi : zigCst16Off30Val.extractLsb' 0 64 = 0x0000000000000000#64 ∧ zigCst16Off30Val.extractLsb' 64 64 = 0x3f8f000000000000#64 := ⟨rfl, rfl⟩

private theorem cst16_ptsToU128 {atom : ObjDataAtom} {pl : LinkPlacement} {v : BitVec 128}
    (hnorel : atom.relocs = []) (hsz : atom.size = 16) (hbs : atom.bytes = AsmCore.leBytes128 v) :
    RODataAtomLoaded atom pl ⊢ ptsToU128 (pl.atomAddr atom.id) .discarded v := by
  have hlen : atom.bytes.length = atom.size := by rw [hbs, hsz]; simp [AsmCore.leBytes128]
  have h := rodata_full (atom := atom) (pl := pl) hnorel hlen
  rwa [hbs] at h

public theorem zigCst16Off0_ptsToU128  (pl : LinkPlacement) : RODataAtomLoaded zigCst16Off0Atom pl  ⊢ ptsToU128 (pl.atomAddr zigCst16Off0AtomId)  .discarded zigCst16Off0Val  := cst16_ptsToU128 rfl rfl zigCst16Off0_bytes
public theorem zigCst16Off10_ptsToU128 (pl : LinkPlacement) : RODataAtomLoaded zigCst16Off10Atom pl ⊢ ptsToU128 (pl.atomAddr zigCst16Off10AtomId) .discarded zigCst16Off10Val := cst16_ptsToU128 rfl rfl zigCst16Off10_bytes
public theorem zigCst16Off20_ptsToU128 (pl : LinkPlacement) : RODataAtomLoaded zigCst16Off20Atom pl ⊢ ptsToU128 (pl.atomAddr zigCst16Off20AtomId) .discarded zigCst16Off20Val := cst16_ptsToU128 rfl rfl zigCst16Off20_bytes
public theorem zigCst16Off30_ptsToU128 (pl : LinkPlacement) : RODataAtomLoaded zigCst16Off30Atom pl ⊢ ptsToU128 (pl.atomAddr zigCst16Off30AtomId) .discarded zigCst16Off30Val := cst16_ptsToU128 rfl rfl zigCst16Off30_bytes

public theorem zigCst16Off0_ptsToU64_pair  (pl : LinkPlacement) : RODataAtomLoaded zigCst16Off0Atom pl  ⊢ (ptsToU64 (pl.atomAddr zigCst16Off0AtomId)  .discarded 0x0000000000000000#64 ∗ ptsToU64 (pl.atomAddr zigCst16Off0AtomId  + 8#64) .discarded 0x0000000000000000#64) := by simpa only [ptsToU128_split64, zigCst16Off0_lo_hi.1, zigCst16Off0_lo_hi.2] using zigCst16Off0_ptsToU128 pl
public theorem zigCst16Off10_ptsToU64_pair (pl : LinkPlacement) : RODataAtomLoaded zigCst16Off10Atom pl ⊢ (ptsToU64 (pl.atomAddr zigCst16Off10AtomId) .discarded 0x000000010000000a#64 ∗ ptsToU64 (pl.atomAddr zigCst16Off10AtomId + 8#64) .discarded 0x0000000100000001#64) := by simpa only [ptsToU128_split64, zigCst16Off10_lo_hi.1, zigCst16Off10_lo_hi.2] using zigCst16Off10_ptsToU128 pl
public theorem zigCst16Off20_ptsToU64_pair (pl : LinkPlacement) : RODataAtomLoaded zigCst16Off20Atom pl ⊢ (ptsToU64 (pl.atomAddr zigCst16Off20AtomId) .discarded 0x0000000100000000#64 ∗ ptsToU64 (pl.atomAddr zigCst16Off20AtomId + 8#64) .discarded 0x0000000300000002#64) := by simpa only [ptsToU128_split64, zigCst16Off20_lo_hi.1, zigCst16Off20_lo_hi.2] using zigCst16Off20_ptsToU128 pl
public theorem zigCst16Off30_ptsToU64_pair (pl : LinkPlacement) : RODataAtomLoaded zigCst16Off30Atom pl ⊢ (ptsToU64 (pl.atomAddr zigCst16Off30AtomId) .discarded 0x0000000000000000#64 ∗ ptsToU64 (pl.atomAddr zigCst16Off30AtomId + 8#64) .discarded 0x3f8f000000000000#64) := by simpa only [ptsToU128_split64, zigCst16Off30_lo_hi.1, zigCst16Off30_lo_hi.2] using zigCst16Off30_ptsToU128 pl

/-! ## 8. Switch Tables (`zigPrintfCoreTabAtom` & `zigPopArgTabAtom`) -/

@[expose] public def zigPrintfCoreTabIdx : FmtConv → Nat
  | .X => 5 | .c => 16 | .d => 17 | .e => 18 | .f => 19 | .g => 20
  | .i => 22 | .o => 28 | .p => 29 | .s => 32 | .u => 34 | .x => 37
  | .E | .F | .G | .percent => 0
@[expose] public def zigPrintfCoreTabEntry : FmtConv → BitVec 16
  | .X => 0x0107#16 | .c => 0x00b8#16 | .d => 0x0000#16 | .e | .f | .g => 0x001a#16
  | .i => 0x0000#16 | .o => 0x00c0#16 | .p => 0x0102#16 | .s => 0x0127#16
  | .u => 0x011c#16 | .x => 0x0107#16 | .E | .F | .G | .percent => 0#16
@[expose] public def zigPrintfCoreTargetOff (conv : FmtConv) : BitVec 64 :=
  0x56c#64 + ((zigPrintfCoreTabEntry conv).zeroExtend 64 <<< 2)
public theorem zigPrintfCoreTabAtom_bytes_length : zigPrintfCoreTabAtom.bytes.length = 76 := rfl
public theorem zigPrintfCoreTab_idx_eq (conv : FmtConv) (hGe53 : 0x53 ≤ conv.toByte.toNat) :
    conv.toByte.toNat - 0x53 = zigPrintfCoreTabIdx conv ∧ zigPrintfCoreTabIdx conv ≤ 0x25 := by
  cases conv <;> simp_all [FmtConv.toByte, zigPrintfCoreTabIdx]
public theorem zigPrintfCoreTab_slice_eq (conv : FmtConv) (hGe53 : 0x53 ≤ conv.toByte.toNat) :
    (zigPrintfCoreTabAtom.bytes.drop (2 * zigPrintfCoreTabIdx conv)).take 2 =
      AsmCore.leBytes16 (zigPrintfCoreTabEntry conv) := by
  cases conv <;> first | rfl | (exfalso; revert hGe53; decide)
public theorem zigPrintfCoreTab_ptsToU16 (pl : LinkPlacement) (conv : FmtConv)
    (hGe53 : 0x53 ≤ conv.toByte.toNat) :
    RODataAtomLoaded zigPrintfCoreTabAtom pl ⊢
      ptsToU16 (pl.atomAddr zigPrintfCoreTabAtomId + BitVec.ofNat 64 (2 * zigPrintfCoreTabIdx conv))
        .discarded (zigPrintfCoreTabEntry conv) := by
  have hbound : 2 * zigPrintfCoreTabIdx conv + 2 ≤ 76 := by have := (zigPrintfCoreTab_idx_eq conv hGe53).2; omega
  have h := rodata_slice (atom := zigPrintfCoreTabAtom) (pl := pl) (off := 2 * zigPrintfCoreTabIdx conv) (len := 2) rfl rfl hbound
  rw [zigPrintfCoreTab_slice_eq conv hGe53] at h; exact h
public theorem zigPrintfCoreTargetOff_d : zigPrintfCoreTargetOff .d = 0x056c#64 := rfl
public theorem zigPrintfCoreTargetOff_i : zigPrintfCoreTargetOff .i = 0x056c#64 := rfl
public theorem zigPrintfCoreTargetOff_e : zigPrintfCoreTargetOff .e = 0x05d4#64 := rfl
public theorem zigPrintfCoreTargetOff_f : zigPrintfCoreTargetOff .f = 0x05d4#64 := rfl
public theorem zigPrintfCoreTargetOff_g : zigPrintfCoreTargetOff .g = 0x05d4#64 := rfl
public theorem zigPrintfCoreTargetOff_c : zigPrintfCoreTargetOff .c = 0x084c#64 := rfl
public theorem zigPrintfCoreTargetOff_o : zigPrintfCoreTargetOff .o = 0x086c#64 := rfl
public theorem zigPrintfCoreTargetOff_p : zigPrintfCoreTargetOff .p = 0x0974#64 := rfl
public theorem zigPrintfCoreTargetOff_x : zigPrintfCoreTargetOff .x = 0x0988#64 := rfl
public theorem zigPrintfCoreTargetOff_X : zigPrintfCoreTargetOff .X = 0x0988#64 := rfl
public theorem zigPrintfCoreTargetOff_u : zigPrintfCoreTargetOff .u = 0x09dc#64 := rfl
public theorem zigPrintfCoreTargetOff_s : zigPrintfCoreTargetOff .s = 0x0a08#64 := rfl
public theorem zigPrintfCore_dispatchChar_unchanged (len : FmtLength) (conv : FmtConv)
    (hnp : conv ≠ .percent) (hcs : (conv = .c ∨ conv = .s) → len = .none) :
    ((conv.toByte &&& 0x0f#8) = 3#8 ∧ len.stateIdx ≠ 0) → False := by
  cases conv <;> cases len <;> simp_all [FmtConv.toByte, FmtLength.stateIdx]
@[expose] public def zigPopArgTabEntry (i : Nat) : BitVec 8 :=
  cond (i == 1) 0x50#8 <| cond (i == 2) 0x23#8 <| cond (i == 6) 0x2c#8 <|
  cond (i == 7) 0x47#8 <| cond (i == 8) 0x1a#8 <| cond (i == 9) 0x35#8 <|
  cond (i == 16) 0x11#8 <| cond (i == 17) 0x3e#8 0x00#8
public theorem zigPopArgTabAtom_bytes_length : zigPopArgTabAtom.bytes.length = 18 := rfl
public theorem zigPopArgTab_getElem (i : Nat) (hi : i < 18) : zigPopArgTabAtom.bytes[i] = zigPopArgTabEntry i := by
  match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17 => rfl | i + 18 => omega
public theorem zigPopArgTab_ptsTo_byte (pl : LinkPlacement) (i : Nat) (hi : i < 18) :
    RODataAtomLoaded zigPopArgTabAtom pl ⊢
      ptsTo (pl.atomAddr zigPopArgTabAtomId + BitVec.ofNat 64 i) .discarded [zigPopArgTabEntry i] := by
  have h := rodata_slice (atom := zigPopArgTabAtom) (pl := pl) (off := i) (len := 1) rfl rfl (by show i + 1 ≤ 18; omega)
  rwa [drop_take_one_eq_getElem hi, zigPopArgTab_getElem i hi] at h

/-! ### Float Switch-Table Entries (`'e'`/`'f'`/`'g'` in `zigPrintfCoreTab`, `argDbl`/`argLdbl` in `zigPopArgTab`) -/

public theorem zigPrintfCoreTab_slice_e :
    (zigPrintfCoreTabAtom.bytes.drop (2 * 18)).take 2 = AsmCore.leBytes16 0x001a#16 := rfl
public theorem zigPrintfCoreTab_slice_f :
    (zigPrintfCoreTabAtom.bytes.drop (2 * 19)).take 2 = AsmCore.leBytes16 0x001a#16 := rfl
public theorem zigPrintfCoreTab_slice_g :
    (zigPrintfCoreTabAtom.bytes.drop (2 * 20)).take 2 = AsmCore.leBytes16 0x001a#16 := rfl

public theorem zigPrintfCoreTab_ptsToU16_e (pl : LinkPlacement) :
    RODataAtomLoaded zigPrintfCoreTabAtom pl ⊢
      ptsToU16 (pl.atomAddr zigPrintfCoreTabAtomId + BitVec.ofNat 64 (2 * 18)) .discarded 0x001a#16 := by
  have h := rodata_slice (atom := zigPrintfCoreTabAtom) (pl := pl) (off := 2 * 18) (len := 2) rfl rfl (by decide)
  rwa [zigPrintfCoreTab_slice_e] at h

public theorem zigPrintfCoreTab_ptsToU16_f (pl : LinkPlacement) :
    RODataAtomLoaded zigPrintfCoreTabAtom pl ⊢
      ptsToU16 (pl.atomAddr zigPrintfCoreTabAtomId + BitVec.ofNat 64 (2 * 19)) .discarded 0x001a#16 := by
  have h := rodata_slice (atom := zigPrintfCoreTabAtom) (pl := pl) (off := 2 * 19) (len := 2) rfl rfl (by decide)
  rwa [zigPrintfCoreTab_slice_f] at h

public theorem zigPrintfCoreTab_ptsToU16_g (pl : LinkPlacement) :
    RODataAtomLoaded zigPrintfCoreTabAtom pl ⊢
      ptsToU16 (pl.atomAddr zigPrintfCoreTabAtomId + BitVec.ofNat 64 (2 * 20)) .discarded 0x001a#16 := by
  have h := rodata_slice (atom := zigPrintfCoreTabAtom) (pl := pl) (off := 2 * 20) (len := 2) rfl rfl (by decide)
  rwa [zigPrintfCoreTab_slice_g] at h

public theorem zigPrintfCoreTargetOff_float :
    0x56c#64 + ((0x001a#16).zeroExtend 64 <<< 2) = 0x05d4#64 := rfl

public theorem zigPopArgTabEntry_argDbl  : zigPopArgTabEntry (argDbl.toNat - 9)  = 0x11#8 := rfl
public theorem zigPopArgTabEntry_argLdbl : zigPopArgTabEntry (argLdbl.toNat - 9) = 0x3e#8 := rfl
public theorem zigPopArgTab_getElem_argDbl  : zigPopArgTabAtom.bytes[16] = 0x11#8 := rfl
public theorem zigPopArgTab_getElem_argLdbl : zigPopArgTabAtom.bytes[17] = 0x3e#8 := rfl

public theorem zigPopArgTab_ptsTo_argDbl (pl : LinkPlacement) :
    RODataAtomLoaded zigPopArgTabAtom pl ⊢
      ptsTo (pl.atomAddr zigPopArgTabAtomId + 16#64) .discarded [0x11#8] :=
  zigPopArgTab_ptsTo_byte pl 16 (by decide)

public theorem zigPopArgTab_ptsTo_argLdbl (pl : LinkPlacement) :
    RODataAtomLoaded zigPopArgTabAtom pl ⊢
      ptsTo (pl.atomAddr zigPopArgTabAtomId + 17#64) .discarded [0x3e#8] :=
  zigPopArgTab_ptsTo_byte pl 17 (by decide)

/-! ## 9. Float `.rodata` Atoms (`printfCoreFloatRodataMem` & `Dfrac`-Polymorphic Slices) -/

public theorem zigSnprintfFloatRodataCtx_floatPrefixStr (pl : LinkPlacement) :
    ZigSnprintfFloatRodataCtx pl ⊢ RODataAtomLoaded zigFloatPrefixStrAtom pl := by
  unfold ZigSnprintfFloatRodataCtx; sep_perm
public theorem zigSnprintfFloatRodataCtx_infLowerStr (pl : LinkPlacement) :
    ZigSnprintfFloatRodataCtx pl ⊢ RODataAtomLoaded zigInfLowerStrAtom pl := by
  unfold ZigSnprintfFloatRodataCtx; sep_perm
public theorem zigSnprintfFloatRodataCtx_infUpperStr (pl : LinkPlacement) :
    ZigSnprintfFloatRodataCtx pl ⊢ RODataAtomLoaded zigInfUpperStrAtom pl := by
  unfold ZigSnprintfFloatRodataCtx; sep_perm
public theorem zigSnprintfFloatRodataCtx_nanLowerStr (pl : LinkPlacement) :
    ZigSnprintfFloatRodataCtx pl ⊢ RODataAtomLoaded zigNanLowerStrAtom pl := by
  unfold ZigSnprintfFloatRodataCtx; sep_perm
public theorem zigSnprintfFloatRodataCtx_nanUpperStr (pl : LinkPlacement) :
    ZigSnprintfFloatRodataCtx pl ⊢ RODataAtomLoaded zigNanUpperStrAtom pl := by
  unfold ZigSnprintfFloatRodataCtx; sep_perm
public theorem zigSnprintfFloatRodataCtx_dotStr (pl : LinkPlacement) :
    ZigSnprintfFloatRodataCtx pl ⊢ RODataAtomLoaded zigDotStrAtom pl := by
  unfold ZigSnprintfFloatRodataCtx; sep_perm

public theorem zigFloatPrefixStrAtom_ptsTo_full (pl : LinkPlacement) :
    RODataAtomLoaded zigFloatPrefixStrAtom pl ⊢
      ptsTo (pl.atomAddr zigFloatPrefixStrAtomId) .discarded zigFloatPrefixStrAtom.bytes :=
  rodata_full rfl rfl
public theorem zigInfLowerStrAtom_ptsTo_full (pl : LinkPlacement) :
    RODataAtomLoaded zigInfLowerStrAtom pl ⊢
      ptsTo (pl.atomAddr zigInfLowerStrAtomId) .discarded zigInfLowerStrAtom.bytes :=
  rodata_full rfl rfl
public theorem zigInfUpperStrAtom_ptsTo_full (pl : LinkPlacement) :
    RODataAtomLoaded zigInfUpperStrAtom pl ⊢
      ptsTo (pl.atomAddr zigInfUpperStrAtomId) .discarded zigInfUpperStrAtom.bytes :=
  rodata_full rfl rfl
public theorem zigNanLowerStrAtom_ptsTo_full (pl : LinkPlacement) :
    RODataAtomLoaded zigNanLowerStrAtom pl ⊢
      ptsTo (pl.atomAddr zigNanLowerStrAtomId) .discarded zigNanLowerStrAtom.bytes :=
  rodata_full rfl rfl
public theorem zigNanUpperStrAtom_ptsTo_full (pl : LinkPlacement) :
    RODataAtomLoaded zigNanUpperStrAtom pl ⊢
      ptsTo (pl.atomAddr zigNanUpperStrAtomId) .discarded zigNanUpperStrAtom.bytes :=
  rodata_full rfl rfl
public theorem zigDotStrAtom_ptsTo_full (pl : LinkPlacement) :
    RODataAtomLoaded zigDotStrAtom pl ⊢
      ptsTo (pl.atomAddr zigDotStrAtomId) .discarded zigDotStrAtom.bytes :=
  rodata_full rfl rfl

/-- Combined read-only ownership of all 6 float-arm `.rodata` string atoms read by `printf_core`,
    parameterized by `roDq : Dfrac := .discarded`. -/
@[expose] public def printfCoreFloatRodataMem (pl : LinkPlacement)
    (roDq : Dfrac := .discarded) : SepProp :=
  ptsTo (pl.atomAddr zigFloatPrefixStrAtomId) roDq zigFloatPrefixStrAtom.bytes ∗
  ptsTo (pl.atomAddr zigInfLowerStrAtomId) roDq zigInfLowerStrAtom.bytes ∗
  ptsTo (pl.atomAddr zigInfUpperStrAtomId) roDq zigInfUpperStrAtom.bytes ∗
  ptsTo (pl.atomAddr zigNanLowerStrAtomId) roDq zigNanLowerStrAtom.bytes ∗
  ptsTo (pl.atomAddr zigNanUpperStrAtomId) roDq zigNanUpperStrAtom.bytes ∗
  ptsTo (pl.atomAddr zigDotStrAtomId) roDq zigDotStrAtom.bytes

public instance instSepPersistentPrintfCoreFloatRodataMem (pl : LinkPlacement) :
    SepPersistent (printfCoreFloatRodataMem pl .discarded) := by
  unfold printfCoreFloatRodataMem; infer_instance

/-- Extract persistent `printfCoreFloatRodataMem pl .discarded` from `ZigSnprintfFloatRodataCtx pl`. -/
public theorem printfCoreFloatRodataMem_of_ctx (pl : LinkPlacement) :
    ZigSnprintfFloatRodataCtx pl ⊢ printfCoreFloatRodataMem pl .discarded := by
  unfold ZigSnprintfFloatRodataCtx printfCoreFloatRodataMem
  exact sepConj_mono (zigFloatPrefixStrAtom_ptsTo_full pl) <|
    sepConj_mono (zigInfLowerStrAtom_ptsTo_full pl) <|
    sepConj_mono (zigInfUpperStrAtom_ptsTo_full pl) <|
    sepConj_mono (zigNanLowerStrAtom_ptsTo_full pl) <|
    sepConj_mono (zigNanUpperStrAtom_ptsTo_full pl) <|
    zigDotStrAtom_ptsTo_full pl

public theorem zigFloatPrefixStr_ptsTo (pl : LinkPlacement) (roDq : Dfrac := .discarded) :
    printfCoreFloatRodataMem pl roDq ⊢
      ptsTo (pl.atomAddr zigFloatPrefixStrAtomId) roDq zigFloatPrefixStrAtom.bytes := by
  unfold printfCoreFloatRodataMem; sep_perm

public theorem zigFloatPrefixStr_neg_ptsTo (pl : LinkPlacement) (roDq : Dfrac := .discarded) :
    printfCoreFloatRodataMem pl roDq ⊢
      ptsTo (pl.atomAddr zigFloatPrefixStrAtomId) roDq [0x2d#8] := by
  have h := ptsTo_subslice (base := pl.atomAddr zigFloatPrefixStrAtomId) (dq := roDq)
    (bs := zigFloatPrefixStrAtom.bytes) (off := 0) (len := 1) (by decide)
  rw [BitVec.add_zero] at h
  exact Entails.trans (zigFloatPrefixStr_ptsTo pl roDq) h

public theorem zigFloatPrefixStr_plus_ptsTo (pl : LinkPlacement) (roDq : Dfrac := .discarded) :
    printfCoreFloatRodataMem pl roDq ⊢
      ptsTo (pl.atomAddr zigFloatPrefixStrAtomId + 3#64) roDq [0x2b#8] := by
  have h := ptsTo_subslice (base := pl.atomAddr zigFloatPrefixStrAtomId) (dq := roDq)
    (bs := zigFloatPrefixStrAtom.bytes) (off := 3) (len := 1) (by decide)
  exact Entails.trans (zigFloatPrefixStr_ptsTo pl roDq) h

public theorem zigFloatPrefixStr_space_ptsTo (pl : LinkPlacement) (roDq : Dfrac := .discarded) :
    printfCoreFloatRodataMem pl roDq ⊢
      ptsTo (pl.atomAddr zigFloatPrefixStrAtomId + 6#64) roDq [0x20#8] := by
  have h := ptsTo_subslice (base := pl.atomAddr zigFloatPrefixStrAtomId) (dq := roDq)
    (bs := zigFloatPrefixStrAtom.bytes) (off := 6) (len := 1) (by decide)
  exact Entails.trans (zigFloatPrefixStr_ptsTo pl roDq) h

public theorem zigFloatPrefixStr_empty_ptsTo (pl : LinkPlacement) (roDq : Dfrac := .discarded) :
    printfCoreFloatRodataMem pl roDq ⊢
      ptsTo (pl.atomAddr zigFloatPrefixStrAtomId + 1#64) roDq [] := by
  have h := ptsTo_subslice (base := pl.atomAddr zigFloatPrefixStrAtomId) (dq := roDq)
    (bs := zigFloatPrefixStrAtom.bytes) (off := 1) (len := 0) (by decide)
  exact Entails.trans (zigFloatPrefixStr_ptsTo pl roDq) h

public theorem zigInfLowerStr_ptsTo (pl : LinkPlacement) (roDq : Dfrac := .discarded) :
    printfCoreFloatRodataMem pl roDq ⊢
      ptsTo (pl.atomAddr zigInfLowerStrAtomId) roDq [0x69#8, 0x6e#8, 0x66#8] := by
  have hFull : printfCoreFloatRodataMem pl roDq ⊢
      ptsTo (pl.atomAddr zigInfLowerStrAtomId) roDq zigInfLowerStrAtom.bytes := by
    unfold printfCoreFloatRodataMem; sep_perm
  have h := ptsTo_subslice (base := pl.atomAddr zigInfLowerStrAtomId) (dq := roDq)
    (bs := zigInfLowerStrAtom.bytes) (off := 0) (len := 3) (by decide)
  rw [BitVec.add_zero] at h
  exact Entails.trans hFull h

public theorem zigInfUpperStr_ptsTo (pl : LinkPlacement) (roDq : Dfrac := .discarded) :
    printfCoreFloatRodataMem pl roDq ⊢
      ptsTo (pl.atomAddr zigInfUpperStrAtomId) roDq [0x49#8, 0x4e#8, 0x46#8] := by
  have hFull : printfCoreFloatRodataMem pl roDq ⊢
      ptsTo (pl.atomAddr zigInfUpperStrAtomId) roDq zigInfUpperStrAtom.bytes := by
    unfold printfCoreFloatRodataMem; sep_perm
  have h := ptsTo_subslice (base := pl.atomAddr zigInfUpperStrAtomId) (dq := roDq)
    (bs := zigInfUpperStrAtom.bytes) (off := 0) (len := 3) (by decide)
  rw [BitVec.add_zero] at h
  exact Entails.trans hFull h

public theorem zigNanLowerStr_ptsTo (pl : LinkPlacement) (roDq : Dfrac := .discarded) :
    printfCoreFloatRodataMem pl roDq ⊢
      ptsTo (pl.atomAddr zigNanLowerStrAtomId) roDq [0x6e#8, 0x61#8, 0x6e#8] := by
  have hFull : printfCoreFloatRodataMem pl roDq ⊢
      ptsTo (pl.atomAddr zigNanLowerStrAtomId) roDq zigNanLowerStrAtom.bytes := by
    unfold printfCoreFloatRodataMem; sep_perm
  have h := ptsTo_subslice (base := pl.atomAddr zigNanLowerStrAtomId) (dq := roDq)
    (bs := zigNanLowerStrAtom.bytes) (off := 0) (len := 3) (by decide)
  rw [BitVec.add_zero] at h
  exact Entails.trans hFull h

public theorem zigNanUpperStr_ptsTo (pl : LinkPlacement) (roDq : Dfrac := .discarded) :
    printfCoreFloatRodataMem pl roDq ⊢
      ptsTo (pl.atomAddr zigNanUpperStrAtomId) roDq [0x4e#8, 0x41#8, 0x4e#8] := by
  have hFull : printfCoreFloatRodataMem pl roDq ⊢
      ptsTo (pl.atomAddr zigNanUpperStrAtomId) roDq zigNanUpperStrAtom.bytes := by
    unfold printfCoreFloatRodataMem; sep_perm
  have h := ptsTo_subslice (base := pl.atomAddr zigNanUpperStrAtomId) (dq := roDq)
    (bs := zigNanUpperStrAtom.bytes) (off := 0) (len := 3) (by decide)
  rw [BitVec.add_zero] at h
  exact Entails.trans hFull h

public theorem zigDotStr_ptsTo (pl : LinkPlacement) (roDq : Dfrac := .discarded) :
    printfCoreFloatRodataMem pl roDq ⊢
      ptsTo (pl.atomAddr zigDotStrAtomId) roDq [0x2e#8] := by
  have hFull : printfCoreFloatRodataMem pl roDq ⊢
      ptsTo (pl.atomAddr zigDotStrAtomId) roDq zigDotStrAtom.bytes := by
    unfold printfCoreFloatRodataMem; sep_perm
  have h := ptsTo_subslice (base := pl.atomAddr zigDotStrAtomId) (dq := roDq)
    (bs := zigDotStrAtom.bytes) (off := 0) (len := 1) (by decide)
  rw [BitVec.add_zero] at h
  exact Entails.trans hFull h

end VerifiedLibraries.Musl.Snprintf.Zig
