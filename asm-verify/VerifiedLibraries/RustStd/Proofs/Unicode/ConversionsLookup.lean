/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Pure.CaseConversionPure

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.RustStd.Generated.Unicode.ConversionsLookupDecomp

/-!
# ProofLib V5 Verification of `core::unicode::unicode_data::conversions::lookup`

Placement-generic ProofLib V5 Tier-0 (`MidProg`) proof of
`core::unicode::unicode_data::conversions::lookup`
(`rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookupAtom`, 79 insns, 0 stack,
0 callees) parametric over any pair of well-formed Unicode plane tables `(plane0, plane1)`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Generated.Unicode.ConversionsLookupDecomp

public section

/-! ## 1. Public Memory Predicates & `conversions::lookup` Specification -/

/-- Persistent representation of one 32-byte plane descriptor `(ranges, specials)` at `planePtr`
    and its non-empty backing `.rodata` slices. -/
@[expose] def PlaneLutLoaded (planePtr rangesPtr specialsPtr : BitVec 64)
    (t : PlaneTable) : SepProp :=
  ptsToU64 planePtr .discarded rangesPtr ∗
  ptsToU64 (planePtr + 8#64) .discarded (BitVec.ofNat 64 t.ranges.length) ∗
  ptsToU64 (planePtr + 16#64) .discarded specialsPtr ∗
  ptsToU64 (planePtr + 24#64) .discarded (BitVec.ofNat 64 t.specials.length) ∗
  (if t.ranges.isEmpty then emp else ptsTo rangesPtr .discarded (encodeRanges t.ranges)) ∗
  (if t.specials.isEmpty then emp else ptsTo specialsPtr .discarded (encodeSpecials t.specials))

instance instSepPersistentPlaneLutLoaded (planePtr rangesPtr specialsPtr : BitVec 64)
    (t : PlaneTable) : SepPersistent (PlaneLutLoaded planePtr rangesPtr specialsPtr t) := by
  unfold PlaneLutLoaded
  cases t.ranges.isEmpty <;> cases t.specials.isEmpty <;> simp <;> infer_instance

/-- Persistent representation of a 2-plane conversion LUT at `lutPtr` (64 bytes). -/
@[expose] def CaseLutLoaded (lutPtr r0Ptr s0Ptr r1Ptr s1Ptr : BitVec 64)
    (plane0 plane1 : PlaneTable) : SepProp :=
  PlaneLutLoaded lutPtr r0Ptr s0Ptr plane0 ∗
  PlaneLutLoaded (lutPtr + 32#64) r1Ptr s1Ptr plane1

instance instSepPersistentCaseLutLoaded (lutPtr r0Ptr s0Ptr r1Ptr s1Ptr : BitVec 64)
    (plane0 plane1 : PlaneTable) :
    SepPersistent (CaseLutLoaded lutPtr r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1) := by
  unfold CaseLutLoaded; infer_instance

/-- Postcondition memory at `outPtr` (12 bytes) after `conversions::lookup`:
    - `some (r0, r1, r2)`: all 12 bytes initialized to `[r0, r1, r2]`.
    - `none`: first 4 bytes set to `0xffffffff` (`None` niche); trailing 8 bytes remain uninit. -/
@[expose] def lookupResultAt (outPtr : BitVec 64)
    (res : Option (BitVec 32 × BitVec 32 × BitVec 32)) : SepProp :=
  res.elim
    (ptsToU32 outPtr .full 0xffffffff#32 ∗ ptsToUninit (outPtr + 4#64) 8)
    (fun r =>
      ptsTo outPtr .full
        (AsmCore.leBytes32 r.1 ++ AsmCore.leBytes32 r.2.1 ++ AsmCore.leBytes32 r.2.2))

/-- V2 `CallSpec` for `core::unicode::unicode_data::conversions::lookup(outPtr, c, lutPtr)`. -/
@[expose] def conversionsLookupCallSpec
    (outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr : BitVec 64)
    (c : BitVec 32) (plane0 plane1 : PlaneTable) : CallSpec :=
  .fn3_void (stackNeed := 0) (flavor := .sysv)
    (fun a0 a1 a2 =>
      ⌜a0 = outPtr ∧ a1.truncate 32 = c ∧ a2 = lutPtr ∧
        PlaneTableWf plane0 ∧ PlaneTableWf plane1 ∧
        plane0.ranges.length < 2 ^ 60 ∧ plane0.specials.length < 2 ^ 60 ∧
        plane1.ranges.length < 2 ^ 60 ∧ plane1.specials.length < 2 ^ 60⌝ ∗
      ptsToUninit outPtr 12 ∗
      CaseLutLoaded lutPtr r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1)
    (fun _ _ _ =>
      lookupResultAt outPtr (lookupTables plane0 plane1 c) ∗
      CaseLutLoaded lutPtr r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1)

/-- AAPCS64 `AbiSpec` for `core::unicode::unicode_data::conversions::lookup`. -/
@[expose] def conversionsLookupSpec
    (outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr : BitVec 64)
    (c : BitVec 32) (plane0 plane1 : PlaneTable) : AbiSpec :=
  (conversionsLookupCallSpec outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr c plane0 plane1).toAbiSpec

end

/-! ## 2. ProofLib V5 Tier-0 (`MidProg`) Setup & Bitvector Helpers -/

private def lookupSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | _ => pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookupAtom.id

private def lookupExt (pl : LinkPlacement) : arm64V4Arch.EnvCtx :=
  Arm64EnvCtx.empty (lookupSymAddr pl) conversionsLookup_ccTable

private def lookupProg : MidProg :=
  MidProg.add MidProg.empty 0 { fn := conversionsLookup_l2, cc := 0 }

private def lookupCfg : arm64V4Arch.CallCfg :=
  ({ tlsBase := 0#64 } : Arm64CallCfg)

private def lookupPost (outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr : BitVec 64)
    (c : BitVec 32) (plane0 plane1 : PlaneTable) (rets : List Val) : SepProp :=
  ⌜rets = []⌝ ∗
  lookupResultAt outPtr (lookupTables plane0 plane1 c) ∗
  CaseLutLoaded lutPtr r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1

private abbrev lookupArch (pl : LinkPlacement) (onExit : ProcessOutcome → Prop) :=
  progArch arm64V4Arch .erased lookupProg (lookupExt pl) lookupCfg (fun o _ => onExit o)

private abbrev lookupBlkCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr : BitVec 64)
    (c : BitVec 32) (plane0 plane1 : PlaneTable) (ab : AllocaId → BitVec 64) :
    MidBlockCtx arm64V4Arch .erased where
  prog := lookupProg
  ext := lookupExt pl
  cfg := lookupCfg
  onExit := fun o _ => onExit o
  fn := conversionsLookup_l2
  ab := ab
  post := lookupPost outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr c plane0 plane1

private theorem ptsTo_12_of_u32_u64 (a : BitVec 64) (r0 : BitVec 32) :
    ptsTo a .full (AsmCore.leBytes32 r0) ∗ ptsTo (a + 4#64) .full (AsmCore.leBytes64 0#64) ⊢
      ptsTo a .full (AsmCore.leBytes32 r0 ++ AsmCore.leBytes32 0#32 ++ AsmCore.leBytes32 0#32) := by
  have hzero : AsmCore.leBytes64 0#64 = AsmCore.leBytes32 0#32 ++ AsmCore.leBytes32 0#32 := by decide
  rw [hzero, List.append_assoc]
  have happ := ptsTo_append (addr := a) (dq := .full)
    (bs1 := AsmCore.leBytes32 r0) (bs2 := AsmCore.leBytes32 0#32 ++ AsmCore.leBytes32 0#32) (by simp)
  simp only [ProofLib.Core.V5.leBytes32_len] at happ
  rw [show (BitVec.ofNat 64 4 : BitVec 64) = 4#64 from rfl] at happ
  rw [happ]; exact Entails.refl _

private theorem bvInsertBits_32_32_eq (r0 r1 : BitVec 32) :
    bvInsertBits 32 32 (BitVec.zeroExtend 64 r0) (BitVec.zeroExtend 64 r1) = r1 ++ r0 := by
  dsimp only [bvInsertBits]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  rw [BitVec.getLsbD_append]
  have hlo : ∀ k < 32, (4294967295#64 : BitVec 64).getLsbD k = true := fun k hk => by
    rw [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 4294967295 < 2 ^ 64)]
    have h2 : (4294967295 : Nat) = 2 ^ 32 - 1 := rfl
    rw [h2, Nat.testBit_two_pow_sub_one]; simp [hk]
  by_cases h32 : i < 32
  · simp [h32]
  · have h32' : i - 32 < 32 := by omega
    have hmk := hlo (i - 32) h32'
    rw [hmk]; simp [h32, show i - 32 < 64 by omega]

private theorem leBytes64_append32 (r0 r1 : BitVec 32) :
    AsmCore.leBytes64 (r1 ++ r0) = AsmCore.leBytes32 r0 ++ AsmCore.leBytes32 r1 := by
  simp only [AsmCore.leBytes64, AsmCore.leBytes32, List.cons_append, List.nil_append,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
    rw [BitVec.getLsbD_append]; simp [show i < 32 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append]; simp [show 8 + i < 32 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append]; simp [show 16 + i < 32 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append]; simp [show 24 + i < 32 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
    rw [BitVec.getLsbD_append]; simp [show ¬(32 + i < 32) by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append]
    simp [show ¬(40 + i < 32) by omega, show 40 + i - 32 = 8 + i by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append]
    simp [show ¬(48 + i < 32) by omega, show 48 + i - 32 = 16 + i by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append]
    simp [show ¬(56 + i < 32) by omega, show 56 + i - 32 = 24 + i by omega]

private theorem ptsTo_12_of_bvInsert_u32 (a : BitVec 64) (r0 r1 r2 : BitVec 32) :
    ptsTo a .full (AsmCore.leBytes64 (bvInsertBits 32 32 (BitVec.zeroExtend 64 r0) (BitVec.zeroExtend 64 r1))) ∗
    ptsTo (a + 8#64) .full (AsmCore.leBytes32 r2) ⊢
      ptsTo a .full (AsmCore.leBytes32 r0 ++ AsmCore.leBytes32 r1 ++ AsmCore.leBytes32 r2) := by
  rw [bvInsertBits_32_32_eq, leBytes64_append32]
  have happ := ptsTo_append (addr := a) (dq := .full)
    (bs1 := AsmCore.leBytes32 r0 ++ AsmCore.leBytes32 r1) (bs2 := AsmCore.leBytes32 r2) (by simp)
  simp only [List.length_append, ProofLib.Core.V5.leBytes32_len] at happ
  rw [show (BitVec.ofNat 64 (4 + 4) : BitVec 64) = 8#64 from rfl] at happ
  rw [happ]; exact Entails.refl _

private theorem val_decodeLE_w8 (b : BitVec 8) : Val.decodeLE .w8 [b] = .int .w8 b := rfl
private theorem val_decodeLE_w16 (v : BitVec 16) :
    Val.decodeLE .w16 (AsmCore.leBytes16 v) = .int .w16 v := by
  simp only [Val.decodeLE, word16OfBytesLE_leBytes16]
private theorem val_decodeLE_w32 (v : BitVec 32) :
    Val.decodeLE .w32 (AsmCore.leBytes32 v) = .int .w32 v := by
  simp only [Val.decodeLE, word32OfBytesLE_leBytes32]

private theorem bv32_planeBit (c : BitVec 32) (hlt : c.toNat < 0x20000) :
    c &&& 0x10000#32 = if c.toNat < 0x10000 then 0#32 else 0x10000#32 := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  by_cases h16 : i = 16
  · subst h16
    simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_and]
    split
    · rename_i hlt16
      have hc16 : c.toNat.testBit 16 = false := Nat.testBit_lt_two_pow (by omega)
      simp [hc16]
    · rename_i hge16
      have hc16 : c.toNat.testBit 16 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]; simp [show c.toNat / 2 ^ 16 % 2 = 1 by omega]
      simp [hc16]
  · simp only [BitVec.getElem_and]
    have hmask : (0x10000#32 : BitVec 32)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
      have : (65536 : Nat) = 1 <<< 16 := rfl
      rw [Nat.mod_eq_of_lt (by omega), this, Nat.testBit_shiftLeft]
      by_cases hge : 16 ≤ i
      · have hgt : i - 16 ≥ 1 := by omega
        simp [hge, Nat.testBit_lt_two_pow (show 1 < 2 ^ (i - 16) from
          Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) hgt))]
      · simp [hge]
    split <;> simp [hmask]

private theorem bv32_bfxil_plane (planeBit : BitVec 32) (v : BitVec 32)
    (hp : planeBit = 0#32 ∨ planeBit = 0x10000#32) :
    bvInsertBits 0 16 planeBit v = planeBit ||| BitVec.zeroExtend 32 (v.truncate 16) := by
  dsimp only [bvInsertBits]
  have hm : BitVec.ofNat 32 (2 ^ 16 - 1) = 0xffff#32 := by decide
  rw [hm, BitVec.shiftLeft_zero, BitVec.shiftLeft_zero]
  have hpand : planeBit &&& ~~~0xffff#32 = planeBit := by rcases hp with rfl | rfl <;> decide
  have hv : v &&& 0xffff#32 = BitVec.zeroExtend 32 (v.truncate 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    have hmask : (0xffff#32 : BitVec 32).toNat = 2 ^ 16 - 1 := by decide
    have hmod : v.toNat % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by omega)
    have hlt32 : v.toNat % 2 ^ 16 < 2 ^ 32 := Nat.lt_trans hmod (by decide)
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt32]
  rw [hpand, hv]

private theorem bv32_trunc16_add_zext16 (d : BitVec 16) (c : BitVec 32) :
    (BitVec.zeroExtend 32 d + c).truncate 16 = d + c.truncate 16 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  have hd : d.toNat < 2 ^ 16 := d.isLt
  rw [Nat.mod_eq_of_lt (by omega : d.toNat < 2 ^ 32)]
  omega

private theorem bv32_trunc16_append16 (hi lo : BitVec 16) : (hi ++ lo).truncate 16 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_setWidth, hi', decide_true, Bool.true_and]
  rw [BitVec.getLsbD_append]; simp [hi']

private theorem bv32_ushiftRight16_append16 (hi lo : BitVec 16) :
    (hi ++ lo) >>> 16 = BitVec.zeroExtend 32 hi := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_append, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by have := hi.isLt; omega : hi.toNat < 2 ^ 32)]
  have hor := Nat.shiftLeft_add_eq_or_of_lt lo.isLt hi.toNat
  rw [← hor, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega

private theorem bv64_lsr1_ofNat {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]

private theorem bv64_sub_ofNat_le {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  have h1 : 2 ^ 64 - b + a = 2 ^ 64 + (a - b) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_add_ofNat_lt {a b : Nat} (hab : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt hab]

private theorem bv64_mul_6_ofNat {n : Nat} (hn : 6 * n < 2 ^ 64) :
    BitVec.ofNat 64 n * 6#64 = BitVec.ofNat 64 (6 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 6 < 2 ^ 64),
    Nat.mul_comm, Nat.mod_eq_of_lt hn]

private theorem bv64_shl3_ofNat {n : Nat} (hn : 8 * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have h8 : 2 ^ 3 = 8 := rfl
  rw [h8, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mul_comm, Nat.mod_eq_of_lt hn]

private theorem bv32_lsr16_plane (c : BitVec 32) (hlt : c.toNat < 0x20000) :
    c >>> 16 = if c.toNat < 0x10000 then 0#32 else 1#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  split <;> simp only [BitVec.toNat_ofNat] <;> omega

private theorem trunc16_trunc32 (x : BitVec 64) :
    (x.truncate 32).truncate 16 = x.truncate 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

private theorem trunc32_zext64_16 (x : BitVec 16) :
    (BitVec.zeroExtend 64 x).truncate 32 = BitVec.zeroExtend 32 x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem bv32_zext16_trunc16 (x : BitVec 64) :
    (BitVec.zeroExtend 32 (x.truncate 16)).toNat = ((x.truncate 32).truncate 16).toNat := by
  rw [trunc16_trunc32, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans (x.truncate 16).isLt (by decide))]

private theorem bv32_zext16_toNat (x : BitVec 16) :
    (BitVec.zeroExtend 32 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem bv32_zext8_toNat (x : BitVec 8) :
    (BitVec.zeroExtend 32 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem bv32_range_end_toNat (s : BitVec 16) (l : BitVec 8) :
    ((BitVec.zeroExtend 32 s + BitVec.zeroExtend 32 l) &&& 0xffff#32).toNat =
      (s + BitVec.zeroExtend 16 l).toNat := by
  rw [BitVec.toNat_and, BitVec.toNat_add, bv32_zext16_toNat, bv32_zext8_toNat,
    BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans l.isLt (by decide))]
  have hm : (0xffff#32 : BitVec 32).toNat = 2 ^ 16 - 1 := by decide
  have hsum : s.toNat + l.toNat < 2 ^ 32 := by have := s.isLt; have := l.isLt; omega
  rw [hm, Nat.mod_eq_of_lt hsum, Nat.and_two_pow_sub_one_eq_mod]

private theorem bv32_range_parity_iff (s : BitVec 16) (m : BitVec 8) (c : BitVec 32) :
    (BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 s ^^^ c) &&& BitVec.zeroExtend 32 m) &&& 1#64 == 0#64) =
      decide (((s ^^^ c.truncate 16) &&& BitVec.zeroExtend 16 m).getLsbD 0 = false) := by
  have h1 : ∀ x : BitVec 64, (x &&& 1#64 == 0#64) = decide (x.getLsbD 0 = false) := by
    intro x
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro hx
      have h0 := congrArg (fun v => v.getLsbD 0) hx
      simpa [BitVec.getLsbD_and] using h0
    · intro h0
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi0 : i = 0
      · subst hi0; rw [BitVec.getLsbD_and, h0]; rfl
      · have h1i : (1#64 : BitVec 64).getLsbD i = false := by
          rw [BitVec.getLsbD]
          have hpow : 2 ≤ 2 ^ i := by
            have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 1 ≤ i by omega)
            simpa using this
          exact Nat.testBit_lt_two_pow (by rw [BitVec.toNat_ofNat]; omega)
        simp [BitVec.getLsbD_and, h1i]
  rw [h1]
  congr 1
  simp

/-! ## 3. Terminal & Inner Block Helpers (`18`, `19`, `17`, `16`, `15`, `7`, `4`, `12`) -/

/-- Block 18: write `0xffffffff` (`None`) at `[outPtr]` and return. -/
private theorem lookup_blk18_none (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr : BitVec 64)
    (c : BitVec 32) (plane0 plane1 : PlaneTable) (ab : AllocaId → BitVec 64)
    (hNone : lookupTables plane0 plane1 c = none) :
    ptsToUninit outPtr 12 ∗ CaseLutLoaded lutPtr r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1 ⊢
      (lookupBlkCtx onExit pl outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr c plane0 plane1 ab).wpBlk
        18 [.int .w64 outPtr] := by
  unfold lookupBlkCtx
  rw [ptsToUninit_split outPtr 4 8 (by decide)]
  prog_steps_block
  unfold lookupPost
  rw [hNone]; unfold lookupResultAt ptsToU32
  simp only [Option.elim]
  have henc : Val.encodeLE .w32 (.int .w32 0xffffffff#32) = AsmCore.leBytes32 0xffffffff#32 := rfl
  rw [henc]
  refine pure_sepConj_intro_left trivial ?_
  sep_perm

/-- Block 19: range hit — load `delta`, write `[mapped, 0, 0]` to `[outPtr..outPtr+12]`, return. -/
private theorem lookup_blk19_range_hit (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr c64 lutPtr r0Ptr s0Ptr r1Ptr s1Ptr rangesPtr : BitVec 64)
    (plane0 plane1 t : PlaneTable) (ab : AllocaId → BitVec 64)
    (idx : Nat) (hIdx : idx < t.ranges.length) (hLen60 : t.ranges.length < 2 ^ 60)
    (hLt : (c64.truncate 32).toNat < 0x20000)
    (hTable : lookupTables plane0 plane1 (c64.truncate 32) =
      some (t.ranges[idx].apply
        (if (c64.truncate 32).toNat < 0x10000 then 0#32 else 0x10000#32)
        ((c64.truncate 32).truncate 16))) :
    ptsToUninit outPtr 12 ∗
    ptsTo rangesPtr .discarded (encodeRanges t.ranges) ∗
    CaseLutLoaded lutPtr r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1 ⊢
      (lookupBlkCtx onExit pl outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr (c64.truncate 32)
        plane0 plane1 ab).wpBlk
        19 [.int .w64 outPtr, .int .w64 c64, .int .w64 (rangesPtr + BitVec.ofNat 64 (6 * idx))] := by
  unfold lookupBlkCtx
  rw [ptsToUninit_split outPtr 4 8 (by decide)]
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo rangesPtr .discarded (encodeRanges t.ranges) ∗ _) ?_
  refine wpOps_load_slice_erased (A := lookupArch pl onExit) (w := .w16) (off := 6 * idx + 4) ?_ ?_ ?_
  · simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
      Val.as64, BitVec.add_assoc]
    congr 1; exact bv64_add_ofNat_lt (by omega)
  · rw [encodeRanges_length]; simp [MemW.bytes]; omega
  rw [drop_take_eq_readSlice, readSlice_encodeRanges_delta t.ranges idx hIdx, val_decodeLE_w16]
  prog_steps_block
  unfold lookupPost
  rw [hTable]; unfold lookupResultAt RangeEntry.apply
  simp only [Option.elim]
  have hpb := bv32_planeBit (c64.truncate 32) hLt
  have hres :
      bvInsertBits 0 16 (c64.truncate 32 &&& 0x10000#32)
        (BitVec.zeroExtend 32 t.ranges[idx].delta + c64.truncate 32) =
      (if (c64.truncate 32).toNat < 0x10000 then 0#32 else 0x10000#32) |||
        BitVec.zeroExtend 32 (t.ranges[idx].delta + (c64.truncate 32).truncate 16) := by
    rw [bv32_bfxil_plane _ _ (by rw [hpb]; split <;> simp), hpb, bv32_trunc16_add_zext16]
  have hst : ptsTo outPtr .full
      (Val.encodeLE .w32 (.int .w32
        (bvInsertBits 0 16 (c64.truncate 32 &&& 0x10000#32)
          (BitVec.zeroExtend 32 t.ranges[idx].delta + c64.truncate 32)))) ∗
      ptsTo (outPtr + 4#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ⊢
      ptsTo outPtr .full
        (AsmCore.leBytes32
            ((if (c64.truncate 32).toNat < 0x10000 then 0#32 else 0x10000#32) |||
              BitVec.zeroExtend 32 (t.ranges[idx].delta + (c64.truncate 32).truncate 16)) ++
          AsmCore.leBytes32 0#32 ++ AsmCore.leBytes32 0#32) := by
    change ptsTo outPtr .full (AsmCore.leBytes32 _) ∗ ptsTo (outPtr + 4#64) .full (AsmCore.leBytes64 0#64) ⊢ _
    rw [hres]; exact ptsTo_12_of_u32_u64 outPtr _
  refine pure_sepConj_intro_left trivial ?_
  rw [← sepConj_assoc]
  exact sepConj_mono hst (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))

/-- Block 17: special hit — load `(m0, m1, m2)`, write `[m0', m1', m2']` to `[outPtr..outPtr+12]`, return. -/
private theorem lookup_blk17_special_hit (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr c64 lutPtr r0Ptr s0Ptr r1Ptr s1Ptr specialsPtr : BitVec 64)
    (plane0 plane1 t : PlaneTable) (ab : AllocaId → BitVec 64)
    (idx : Nat) (hIdx : idx < t.specials.length) (hLen60 : t.specials.length < 2 ^ 60)
    (hLt : (c64.truncate 32).toNat < 0x20000)
    (hTable : lookupTables plane0 plane1 (c64.truncate 32) =
      some (t.specials[idx].apply
        (if (c64.truncate 32).toNat < 0x10000 then 0#32 else 0x10000#32))) :
    ptsToUninit outPtr 12 ∗
    ptsTo specialsPtr .discarded (encodeSpecials t.specials) ∗
    CaseLutLoaded lutPtr r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1 ⊢
      (lookupBlkCtx onExit pl outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr (c64.truncate 32)
        plane0 plane1 ab).wpBlk
        17 [.int .w64 outPtr, .int .w64 c64, .int .w64 (specialsPtr + BitVec.ofNat 64 (8 * idx))] := by
  unfold lookupBlkCtx
  rw [ptsToUninit_split outPtr 8 4 (by decide)]
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo specialsPtr .discarded (encodeSpecials t.specials) ∗ _) ?_
  refine wpOps_load_slice_erased (A := lookupArch pl onExit) (w := .w32) (off := 8 * idx + 2) ?_ ?_ ?_
  · simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
      Val.as64, BitVec.add_assoc]
    congr 1; exact bv64_add_ofNat_lt (by omega)
  · rw [encodeSpecials_length]; simp [MemW.bytes]; omega
  rw [drop_take_eq_readSlice, readSlice_encodeSpecials_m01 t.specials idx hIdx, val_decodeLE_w32]
  prog_steps_block
  refine wpOps_load_slice_erased (A := lookupArch pl onExit) (w := .w16) (off := 8 * idx + 6) ?_ ?_ ?_
  · simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
      Val.as64, BitVec.add_assoc]
    congr 1; exact bv64_add_ofNat_lt (by omega)
  · rw [encodeSpecials_length]; simp [MemW.bytes]; omega
  rw [drop_take_eq_readSlice, readSlice_encodeSpecials_m2 t.specials idx hIdx, val_decodeLE_w16]
  prog_steps_block
  unfold lookupPost
  rw [hTable]; unfold lookupResultAt SpecialEntry.apply
  simp only [Option.elim]
  have hpb := bv32_planeBit (c64.truncate 32) hLt
  have hm0 :
      bvInsertBits 0 16 (c64.truncate 32 &&& 0x10000#32)
        (t.specials[idx].mapped1 ++ t.specials[idx].mapped0) =
      (if (c64.truncate 32).toNat < 0x10000 then 0#32 else 0x10000#32) |||
        BitVec.zeroExtend 32 t.specials[idx].mapped0 := by
    rw [bv32_bfxil_plane _ _ (by rw [hpb]; split <;> simp), hpb, bv32_trunc16_append16]
  have hm1 :
      (c64.truncate 32 &&& 0x10000#32) ||| ((t.specials[idx].mapped1 ++ t.specials[idx].mapped0) >>> 16) =
      (if (c64.truncate 32).toNat < 0x10000 then 0#32 else 0x10000#32) |||
        BitVec.zeroExtend 32 t.specials[idx].mapped1 := by
    rw [hpb, bv32_ushiftRight16_append16]
  have hm2 :
      (c64.truncate 32 &&& 0x10000#32) ||| BitVec.zeroExtend 32 t.specials[idx].mapped2 =
      (if (c64.truncate 32).toNat < 0x10000 then 0#32 else 0x10000#32) |||
        BitVec.zeroExtend 32 t.specials[idx].mapped2 := by
    rw [hpb]
  have hst :
      ptsTo outPtr .full
          (Val.encodeLE .w64 (.int .w64
            (bvInsertBits 32 32
              (BitVec.zeroExtend 64
                (bvInsertBits 0 16 (c64.truncate 32 &&& 0x10000#32)
                  (t.specials[idx].mapped1 ++ t.specials[idx].mapped0)))
              (BitVec.zeroExtend 64
                ((c64.truncate 32 &&& 0x10000#32) |||
                  ((t.specials[idx].mapped1 ++ t.specials[idx].mapped0) >>> 16)))))) ∗
      ptsTo (outPtr + 8#64) .full
          (Val.encodeLE .w32 (.int .w32
            ((c64.truncate 32 &&& 0x10000#32) ||| BitVec.zeroExtend 32 t.specials[idx].mapped2))) ⊢
      ptsTo outPtr .full
        (AsmCore.leBytes32
            ((if (c64.truncate 32).toNat < 0x10000 then 0#32 else 0x10000#32) |||
              BitVec.zeroExtend 32 t.specials[idx].mapped0) ++
          AsmCore.leBytes32
            ((if (c64.truncate 32).toNat < 0x10000 then 0#32 else 0x10000#32) |||
              BitVec.zeroExtend 32 t.specials[idx].mapped1) ++
          AsmCore.leBytes32
            ((if (c64.truncate 32).toNat < 0x10000 then 0#32 else 0x10000#32) |||
              BitVec.zeroExtend 32 t.specials[idx].mapped2)) := by
    change ptsTo outPtr .full (AsmCore.leBytes64 _) ∗ ptsTo (outPtr + 8#64) .full (AsmCore.leBytes32 _) ⊢ _
    rw [hm0, hm1, hm2]; exact ptsTo_12_of_bvInsert_u32 outPtr _ _ _
  refine pure_sepConj_intro_left trivial ?_
  rw [← sepConj_assoc]
  exact sepConj_mono hst (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))

/-- Block 16: check `specials[base].key == c16`, dispatching to Block 17 (hit) or Block 18 (miss). -/
private theorem lookup_blk16_special_check (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr c64 lutPtr r0Ptr s0Ptr r1Ptr s1Ptr specialsPtr : BitVec 64)
    (plane0 plane1 t : PlaneTable) (ab : AllocaId → BitVec 64)
    (hLt : (c64.truncate 32).toNat < 0x20000)
    (ht : t = if (c64.truncate 32).toNat < 0x10000 then plane0 else plane1)
    (hNoRange : t.ranges.find? (fun r => r.matches ((c64.truncate 32).truncate 16)) = none)
    (hWf : SpecialsWf t.specials) (hLen60 : t.specials.length < 2 ^ 60)
    (base : Nat) (hInv : BSearchInv t.specials (fun s => s.key.toNat) ((c64.truncate 32).truncate 16).toNat base 1) :
    ptsToUninit outPtr 12 ∗
    ptsTo specialsPtr .discarded (encodeSpecials t.specials) ∗
    CaseLutLoaded lutPtr r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1 ⊢
      (lookupBlkCtx onExit pl outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr (c64.truncate 32)
        plane0 plane1 ab).wpBlk
        16 [.int .w64 outPtr, .int .w64 c64, .int .w64 specialsPtr, .int .w64 (BitVec.ofNat 64 base)] := by
  have hBase : base < t.specials.length := by rcases hInv with ⟨_, h, _, _⟩; omega
  have hFind := specials_find?_of_bsearch hWf hInv
  have hLookupEq : lookupTables plane0 plane1 (c64.truncate 32) =
      lookupPlane (if (c64.truncate 32).toNat < 0x10000 then 0#32 else 0x10000#32)
        (c64.truncate 32) t := by
    rw [ht]; exact lookupTables_eq_plane plane0 plane1 hLt
  unfold lookupBlkCtx
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo specialsPtr .discarded (encodeSpecials t.specials) ∗ _) ?_
  refine wpOps_load_slice_erased (A := lookupArch pl onExit) (w := .w16) (off := 8 * base) ?_ ?_ ?_
  · simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]
    congr 1; exact bv64_shl3_ofNat (by omega)
  · rw [encodeSpecials_length]; simp [MemW.bytes]; omega
  rw [drop_take_eq_readSlice, readSlice_encodeSpecials_key t.specials base hBase, val_decodeLE_w16]
  prog_steps_block
  prog_branch
  · rename_i hNe
    have hKeyNe : (t.specials[base].key == (c64.truncate 32).truncate 16) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      rw [trunc16_trunc32] at heq
      have h0 : BitVec.zeroExtend 32 t.specials[base].key =
          BitVec.zeroExtend 32 (c64.truncate 16) := by rw [heq]
      simp [h0] at hNe
    have hNone : lookupTables plane0 plane1 (c64.truncate 32) = none := by
      rw [hLookupEq]; dsimp only [lookupPlane]; rw [hNoRange, hFind, hKeyNe]; rfl
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit outPtr 12 ∗ CaseLutLoaded lutPtr r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1) ∗
      ptsTo specialsPtr .discarded (encodeSpecials t.specials)) ?_
    refine Entails.trans (sepConj_elim_left _ _) ?_
    exact lookup_blk18_none onExit pl outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr
      (c64.truncate 32) plane0 plane1 ab hNone
  · rename_i hEq
    have hKeyEq : t.specials[base].key = (c64.truncate 32).truncate 16 := by
      have hz : BitVec.zeroExtend 32 t.specials[base].key =
          BitVec.zeroExtend 32 (c64.truncate 16) := by
        simpa [bne_iff_ne] using hEq
      apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat hz
      rw [bv32_zext16_toNat, bv32_zext16_trunc16] at this
      exact this
    have hSome : lookupTables plane0 plane1 (c64.truncate 32) =
        some (t.specials[base].apply
          (if (c64.truncate 32).toNat < 0x10000 then 0#32 else 0x10000#32)) := by
      rw [hLookupEq]; dsimp only [lookupPlane]; rw [hNoRange, hFind, hKeyEq]; simp
    have hAddr : specialsPtr + (BitVec.ofNat 64 base <<< 3) = specialsPtr + BitVec.ofNat 64 (8 * base) := by
      rw [bv64_shl3_ofNat (by omega)]
    rw [hAddr]
    refine Entails.trans (sepConj_elim_right _ _) ?_
    exact lookup_blk17_special_hit onExit pl outPtr c64 lutPtr r0Ptr s0Ptr r1Ptr s1Ptr specialsPtr
      plane0 plane1 t ab base hBase hLen60 hLt hSome

/-- Block 15: special-table binary search loop (`wpBlockTerm_loop_gen` on `size`). -/
private theorem lookup_blk15_special_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr c64 lutPtr r0Ptr s0Ptr r1Ptr s1Ptr specialsPtr : BitVec 64)
    (plane0 plane1 t : PlaneTable) (ab : AllocaId → BitVec 64)
    (hLt : (c64.truncate 32).toNat < 0x20000)
    (ht : t = if (c64.truncate 32).toNat < 0x10000 then plane0 else plane1)
    (hNoRange : t.ranges.find? (fun r => r.matches ((c64.truncate 32).truncate 16)) = none)
    (hWf : SpecialsWf t.specials) (hLen60 : t.specials.length < 2 ^ 60)
    (size base : Nat) (hGt : 1 < size)
    (hInv : BSearchInv t.specials (fun s => s.key.toNat) ((c64.truncate 32).truncate 16).toNat base size) :
    ptsToUninit outPtr 12 ∗
    ptsTo specialsPtr .discarded (encodeSpecials t.specials) ∗
    CaseLutLoaded lutPtr r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1 ⊢
      (lookupBlkCtx onExit pl outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr (c64.truncate 32)
        plane0 plane1 ab).wpBlk
        15 [.int .w64 outPtr, .int .w64 c64, .int .w64 specialsPtr,
            .int .w64 (BitVec.ofNat 64 base), .int .w64 (BitVec.ofNat 64 size)] := by
  let inv : Nat → List Val → SepProp := fun sz args =>
    ∃ₛ b : Nat,
      ⌜args = [.int .w64 outPtr, .int .w64 c64, .int .w64 specialsPtr,
          .int .w64 (BitVec.ofNat 64 b), .int .w64 (BitVec.ofNat 64 sz)] ∧
        1 < sz ∧
        BSearchInv t.specials (fun s => s.key.toNat) ((c64.truncate 32).truncate 16).toNat b sz⌝ ∗
      ptsToUninit outPtr 12 ∗
      ptsTo specialsPtr .discarded (encodeSpecials t.specials) ∗
      CaseLutLoaded lutPtr r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1
  have hLoop := wpBlockTerm_loop_gen (A := lookupArch pl onExit) (lm := .erased)
    (envCtx := lookupExt pl) (cfg := lookupCfg)
    (fn := conversionsLookup_l2) (ab := ab)
    (post := lookupPost outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr (c64.truncate 32) plane0 plane1)
    (tailPost := lookupPost outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr (c64.truncate 32) plane0 plane1)
    (onExit := fun o _ => onExit o) (loopBlk := 15) (inv := inv) (fun sz args ih => by
      dsimp only [inv]
      refine sepExists_elim fun b => ?_
      refine pure_sepConj_elim_left fun ⟨hArgs, hSzGt, hBInv⟩ => ?_
      subst hArgs
      have hBnd : b + sz ≤ t.specials.length := by rcases hBInv with ⟨_, h, _, _⟩; exact h
      have hMid : b + sz / 2 < t.specials.length := by omega
      prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢ ptsTo specialsPtr .discarded (encodeSpecials t.specials) ∗ _) ?_
      refine wpOps_load_slice_erased (A := lookupArch pl onExit) (w := .w16) (off := 8 * (b + sz / 2)) ?_ ?_ ?_
      · simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]
        rw [bv64_lsr1_ofNat (by omega), bv64_add_ofNat_lt (by omega),
          Nat.add_comm (sz / 2) b, bv64_shl3_ofNat (by omega)]
      · rw [encodeSpecials_length]; simp [MemW.bytes]; omega
      rw [drop_take_eq_readSlice, readSlice_encodeSpecials_key t.specials (b + sz / 2) hMid, val_decodeLE_w16]
      prog_steps_block
      have hStep := bsearch_inv_step (fun i j hi hj hij => hWf i j hi hj hij) hBInv hSzGt
      dsimp only at hStep
      have hSzSub : BitVec.ofNat 64 sz - (BitVec.ofNat 64 sz >>> 1) = BitVec.ofNat 64 (sz - sz / 2) := by
        rw [bv64_lsr1_ofNat (by omega), bv64_sub_ofNat_le (by omega) (by omega)]
      have hMidVal : (BitVec.ofNat 64 sz >>> 1) + BitVec.ofNat 64 b = BitVec.ofNat 64 (b + sz / 2) := by
        rw [bv64_lsr1_ofNat (by omega), bv64_add_ofNat_lt (by omega), Nat.add_comm]
      have hCondEq :
          (BitVec.zeroExtend 32 (c64.truncate 16)).ult
            (BitVec.zeroExtend 32 t.specials[b + sz / 2].key) =
          decide (((c64.truncate 32).truncate 16).toNat < t.specials[b + sz / 2].key.toNat) := by
        simp only [BitVec.ult, bv32_zext16_toNat]
        rw [trunc16_trunc32]
      have hBase' :
          (if (BitVec.zeroExtend 32 (c64.truncate 16)).ult
              (BitVec.zeroExtend 32 t.specials[b + sz / 2].key) = true
           then BitVec.ofNat 64 b
           else (BitVec.ofNat 64 sz >>> 1) + BitVec.ofNat 64 b) =
          BitVec.ofNat 64
            (if ((c64.truncate 32).truncate 16).toNat < t.specials[b + sz / 2].key.toNat
             then b else b + sz / 2) := by
        rw [hCondEq, hMidVal]
        by_cases hc : ((c64.truncate 32).truncate 16).toNat < t.specials[b + sz / 2].key.toNat
        · simp only [hc, decide_true, ↓reduceIte]
        · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hSzSub, hBase']
      refine Entails.trans (sepConj_elim_right _ _) ?_
      prog_branch
      · rename_i hCont
        have hGt' : 1 < sz - sz / 2 := by
          simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hCont
          rw [Nat.mod_eq_of_lt (by omega : sz - sz / 2 < 2 ^ 64)] at hCont
          omega
        refine Entails.trans ?_ (ih (sz - sz / 2) _ (by omega))
        dsimp only [inv]
        refine Entails.trans ?_ (sepExists_intro _
          (if ((c64.truncate 32).truncate 16).toNat < t.specials[b + sz / 2].key.toNat
           then b else b + sz / 2))
        exact pure_sepConj_intro_left ⟨rfl, hGt', hStep⟩ (by sep_perm)
      · rename_i hDone
        have hEq1 : sz - sz / 2 = 1 := by
          simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hDone
          rw [Nat.mod_eq_of_lt (by omega : sz - sz / 2 < 2 ^ 64)] at hDone
          omega
        rw [hEq1] at hStep
        refine Entails.trans (by sep_perm)
          (lookup_blk16_special_check onExit pl outPtr c64 lutPtr r0Ptr s0Ptr r1Ptr s1Ptr specialsPtr
            plane0 plane1 t ab hLt ht hNoRange hWf hLen60 _ hStep))
  refine Entails.trans ?_ (hLoop size _)
  dsimp only [inv]
  refine Entails.trans ?_ (sepExists_intro _ base)
  exact pure_sepConj_intro_left ⟨rfl, hGt, hInv⟩ (by sep_perm)

/-- Block 7: check `specials.len` and dispatch empty / singleton / binary-search special lookup. -/
private theorem lookup_blk7_specials (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr c64 lutPtr r0Ptr s0Ptr r1Ptr s1Ptr planePtr rangesPtr specialsPtr : BitVec 64)
    (plane0 plane1 t : PlaneTable) (ab : AllocaId → BitVec 64)
    (hLt : (c64.truncate 32).toNat < 0x20000)
    (ht : t = if (c64.truncate 32).toNat < 0x10000 then plane0 else plane1)
    (hNoRange : t.ranges.find? (fun r => r.matches ((c64.truncate 32).truncate 16)) = none)
    (hWf : SpecialsWf t.specials) (hLen60 : t.specials.length < 2 ^ 60) :
    ptsToUninit outPtr 12 ∗
    PlaneLutLoaded planePtr rangesPtr specialsPtr t ∗
    CaseLutLoaded lutPtr r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1 ⊢
      (lookupBlkCtx onExit pl outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr (c64.truncate 32)
        plane0 plane1 ab).wpBlk
        7 [.int .w64 outPtr, .int .w64 c64, .int .w64 planePtr] := by
  have hLookupEq : lookupTables plane0 plane1 (c64.truncate 32) =
      lookupPlane (if (c64.truncate 32).toNat < 0x10000 then 0#32 else 0x10000#32)
        (c64.truncate 32) t := by
    rw [ht]; exact lookupTables_eq_plane plane0 plane1 hLt
  unfold lookupBlkCtx PlaneLutLoaded
  prog_steps_block
  by_cases hZero : (BitVec.ofNat 64 t.specials.length == 0#64) = true
  · simp only [hZero, ↓reduceIte]
    have hLen0 : t.specials.length = 0 := by
      simp only [beq_iff_eq] at hZero
      have := congrArg BitVec.toNat hZero
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : t.specials.length < 2 ^ 64)] at this
      exact this
    have hNil : t.specials = [] := List.eq_nil_of_length_eq_zero hLen0
    have hNone : lookupTables plane0 plane1 (c64.truncate 32) = none := by
      rw [hLookupEq]; dsimp only [lookupPlane]; rw [hNoRange, hNil]; rfl
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit outPtr 12 ∗ CaseLutLoaded lutPtr r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1) ∗ _) ?_
    refine Entails.trans (sepConj_elim_left _ _) ?_
    exact lookup_blk18_none onExit pl outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr
      (c64.truncate 32) plane0 plane1 ab hNone
  · simp only [hZero, Bool.false_eq_true, ↓reduceIte]
    have hPos : 0 < t.specials.length := by
      by_cases h0 : t.specials.length = 0
      · simp [h0] at hZero
      · omega
    have hNotEmpty : t.specials.isEmpty = false := by
      cases hs : t.specials with
      | nil => simp [hs] at hPos
      | cons _ _ => rfl
    simp only [hNotEmpty, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    by_cases hNe1 : (BitVec.ofNat 64 t.specials.length != 1#64) = true
    · simp only [hNe1, ↓reduceIte]
      have hGt1 : 1 < t.specials.length := by
        by_cases h1 : t.specials.length = 1
        · simp [h1] at hNe1
        · omega
      prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit outPtr 12 ∗ ptsTo specialsPtr .discarded (encodeSpecials t.specials) ∗
          CaseLutLoaded lutPtr r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1) ∗ _) ?_
      refine Entails.trans (sepConj_elim_left _ _) ?_
      exact lookup_blk15_special_loop onExit pl outPtr c64 lutPtr r0Ptr s0Ptr r1Ptr s1Ptr specialsPtr
        plane0 plane1 t ab hLt ht hNoRange hWf hLen60 t.specials.length 0 hGt1
        (bsearch_inv_init hPos)
    · simp only [hNe1, Bool.false_eq_true, ↓reduceIte]
      have hLen1 : t.specials.length = 1 := by
        have h1 : BitVec.ofNat 64 t.specials.length = 1#64 := by simpa [bne_iff_ne] using hNe1
        have := congrArg BitVec.toNat h1
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : t.specials.length < 2 ^ 64)] at this
        exact this
      prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit outPtr 12 ∗ ptsTo specialsPtr .discarded (encodeSpecials t.specials) ∗
          CaseLutLoaded lutPtr r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1) ∗ _) ?_
      refine Entails.trans (sepConj_elim_left _ _) ?_
      exact lookup_blk16_special_check onExit pl outPtr c64 lutPtr r0Ptr s0Ptr r1Ptr s1Ptr specialsPtr
        plane0 plane1 t ab hLt ht hNoRange hWf hLen60 0
        (hLen1 ▸ bsearch_inv_init hPos)

/-- Block 4: check candidate `ranges[base]` (`start`, `end`, `parityMask`); hit → Block 19, miss → Block 7. -/
private theorem lookup_blk4_range_check (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr c64 lutPtr r0Ptr s0Ptr r1Ptr s1Ptr planePtr rangesPtr specialsPtr : BitVec 64)
    (plane0 plane1 t : PlaneTable) (ab : AllocaId → BitVec 64)
    (hLt : (c64.truncate 32).toNat < 0x20000)
    (ht : t = if (c64.truncate 32).toNat < 0x10000 then plane0 else plane1)
    (hWf : PlaneTableWf t) (hRLen60 : t.ranges.length < 2 ^ 60) (hSLen60 : t.specials.length < 2 ^ 60)
    (base : Nat)
    (hInv : BSearchInv t.ranges (fun r => r.start.toNat) ((c64.truncate 32).truncate 16).toNat base 1) :
    ptsToUninit outPtr 12 ∗
    PlaneLutLoaded planePtr rangesPtr specialsPtr t ∗
    ptsTo rangesPtr .discarded (encodeRanges t.ranges) ∗
    CaseLutLoaded lutPtr r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1 ⊢
      (lookupBlkCtx onExit pl outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr (c64.truncate 32)
        plane0 plane1 ab).wpBlk
        4 [.int .w64 outPtr, .int .w64 c64, .int .w64 planePtr,
           .int .w64 rangesPtr, .int .w64 (BitVec.ofNat 64 base)] := by
  have hBase : base < t.ranges.length := by rcases hInv with ⟨_, h, _, _⟩; omega
  have hFind := ranges_find?_of_bsearch hWf.1 hInv
  have hLookupEq : lookupTables plane0 plane1 (c64.truncate 32) =
      lookupPlane (if (c64.truncate 32).toNat < 0x10000 then 0#32 else 0x10000#32)
        (c64.truncate 32) t := by
    rw [ht]; exact lookupTables_eq_plane plane0 plane1 hLt
  have hGo7 : t.ranges[base].matches ((c64.truncate 32).truncate 16) = false →
      ptsToUninit outPtr 12 ∗ PlaneLutLoaded planePtr rangesPtr specialsPtr t ∗
      ptsTo rangesPtr .discarded (encodeRanges t.ranges) ∗
      CaseLutLoaded lutPtr r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1 ⊢
        (lookupBlkCtx onExit pl outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr (c64.truncate 32)
          plane0 plane1 ab).wpBlk 7 [.int .w64 outPtr, .int .w64 c64, .int .w64 planePtr] := fun hF => by
    have hNoR : t.ranges.find? (fun r => r.matches ((c64.truncate 32).truncate 16)) = none := by
      rw [hFind, hF]; rfl
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit outPtr 12 ∗ PlaneLutLoaded planePtr rangesPtr specialsPtr t ∗
        CaseLutLoaded lutPtr r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1) ∗
      ptsTo rangesPtr .discarded (encodeRanges t.ranges)) ?_
    refine Entails.trans (sepConj_elim_left _ _) ?_
    exact lookup_blk7_specials onExit pl outPtr c64 lutPtr r0Ptr s0Ptr r1Ptr s1Ptr planePtr
      rangesPtr specialsPtr plane0 plane1 t ab hLt ht hNoR hWf.2 hSLen60
  unfold lookupBlkCtx
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo rangesPtr .discarded (encodeRanges t.ranges) ∗ _) ?_
  refine wpOps_load_slice_erased (A := lookupArch pl onExit) (w := .w16) (off := 6 * base) ?_ ?_ ?_
  · simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]
    rw [bv64_mul_6_ofNat (by omega)]
  · rw [encodeRanges_length]; simp [MemW.bytes]; omega
  rw [drop_take_eq_readSlice, readSlice_encodeRanges_start t.ranges base hBase, val_decodeLE_w16]
  prog_steps_block
  prog_branch
  · rename_i hHi
    have hNotLe : ¬(t.ranges[base].start.toNat ≤ ((c64.truncate 32).truncate 16).toNat) := by
      simp only [BitVec.ult, decide_eq_true_eq, bv32_zext16_toNat] at hHi
      rw [trunc16_trunc32]
      omega
    have hF : t.ranges[base].matches ((c64.truncate 32).truncate 16) = false := by
      unfold RangeEntry.matches; simp only [hNotLe, decide_false, Bool.false_and]
    exact Entails.trans (sepConj_elim_right _ _) (hGo7 hF)
  · rename_i hStartLe
    have hLe1 : t.ranges[base].start.toNat ≤ ((c64.truncate 32).truncate 16).toNat := by
      simp only [BitVec.ult, decide_eq_true_eq, bv32_zext16_toNat] at hStartLe
      rw [trunc16_trunc32]
      omega
    -- Block 5: load len
    prog_steps_block
    refine wpOps_load_slice_erased (A := lookupArch pl onExit) (w := .w8) (off := 6 * base + 2) ?_ ?_ ?_
    · simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]
      rw [bv64_mul_6_ofNat (by omega), BitVec.add_assoc, bv64_add_ofNat_lt (by omega)]
    · rw [encodeRanges_length]; simp [MemW.bytes]; omega
    rw [drop_take_eq_readSlice, readSlice_encodeRanges_len t.ranges base hBase, val_decodeLE_w8]
    prog_steps_block
    prog_branch
    · rename_i hLo
      have hNotLe2 : ¬(((c64.truncate 32).truncate 16).toNat ≤
          (t.ranges[base].start + BitVec.zeroExtend 16 t.ranges[base].len).toNat) := by
        simp only [BitVec.ult, decide_eq_true_eq, trunc32_zext64_16, bv32_zext16_trunc16,
          bv32_range_end_toNat] at hLo
        omega
      have hF : t.ranges[base].matches ((c64.truncate 32).truncate 16) = false := by
        unfold RangeEntry.matches; simp only [hNotLe2, decide_false, Bool.and_false, Bool.false_and]
      exact Entails.trans (sepConj_elim_right _ _) (hGo7 hF)
    · rename_i hEndGe
      have hLe2 : ((c64.truncate 32).truncate 16).toNat ≤
          (t.ranges[base].start + BitVec.zeroExtend 16 t.ranges[base].len).toNat := by
        simp only [BitVec.ult, decide_eq_true_eq, trunc32_zext64_16, bv32_zext16_trunc16,
          bv32_range_end_toNat] at hEndGe
        omega
      -- Block 6: load parityMask
      prog_steps_block
      refine wpOps_load_slice_erased (A := lookupArch pl onExit) (w := .w8) (off := 6 * base + 3) ?_ ?_ ?_
      · simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]
        rw [bv64_mul_6_ofNat (by omega), BitVec.add_assoc, bv64_add_ofNat_lt (by omega)]
      · rw [encodeRanges_length]; simp [MemW.bytes]; omega
      rw [drop_take_eq_readSlice, readSlice_encodeRanges_parityMask t.ranges base hBase, val_decodeLE_w8]
      prog_steps_block
      prog_branch
      · rename_i hParOk
        rw [trunc32_zext64_16, bv32_range_parity_iff, decide_eq_true_eq] at hParOk
        have hM : t.ranges[base].matches ((c64.truncate 32).truncate 16) = true := by
          unfold RangeEntry.matches
          simp only [hLe1, hLe2, hParOk, decide_true, Bool.and_self]
        have hSome : lookupTables plane0 plane1 (c64.truncate 32) =
            some (t.ranges[base].apply
              (if (c64.truncate 32).toNat < 0x10000 then 0#32 else 0x10000#32)
              ((c64.truncate 32).truncate 16)) := by
          rw [hLookupEq]; dsimp only [lookupPlane]; rw [hFind, hM]; rfl
        have hAddr : rangesPtr + BitVec.ofNat 64 base * 6#64 =
            rangesPtr + BitVec.ofNat 64 (6 * base) := by
          rw [bv64_mul_6_ofNat (by omega)]
        rw [hAddr]
        refine Entails.trans (sepConj_elim_right _ _) ?_
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToUninit outPtr 12 ∗ ptsTo rangesPtr .discarded (encodeRanges t.ranges) ∗
            CaseLutLoaded lutPtr r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1) ∗
          PlaneLutLoaded planePtr rangesPtr specialsPtr t) ?_
        refine Entails.trans (sepConj_elim_left _ _) ?_
        exact lookup_blk19_range_hit onExit pl outPtr c64 lutPtr r0Ptr s0Ptr r1Ptr s1Ptr rangesPtr
          plane0 plane1 t ab base hBase hRLen60 hLt hSome
      · rename_i hParFail
        rw [trunc32_zext64_16, bv32_range_parity_iff] at hParFail
        have hParFalse : decide (((t.ranges[base].start ^^^ (c64.truncate 32).truncate 16) &&&
            BitVec.zeroExtend 16 t.ranges[base].parityMask).getLsbD 0 = false) = false :=
          Bool.eq_false_iff.mpr hParFail
        have hF : t.ranges[base].matches ((c64.truncate 32).truncate 16) = false := by
          unfold RangeEntry.matches; simp only [hParFalse, Bool.and_false]
        exact Entails.trans (sepConj_elim_right _ _) (hGo7 hF)

/-- Block 11: shared range-search decrement & termination check (`size - half ≤ 1` → Block 4, else Block 12). -/
private theorem lookup_blk11_step (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr c64 lutPtr r0Ptr s0Ptr r1Ptr s1Ptr planePtr rangesPtr specialsPtr : BitVec 64)
    (plane0 plane1 t : PlaneTable) (ab : AllocaId → BitVec 64)
    (hLt : (c64.truncate 32).toNat < 0x20000)
    (ht : t = if (c64.truncate 32).toNat < 0x10000 then plane0 else plane1)
    (hWf : PlaneTableWf t) (hRLen60 : t.ranges.length < 2 ^ 60) (hSLen60 : t.specials.length < 2 ^ 60)
    (sz b' : Nat) (hSzGt : 1 < sz) (hSzLt : sz ≤ t.ranges.length)
    (hStep : BSearchInv t.ranges (fun r => r.start.toNat) ((c64.truncate 32).truncate 16).toNat b' (sz - sz / 2))
    (hCont12 : 1 < sz - sz / 2 →
      ptsToUninit outPtr 12 ∗ PlaneLutLoaded planePtr rangesPtr specialsPtr t ∗
      ptsTo rangesPtr .discarded (encodeRanges t.ranges) ∗
      CaseLutLoaded lutPtr r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1 ⊢
        (lookupBlkCtx onExit pl outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr (c64.truncate 32)
          plane0 plane1 ab).wpBlk
          12 [.int .w64 outPtr, .int .w64 c64, .int .w64 planePtr,
              .int .w64 (BitVec.ofNat 64 (sz - sz / 2)), .int .w64 rangesPtr,
              .int .w64 (BitVec.ofNat 64 b'), .int .w64 6#64]) :
    ptsToUninit outPtr 12 ∗
    PlaneLutLoaded planePtr rangesPtr specialsPtr t ∗
    ptsTo rangesPtr .discarded (encodeRanges t.ranges) ∗
    CaseLutLoaded lutPtr r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1 ⊢
      (lookupBlkCtx onExit pl outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr (c64.truncate 32)
        plane0 plane1 ab).wpBlk
        11 [.int .w64 outPtr, .int .w64 c64, .int .w64 planePtr,
            .int .w64 (BitVec.ofNat 64 sz), .int .w64 rangesPtr,
            .int .w64 (BitVec.ofNat 64 b'), .int .w64 6#64, .int .w64 (BitVec.ofNat 64 (sz / 2))] := by
  unfold lookupBlkCtx
  prog_steps_block
  rw [bv64_sub_ofNat_le (by omega) (by omega)]
  prog_branch
  · rename_i hDone
    have hEq1 : sz - sz / 2 = 1 := by
      simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat] at hDone
      rw [Nat.mod_eq_of_lt (by omega : sz - sz / 2 < 2 ^ 64)] at hDone
      omega
    rw [hEq1] at hStep
    exact lookup_blk4_range_check onExit pl outPtr c64 lutPtr r0Ptr s0Ptr r1Ptr s1Ptr planePtr
      rangesPtr specialsPtr plane0 plane1 t ab hLt ht hWf hRLen60 hSLen60 b' hStep
  · rename_i hCont
    have hGt' : 1 < sz - sz / 2 := by
      simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat] at hCont
      rw [Nat.mod_eq_of_lt (by omega : sz - sz / 2 < 2 ^ 64)] at hCont
      omega
    exact hCont12 hGt'

/-- Block 13: advance `base` to `mid = base + sz / 2` and jump to block 11. -/
private theorem lookup_blk13_step (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr c64 lutPtr r0Ptr s0Ptr r1Ptr s1Ptr planePtr rangesPtr specialsPtr : BitVec 64)
    (plane0 plane1 t : PlaneTable) (ab : AllocaId → BitVec 64)
    (hLt : (c64.truncate 32).toNat < 0x20000)
    (ht : t = if (c64.truncate 32).toNat < 0x10000 then plane0 else plane1)
    (hWf : PlaneTableWf t) (hRLen60 : t.ranges.length < 2 ^ 60) (hSLen60 : t.specials.length < 2 ^ 60)
    (sz b : Nat) (hSzGt : 1 < sz) (hBnd : b + sz ≤ t.ranges.length)
    (hStep : BSearchInv t.ranges (fun r => r.start.toNat) ((c64.truncate 32).truncate 16).toNat (b + sz / 2) (sz - sz / 2))
    (hCont12 : 1 < sz - sz / 2 →
      ptsToUninit outPtr 12 ∗ PlaneLutLoaded planePtr rangesPtr specialsPtr t ∗
      ptsTo rangesPtr .discarded (encodeRanges t.ranges) ∗
      CaseLutLoaded lutPtr r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1 ⊢
        (lookupBlkCtx onExit pl outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr (c64.truncate 32)
          plane0 plane1 ab).wpBlk
          12 [.int .w64 outPtr, .int .w64 c64, .int .w64 planePtr,
              .int .w64 (BitVec.ofNat 64 (sz - sz / 2)), .int .w64 rangesPtr,
              .int .w64 (BitVec.ofNat 64 (b + sz / 2)), .int .w64 6#64]) :
    ptsToUninit outPtr 12 ∗
    PlaneLutLoaded planePtr rangesPtr specialsPtr t ∗
    ptsTo rangesPtr .discarded (encodeRanges t.ranges) ∗
    CaseLutLoaded lutPtr r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1 ⊢
      (lookupBlkCtx onExit pl outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr (c64.truncate 32)
        plane0 plane1 ab).wpBlk
        13 [.int .w64 outPtr, .int .w64 c64, .int .w64 planePtr,
            .int .w64 (BitVec.ofNat 64 sz), .int .w64 rangesPtr,
            .int .w64 6#64, .int .w64 (BitVec.ofNat 64 (sz / 2)),
            .int .w64 (BitVec.ofNat 64 (b + sz / 2))] := by
  unfold lookupBlkCtx
  prog_steps_block
  exact lookup_blk11_step onExit pl outPtr c64 lutPtr r0Ptr s0Ptr r1Ptr s1Ptr planePtr
    rangesPtr specialsPtr plane0 plane1 t ab hLt ht hWf hRLen60 hSLen60 sz (b + sz / 2)
    hSzGt (by omega) hStep hCont12

/-- Block 12: range-table binary search loop (`wpBlockTerm_loop_gen` on `size`). -/
private theorem lookup_blk12_range_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr c64 lutPtr r0Ptr s0Ptr r1Ptr s1Ptr planePtr rangesPtr specialsPtr : BitVec 64)
    (plane0 plane1 t : PlaneTable) (ab : AllocaId → BitVec 64)
    (hLt : (c64.truncate 32).toNat < 0x20000)
    (ht : t = if (c64.truncate 32).toNat < 0x10000 then plane0 else plane1)
    (hWf : PlaneTableWf t) (hRLen60 : t.ranges.length < 2 ^ 60) (hSLen60 : t.specials.length < 2 ^ 60)
    (size base : Nat) (hGt : 1 < size)
    (hInv : BSearchInv t.ranges (fun r => r.start.toNat) ((c64.truncate 32).truncate 16).toNat base size) :
    ptsToUninit outPtr 12 ∗
    PlaneLutLoaded planePtr rangesPtr specialsPtr t ∗
    ptsTo rangesPtr .discarded (encodeRanges t.ranges) ∗
    CaseLutLoaded lutPtr r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1 ⊢
      (lookupBlkCtx onExit pl outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr (c64.truncate 32)
        plane0 plane1 ab).wpBlk
        12 [.int .w64 outPtr, .int .w64 c64, .int .w64 planePtr,
            .int .w64 (BitVec.ofNat 64 size), .int .w64 rangesPtr,
            .int .w64 (BitVec.ofNat 64 base), .int .w64 6#64] := by
  have hMono : ∀ i j (hi : i < t.ranges.length) (hj : j < t.ranges.length),
      i < j → t.ranges[i].start.toNat < t.ranges[j].start.toNat := fun i j hi hj hij => by
    have := hWf.1.2 i j hi hj hij; omega
  let inv : Nat → List Val → SepProp := fun sz args =>
    ∃ₛ b : Nat,
      ⌜args = [.int .w64 outPtr, .int .w64 c64, .int .w64 planePtr,
          .int .w64 (BitVec.ofNat 64 sz), .int .w64 rangesPtr,
          .int .w64 (BitVec.ofNat 64 b), .int .w64 6#64] ∧
        1 < sz ∧
        BSearchInv t.ranges (fun r => r.start.toNat) ((c64.truncate 32).truncate 16).toNat b sz⌝ ∗
      ptsToUninit outPtr 12 ∗
      PlaneLutLoaded planePtr rangesPtr specialsPtr t ∗
      ptsTo rangesPtr .discarded (encodeRanges t.ranges) ∗
      CaseLutLoaded lutPtr r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1
  have hLoop := wpBlockTerm_loop_gen (A := lookupArch pl onExit) (lm := .erased)
    (envCtx := lookupExt pl) (cfg := lookupCfg)
    (fn := conversionsLookup_l2) (ab := ab)
    (post := lookupPost outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr (c64.truncate 32) plane0 plane1)
    (tailPost := lookupPost outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr (c64.truncate 32) plane0 plane1)
    (onExit := fun o _ => onExit o) (loopBlk := 12) (inv := inv) (fun sz args ih => by
      dsimp only [inv]
      refine sepExists_elim fun b => ?_
      refine pure_sepConj_elim_left fun ⟨hArgs, hSzGt, hBInv⟩ => ?_
      subst hArgs
      have hBnd : b + sz ≤ t.ranges.length := by rcases hBInv with ⟨_, h, _, _⟩; exact h
      have hMid : b + sz / 2 < t.ranges.length := by omega
      prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢ ptsTo rangesPtr .discarded (encodeRanges t.ranges) ∗ _) ?_
      refine wpOps_load_slice_erased (A := lookupArch pl onExit) (w := .w16) (off := 6 * (b + sz / 2)) ?_ ?_ ?_
      · simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]
        rw [bv64_lsr1_ofNat (by omega), bv64_add_ofNat_lt (by omega),
          Nat.add_comm (sz / 2) b, bv64_mul_6_ofNat (by omega)]
      · rw [encodeRanges_length]; simp [MemW.bytes]; omega
      rw [drop_take_eq_readSlice, readSlice_encodeRanges_start t.ranges (b + sz / 2) hMid, val_decodeLE_w16]
      prog_steps_block
      have hStep := bsearch_inv_step hMono hBInv hSzGt
      dsimp only at hStep
      have hHalf : BitVec.ofNat 64 sz >>> 1 = BitVec.ofNat 64 (sz / 2) := bv64_lsr1_ofNat (by omega)
      have hMidVal : (BitVec.ofNat 64 sz >>> 1) + BitVec.ofNat 64 b = BitVec.ofNat 64 (b + sz / 2) := by
        rw [hHalf, bv64_add_ofNat_lt (by omega), Nat.add_comm]
      refine Entails.trans (sepConj_elim_right _ _) ?_
      by_cases hHi : (BitVec.zeroExtend 32 (c64.truncate 16)).ult
          (BitVec.zeroExtend 32 t.ranges[b + sz / 2].start) = true
      · simp only [hHi, ↓reduceIte]
        have hLtMid : ((c64.truncate 32).truncate 16).toNat < t.ranges[b + sz / 2].start.toNat := by
          simp only [BitVec.ult, decide_eq_true_eq, bv32_zext16_toNat] at hHi
          rw [trunc16_trunc32]; exact hHi
        simp only [hLtMid, ↓reduceIte] at hStep
        rw [hHalf]
        refine lookup_blk11_step onExit pl outPtr c64 lutPtr r0Ptr s0Ptr r1Ptr s1Ptr planePtr
          rangesPtr specialsPtr plane0 plane1 t ab hLt ht hWf hRLen60 hSLen60 sz b hSzGt (by omega) hStep
          (fun hGt' => by
            refine Entails.trans ?_ (ih (sz - sz / 2) _ (by omega))
            dsimp only [inv]
            refine Entails.trans ?_ (sepExists_intro _ b)
            exact pure_sepConj_intro_left ⟨rfl, hGt', hStep⟩ (by sep_perm))
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hHi)]
        have hNotLt : ¬(((c64.truncate 32).truncate 16).toNat < t.ranges[b + sz / 2].start.toNat) := by
          simp only [BitVec.ult, decide_eq_true_eq, bv32_zext16_toNat] at hHi
          rw [trunc16_trunc32]; exact hHi
        simp only [hNotLt, ↓reduceIte] at hStep
        rw [hMidVal, hHalf]
        refine lookup_blk13_step onExit pl outPtr c64 lutPtr r0Ptr s0Ptr r1Ptr s1Ptr planePtr
          rangesPtr specialsPtr plane0 plane1 t ab hLt ht hWf hRLen60 hSLen60 sz b
          hSzGt hBnd hStep
          (fun hGt' => by
            refine Entails.trans ?_ (ih (sz - sz / 2) _ (by omega))
            dsimp only [inv]
            refine Entails.trans ?_ (sepExists_intro _ (b + sz / 2))
            exact pure_sepConj_intro_left ⟨rfl, hGt', hStep⟩ (by sep_perm)))
  refine Entails.trans ?_ (hLoop size _)
  dsimp only [inv]
  refine Entails.trans ?_ (sepExists_intro _ base)
  exact pure_sepConj_intro_left ⟨rfl, hGt, hInv⟩ (by sep_perm)

/-! ## 4. Main `MidProg` WP Proof & Public Exports -/

private theorem lookup_plane_dispatch (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr c64 lutPtr r0Ptr s0Ptr r1Ptr s1Ptr planePtr rangesPtr specialsPtr : BitVec 64)
    (plane0 plane1 t : PlaneTable) (ab : AllocaId → BitVec 64)
    (hLt : (c64.truncate 32).toNat < 0x20000)
    (ht : t = if (c64.truncate 32).toNat < 0x10000 then plane0 else plane1)
    (hPlanePtr : planePtr = lutPtr + (BitVec.zeroExtend 64 ((c64.truncate 32) >>> 16) <<< 5))
    (hWf : PlaneTableWf t) (hRLen60 : t.ranges.length < 2 ^ 60) (hSLen60 : t.specials.length < 2 ^ 60) :
    ptsToUninit outPtr 12 ∗
    PlaneLutLoaded planePtr rangesPtr specialsPtr t ∗
    CaseLutLoaded lutPtr r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1 ⊢
      (lookupBlkCtx onExit pl outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr (c64.truncate 32)
        plane0 plane1 ab).wpBlk
        1 [.int .w64 outPtr, .int .w64 c64, .int .w64 lutPtr] := by
  have hUnf : PlaneLutLoaded planePtr rangesPtr specialsPtr t ⊢
      (ptsToU64 planePtr .discarded rangesPtr ∗
       ptsToU64 (planePtr + 8#64) .discarded (BitVec.ofNat 64 t.ranges.length) ∗
       (if t.ranges.isEmpty then emp else ptsTo rangesPtr .discarded (encodeRanges t.ranges))) ∗
      PlaneLutLoaded planePtr rangesPtr specialsPtr t := by
    refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono ?_ (Entails.refl _))
    unfold PlaneLutLoaded
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 planePtr .discarded rangesPtr ∗
       ptsToU64 (planePtr + 8#64) .discarded (BitVec.ofNat 64 t.ranges.length) ∗
       (if t.ranges.isEmpty then emp else ptsTo rangesPtr .discarded (encodeRanges t.ranges))) ∗ _)
      (sepConj_elim_left _ _)
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono hUnf (Entails.refl _))) ?_
  unfold lookupBlkCtx
  prog_steps_block
  rw [← hPlanePtr]
  by_cases hZero : (BitVec.ofNat 64 t.ranges.length == 0#64) = true
  · simp only [hZero, ↓reduceIte]
    have hLen0 : t.ranges.length = 0 := by
      simp only [beq_iff_eq] at hZero
      have := congrArg BitVec.toNat hZero
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : t.ranges.length < 2 ^ 64)] at this
      exact this
    have hNil : t.ranges = [] := List.eq_nil_of_length_eq_zero hLen0
    have hNoR : t.ranges.find? (fun r => r.matches ((c64.truncate 32).truncate 16)) = none := by
      rw [hNil]; rfl
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit outPtr 12 ∗ PlaneLutLoaded planePtr rangesPtr specialsPtr t ∗
        CaseLutLoaded lutPtr r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1) ∗ _) ?_
    refine Entails.trans (sepConj_elim_left _ _) ?_
    exact lookup_blk7_specials onExit pl outPtr c64 lutPtr r0Ptr s0Ptr r1Ptr s1Ptr planePtr
      rangesPtr specialsPtr plane0 plane1 t ab hLt ht hNoR hWf.2 hSLen60
  · simp only [hZero, Bool.false_eq_true, ↓reduceIte]
    have hPos : 0 < t.ranges.length := by
      by_cases h0 : t.ranges.length = 0
      · simp [h0] at hZero
      · omega
    have hNotEmpty : t.ranges.isEmpty = false := by
      cases hr : t.ranges with
      | nil => simp [hr] at hPos
      | cons _ _ => rfl
    simp only [hNotEmpty, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    by_cases hNe1 : (BitVec.ofNat 64 t.ranges.length != 1#64) = true
    · simp only [hNe1, ↓reduceIte]
      have hGt1 : 1 < t.ranges.length := by
        by_cases h1 : t.ranges.length = 1
        · simp [h1] at hNe1
        · omega
      prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit outPtr 12 ∗ PlaneLutLoaded planePtr rangesPtr specialsPtr t ∗
          ptsTo rangesPtr .discarded (encodeRanges t.ranges) ∗
          CaseLutLoaded lutPtr r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1) ∗ _) ?_
      refine Entails.trans (sepConj_elim_left _ _) ?_
      exact lookup_blk12_range_loop onExit pl outPtr c64 lutPtr r0Ptr s0Ptr r1Ptr s1Ptr planePtr
        rangesPtr specialsPtr plane0 plane1 t ab hLt ht hWf hRLen60 hSLen60
        t.ranges.length 0 hGt1 (bsearch_inv_init hPos)
    · simp only [hNe1, Bool.false_eq_true, ↓reduceIte]
      have hLen1 : t.ranges.length = 1 := by
        have h1 : BitVec.ofNat 64 t.ranges.length = 1#64 := by simpa [bne_iff_ne] using hNe1
        have := congrArg BitVec.toNat h1
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : t.ranges.length < 2 ^ 64)] at this
        exact this
      prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit outPtr 12 ∗ PlaneLutLoaded planePtr rangesPtr specialsPtr t ∗
          ptsTo rangesPtr .discarded (encodeRanges t.ranges) ∗
          CaseLutLoaded lutPtr r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1) ∗ _) ?_
      refine Entails.trans (sepConj_elim_left _ _) ?_
      exact lookup_blk4_range_check onExit pl outPtr c64 lutPtr r0Ptr s0Ptr r1Ptr s1Ptr planePtr
        rangesPtr specialsPtr plane0 plane1 t ab hLt ht hWf hRLen60 hSLen60 0
        (hLen1 ▸ bsearch_inv_init hPos)

private theorem lookup_wp (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr : BitVec 64)
    (c : BitVec 32) (plane0 plane1 : PlaneTable) (args : List Val) :
    (V4CallSpec.ofCallSpecExact 0 3 0
      (conversionsLookupCallSpec outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr c plane0 plane1)).pre args ⊢
      wpProgCall arm64V4Arch .erased lookupProg (lookupExt pl) lookupCfg
        (fun o _ => onExit o) 0 0 args
        ((V4CallSpec.ofCallSpecExact 0 3 0
          (conversionsLookupCallSpec outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr c plane0 plane1)).post args) := by
  prog_inline
  intro ab _
  dsimp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, conversionsLookupCallSpec,
    CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD]
  cases args with
  | nil => exact AtomSep.pure_elim (fun h => by simp at h)
  | cons v0 r0 =>
    cases v0 with
    | int w0 a0 =>
      cases w0 <;> try exact AtomSep.pure_elim (fun h => by simp at h)
      cases r0 with
      | nil => exact AtomSep.pure_elim (fun h => by simp at h)
      | cons v1 r1 =>
        cases v1 with
        | int w1 a1 =>
          cases w1 <;> try exact AtomSep.pure_elim (fun h => by simp at h)
          cases r1 with
          | nil => exact AtomSep.pure_elim (fun h => by simp at h)
          | cons v2 r2 =>
            cases v2 with
            | int w2 a2 =>
              cases w2 <;> try exact AtomSep.pure_elim (fun h => by simp at h)
              cases r2 with
              | cons _ _ => exact AtomSep.pure_elim (fun h => by simp at h)
              | nil =>
                dsimp only [Bridges.matchGprList, List.map, CallSpec.listGetD, AbiVal.as64]
                refine pure_sepConj_elim_left fun ⟨ha0, hc, ha2, hWf0, hWf1, hR0, hS0, hR1, hS1⟩ => ?_
                subst ha0; subst hc; subst ha2
                have hGoal : ptsToUninit a0 12 ∗ CaseLutLoaded a2 r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1 ⊢
                    (lookupBlkCtx onExit pl a0 a2 r0Ptr s0Ptr r1Ptr s1Ptr (a1.truncate 32)
                      plane0 plane1 ab).wpFn [.int .w64 a0, .int .w64 a1, .int .w64 a2] := by
                  unfold lookupBlkCtx
                  prog_steps_block
                  prog_branch
                  · rename_i hGe
                    have hGeNat : 0x20000 ≤ (a1.truncate 32).toNat := by
                      simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat] at hGe; exact hGe
                    have hNone : lookupTables plane0 plane1 (a1.truncate 32) = none := by
                      unfold lookupTables
                      simp only [show ¬((a1.truncate 32).toNat < 0x10000) by omega,
                        show ¬((a1.truncate 32).toNat < 0x20000) by omega,
                        decide_false, Bool.false_eq_true, ↓reduceIte]
                    exact lookup_blk18_none onExit pl a0 a2 r0Ptr s0Ptr r1Ptr s1Ptr
                      (a1.truncate 32) plane0 plane1 ab hNone
                  · rename_i hLt
                    have hLtNat : (a1.truncate 32).toNat < 0x20000 := by
                      simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat] at hLt; omega
                    by_cases h16 : (a1.truncate 32).toNat < 0x10000
                    · have hP0 : a2 = a2 + (BitVec.zeroExtend 64 ((a1.truncate 32) >>> 16) <<< 5) := by
                        rw [bv32_lsr16_plane _ hLtNat]; simp only [h16, ↓reduceIte]
                        show a2 = a2 + 0#64; simp only [BitVec.add_zero]
                      refine Entails.trans ?_ (lookup_plane_dispatch onExit pl a0 a1 a2 r0Ptr s0Ptr
                        r1Ptr s1Ptr a2 r0Ptr s0Ptr plane0 plane1 plane0 ab hLtNat
                        (by simp only [h16, ↓reduceIte]) hP0 hWf0 hR0 hS0)
                      have hDup : CaseLutLoaded a2 r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1 ⊢
                          PlaneLutLoaded a2 r0Ptr s0Ptr plane0 ∗
                          CaseLutLoaded a2 r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1 := by
                        refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono ?_ (Entails.refl _))
                        unfold CaseLutLoaded; exact sepConj_elim_left _ _
                      refine Entails.trans (sepConj_mono (Entails.refl _) hDup) (by sep_perm)
                    · have hP1 : a2 + 32#64 = a2 + (BitVec.zeroExtend 64 ((a1.truncate 32) >>> 16) <<< 5) := by
                        rw [bv32_lsr16_plane _ hLtNat]; simp only [h16, ↓reduceIte]
                        rfl
                      refine Entails.trans ?_ (lookup_plane_dispatch onExit pl a0 a1 a2 r0Ptr s0Ptr
                        r1Ptr s1Ptr (a2 + 32#64) r1Ptr s1Ptr plane0 plane1 plane1 ab hLtNat
                        (by simp only [h16, ↓reduceIte]) hP1 hWf1 hR1 hS1)
                      have hDup : CaseLutLoaded a2 r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1 ⊢
                          PlaneLutLoaded (a2 + 32#64) r1Ptr s1Ptr plane1 ∗
                          CaseLutLoaded a2 r0Ptr s0Ptr r1Ptr s1Ptr plane0 plane1 := by
                        refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono ?_ (Entails.refl _))
                        unfold CaseLutLoaded; exact sepConj_elim_right _ _
                      refine Entails.trans (sepConj_mono (Entails.refl _) hDup) (by sep_perm)
                dsimp only [MidBlockCtx.wpFn, lookupBlkCtx, lookupArch] at hGoal
                refine Entails.trans hGoal (wpFnTerm_of_call_imp arm64V4Arch .erased
                  (fun _ _ _ _ => Entails.refl _) (lookupExt pl) lookupCfg conversionsLookup_l2 ab
                  (fun o _ => onExit o) ?_ ?_ _)
                all_goals
                  intro vs; unfold lookupPost
                  refine pure_sepConj_elim_left fun hvs => ?_
                  subst hvs; exact Entails.refl _
            | _ => exact AtomSep.pure_elim (fun h => by simp at h)
        | _ => exact AtomSep.pure_elim (fun h => by simp at h)
    | _ => exact AtomSep.pure_elim (fun h => by simp at h)

public section

/-- Placement-generic ProofLib V5 `FnSpecAt` proof of
    `core::unicode::unicode_data::conversions::lookup` over arbitrary well-formed plane tables. -/
theorem conversions_lookup_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr : BitVec 64)
    (c : BitVec 32) (plane0 plane1 : PlaneTable)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookupAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookupAtom pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookupAtom.id)
      (conversionsLookupCallSpec outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr c plane0 plane1) := by
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (ext := lookupExt pl) (stackOf := fun _ => 0) (sym := 0) (ccId := 0)
    (nArgs := 3) (nRets := 0) (sn := 0) (fn := conversionsLookup_l2)
    (arm64ExtSound_empty (lookupSymAddr pl) conversionsLookup_ccTable (fun _ => 0))
    (by unfold lookupExt Arm64EnvCtx.empty; dsimp only; decide) rfl (Nat.le_refl 0)
    (fun envCtx _ _ _ _ => conversionsLookup_lowerSound onExit pl ctx envCtx hcode hven)
    (fun args => lookup_wp onExit pl outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr c plane0 plane1 args)

/-- Placement-generic `AbiCallOk` proof of `core::unicode::unicode_data::conversions::lookup`. -/
theorem conversions_lookup_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr : BitVec 64)
    (c : BitVec 32) (plane0 plane1 : PlaneTable)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookupAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookupAtom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookupAtom.id)
      ctx (conversionsLookupSpec outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr c plane0 plane1) .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (conversions_lookup_atom_ok outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr c plane0 plane1 hcode hven)

/-- Symbol-level `@[fn_spec]` contract for `core::unicode::unicode_data::conversions::lookup`. -/
@[fn_spec "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookup"]
theorem conversions_lookup_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr : BitVec 64)
    (c : BitVec 32) (plane0 plane1 : PlaneTable)
    (hsym : pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookup" =
      pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookupAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookupAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookupAtom pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookup")
      (conversionsLookupCallSpec outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr c plane0 plane1) := by
  rw [hsym]
  exact conversions_lookup_atom_ok outPtr lutPtr r0Ptr s0Ptr r1Ptr s1Ptr c plane0 plane1 hcode hven

end

end VerifiedLibraries.RustStd
