/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Runtime.Utf8Core
import GeneratedLean.VDec.FromUtf8Decomp
import ProofLib.VDec.Extract.StateBridge
import ProofLib.VDec.IR.BV

/-!
# UTF-8 Validation VDec Proof (`LibsignalBinary.Proofs.Runtime.Utf8Step`)

Proves `from_utf8_sym_ok` for `core::str::converts::from_utf8` using the `StateRW` VDec extraction
`GeneratedLean.VDec.FromUtf8Decomp`
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.Utf8Step

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Entails Dfrac MachineRegs AbiSpec AbiCallOk
  CodeAtomLoaded RODataAtomLoaded ptsTo ptsToUninit ptsToU8 ptsToU64
  ptsTo_append pers_dup sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
  conditionHolds_EQ_subPState conditionHolds_NE_subPState
)
open AtomSep.ObjLink (LinkPlacement)
open GeneratedLean.VDec.FromUtf8Decomp (
  fromUtf8Hints fromUtf8IR fromUtf8MachCFG fromUtf8_all64 fromUtf8_decompiled fromUtf8PureFuel
  fromUtf8PureFuel_eq_some fromUtf8PureFuelBlk0_succ fromUtf8PureFuelBlk1_succ fromUtf8PureFuelBlk2_succ
  fromUtf8PureFuelBlk3 fromUtf8PureFuelBlk3_succ fromUtf8PureFuelBlk4 fromUtf8PureFuelBlk4_succ
  fromUtf8PureFuelBlk5_succ fromUtf8PureFuelBlk6_succ fromUtf8PureFuelBlk7_succ fromUtf8PureFuelBlk8
  fromUtf8PureFuelBlk8_succ fromUtf8PureFuelBlk9_succ fromUtf8PureFuelBlk10 fromUtf8PureFuelBlk10_succ
  fromUtf8PureFuelBlk11 fromUtf8PureFuelBlk11_succ fromUtf8PureFuelBlk12_succ fromUtf8PureFuelBlk13_succ
  fromUtf8PureFuelBlk14 fromUtf8PureFuelBlk14_succ fromUtf8PureFuelBlk15_succ fromUtf8PureFuelBlk16_succ
  fromUtf8PureFuelBlk17_succ fromUtf8PureFuelBlk18_succ fromUtf8PureFuelBlk19_succ fromUtf8PureFuelBlk20_succ
  fromUtf8PureFuelBlk21_succ fromUtf8PureFuelBlk22_succ fromUtf8PureFuelBlk23_succ fromUtf8PureFuelBlk24_succ
  fromUtf8PureFuelBlk25_succ fromUtf8PureFuelBlk26_succ fromUtf8PureFuelBlk27_succ fromUtf8PureFuelBlk28_succ
  fromUtf8PureFuelBlk29_succ fromUtf8PureFuelBlk30_succ fromUtf8PureFuelBlk31_succ fromUtf8PureFuelBlk32_succ
  fromUtf8PureFuelBlk33_succ fromUtf8PureFuelBlk34_succ fromUtf8PureFuelBlk35_succ fromUtf8PureFuelBlk36_succ
  fromUtf8PureFuelBlk37_succ fromUtf8PureFuelBlk38_succ fromUtf8PureFuelBlk39 fromUtf8PureFuelBlk39_succ
  fromUtf8PureFuelBlk40_succ fromUtf8PureFuelBlk41_succ fromUtf8PureFuelBlk42_succ fromUtf8PureFuelBlk43_succ
  fromUtf8PureFuelBlk44_succ fromUtf8PureFuelBlk45_succ fromUtf8PureFuelBlk46 fromUtf8PureFuelBlk46_succ
  fromUtf8PureFuelBlk47_succ fromUtf8PureFuelBlk48 fromUtf8PureFuelBlk48_succ fromUtf8PureFuelBlk49
  fromUtf8PureFuelBlk49_succ fromUtf8PureFuelBlk50 fromUtf8PureFuelBlk50_succ fromUtf8PureFuelBlk51
  fromUtf8PureFuelBlk51_succ fromUtf8PureFuelBlk52 fromUtf8PureFuelBlk52_succ fromUtf8PureFuelBlk53_succ
  fromUtf8PureFuelBlk54 fromUtf8PureFuelBlk54_succ)
open LibsignalBinary.Generated.Runtime (
  rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom)
open LibsignalBinary.Proofs.Runtime.Defs (
  fromUtf8Sym Utf8ErrorInfo isUtf8Cont utf8StepChar utf8ValidateAux utf8Validate FromUtf8ResultOwn fromUtf8Spec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.Utf8Core (
  and_ff_sxtb32 and_ff_sxtb64 byte_ge80_of_getLsbD7_true byte_lt80_of_getLsbD7_false
  cmn_sxtb_40_ge cmn_sxtb_40_lt cmn_sxtb_41_gt cmn_sxtb_41_le cmn_sxtb_61_le cmn_sxtb_71_le
  cond_and_e0_eq_a0 cond_and_fe_ne_ee cond_sub_90_cc_30 cond_sub_e1_cs_c cond_sub_f1_hi_2
  fromUtf8X10 fromUtf8X11 idx_add16_le_of_lt_x10 sbfm_zext_byte0 swar16_all_ascii_of_tst_zero
  sxtb32_zext64_getLsbD31 utf8StepChar_invalid_lead utf8ValidateAux_advance_ascii
  utf8ValidateAux_singleton_eof utf8ValidateAux_step_ascii utf8WidthByte utf8WidthByte_eq_0
  utf8WidthByte_eq_2 utf8WidthByte_eq_3 utf8WidthByte_eq_4 utf8_table_byte utf8_table_length)
open VDec.Extract (
  ReadRegion RWRegion SepRegion readMemRegions readMemRegions16
  readRWRegions readRWRegions16 readStateMem readStateMem16
  writeRWRegions writeOptSlice rwBytesOwn rwRegionsOwn regionsOwn sepRegionsToMem
  ptsToUninit_to_rwBytesOwn rwBytesOwn_append rwBytesOwn_to_ptsTo rwBytesOwn_to_ptsToUninit_exact
  rwBytesOwn_ptsTo_noOverlap liftFnAtom_state_sret_void_sound abiCallOk_of_stateVoid_spec_conseq_ctx
)
open VDec.IR (
  SymId conditionHolds_CC_subPState_toNat conditionHolds_CS_subPState_toNat
  conditionHolds_EQ_logicalPState_decide
)
open VDec.Lift (symAddrOfSigs)

/-! ## 1. Pure Helpers, Sret Output Encoding, and Exit Blocks -/

private theorem opt_bind_some {α β : Type} (x : α) (f : α → Option β) : (some x >>= f) = f x := rfl

private theorem bv_sub_add_cancel_right (base off : BitVec 64) : (base + off) - base = off := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

private theorem truncate8_truncate32_ofNat (k : Nat) :
    ((BitVec.ofNat 64 k).truncate 32).truncate 8 = BitVec.ofNat 8 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

private theorem truncate32_zext64 (v : BitVec 32) : (v.zeroExtend 64).truncate 32 = v :=
  AtomSep.truncate32_zeroExtend64 v

private theorem zext32_zext64_truncate32 (b : BitVec 8) :
    ((b.zeroExtend 32).zeroExtend 64).truncate 32 = b.zeroExtend 32 :=
  AtomSep.truncate32_zeroExtend64 (b.zeroExtend 32)

private theorem bv8_zext32_zext64 (b : BitVec 8) : (b.zeroExtend 32).zeroExtend 64 = b.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq; have := b.isLt; simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]; omega

private theorem bv8_zext32_truncate8 (b : BitVec 8) : (b.zeroExtend 32).truncate 8 = b := by
  apply BitVec.eq_of_toNat_eq; have := b.isLt; simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]; omega

private theorem bv8_zext32_eq_iff (b : BitVec 8) (c : BitVec 32) (hc : c.toNat < 256) :
    (b.zeroExtend 32 == c) = decide (b.toNat = c.toNat) := by
  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_iff]; have := b.isLt
  constructor
  · intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_setWidth] at ht; omega
  · intro h; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega

private theorem bv8_zext32_ne_iff (b : BitVec 8) (c : BitVec 32) (hc : c.toNat < 256) :
    (b.zeroExtend 32 != c) = decide (b.toNat ≠ c.toNat) := by
  simp only [bne, bv8_zext32_eq_iff b c hc]; by_cases h : b.toNat = c.toNat <;> simp [h]

private theorem bv64_add_ofNat_eq (idx k : Nat) :
    BitVec.ofNat 64 idx + BitVec.ofNat 64 k = BitVec.ofNat 64 (idx + k) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.add_mod_mod, Nat.mod_add_mod]

private theorem bv64_ofNat_toNat_lt {k : Nat} (hk : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

private theorem take_append_exact {α : Type} (a b : List α) {n : Nat} (h : a.length = n) : (a ++ b).take n = a := by
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem drop_append_ge {α : Type} (a b : List α) {n : Nat} (h : a.length ≤ n) :
    (a ++ b).drop n = b.drop (n - a.length) := by
  rw [List.drop_append, List.drop_of_length_le h, List.nil_append]

private theorem drop_append_exact {α : Type} (a b : List α) {n : Nat} (h : a.length = n) : (a ++ b).drop n = b := by
  rw [drop_append_ge a b (by omega), h, Nat.sub_self]; rfl

private def fromUtf8Junk17 (bs : List (BitVec 8)) (idx : Nat) : BitVec 8 :=
  if idx + 1 ≥ bs.length then
    let b0 := bs.getD idx 0#8
    if 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF then BitVec.ofNat 8 (idx + 1) else b0
  else if idx + 2 ≥ bs.length then BitVec.ofNat 8 (idx + 2)
  else BitVec.ofNat 8 (idx + 3)

private def fromUtf8ExpectedRW (sretPtr slicePtr : BitVec 64) (bs : List (BitVec 8)) : List RWRegion :=
  match utf8Validate bs with
  | none => [RWRegion.init sretPtr (leBytes64 0#64 ++ leBytes64 slicePtr ++ leBytes64 (BitVec.ofNat 64 bs.length))]
  | some { validUpTo := idx, errorLen := none } =>
      [(sretPtr, (leBytes64 1#64 ++ leBytes64 (BitVec.ofNat 64 idx) ++ [0#8, fromUtf8Junk17 bs idx]).map some ++
        List.replicate 6 none)]
  | some { validUpTo := idx, errorLen := some k } =>
      [(sretPtr, (leBytes64 1#64 ++ leBytes64 (BitVec.ofNat 64 idx) ++ [1#8, BitVec.ofNat 8 k]).map some ++
        List.replicate 6 none)]

private theorem writeRW_single_at (base off : BitVec 64) (a b : List (Option (BitVec 8)))
    (patch : List (BitVec 8)) (ha : a.length = off.toNat) (hb : patch.length ≤ b.length) :
    writeRWRegions [(base, a ++ b)] (base + off) patch =
      some [(base, a ++ patch.map some ++ b.drop patch.length)] := by
  dsimp only [writeRWRegions, writeOptSlice]; rw [bv_sub_add_cancel_right]
  have hfit : off.toNat + patch.length ≤ (a ++ b).length := by simp [ha]; omega
  simp only [hfit, decide_true, ↓reduceIte, take_append_exact a b ha, List.length_map]
  rw [drop_append_ge a b (by omega), ha, Nat.add_sub_cancel_left]

private theorem writeRW_at0 (base : BitVec 64) (a b : List (Option (BitVec 8)))
    (patch : List (BitVec 8)) (ha : a.length = patch.length) :
    writeRWRegions [(base, a ++ b)] base patch = some [(base, patch.map some ++ b)] := by
  have h := writeRW_single_at base 0#64 [] (a ++ b) patch rfl (by simp [ha])
  rw [BitVec.add_zero, List.nil_append, List.nil_append, drop_append_exact a b ha] at h; exact h

private theorem writeRW_ok (sretPtr p1 p2 : BitVec 64) :
    (do let rw ← writeRWRegions [RWRegion.uninit sretPtr 24] (sretPtr + 8#64) (leBytes64 p1 ++ leBytes64 p2)
        let rw ← writeRWRegions rw sretPtr (leBytes64 0#64); some rw) =
      some [RWRegion.init sretPtr (leBytes64 0#64 ++ leBytes64 p1 ++ leBytes64 p2)] := by
  have h0 : RWRegion.uninit sretPtr 24 = (sretPtr, List.replicate 8 none ++ List.replicate 16 none) := rfl
  rw [h0, writeRW_single_at sretPtr 8#64 _ _ _ (by simp) (by simp), opt_bind_some]
  rw [show (List.replicate 16 none : List (Option (BitVec 8))).drop (leBytes64 p1 ++ leBytes64 p2).length = []
        from by simp, List.append_nil,
      writeRW_at0 sretPtr (List.replicate 8 none) _ (leBytes64 0#64) (by simp), opt_bind_some]
  dsimp only [RWRegion.init]; simp [List.map_append, List.append_assoc]

private theorem writeRW_err (sretPtr p1 : BitVec 64) (b16 b17 : BitVec 8) :
    (do let rw ← writeRWRegions [RWRegion.uninit sretPtr 24] (sretPtr + 8#64) (leBytes64 p1)
        let rw ← writeRWRegions rw (sretPtr + 16#64) [b16]
        let rw ← writeRWRegions rw (sretPtr + 17#64) [b17]
        let rw ← writeRWRegions rw sretPtr (leBytes64 1#64); some rw) =
      some [(sretPtr, (leBytes64 1#64 ++ leBytes64 p1 ++ [b16, b17]).map some ++ List.replicate 6 none)] := by
  let mid := (leBytes64 p1).map some
  have hmid : mid.length = 8 := by simp [mid]
  have h0 : RWRegion.uninit sretPtr 24 = (sretPtr, List.replicate 8 none ++ List.replicate 16 none) := rfl
  rw [h0, writeRW_single_at sretPtr 8#64 _ _ _ (by simp) (by simp), opt_bind_some]
  rw [show (List.replicate 16 none : List (Option (BitVec 8))).drop (leBytes64 p1).length = List.replicate 8 none
        from by simp [show (leBytes64 p1).length = 8 from by simp]]
  rw [writeRW_single_at sretPtr 16#64 (List.replicate 8 none ++ mid) (List.replicate 8 none) [b16] (by simp [hmid]) (by simp), opt_bind_some]
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil]
  rw [show (List.replicate 8 none : List (Option (BitVec 8))).drop 1 = List.replicate 7 none from rfl]
  rw [writeRW_single_at sretPtr 17#64 (List.replicate 8 none ++ mid ++ [some b16]) (List.replicate 7 none) [b17] (by simp [hmid]) (by simp), opt_bind_some]
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil]
  rw [show (List.replicate 7 none : List (Option (BitVec 8))).drop 1 = List.replicate 6 none from rfl]
  rw [show List.replicate 8 none ++ mid ++ [some b16] ++ [some b17] ++ List.replicate 6 none =
        List.replicate 8 none ++ (mid ++ [some b16, some b17] ++ List.replicate 6 none) from by simp [List.append_assoc]]
  rw [writeRW_at0 sretPtr (List.replicate 8 none) _ (leBytes64 1#64) (by simp), opt_bind_some]
  simp [mid, List.map_append, List.append_assoc]

private theorem rwBytes_err_split (sretPtr : BitVec 64) (idx : Nat) (b16 b17 : BitVec 8) :
    rwRegionsOwn [(sretPtr, (leBytes64 1#64 ++ leBytes64 (BitVec.ofNat 64 idx) ++ [b16, b17]).map some ++
        List.replicate 6 none)] ⊢
      ptsToU64 sretPtr .full 1#64 ∗ ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 idx) ∗
      ptsToU8 (sretPtr + 16#64) .full b16 ∗ ptsToU8 (sretPtr + 17#64) .full b17 ∗
      ptsToUninit (sretPtr + 18#64) 6 := by
  dsimp only [rwRegionsOwn]
  refine Entails.trans (AtomSep.sepConj_elim_left _ _) ?_
  rw [rwBytesOwn_append (by simp)]
  refine Entails.trans (sepConj_mono (rwBytesOwn_to_ptsTo sretPtr _) (rwBytesOwn_to_ptsToUninit_exact _ 6)) ?_
  have h18 : ((leBytes64 1#64 ++ leBytes64 (BitVec.ofNat 64 idx) ++ [b16, b17]).map some).length = 18 := by simp
  rw [h18, List.append_assoc, ptsTo_append (by simp), ptsTo_append (by simp),
      show (leBytes64 1#64).length = 8 from by simp,
      show (leBytes64 (BitVec.ofNat 64 idx)).length = 8 from by simp,
      AtomSep.atomAddr_add_off_add sretPtr 8 8]
  have h2 : ptsTo (sretPtr + 16#64) .full [b16, b17] ⊢
      ptsToU8 (sretPtr + 16#64) .full b16 ∗ ptsToU8 (sretPtr + 17#64) .full b17 := by
    rw [show ([b16, b17] : List (BitVec 8)) = [b16] ++ [b17] from rfl,
        ptsTo_append (by simp), show ([b16] : List (BitVec 8)).length = 1 from rfl,
        AtomSep.atomAddr_add_off_add sretPtr 16 1]
    exact Entails.rfl
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ h2))) ?_
  dsimp only [ptsToU64]; sep_cancel

private theorem rwOut_to_resultOwn (sretPtr slicePtr : BitVec 64) (bs : List (BitVec 8)) :
    rwRegionsOwn (fromUtf8ExpectedRW sretPtr slicePtr bs) ⊢
      FromUtf8ResultOwn sretPtr slicePtr bs.length (utf8Validate bs) := by
  unfold fromUtf8ExpectedRW
  cases utf8Validate bs with
  | none =>
      dsimp only [rwRegionsOwn, RWRegion.init, FromUtf8ResultOwn]
      refine Entails.trans (sepConj_mono_left _ (rwBytesOwn_to_ptsTo sretPtr _)) ?_
      refine Entails.trans (AtomSep.sepConj_elim_left _ _) ?_
      rw [List.append_assoc, ptsTo_append (by simp), ptsTo_append (by simp),
          show (leBytes64 0#64).length = 8 from by simp, show (leBytes64 slicePtr).length = 8 from by simp,
          AtomSep.atomAddr_add_off_add sretPtr 8 8]
      dsimp only [ptsToU64]; exact Entails.rfl
  | some err =>
      rcases err with ⟨idx, _ | k⟩
      · exact Entails.trans (rwBytes_err_split sretPtr idx 0#8 (fromUtf8Junk17 bs idx))
          (sepExists_intro (fun j =>
            ptsToU64 sretPtr .full 1#64 ∗ ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 idx) ∗
            ptsToU8 (sretPtr + 16#64) .full 0#8 ∗ ptsToU8 (sretPtr + 17#64) .full j ∗
            ptsToUninit (sretPtr + 18#64) 6) (fromUtf8Junk17 bs idx))
      · exact rwBytes_err_split sretPtr idx 1#8 (BitVec.ofNat 8 k)

private theorem blk50_eval (symAddr : SymId → BitVec 64) (ro : List ReadRegion)
    (sretPtr slicePtr : BitVec 64) (bs : List (BitVec 8)) (hres : utf8Validate bs = none)
    {fuel : Nat} (hf : 1 ≤ fuel) :
    fromUtf8PureFuelBlk50 symAddr ro fuel sretPtr slicePtr (BitVec.ofNat 64 bs.length)
      [RWRegion.uninit sretPtr 24] = some (fromUtf8ExpectedRW sretPtr slicePtr bs) := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hf
  rw [fromUtf8PureFuelBlk50_succ]; dsimp only [fromUtf8ExpectedRW]; rw [hres]
  exact writeRW_ok sretPtr slicePtr (BitVec.ofNat 64 bs.length)

private theorem blk51_eval (symAddr : SymId → BitVec 64) (ro : List ReadRegion)
    (sretPtr slicePtr : BitVec 64) (bs : List (BitVec 8)) (idx : Nat) (p2 : BitVec 64)
    (hres : utf8Validate bs = some { validUpTo := idx, errorLen := none })
    (hjunk : (p2.truncate 32).truncate 8 = fromUtf8Junk17 bs idx) {fuel : Nat} (hf : 1 ≤ fuel) :
    fromUtf8PureFuelBlk51 symAddr ro fuel sretPtr (BitVec.ofNat 64 idx) p2
      [RWRegion.uninit sretPtr 24] = some (fromUtf8ExpectedRW sretPtr slicePtr bs) := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hf
  rw [fromUtf8PureFuelBlk51_succ]; dsimp only [fromUtf8ExpectedRW]; rw [hres, hjunk]
  exact writeRW_err sretPtr (BitVec.ofNat 64 idx) 0#8 (fromUtf8Junk17 bs idx)

private theorem blk51_eof1 (symAddr : SymId → BitVec 64) (ro : List ReadRegion)
    (sretPtr slicePtr : BitVec 64) (bs : List (BitVec 8)) {idx fuel : Nat}
    (hlt : idx < bs.length) (hge1 : bs.length ≤ idx + 1) (b0 : BitVec 8) (hb0 : b0 = bs[idx]'hlt)
    (hlead : 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4)
    (hval : utf8Validate bs = utf8ValidateAux idx (bs.drop idx)) (hf : 1 ≤ fuel)
    {p2 : BitVec 64} (hp2 : (p2.truncate 32).truncate 8 =
      if 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF then BitVec.ofNat 8 (idx + 1) else b0) :
    fromUtf8PureFuelBlk51 symAddr ro fuel sretPtr (BitVec.ofNat 64 idx) p2
      [RWRegion.uninit sretPtr 24] = some (fromUtf8ExpectedRW sretPtr slicePtr bs) := by
  subst hb0
  have hres : utf8Validate bs = some { validUpTo := idx, errorLen := none } := by
    rw [hval, List.drop_eq_getElem_cons hlt, List.drop_eq_nil_iff.mpr hge1]
    exact utf8ValidateAux_singleton_eof idx hlead
  refine blk51_eval symAddr ro sretPtr slicePtr bs idx p2 hres ?_ hf
  rw [hp2]; dsimp only [fromUtf8Junk17]
  have hget : bs.getD idx 0#8 = bs[idx]'hlt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [ge_iff_le, hge1, ↓reduceIte, hget]

private theorem blk49_eval (symAddr : SymId → BitVec 64) (ro : List ReadRegion)
    (sretPtr slicePtr : BitVec 64) (bs : List (BitVec 8)) (idx k : Nat)
    (hres : utf8Validate bs = some { validUpTo := idx, errorLen := some k }) {fuel : Nat} (hf : 1 ≤ fuel) :
    fromUtf8PureFuelBlk49 symAddr ro fuel sretPtr (BitVec.ofNat 64 idx) 1#64 (BitVec.ofNat 64 k)
      [RWRegion.uninit sretPtr 24] = some (fromUtf8ExpectedRW sretPtr slicePtr bs) := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hf
  rw [fromUtf8PureFuelBlk49_succ]; dsimp only [fromUtf8ExpectedRW]; rw [hres]
  change (do let rw ← writeRWRegions [RWRegion.uninit sretPtr 24] (sretPtr + 8#64) (leBytes64 (BitVec.ofNat 64 idx))
             let rw ← writeRWRegions rw (sretPtr + 16#64) [1#8]
             let rw ← writeRWRegions rw (sretPtr + 17#64) [((BitVec.ofNat 64 k).truncate 32).truncate 8]
             let rw ← writeRWRegions rw sretPtr (leBytes64 1#64); some rw) = _
  rw [truncate8_truncate32_ofNat]; exact writeRW_err sretPtr (BitVec.ofNat 64 idx) 1#8 (BitVec.ofNat 8 k)

private theorem blk52_eval (symAddr : SymId → BitVec 64) (ro : List ReadRegion)
    (sretPtr slicePtr : BitVec 64) (bs : List (BitVec 8)) (idx : Nat)
    (hres : utf8Validate bs = some { validUpTo := idx, errorLen := some 1 }) {fuel : Nat} (hf : 2 ≤ fuel) :
    fromUtf8PureFuelBlk52 symAddr ro fuel sretPtr (BitVec.ofNat 64 idx)
      [RWRegion.uninit sretPtr 24] = some (fromUtf8ExpectedRW sretPtr slicePtr bs) := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' hf
  rw [show f + 2 = (f + 1) + 1 from rfl, fromUtf8PureFuelBlk52_succ, fromUtf8PureFuelBlk53_succ]
  dsimp only [fromUtf8ExpectedRW]; rw [hres]; exact writeRW_err sretPtr (BitVec.ofNat 64 idx) 1#8 1#8

private theorem blk48_eval (symAddr : SymId → BitVec 64) (ro : List ReadRegion)
    (sretPtr slicePtr : BitVec 64) (bs : List (BitVec 8)) (idx : Nat)
    (hres : utf8Validate bs = some { validUpTo := idx, errorLen := some 2 }) {fuel : Nat} (hf : 2 ≤ fuel) :
    fromUtf8PureFuelBlk48 symAddr ro fuel sretPtr (BitVec.ofNat 64 idx)
      [RWRegion.uninit sretPtr 24] = some (fromUtf8ExpectedRW sretPtr slicePtr bs) := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hf
  rw [fromUtf8PureFuelBlk48_succ]; exact blk49_eval symAddr ro sretPtr slicePtr bs idx 2 hres (by omega)

private theorem blk54_eval (symAddr : SymId → BitVec 64) (ro : List ReadRegion)
    (sretPtr slicePtr : BitVec 64) (bs : List (BitVec 8)) (idx : Nat)
    (hres : utf8Validate bs = some { validUpTo := idx, errorLen := some 3 }) {fuel : Nat} (hf : 1 ≤ fuel) :
    fromUtf8PureFuelBlk54 symAddr ro fuel sretPtr (BitVec.ofNat 64 idx)
      [RWRegion.uninit sretPtr 24] = some (fromUtf8ExpectedRW sretPtr slicePtr bs) := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hf
  rw [fromUtf8PureFuelBlk54_succ]; dsimp only [fromUtf8ExpectedRW]; rw [hres]
  exact writeRW_err sretPtr (BitVec.ofNat 64 idx) 1#8 3#8

/-! ## 2. Pure Read-Only Memory Interface & SWAR / ASCII Fast Path -/

private structure FromUtf8Mem (symAddr : SymId → BitVec 64) (ro : List ReadRegion)
    (slicePtr sretPtr : BitVec 64) (bs : List (BitVec 8)) : Prop where
  slice_len : bs.length < 2 ^ 64
  read_slice : ∀ (idx : Nat) (h : idx < bs.length),
    readStateMem ro [RWRegion.uninit sretPtr 24] (slicePtr + BitVec.ofNat 64 idx) .B8 = some [bs[idx]'h]
  read_slice16 : ∀ (idx : Nat), idx + 16 ≤ bs.length →
    readStateMem16 ro [RWRegion.uninit sretPtr 24] (slicePtr + BitVec.ofNat 64 idx) = some ((bs.drop idx).take 16)
  read_table : ∀ (b : BitVec 8),
    readStateMem ro [RWRegion.uninit sretPtr 24] (symAddr 0 + b.zeroExtend 64) .B8 = some [utf8WidthByte b]

private abbrev Blk3Ok (symAddr : SymId → BitVec 64) (ro : List ReadRegion)
    (slicePtr sretPtr : BitVec 64) (bs : List (BitVec 8)) (idx fuel : Nat) : Prop :=
  fromUtf8PureFuelBlk3 symAddr ro fuel (BitVec.ofNat 64 idx) (BitVec.ofNat 64 bs.length)
    sretPtr slicePtr (symAddr 0) (fromUtf8X11 slicePtr) (fromUtf8X10 bs.length)
    [RWRegion.uninit sretPtr 24] = some (fromUtf8ExpectedRW sretPtr slicePtr bs)

private abbrev Blk3IH (symAddr : SymId → BitVec 64) (ro : List ReadRegion)
    (slicePtr sretPtr : BitVec 64) (bs : List (BitVec 8)) (idx0 : Nat) : Prop :=
  ∀ (idx' fuel' : Nat), idx0 < idx' → idx' ≤ bs.length →
    utf8Validate bs = utf8ValidateAux idx' (bs.drop idx') →
    16 * (bs.length - idx') + 24 ≤ fuel' → Blk3Ok symAddr ro slicePtr sretPtr bs idx' fuel'

private theorem blk11_loop {symAddr : SymId → BitVec 64} {ro : List ReadRegion}
    {slicePtr sretPtr : BitVec 64} {bs : List (BitVec 8)}
    (hm : FromUtf8Mem symAddr ro slicePtr sretPtr bs) (idx0 : Nat)
    (ih : Blk3IH symAddr ro slicePtr sretPtr bs idx0) :
    ∀ (rem idx fuel : Nat), idx0 ≤ idx → idx + rem = bs.length → (hlt : idx < bs.length) →
      (idx = idx0 → (bs[idx]'hlt).getLsbD 7 = false) →
      utf8Validate bs = utf8ValidateAux idx (bs.drop idx) →
      16 * rem + (if idx = idx0 then 18 else 25) ≤ fuel →
      fromUtf8PureFuelBlk11 symAddr ro fuel slicePtr (BitVec.ofNat 64 idx)
        (BitVec.ofNat 64 bs.length) sretPtr (symAddr 0) (fromUtf8X11 slicePtr)
        (fromUtf8X10 bs.length) [RWRegion.uninit sretPtr 24] = some (fromUtf8ExpectedRW sretPtr slicePtr bs)
  | 0, _, _, _, hrem, hlt, _, _, _ => by omega
  | rem + 1, idx, fuel, hge0, hrem, hlt, hinit, hval, hf => by
      obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by split at hf <;> omega : 1 ≤ fuel)
      rw [fromUtf8PureFuelBlk11_succ, hm.read_slice idx hlt, opt_bind_some]
      dsimp only [List.headD]; rw [sxtb32_zext64_getLsbD31]
      cases hb : (bs[idx]'hlt).getLsbD 7
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hval1 : utf8Validate bs = utf8ValidateAux (idx + 1) (bs.drop (idx + 1)) := by
          rw [hval, List.drop_eq_getElem_cons hlt, utf8ValidateAux_step_ascii (byte_lt80_of_getLsbD7_false hb)]
        obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by split at hf <;> omega : 1 ≤ fuel)
        rw [fromUtf8PureFuelBlk12_succ, bv64_add_ofNat_eq idx 1, conditionHolds_NE_subPState]
        by_cases hdone : idx + 1 = bs.length
        · simp only [show (BitVec.ofNat 64 bs.length != BitVec.ofNat 64 (idx + 1)) = false from by rw [hdone]; simp,
            Bool.false_eq_true, ↓reduceIte]
          obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by split at hf <;> omega : 1 ≤ fuel)
          rw [fromUtf8PureFuelBlk13_succ]
          exact blk50_eval symAddr ro sretPtr slicePtr bs
            (by rw [hval1, hdone, List.drop_length]; unfold utf8ValidateAux; rfl) (by split at hf <;> omega)
        · have hne : (BitVec.ofNat 64 bs.length != BitVec.ofNat 64 (idx + 1)) = true := by
            simp only [bne_iff_ne]; intro h; have ht := congrArg BitVec.toNat h
            rw [bv64_ofNat_toNat_lt hm.slice_len, bv64_ofNat_toNat_lt (by have := hm.slice_len; omega)] at ht; omega
          simp only [hne, ↓reduceIte]
          exact blk11_loop hm idx0 ih rem (idx + 1) fuel (by omega) (by omega) (by omega)
            (fun _ => by omega) hval1 (by split at hf <;> simp [show ¬ (idx + 1 = idx0) by omega] <;> omega)
      · simp only [↓reduceIte]
        have hne0 : idx ≠ idx0 := fun heq => by rw [hinit heq] at hb; cases hb
        simp only [hne0, ↓reduceIte] at hf
        exact ih idx fuel (by omega) (by omega) hval (by omega)

private theorem blk10_eval {symAddr : SymId → BitVec 64} {ro : List ReadRegion}
    {slicePtr sretPtr : BitVec 64} {bs : List (BitVec 8)}
    (hm : FromUtf8Mem symAddr ro slicePtr sretPtr bs) (idx0 : Nat)
    (ih : Blk3IH symAddr ro slicePtr sretPtr bs idx0)
    {idx fuel : Nat} (hge0 : idx0 ≤ idx) (hle : idx ≤ bs.length)
    (hinit : ∀ hlt : idx < bs.length, idx = idx0 → (bs[idx]'hlt).getLsbD 7 = false)
    (hval : utf8Validate bs = utf8ValidateAux idx (bs.drop idx))
    (hf : 16 * (bs.length - idx) + (if idx = idx0 then 19 else 26) ≤ fuel) :
    fromUtf8PureFuelBlk10 symAddr ro fuel (BitVec.ofNat 64 idx) (BitVec.ofNat 64 bs.length)
      slicePtr sretPtr (symAddr 0) (fromUtf8X11 slicePtr) (fromUtf8X10 bs.length)
      [RWRegion.uninit sretPtr 24] = some (fromUtf8ExpectedRW sretPtr slicePtr bs) := by
  obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by split at hf <;> omega : 1 ≤ fuel)
  rw [fromUtf8PureFuelBlk10_succ, conditionHolds_CS_subPState_toNat,
      bv64_ofNat_toNat_lt (k := idx) (by have := hm.slice_len; omega), bv64_ofNat_toNat_lt hm.slice_len]
  by_cases hge : bs.length ≤ idx
  · simp only [hge, decide_true, ↓reduceIte]
    obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by split at hf <;> omega : 1 ≤ fuel)
    rw [fromUtf8PureFuelBlk3_succ, conditionHolds_CS_subPState_toNat,
        bv64_ofNat_toNat_lt (k := idx) (by have := hm.slice_len; omega), bv64_ofNat_toNat_lt hm.slice_len]
    simp only [hge, decide_true, ↓reduceIte]
    exact blk50_eval symAddr ro sretPtr slicePtr bs
      (by rw [hval, List.drop_eq_nil_iff.mpr hge]; unfold utf8ValidateAux; rfl) (by split at hf <;> omega)
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact blk11_loop hm idx0 ih (bs.length - idx) idx fuel hge0 (by omega) (by omega)
      (hinit (by omega)) hval (by split at hf <;> split <;> omega)

private theorem blk8_swar_loop {symAddr : SymId → BitVec 64} {ro : List ReadRegion}
    {slicePtr sretPtr : BitVec 64} {bs : List (BitVec 8)}
    (hm : FromUtf8Mem symAddr ro slicePtr sretPtr bs) (idx0 : Nat)
    (ih : Blk3IH symAddr ro slicePtr sretPtr bs idx0) :
    ∀ (rem idx fuel : Nat), idx0 ≤ idx → idx + rem = bs.length →
      (∀ hlt : idx < bs.length, idx = idx0 → (bs[idx]'hlt).getLsbD 7 = false) →
      utf8Validate bs = utf8ValidateAux idx (bs.drop idx) →
      16 * rem + (if idx = idx0 then 21 else 28) ≤ fuel →
      fromUtf8PureFuelBlk8 symAddr ro fuel (BitVec.ofNat 64 idx) (fromUtf8X10 bs.length)
        (BitVec.ofNat 64 bs.length) slicePtr sretPtr (symAddr 0) (fromUtf8X11 slicePtr)
        [RWRegion.uninit sretPtr 24] = some (fromUtf8ExpectedRW sretPtr slicePtr bs) := by
  intro rem; induction rem using Nat.strongRecOn with
  | ind rem rec =>
    intro idx fuel hge0 hrem hinit hval hf
    obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by split at hf <;> omega : 1 ≤ fuel)
    rw [fromUtf8PureFuelBlk8_succ, conditionHolds_CS_subPState_toNat,
        bv64_ofNat_toNat_lt (by have := hm.slice_len; omega)]
    by_cases hge : (fromUtf8X10 bs.length).toNat ≤ idx
    · simp only [hge, decide_true, ↓reduceIte]
      exact blk10_eval hm idx0 ih hge0 (by omega) hinit hval (by split at hf <;> split <;> omega)
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h16 : idx + 16 ≤ bs.length := idx_add16_le_of_lt_x10 hm.slice_len (by omega) (by omega)
      obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by split at hf <;> omega : 1 ≤ fuel)
      rw [fromUtf8PureFuelBlk9_succ, hm.read_slice16 idx h16, opt_bind_some]; dsimp only
      rw [conditionHolds_EQ_logicalPState_decide]
      by_cases hzero : (word64OfBytesLE (((bs.drop idx).take 16).drop 8) 0 |||
          word64OfBytesLE (((bs.drop idx).take 16).take 8) 0) &&& 0x8080808080808080#64 = 0#64
      · simp only [hzero, decide_true, ↓reduceIte]
        have hchunk_len : ((bs.drop idx).take 16).length = 16 := by simp; omega
        have hall := swar16_all_ascii_of_tst_zero hchunk_len (beq_iff_eq.mpr hzero)
        have hval16 : utf8Validate bs = utf8ValidateAux (idx + 16) (bs.drop (idx + 16)) := by
          rw [hval]; refine utf8ValidateAux_advance_ascii bs 16 idx h16 fun i hi hi16 => ?_
          rw [← show ((bs.drop idx).take 16)[i]'(by omega) = bs[idx + i]'hi from by
            rw [List.getElem_take, List.getElem_drop]]; exact hall i hi16
        obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by split at hf <;> omega : 1 ≤ fuel)
        rw [fromUtf8PureFuelBlk7_succ, bv64_add_ofNat_eq idx 16]
        exact rec (rem - 16) (by omega) (idx + 16) fuel (by omega) (by omega)
          (fun _ _ => by omega) hval16 (by split at hf <;> simp [show ¬ (idx + 16 = idx0) by omega] <;> omega)
      · simp only [hzero, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact blk10_eval hm idx0 ih hge0 (by omega) hinit hval (by split at hf <;> split <;> omega)

/-! ## 3. Multi-Byte Character Validation (`Blk14`..`Blk47`) -/

private def valid3Second (b0 b1 : BitVec 8) : Prop :=
  (b0.toNat = 0xE0 ∧ 0xA0 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF) ∨
  (((0xE1 ≤ b0.toNat ∧ b0.toNat ≤ 0xEC) ∨ (0xEE ≤ b0.toNat ∧ b0.toNat ≤ 0xEF)) ∧ isUtf8Cont b1 = true) ∨
  (b0.toNat = 0xED ∧ 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0x9F)

private def valid4Second (b0 b1 : BitVec 8) : Prop :=
  (b0.toNat = 0xF0 ∧ 0x90 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF) ∨
  (0xF1 ≤ b0.toNat ∧ b0.toNat ≤ 0xF3 ∧ isUtf8Cont b1 = true) ∨
  (b0.toNat = 0xF4 ∧ 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0x8F)

private theorem utf8ValidateAux_3byte {idx : Nat} {b0 b1 : BitVec 8} {rest : List (BitVec 8)}
    (h0 : 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF) :
    (valid3Second b0 b1 → utf8ValidateAux idx (b0 :: b1 :: rest) = match rest with
      | [] => some { validUpTo := idx, errorLen := none }
      | b2 :: tail => if isUtf8Cont b2 then utf8ValidateAux (idx + 3) tail
                      else some { validUpTo := idx, errorLen := some 2 }) ∧
    (¬ valid3Second b0 b1 → utf8ValidateAux idx (b0 :: b1 :: rest) = some { validUpTo := idx, errorLen := some 1 }) := by
  have h12 : ¬ (b0.toNat < 0x80) ∧ ¬ (0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF) := by omega
  constructor
  · intro hv
    have hstep : utf8StepChar (b0 :: b1 :: rest) = match rest with
        | [] => Sum.inr none
        | b2 :: _ => if isUtf8Cont b2 then Sum.inl 3 else Sum.inr (some 2) := by
      unfold utf8StepChar; dsimp only
      rcases hv with ⟨he0, hb1⟩ | ⟨he, hb1⟩ | ⟨hed, hb1⟩
      · simp [he0, hb1]; cases rest <;> rfl
      · simp [h12.1, h12.2, show ¬ (b0.toNat = 0xE0) by omega, he, hb1]; cases rest <;> rfl
      · simp [hed, hb1]; cases rest <;> rfl
    conv => lhs; unfold utf8ValidateAux
    rw [hstep]; cases rest with | nil => rfl | cons b2 tail => cases hc2 : isUtf8Cont b2 <;> simp [hc2]
  · intro hnot; conv => lhs; unfold utf8ValidateAux
    unfold utf8StepChar; dsimp only
    by_cases he0 : b0.toNat = 0xE0
    · simp [he0, show ¬ (0xA0 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF) from fun h => hnot (.inl ⟨he0, h⟩)]
    · by_cases hed : b0.toNat = 0xED
      · simp [hed, show ¬ (0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0x9F) from fun h => hnot (.inr (.inr ⟨hed, h⟩))]
      · have he : (0xE1 ≤ b0.toNat ∧ b0.toNat ≤ 0xEC) ∨ (0xEE ≤ b0.toNat ∧ b0.toNat ≤ 0xEF) := by omega
        have hb1 : isUtf8Cont b1 = false := by
          cases hc : isUtf8Cont b1 with | false => rfl | true => exact (hnot (.inr (.inl ⟨he, hc⟩))).elim
        simp [h12.1, h12.2, he0, he, hb1]

private theorem utf8ValidateAux_4byte {idx : Nat} {b0 b1 : BitVec 8} {rest : List (BitVec 8)}
    (h0 : 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4) :
    (valid4Second b0 b1 → utf8ValidateAux idx (b0 :: b1 :: rest) = match rest with
      | [] => some { validUpTo := idx, errorLen := none }
      | b2 :: tail2 => if !isUtf8Cont b2 then some { validUpTo := idx, errorLen := some 2 }
                       else match tail2 with
                         | [] => some { validUpTo := idx, errorLen := none }
                         | b3 :: tail3 => if isUtf8Cont b3 then utf8ValidateAux (idx + 4) tail3
                                          else some { validUpTo := idx, errorLen := some 3 }) ∧
    (¬ valid4Second b0 b1 → utf8ValidateAux idx (b0 :: b1 :: rest) = some { validUpTo := idx, errorLen := some 1 }) := by
  have hpre : ¬ (b0.toNat < 0x80) ∧ ¬ (0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF) ∧ ¬ (b0.toNat = 0xE0) ∧
      ¬ ((0xE1 ≤ b0.toNat ∧ b0.toNat ≤ 0xEC) ∨ (0xEE ≤ b0.toNat ∧ b0.toNat ≤ 0xEF)) ∧ ¬ (b0.toNat = 0xED) := by omega
  constructor
  · intro hv
    have hstep : utf8StepChar (b0 :: b1 :: rest) = match rest with
        | [] => Sum.inr none
        | b2 :: tail2 => if isUtf8Cont b2 then
                           match tail2 with
                           | [] => Sum.inr none
                           | b3 :: _ => if isUtf8Cont b3 then Sum.inl 4 else Sum.inr (some 3)
                         else Sum.inr (some 2) := by
      unfold utf8StepChar; dsimp only
      rcases hv with ⟨hf0, hb1⟩ | ⟨hf1, hf3, hb1⟩ | ⟨hf4, hb1⟩
      · simp [hf0, hb1]; cases rest <;> rfl
      · simp [hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.1, hpre.2.2.2.2,
          show ¬ (b0.toNat = 0xF0) by omega, hf1, hf3, hb1]; cases rest <;> rfl
      · simp [hf4, hb1]; cases rest <;> rfl
    conv => lhs; unfold utf8ValidateAux
    rw [hstep]; cases rest with
    | nil => rfl
    | cons b2 tail2 =>
        cases hc2 : isUtf8Cont b2 <;> simp [hc2]
        cases tail2 with | nil => rfl | cons b3 tail3 => cases hc3 : isUtf8Cont b3 <;> simp [hc3]
  · intro hnot; conv => lhs; unfold utf8ValidateAux
    unfold utf8StepChar; dsimp only
    by_cases hf0 : b0.toNat = 0xF0
    · simp [hf0, show ¬ (0x90 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF) from fun h => hnot (.inl ⟨hf0, h⟩)]
    · by_cases hf4 : b0.toNat = 0xF4
      · simp [hf4, show ¬ (0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0x8F) from fun h => hnot (.inr (.inr ⟨hf4, h⟩))]
      · have hf13 : 0xF1 ≤ b0.toNat ∧ b0.toNat ≤ 0xF3 := by omega
        have hb1 : isUtf8Cont b1 = false := by
          cases hc : isUtf8Cont b1 with | false => rfl | true => exact (hnot (.inr (.inl ⟨hf13.1, hf13.2, hc⟩))).elim
        simp [hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.1, hpre.2.2.2.2, hf0, hf13, hb1]

private theorem blk46_eval {symAddr : SymId → BitVec 64} {ro : List ReadRegion}
    {slicePtr sretPtr : BitVec 64} {bs : List (BitVec 8)}
    (hm : FromUtf8Mem symAddr ro slicePtr sretPtr bs) {idx fuel : Nat}
    (ih : Blk3IH symAddr ro slicePtr sretPtr bs idx) (hidx1 : idx + 1 < bs.length)
    (hstep : utf8Validate bs = match bs.drop (idx + 2) with
      | [] => some { validUpTo := idx, errorLen := none }
      | b2 :: tail => if isUtf8Cont b2 then utf8ValidateAux (idx + 3) tail
                      else some { validUpTo := idx, errorLen := some 2 })
    (hf : 16 * (bs.length - idx) + 1 ≤ fuel) :
    fromUtf8PureFuelBlk46 symAddr ro fuel (BitVec.ofNat 64 idx) (BitVec.ofNat 64 bs.length)
      sretPtr slicePtr (symAddr 0) (fromUtf8X11 slicePtr) (fromUtf8X10 bs.length)
      [RWRegion.uninit sretPtr 24] = some (fromUtf8ExpectedRW sretPtr slicePtr bs) := by
  obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
  rw [fromUtf8PureFuelBlk46_succ, bv64_add_ofNat_eq idx 2, conditionHolds_CS_subPState_toNat,
      bv64_ofNat_toNat_lt (k := idx + 2) (by have := hm.slice_len; omega), bv64_ofNat_toNat_lt hm.slice_len]
  by_cases hge : bs.length ≤ idx + 2
  · simp only [hge, decide_true, ↓reduceIte]; rw [List.drop_eq_nil_iff.mpr hge] at hstep
    refine blk51_eval symAddr ro sretPtr slicePtr bs idx (BitVec.ofNat 64 (idx + 2)) hstep ?_ (by omega)
    rw [truncate8_truncate32_ofNat]; unfold fromUtf8Junk17
    simp [show ¬ (idx + 1 ≥ bs.length) by omega, show idx + 2 ≥ bs.length by omega]
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hlt2 : idx + 2 < bs.length := by omega
    obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
    rw [fromUtf8PureFuelBlk47_succ, hm.read_slice (idx + 2) hlt2, opt_bind_some]
    dsimp only [List.headD]; rw [cmn_sxtb_41_le]; rw [List.drop_eq_getElem_cons hlt2] at hstep
    cases hc2 : isUtf8Cont (bs[idx + 2]'hlt2)
    · simp only [Bool.false_eq_true, ↓reduceIte]; simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hstep
      exact blk48_eval symAddr ro sretPtr slicePtr bs idx hstep (by omega)
    · simp only [↓reduceIte]; simp only [hc2, ↓reduceIte] at hstep
      obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
      rw [fromUtf8PureFuelBlk2_succ, bv64_add_ofNat_eq (idx + 2) 1]
      exact ih (idx + 3) fuel (by omega) (by omega) hstep (by omega)

private theorem blk39_eval {symAddr : SymId → BitVec 64} {ro : List ReadRegion}
    {slicePtr sretPtr : BitVec 64} {bs : List (BitVec 8)}
    (hm : FromUtf8Mem symAddr ro slicePtr sretPtr bs) {idx fuel : Nat}
    (ih : Blk3IH symAddr ro slicePtr sretPtr bs idx) (hidx1 : idx + 1 < bs.length)
    (hstep : utf8Validate bs = match bs.drop (idx + 2) with
      | [] => some { validUpTo := idx, errorLen := none }
      | b2 :: tail2 => if !isUtf8Cont b2 then some { validUpTo := idx, errorLen := some 2 }
                       else match tail2 with
                         | [] => some { validUpTo := idx, errorLen := none }
                         | b3 :: tail3 => if isUtf8Cont b3 then utf8ValidateAux (idx + 4) tail3
                                          else some { validUpTo := idx, errorLen := some 3 })
    (hf : 16 * (bs.length - idx) + 1 ≤ fuel) :
    fromUtf8PureFuelBlk39 symAddr ro fuel (BitVec.ofNat 64 idx) (BitVec.ofNat 64 bs.length)
      sretPtr slicePtr (symAddr 0) (fromUtf8X11 slicePtr) (fromUtf8X10 bs.length)
      [RWRegion.uninit sretPtr 24] = some (fromUtf8ExpectedRW sretPtr slicePtr bs) := by
  obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
  rw [fromUtf8PureFuelBlk39_succ, bv64_add_ofNat_eq idx 2, conditionHolds_CS_subPState_toNat,
      bv64_ofNat_toNat_lt (k := idx + 2) (by have := hm.slice_len; omega), bv64_ofNat_toNat_lt hm.slice_len]
  by_cases hge2 : bs.length ≤ idx + 2
  · simp only [hge2, decide_true, ↓reduceIte]; rw [List.drop_eq_nil_iff.mpr hge2] at hstep
    refine blk51_eval symAddr ro sretPtr slicePtr bs idx (BitVec.ofNat 64 (idx + 2)) hstep ?_ (by omega)
    rw [truncate8_truncate32_ofNat]; unfold fromUtf8Junk17
    simp [show ¬ (idx + 1 ≥ bs.length) by omega, show idx + 2 ≥ bs.length by omega]
  · simp only [hge2, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hlt2 : idx + 2 < bs.length := by omega
    obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
    rw [fromUtf8PureFuelBlk40_succ, hm.read_slice (idx + 2) hlt2, opt_bind_some]
    dsimp only [List.headD]; rw [cmn_sxtb_41_gt]; rw [List.drop_eq_getElem_cons hlt2] at hstep
    cases hc2 : isUtf8Cont (bs[idx + 2]'hlt2)
    · simp only [Bool.not_false, ↓reduceIte]; simp only [hc2, Bool.not_false, ↓reduceIte] at hstep
      exact blk48_eval symAddr ro sretPtr slicePtr bs idx hstep (by omega)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [hc2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
      rw [fromUtf8PureFuelBlk41_succ, bv64_add_ofNat_eq idx 3, conditionHolds_CS_subPState_toNat,
          bv64_ofNat_toNat_lt (k := idx + 3) (by have := hm.slice_len; omega), bv64_ofNat_toNat_lt hm.slice_len]
      by_cases hge3 : bs.length ≤ idx + 3
      · simp only [hge3, decide_true, ↓reduceIte]; rw [List.drop_eq_nil_iff.mpr hge3] at hstep
        refine blk51_eval symAddr ro sretPtr slicePtr bs idx (BitVec.ofNat 64 (idx + 3)) hstep ?_ (by omega)
        rw [truncate8_truncate32_ofNat]; unfold fromUtf8Junk17
        simp [show ¬ (idx + 1 ≥ bs.length) by omega, show ¬ (idx + 2 ≥ bs.length) by omega]
      · simp only [hge3, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hlt3 : idx + 3 < bs.length := by omega
        obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
        rw [fromUtf8PureFuelBlk42_succ, hm.read_slice (idx + 3) hlt3, opt_bind_some]
        dsimp only [List.headD]; rw [cmn_sxtb_40_lt]; rw [List.drop_eq_getElem_cons hlt3] at hstep
        cases hc3 : isUtf8Cont (bs[idx + 3]'hlt3)
        · simp only [Bool.false_eq_true, ↓reduceIte]; simp only [hc3, Bool.false_eq_true, ↓reduceIte] at hstep
          obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
          rw [fromUtf8PureFuelBlk43_succ]; exact blk54_eval symAddr ro sretPtr slicePtr bs idx hstep (by omega)
        · simp only [↓reduceIte]; simp only [hc3, ↓reduceIte] at hstep
          obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
          rw [fromUtf8PureFuelBlk2_succ, bv64_add_ofNat_eq (idx + 3) 1]
          exact ih (idx + 4) fuel (by omega) (by omega) hstep (by omega)

private theorem blk14_eval {symAddr : SymId → BitVec 64} {ro : List ReadRegion}
    {slicePtr sretPtr : BitVec 64} {bs : List (BitVec 8)}
    (hm : FromUtf8Mem symAddr ro slicePtr sretPtr bs) {idx fuel : Nat}
    (ih : Blk3IH symAddr ro slicePtr sretPtr bs idx) (hlt : idx < bs.length)
    (h80 : 0x80 ≤ (bs[idx]'hlt).toNat) (hval : utf8Validate bs = utf8ValidateAux idx (bs.drop idx))
    (hf : 16 * (bs.length - idx) + 22 ≤ fuel) :
    fromUtf8PureFuelBlk14 symAddr ro fuel (((bs[idx]'hlt).signExtend 32).zeroExtend 64) (symAddr 0)
      (BitVec.ofNat 64 idx) (BitVec.ofNat 64 bs.length) sretPtr slicePtr
      (fromUtf8X11 slicePtr) (fromUtf8X10 bs.length) [RWRegion.uninit sretPtr 24] =
      some (fromUtf8ExpectedRW sretPtr slicePtr bs) := by
  let b0 := bs[idx]'hlt
  have hb0_ge80 : 0x80 ≤ b0.toNat := h80
  obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
  rw [fromUtf8PureFuelBlk14_succ, and_ff_sxtb64 b0, truncate32_zext64, and_ff_sxtb32 b0,
      hm.read_table b0, opt_bind_some]; dsimp only [List.headD]; rw [conditionHolds_EQ_subPState]
  by_cases hf4 : 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4
  · rw [utf8WidthByte_eq_4 hf4]
    simp only [show ((4#8 : BitVec 8).zeroExtend 32 == 0x4#32) = true from rfl, ↓reduceIte]
    obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
    rw [fromUtf8PureFuelBlk25_succ, bv64_add_ofNat_eq idx 1, conditionHolds_CS_subPState_toNat,
        bv64_ofNat_toNat_lt (k := idx + 1) (by have := hm.slice_len; omega), bv64_ofNat_toNat_lt hm.slice_len]
    by_cases hge1 : bs.length ≤ idx + 1
    · simp only [hge1, decide_true, ↓reduceIte]
      exact blk51_eof1 symAddr ro sretPtr slicePtr bs hlt hge1 b0 rfl (by omega) hval (by omega)
        (by rw [zext32_zext64_truncate32, bv8_zext32_truncate8]; simp [show ¬ (0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF) by omega])
    · simp only [hge1, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hlt1 : idx + 1 < bs.length := by omega
      let b1 := bs[idx + 1]'hlt1
      have hdrop1 : bs.drop idx = b0 :: b1 :: bs.drop (idx + 2) := by
        rw [List.drop_eq_getElem_cons hlt, List.drop_eq_getElem_cons hlt1]
      have ⟨h4ok, h4err⟩ := utf8ValidateAux_4byte (idx := idx) (b0 := b0) (b1 := b1) (rest := bs.drop (idx + 2)) hf4
      obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
      rw [fromUtf8PureFuelBlk26_succ, hm.read_slice (idx + 1) hlt1, opt_bind_some]; dsimp only [List.headD]
      rw [zext32_zext64_truncate32, conditionHolds_EQ_subPState, bv8_zext32_eq_iff b0 0xf0#32 (by decide)]
      change (if decide (b0.toNat = 0xF0) = true then _ else _) = _
      by_cases hf0 : b0.toNat = 0xF0
      · simp only [hf0, decide_true, ↓reduceIte]
        obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
        rw [fromUtf8PureFuelBlk32_succ, zext32_zext64_truncate32, cond_sub_90_cc_30]
        change (if decide (0x90 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF) = true then _ else _) = _
        by_cases hb1 : 0x90 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF
        · simp only [hb1]
          exact blk39_eval hm ih hlt1 (hval.trans (by rw [hdrop1]; exact h4ok (.inl ⟨hf0, hb1⟩))) (by omega)
        · simp only [hb1, decide_false, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel); rw [fromUtf8PureFuelBlk33_succ]
          exact blk52_eval symAddr ro sretPtr slicePtr bs idx
            (hval.trans (by rw [hdrop1]; exact h4err (by rintro (⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩) <;> omega))) (by omega)
      · simp only [hf0, decide_false, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
        rw [fromUtf8PureFuelBlk27_succ, zext32_zext64_truncate32, zext32_zext64_truncate32,
            bv8_zext32_zext64 b1, sbfm_zext_byte0 b1, conditionHolds_NE_subPState,
            bv8_zext32_ne_iff b0 0xf4#32 (by decide)]
        change (if decide (b0.toNat ≠ 0xF4) = true then _ else _) = _
        by_cases hf4eq : b0.toNat = 0xF4
        · simp only [hf4eq, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
          rw [fromUtf8PureFuelBlk28_succ, truncate32_zext64, cmn_sxtb_71_le]
          by_cases hb1 : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0x8F
          · simp only [hb1]
            exact blk39_eval hm ih hlt1 (hval.trans (by rw [hdrop1]; exact h4ok (.inr (.inr ⟨hf4eq, hb1⟩)))) (by omega)
          · simp only [hb1, decide_false, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel); rw [fromUtf8PureFuelBlk29_succ]
            exact blk52_eval symAddr ro sretPtr slicePtr bs idx
              (hval.trans (by rw [hdrop1]; exact h4err (by rintro (⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩) <;> omega))) (by omega)
        · simp only [hf4eq, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
          obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
          rw [fromUtf8PureFuelBlk37_succ, zext32_zext64_truncate32, cond_sub_f1_hi_2]
          have hf13 : 0xF1 ≤ b0.toNat ∧ b0.toNat ≤ 0xF3 := by omega
          simp only [hf13]
          obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
          rw [fromUtf8PureFuelBlk38_succ, truncate32_zext64, cmn_sxtb_40_ge]
          cases hc1 : isUtf8Cont b1
          · simp only [Bool.not_false, ↓reduceIte]
            exact blk49_eval symAddr ro sretPtr slicePtr bs idx 1
              (hval.trans (by rw [hdrop1]; exact h4err (by rintro (⟨_, _⟩ | ⟨_, _, h⟩ | ⟨_, _⟩) <;> simp_all <;> omega))) (by omega)
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact blk39_eval hm ih hlt1 (hval.trans (by rw [hdrop1]; exact h4ok (.inr (.inl ⟨hf13.1, hf13.2, hc1⟩)))) (by omega)
  · have hw_ne4 : ((utf8WidthByte b0).zeroExtend 32 == 0x4#32) = false := by
      unfold utf8WidthByte; simp only [show ¬ (b0.toNat < 0x80) by omega, hf4, ↓reduceIte]
      split; · rfl
      · split <;> rfl
    simp only [hw_ne4, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
    rw [fromUtf8PureFuelBlk15_succ, zext32_zext64_truncate32, conditionHolds_EQ_subPState]
    by_cases he3 : 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF
    · rw [utf8WidthByte_eq_3 he3]
      simp only [show ((3#8 : BitVec 8).zeroExtend 32 == 0x3#32) = true from rfl, ↓reduceIte]
      obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
      rw [fromUtf8PureFuelBlk20_succ, bv64_add_ofNat_eq idx 1, conditionHolds_CS_subPState_toNat,
          bv64_ofNat_toNat_lt (k := idx + 1) (by have := hm.slice_len; omega), bv64_ofNat_toNat_lt hm.slice_len]
      by_cases hge1 : bs.length ≤ idx + 1
      · simp only [hge1, decide_true, ↓reduceIte]
        exact blk51_eof1 symAddr ro sretPtr slicePtr bs hlt hge1 b0 rfl (by omega) hval (by omega)
          (by rw [zext32_zext64_truncate32, bv8_zext32_truncate8]; simp [show ¬ (0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF) by omega])
      · simp only [hge1, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hlt1 : idx + 1 < bs.length := by omega
        let b1 := bs[idx + 1]'hlt1
        have hdrop1 : bs.drop idx = b0 :: b1 :: bs.drop (idx + 2) := by
          rw [List.drop_eq_getElem_cons hlt, List.drop_eq_getElem_cons hlt1]
        have ⟨h3ok, h3err⟩ := utf8ValidateAux_3byte (idx := idx) (b0 := b0) (b1 := b1) (rest := bs.drop (idx + 2)) he3
        obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
        rw [fromUtf8PureFuelBlk21_succ, hm.read_slice (idx + 1) hlt1, opt_bind_some]; dsimp only [List.headD]
        rw [zext32_zext64_truncate32, conditionHolds_EQ_subPState, bv8_zext32_eq_iff b0 0xe0#32 (by decide)]
        change (if decide (b0.toNat = 0xE0) = true then _ else _) = _
        by_cases he0 : b0.toNat = 0xE0
        · simp only [he0, decide_true, ↓reduceIte]
          obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
          rw [fromUtf8PureFuelBlk30_succ, zext32_zext64_truncate32, cond_and_e0_eq_a0]
          change (if decide (0xA0 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF) = true then _ else _) = _
          by_cases hb1 : 0xA0 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF
          · simp only [hb1]
            exact blk46_eval hm ih hlt1 (hval.trans (by rw [hdrop1]; exact h3ok (.inl ⟨he0, hb1⟩))) (by omega)
          · simp only [hb1, decide_false, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel); rw [fromUtf8PureFuelBlk31_succ]
            exact blk52_eval symAddr ro sretPtr slicePtr bs idx
              (hval.trans (by rw [hdrop1]; exact h3err (by rintro (⟨_, _⟩ | ⟨⟨_, _⟩ | ⟨_, _⟩, _⟩ | ⟨_, _⟩) <;> omega))) (by omega)
        · simp only [he0, decide_false, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
          rw [fromUtf8PureFuelBlk22_succ, zext32_zext64_truncate32, zext32_zext64_truncate32,
              bv8_zext32_zext64 b1, sbfm_zext_byte0 b1, conditionHolds_NE_subPState,
              bv8_zext32_ne_iff b0 0xed#32 (by decide)]
          change (if decide (b0.toNat ≠ 0xED) = true then _ else _) = _
          by_cases hed : b0.toNat = 0xED
          · simp only [hed, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
            rw [fromUtf8PureFuelBlk23_succ, truncate32_zext64, cmn_sxtb_61_le]
            by_cases hb1 : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0x9F
            · simp only [hb1]
              exact blk46_eval hm ih hlt1 (hval.trans (by rw [hdrop1]; exact h3ok (.inr (.inr ⟨hed, hb1⟩)))) (by omega)
            · simp only [hb1, decide_false, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel); rw [fromUtf8PureFuelBlk24_succ]
              exact blk52_eval symAddr ro sretPtr slicePtr bs idx
                (hval.trans (by rw [hdrop1]; exact h3err (by rintro (⟨_, _⟩ | ⟨⟨_, _⟩ | ⟨_, _⟩, _⟩ | ⟨_, _⟩) <;> omega))) (by omega)
          · simp only [hed, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
            obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
            rw [fromUtf8PureFuelBlk34_succ, zext32_zext64_truncate32, cond_sub_e1_cs_c]
            have h3mid : (0xE1 ≤ b0.toNat ∧ b0.toNat ≤ 0xEC) ∨ (0xEE ≤ b0.toNat ∧ b0.toNat ≤ 0xEF) := by omega
            by_cases he1c : 0xE1 ≤ b0.toNat ∧ b0.toNat ≤ 0xEC
            · simp only [he1c]
              obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
              rw [fromUtf8PureFuelBlk35_succ, truncate32_zext64, cmn_sxtb_40_lt]
              cases hc1 : isUtf8Cont b1
              · simp only [Bool.false_eq_true, ↓reduceIte]
                obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel); rw [fromUtf8PureFuelBlk36_succ]
                exact blk52_eval symAddr ro sretPtr slicePtr bs idx
                  (hval.trans (by rw [hdrop1]; exact h3err (by rintro (⟨_, _⟩ | ⟨_, h⟩ | ⟨_, _⟩) <;> simp_all <;> omega))) (by omega)
              · simp only [↓reduceIte]
                exact blk46_eval hm ih hlt1 (hval.trans (by rw [hdrop1]; exact h3ok (.inr (.inl ⟨h3mid, hc1⟩)))) (by omega)
            · simp only [he1c, not_false_eq_true, decide_true, ↓reduceIte]
              obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
              rw [fromUtf8PureFuelBlk44_succ, zext32_zext64_truncate32, cond_and_fe_ne_ee]
              have heef : 0xEE ≤ b0.toNat ∧ b0.toNat ≤ 0xEF := by omega
              simp only [heef]
              obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
              rw [fromUtf8PureFuelBlk45_succ, truncate32_zext64, cmn_sxtb_40_ge]
              cases hc1 : isUtf8Cont b1
              · simp only [Bool.not_false, ↓reduceIte]
                exact blk49_eval symAddr ro sretPtr slicePtr bs idx 1
                  (hval.trans (by rw [hdrop1]; exact h3err (by rintro (⟨_, _⟩ | ⟨_, h⟩ | ⟨_, _⟩) <;> simp_all <;> omega))) (by omega)
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                exact blk46_eval hm ih hlt1 (hval.trans (by rw [hdrop1]; exact h3ok (.inr (.inl ⟨h3mid, hc1⟩)))) (by omega)
    · have hw_ne3 : ((utf8WidthByte b0).zeroExtend 32 == 0x3#32) = false := by
        unfold utf8WidthByte; simp only [show ¬ (b0.toNat < 0x80) by omega, he3, hf4, ↓reduceIte]; split <;> rfl
      simp only [hw_ne3, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
      rw [fromUtf8PureFuelBlk16_succ, zext32_zext64_truncate32, conditionHolds_NE_subPState]
      by_cases hc2 : 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF
      · rw [utf8WidthByte_eq_2 hc2]
        simp only [show ((2#8 : BitVec 8).zeroExtend 32 != 0x2#32) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
        rw [fromUtf8PureFuelBlk17_succ, bv64_add_ofNat_eq idx 1, conditionHolds_CS_subPState_toNat,
            bv64_ofNat_toNat_lt (k := idx + 1) (by have := hm.slice_len; omega), bv64_ofNat_toNat_lt hm.slice_len]
        by_cases hge1 : bs.length ≤ idx + 1
        · simp only [hge1, decide_true, ↓reduceIte]
          exact blk51_eof1 symAddr ro sretPtr slicePtr bs hlt hge1 b0 rfl (by omega) hval (by omega)
            (by rw [truncate8_truncate32_ofNat]; simp [hc2])
        · simp only [hge1, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hlt1 : idx + 1 < bs.length := by omega
          let b1 := bs[idx + 1]'hlt1
          obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
          rw [fromUtf8PureFuelBlk18_succ, hm.read_slice (idx + 1) hlt1, opt_bind_some]
          dsimp only [List.headD]; rw [cmn_sxtb_41_le]
          have hdrop1 : bs.drop idx = b0 :: b1 :: bs.drop (idx + 2) := by
            rw [List.drop_eq_getElem_cons hlt, List.drop_eq_getElem_cons hlt1]
          cases hc1 : isUtf8Cont b1
          · simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel); rw [fromUtf8PureFuelBlk19_succ]
            exact blk52_eval symAddr ro sretPtr slicePtr bs idx
              (by rw [hval, hdrop1]; conv => lhs; unfold utf8ValidateAux
                  unfold utf8StepChar; simp [show ¬ (b0.toNat < 0x80) by omega, hc2, hc1]) (by omega)
          · simp only [↓reduceIte]
            obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
            rw [fromUtf8PureFuelBlk2_succ, bv64_add_ofNat_eq (idx + 1) 1]
            exact ih (idx + 2) fuel (by omega) (by omega)
              (by rw [hval, hdrop1]; conv => lhs; unfold utf8ValidateAux
                  unfold utf8StepChar; simp [show ¬ (b0.toNat < 0x80) by omega, hc2, hc1]) (by omega)
      · rw [utf8WidthByte_eq_0 hb0_ge80 hc2 he3 hf4]
        simp only [show ((0#8 : BitVec 8).zeroExtend 32 != 0x2#32) = true from rfl, ↓reduceIte]
        exact blk52_eval symAddr ro sretPtr slicePtr bs idx
          (by rw [hval, List.drop_eq_getElem_cons hlt]; conv => lhs; unfold utf8ValidateAux
              change match utf8StepChar (b0 :: bs.drop (idx + 1)) with | _ => _ = _
              rw [utf8StepChar_invalid_lead ⟨hb0_ge80, by omega⟩]) (by omega)

/-! ## 4. Main Loop Induction & Top-Level `from_utf8_sym_ok` -/

private theorem blk4_and_blk3_loop {symAddr : SymId → BitVec 64} {ro : List ReadRegion}
    {slicePtr sretPtr : BitVec 64} {bs : List (BitVec 8)}
    (hm : FromUtf8Mem symAddr ro slicePtr sretPtr bs) :
    ∀ (rem idx : Nat), idx + rem = bs.length →
      utf8Validate bs = utf8ValidateAux idx (bs.drop idx) →
      (∀ fuel, 16 * rem + 24 ≤ fuel → Blk3Ok symAddr ro slicePtr sretPtr bs idx fuel) ∧
      (idx < bs.length → ∀ fuel, 16 * rem + 23 ≤ fuel →
        fromUtf8PureFuelBlk4 symAddr ro fuel slicePtr (BitVec.ofNat 64 idx) (symAddr 0)
          (fromUtf8X11 slicePtr) (BitVec.ofNat 64 bs.length) (fromUtf8X10 bs.length) sretPtr
          [RWRegion.uninit sretPtr 24] = some (fromUtf8ExpectedRW sretPtr slicePtr bs)) := by
  intro rem; induction rem using Nat.strongRecOn with
  | ind rem rec =>
    intro idx hrem hval
    have hblk4 : idx < bs.length → ∀ fuel, 16 * rem + 23 ≤ fuel →
        fromUtf8PureFuelBlk4 symAddr ro fuel slicePtr (BitVec.ofNat 64 idx) (symAddr 0)
          (fromUtf8X11 slicePtr) (BitVec.ofNat 64 bs.length) (fromUtf8X10 bs.length) sretPtr
          [RWRegion.uninit sretPtr 24] = some (fromUtf8ExpectedRW sretPtr slicePtr bs) := by
      intro hlt fuel hf
      have ihStrict : Blk3IH symAddr ro slicePtr sretPtr bs idx :=
        fun idx' fuel' hgt hle' hval' hf' => (rec (bs.length - idx') (by omega) idx' (by omega) hval').1 fuel' hf'
      obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
      rw [fromUtf8PureFuelBlk4_succ, hm.read_slice idx hlt, opt_bind_some]
      dsimp only [List.headD]; rw [sxtb32_zext64_getLsbD31]
      cases hb : (bs[idx]'hlt).getLsbD 7
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hval1 : utf8Validate bs = utf8ValidateAux (idx + 1) (bs.drop (idx + 1)) := by
          rw [hval, List.drop_eq_getElem_cons hlt, utf8ValidateAux_step_ascii (byte_lt80_of_getLsbD7_false hb)]
        obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
        rw [fromUtf8PureFuelBlk5_succ]
        cases Arm64.ConditionHolds .EQ (AtomSep.logicalPState
            (((fromUtf8X11 slicePtr).truncate 32 - (BitVec.ofNat 64 idx).truncate 32).zeroExtend 64 &&& 7#64))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
          rw [fromUtf8PureFuelBlk6_succ, bv64_add_ofNat_eq idx 1]
          exact ihStrict (idx + 1) fuel (by omega) (by omega) hval1 (by omega)
        · simp only [↓reduceIte]
          exact blk8_swar_loop hm idx ihStrict rem idx fuel (Nat.le_refl idx) hrem (fun _ _ => hb) hval (by simp; omega)
      · simp only [↓reduceIte]
        exact blk14_eval hm ihStrict hlt (byte_ge80_of_getLsbD7_true hb) hval (by omega)
    refine ⟨fun fuel hf => ?_, hblk4⟩
    obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ fuel)
    dsimp only [Blk3Ok]
    rw [fromUtf8PureFuelBlk3_succ, conditionHolds_CS_subPState_toNat,
        bv64_ofNat_toNat_lt (k := idx) (by have := hm.slice_len; omega), bv64_ofNat_toNat_lt hm.slice_len]
    by_cases hge : bs.length ≤ idx
    · simp only [hge, decide_true, ↓reduceIte]
      exact blk50_eval symAddr ro sretPtr slicePtr bs
        (by rw [hval, List.drop_eq_nil_iff.mpr hge]; unfold utf8ValidateAux; rfl) (by omega)
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hblk4 (by omega) fuel (by omega)

private theorem fromUtf8PureFuel_correct {symAddr : SymId → BitVec 64} {ro : List ReadRegion}
    {slicePtr sretPtr : BitVec 64} {bs : List (BitVec 8)}
    (hm : FromUtf8Mem symAddr ro slicePtr sretPtr bs) :
    fromUtf8PureFuel symAddr ro (16 * bs.length + 32) sretPtr slicePtr (BitVec.ofNat 64 bs.length)
      [RWRegion.uninit sretPtr 24] = some (fromUtf8ExpectedRW sretPtr slicePtr bs) := by
  dsimp only [fromUtf8PureFuel]; rw [fromUtf8PureFuelBlk0_succ]
  rw [show (if Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 bs.length) 0xf#64) then 0#64
        else BitVec.ofNat 64 bs.length - 0xf#64) = fromUtf8X10 bs.length from by
      rw [conditionHolds_CC_subPState_toNat]; rfl]
  by_cases hlen0 : bs.length = 0
  · simp only [hlen0, beq_self_eq_true, ↓reduceIte]
    simpa [hlen0] using blk50_eval symAddr ro sretPtr slicePtr bs
      (by rw [List.eq_nil_of_length_eq_zero hlen0]; unfold utf8Validate utf8ValidateAux; rfl)
      (Nat.succ_le_succ (Nat.zero_le _))
  · have hne0 : (BitVec.ofNat 64 bs.length == 0#64) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; have ht := congrArg BitVec.toNat h
      rw [bv64_ofNat_toNat_lt hm.slice_len] at ht; exact hlen0 ht
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    rw [fromUtf8PureFuelBlk1_succ, show (0#64 : BitVec 64) ||| 0#64 = BitVec.ofNat 64 0 from rfl,
        show symAddr 0 + BitVec.ofInt 64 0 = symAddr 0 from BitVec.add_zero _]
    exact (blk4_and_blk3_loop hm bs.length 0 (by omega) rfl).2 (by omega) _ (by omega)

private theorem ptsTo_split_byte (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    {i : Nat} (hi : i < bs.length) (hb : p.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo p dq bs ⊢ ptsTo (p + BitVec.ofNat 64 i) dq [bs[i]'hi] ∗
      (ptsTo p dq (bs.take i) ∗ ptsTo (p + BitVec.ofNat 64 i + 1#64) dq (bs.drop (i + 1))) := by
  have hdecomp : bs = bs.take i ++ [bs[i]'hi] ++ bs.drop (i + 1) := by
    rw [List.append_assoc]; exact (List.take_append_drop i bs).symm.trans (by rw [List.drop_eq_getElem_cons hi]; rfl)
  conv => lhs; rw [hdecomp]
  rw [ptsTo_append (by simp; omega), ptsTo_append (by simp; omega),
      List.length_take_of_le (by omega), List.length_append, List.length_take_of_le (by omega),
      show ([bs[i]'hi] : List (BitVec 8)).length = 1 from rfl,
      show p + BitVec.ofNat 64 (i + 1) = p + BitVec.ofNat 64 i + 1#64 from by rw [← bv64_add_ofNat_eq, BitVec.add_assoc]]
  sep_cancel

private theorem ptsTo_overlap_agree {p1 p2 : BitVec 64} {dq1 dq2 : Dfrac} {bs1 bs2 : List (BitVec 8)}
    (hb1 : p1.toNat + bs1.length ≤ 2 ^ 64) (hb2 : p2.toNat + bs2.length ≤ 2 ^ 64) :
    (ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2) ⊢
      ⌜∀ (i j : Nat) (hi : i < bs1.length) (hj : j < bs2.length),
        p1 + BitVec.ofNat 64 i = p2 + BitVec.ofNat 64 j → bs1[i]'hi = bs2[j]'hj⌝ := by
  by_cases h : ∀ (i j : Nat) (hi : i < bs1.length) (hj : j < bs2.length),
      p1 + BitVec.ofNat 64 i = p2 + BitVec.ofNat 64 j → bs1[i]'hi = bs2[j]'hj
  · exact AtomSep.pure_intro h
  · rcases Classical.not_forall.mp h with ⟨i, h⟩; rcases Classical.not_forall.mp h with ⟨j, h⟩
    rcases Classical.not_forall.mp h with ⟨hi, h⟩; rcases Classical.not_forall.mp h with ⟨hj, h⟩
    rcases Classical.not_imp.mp h with ⟨heq, hne⟩
    refine Entails.trans (sepConj_mono (ptsTo_split_byte p1 dq1 bs1 hi hb1) (ptsTo_split_byte p2 dq2 bs2 hj hb2)) ?_
    rw [heq]
    refine Entails.trans (Q := (ptsTo (p2 + BitVec.ofNat 64 j) dq1 [bs1[i]'hi] ∗
        ptsTo (p2 + BitVec.ofNat 64 j) dq2 [bs2[j]'hj]) ∗
        ((ptsTo p1 dq1 (bs1.take i) ∗ ptsTo (p2 + BitVec.ofNat 64 j + 1#64) dq1 (bs1.drop (i + 1))) ∗
         (ptsTo p2 dq2 (bs2.take j) ∗ ptsTo (p2 + BitVec.ofNat 64 j + 1#64) dq2 (bs2.drop (j + 1)))))
      (by sep_cancel) ?_
    refine Entails.trans (sepConj_mono_left _ (AtomSep.ptsTo_agree (by rfl))) ?_
    exact pure_sepConj_elim_left fun hlist => (hne (List.cons.inj hlist).1).elim

theorem from_utf8_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (slicePtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr fromUtf8Sym) ctx (fromUtf8Spec slicePtr sretPtr dq bs) := by
  rw [hpl.sym_from_utf8]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have htbl : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  let tblAtom := lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom
  let tblAddr := pl.atomAddr tblAtom.id
  let roOf : MachineRegs → List SepRegion := fun _ => [(slicePtr, dq, bs), (tblAddr, .discarded, tblAtom.bytes)]
  let rwIn : MachineRegs → List RWRegion := fun _ => [RWRegion.uninit sretPtr 24]
  let rwOut : MachineRegs → List RWRegion := fun _ => fromUtf8ExpectedRW sretPtr slicePtr bs
  let preP : MachineRegs → Prop := fun rb =>
    rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧ rb.x8 = sretPtr ∧
    slicePtr ≠ 0#64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
    (∀ off w, 0 < w → off + w ≤ bs.length → ¬ ((slicePtr + BitVec.ofNat 64 off - sretPtr).toNat + w ≤ 24)) ∧
    (∀ off w, 0 < w → off + w ≤ 256 → ¬ ((tblAddr + BitVec.ofNat 64 off - sretPtr).toNat + w ≤ 24)) ∧
    (∀ (i j : Nat) (hi : i < bs.length) (hj : j < tblAtom.bytes.length),
      slicePtr + BitVec.ofNat 64 i = tblAddr + BitVec.ofNat 64 j → bs[i]'hi = tblAtom.bytes[j]'hj)
  have hsound := liftFnAtom_state_sret_void_sound (onExit := onExit)
    rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom fromUtf8MachCFG fromUtf8Hints fromUtf8IR 2
    preP roOf rwIn rwOut (fun _ => 16 * bs.length + 32)
    hcode fromUtf8_decompiled fromUtf8_all64 rfl rfl rfl ⟨fun _ => rfl, fun _ _ => rfl⟩
    (fun rb ⟨hx0, hx1, hx8, hslice_nz, hslice_bd, hno1, hno2, hagree⟩ => by
      have hlen64 : bs.length < 2 ^ 64 := by
        have hpos : 0 < slicePtr.toNat := Classical.byContradiction fun h0 =>
          hslice_nz (BitVec.eq_of_toNat_eq (by simp; omega))
        omega
      have hsym0 : symAddrOfSigs pl fromUtf8MachCFG.symSigs 0 = tblAddr := BitVec.add_zero _
      have hmem : FromUtf8Mem (symAddrOfSigs pl fromUtf8MachCFG.symSigs)
          (sepRegionsToMem (roOf rb)) slicePtr sretPtr bs := by
        refine ⟨hlen64, ?_, ?_, ?_⟩
        · intro idx hlt
          dsimp only [readStateMem, readRWRegions, RWRegion.uninit, roOf, sepRegionsToMem, List.map]
          simp only [List.length_replicate, MemWidth.bytes, hno1 idx 1 (by omega) (by omega),
            decide_false, Bool.false_eq_true, ↓reduceIte]
          dsimp only [readMemRegions]; rw [bv_sub_add_cancel_right, bv64_ofNat_toNat_lt (by omega)]
          simp only [MemWidth.bytes, show idx + 1 ≤ bs.length by omega, decide_true, ↓reduceIte]
          dsimp only [AtomSep.Pure.readSlice]; rw [List.drop_eq_getElem_cons hlt]; rfl
        · intro idx h16
          dsimp only [readStateMem16, readRWRegions16, RWRegion.uninit, roOf, sepRegionsToMem, List.map]
          simp only [List.length_replicate, hno1 idx 16 (by omega) h16, decide_false, Bool.false_eq_true, ↓reduceIte]
          dsimp only [readMemRegions16]; rw [bv_sub_add_cancel_right, bv64_ofNat_toNat_lt (by omega)]
          simp only [h16, decide_true, ↓reduceIte]; rfl
        · intro b; have hb := b.isLt
          have hbv : b.zeroExtend 64 = BitVec.ofNat 64 b.toNat :=
            BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat])
          rw [hsym0, hbv]
          dsimp only [readStateMem, readRWRegions, RWRegion.uninit, roOf, sepRegionsToMem, List.map]
          simp only [List.length_replicate, MemWidth.bytes, hno2 b.toNat 1 (by omega) (by omega),
            decide_false, Bool.false_eq_true, ↓reduceIte]
          dsimp only [readMemRegions]
          by_cases hhit : (tblAddr + BitVec.ofNat 64 b.toNat - slicePtr).toNat + 1 ≤ bs.length
          · simp only [MemWidth.bytes, hhit, decide_true, ↓reduceIte]
            let off := (tblAddr + BitVec.ofNat 64 b.toNat - slicePtr).toNat
            have hoff_lt : off < bs.length := by omega
            have heq_addr : slicePtr + BitVec.ofNat 64 off = tblAddr + BitVec.ofNat 64 b.toNat := by
              rw [show BitVec.ofNat 64 off = tblAddr + BitVec.ofNat 64 b.toNat - slicePtr from
                BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]),
                BitVec.add_comm, BitVec.sub_add_cancel]
            dsimp only [AtomSep.Pure.readSlice]; rw [List.drop_eq_getElem_cons hoff_lt]
            change some [bs[off]'hoff_lt] = some [utf8WidthByte b]
            rw [hagree off b.toNat hoff_lt (by rw [utf8_table_length]; exact hb) heq_addr, utf8_table_byte]
          · simp only [MemWidth.bytes, hhit, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [bv_sub_add_cancel_right, bv64_ofNat_toNat_lt (by omega)]
            simp only [show b.toNat + 1 ≤ tblAtom.bytes.length by rw [utf8_table_length]; omega, decide_true, ↓reduceIte]
            dsimp only [AtomSep.Pure.readSlice]
            rw [List.drop_eq_getElem_cons (by rw [utf8_table_length]; exact hb)]
            change some [tblAtom.bytes[b.toNat]'(by rw [utf8_table_length]; exact hb)] = some [utf8WidthByte b]
            rw [utf8_table_byte]
      change VDec.Extract.evalStateFuel fromUtf8IR (symAddrOfSigs pl fromUtf8MachCFG.symSigs)
        (sepRegionsToMem (roOf rb)) (16 * bs.length + 32) fromUtf8IR.entry
        [.i64 rb.x8, .i64 rb.x0, .i64 rb.x1] [RWRegion.uninit sretPtr 24] =
        some ([], fromUtf8ExpectedRW sretPtr slicePtr bs)
      rw [hx0, hx1, hx8]
      exact fromUtf8PureFuel_eq_some _ _ _ _ _ _ _ (fromUtf8PureFuel_correct hmem))
  refine abiCallOk_of_stateVoid_spec_conseq_ctx (onExit := onExit) (Nat.le_refl 0) ?_ ?_ hsound
  · intro rb; dsimp only [fromUtf8Spec, rwIn, roOf, rwRegionsOwn, regionsOwn, RWRegion.uninit]
    have htbl_pts : ctx ⊢ ptsTo tblAddr .discarded tblAtom.bytes := by
      have h := AtomSep.ObjLink.roDataAtomLoaded_extract_slice
        (atom := lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom) (pl := pl) (off := 0) (len := 256)
        (by decide) rfl (by rw [utf8_table_length]; rfl)
      rw [BitVec.add_zero, List.drop_zero,
          List.take_of_length_le (by rw [utf8_table_length]; exact Nat.le_refl 256)] at h
      exact Entails.trans htbl h
    refine Entails.trans (sepConj_mono_left _
      (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ htbl_pts))) ?_
    refine Entails.trans (Q := ⌜rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
        rb.x8 = sretPtr ∧ slicePtr ≠ 0#64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
        sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
        (rwBytesOwn sretPtr (List.replicate 24 none) ∗ ptsTo slicePtr dq bs ∗
          ptsTo tblAddr .discarded tblAtom.bytes)) ?_ ?_
    · refine Entails.trans (Q := ⌜rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
        rb.x8 = sretPtr ∧ slicePtr ≠ 0#64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
        sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
        (ptsToUninit sretPtr 24 ∗ ptsTo slicePtr dq bs ∗ ptsTo tblAddr .discarded tblAtom.bytes) ∗ ctx)
        (by sep_cancel) ?_
      exact sepConj_mono_right _ (Entails.trans (AtomSep.sepConj_elim_left _ _)
        (sepConj_mono_left _ (ptsToUninit_to_rwBytesOwn sretPtr 24)))
    · refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx8, hsnz, hsbd, _, _, _⟩ => ?_
      have hno1_ent : (rwBytesOwn sretPtr (List.replicate 24 none) ∗ ptsTo slicePtr dq bs) ⊢
          ⌜∀ off w, 0 < w → off + w ≤ bs.length →
            ¬ ((slicePtr + BitVec.ofNat 64 off - sretPtr).toNat + w ≤ 24)⌝ ∗
          (rwBytesOwn sretPtr (List.replicate 24 none) ∗ ptsTo slicePtr dq bs) :=
        AtomSep.assert_pure_left (by
          simpa [List.length_replicate] using
            rwBytesOwn_ptsTo_noOverlap sretPtr (List.replicate 24 none) slicePtr dq bs)
      have hno2_ent : (rwBytesOwn sretPtr (List.replicate 24 none) ∗ ptsTo tblAddr .discarded tblAtom.bytes) ⊢
          ⌜∀ off w, 0 < w → off + w ≤ 256 →
            ¬ ((tblAddr + BitVec.ofNat 64 off - sretPtr).toNat + w ≤ 24)⌝ ∗
          (rwBytesOwn sretPtr (List.replicate 24 none) ∗ ptsTo tblAddr .discarded tblAtom.bytes) :=
        AtomSep.assert_pure_left (by
          have h := rwBytesOwn_ptsTo_noOverlap sretPtr (List.replicate 24 none) tblAddr .discarded tblAtom.bytes
          rw [List.length_replicate, utf8_table_length] at h; exact h)
      have hagr_ent : (ptsTo slicePtr dq bs ∗ ptsTo tblAddr .discarded tblAtom.bytes) ⊢
          ⌜∀ (i j : Nat) (hi : i < bs.length) (hj : j < tblAtom.bytes.length),
            slicePtr + BitVec.ofNat 64 i = tblAddr + BitVec.ofNat 64 j → bs[i]'hi = tblAtom.bytes[j]'hj⌝ ∗
          (ptsTo slicePtr dq bs ∗ ptsTo tblAddr .discarded tblAtom.bytes) :=
        AtomSep.assert_pure_left (ptsTo_overlap_agree hsbd (by rw [utf8_table_length]; exact hpl.utf8_table_bound))
      refine Entails.trans (Q := (rwBytesOwn sretPtr (List.replicate 24 none) ∗ ptsTo slicePtr dq bs) ∗
          ptsTo tblAddr .discarded tblAtom.bytes) (by sep_cancel) ?_
      refine Entails.trans (sepConj_mono_left _ hno1_ent) ?_; rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hno1 => ?_
      refine Entails.trans (Q := (rwBytesOwn sretPtr (List.replicate 24 none) ∗
          ptsTo tblAddr .discarded tblAtom.bytes) ∗ ptsTo slicePtr dq bs) (by sep_cancel) ?_
      refine Entails.trans (sepConj_mono_left _ hno2_ent) ?_; rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hno2 => ?_
      refine Entails.trans (Q := (ptsTo slicePtr dq bs ∗ ptsTo tblAddr .discarded tblAtom.bytes) ∗
          rwBytesOwn sretPtr (List.replicate 24 none)) (by sep_cancel) ?_
      refine Entails.trans (sepConj_mono_left _ hagr_ent) ?_; rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hagr => ?_
      exact pure_sepConj_intro_left ⟨hx0, hx1, hx8, hsnz, hsbd, hno1, hno2, hagr⟩ (by sep_cancel)
  · intro _ _; dsimp only [fromUtf8Spec, rwOut, roOf, regionsOwn]
    exact Entails.trans (sepConj_mono (rwOut_to_resultOwn sretPtr slicePtr bs)
      (sepConj_mono_right _ (AtomSep.sepConj_elim_right _ _))) (by sep_cancel)

end LibsignalBinary.Proofs.Runtime.Utf8Step
