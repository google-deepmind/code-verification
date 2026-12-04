/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledStale -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledSelf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom -- proof-setup: allow-public-import

/-!
# `States::recv` `Ct1Sampled` Join Sub-Atoms, Helpers & `0x2564` Error (`StatesRecvArmCt1SampledJoinAux`)

Sub-atom windows (`0x2564`, `0x278c`, `0x2b28`), ownership conversion & `JoinStackReadOwn` helpers,
and `ct1Sampled_err_reaches` (`0x2564..0x2580 -> 0x2d84`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledJoinAux

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  CalleeSavedPreserved MachineRegs regsOwn StackBelow Reaches SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  sepConj_assoc sepConj_comm sepConj_elim_right sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro bupd_mono bupd_trans bupd_frame_l bupd_frame_r
)
open Carbon.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error MlKem Message PolyEncoder PolyDecoder States spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  extMemcpySym extMaxLogLevelFilterSym vecNoneNicheWord
  PointSliceOwn PolySliceOwn PolyEncoderOwn SortedSetSliceOwn PolyDecoderOwn
  SpqrErrorOwn MessageOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesOwn dropGlueSpec_frameX16 dropGlueSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom OptEpochSecretOwn StatesRecvResultOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement LogFilterOff dropGluePoly16Atom dropGlueSortedSet16Atom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (SpqrChunkedRecvContracts)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
  sp_sub_add_bnd_al8 add_ofNat_align8 leBytes64_length leBytes128_length
  leBytes64_word64_exact leBytes128_word128_exact leBytes128_pair_32
  ptsTo_merge_zero ptsTo_merge_off
  reaches_open_exists reaches_pure_focus reaches_mat_uninit_focus
  reaches_split_uninit_focus reaches_bupd_focus
  bupd_uninit_ptsTo bupd_uninit_u64 bupd_uninit_join_zero bupd_uninit_join_off
  pack_err_result pack_optEpochSecret_none
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_veneer_none
  checkSubCodeAtom reaches_with_subAtom
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (
  spF_mod16 FrameSavedOwn EpilogueStageOwn
  epilogueStateBytes epilogueStateBytes_length states_recv_apply_ret states_recv_ok_epilogue
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledStale (
  le_max_chain PolyEncBodyOwn polyEncTagWord
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledSelf (
  Ct1TailLayout readSlice_zero_pair64 readSlice_zero_pair128
)

attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30

/-! ## 1. Sub-Atom Windows (`0x2564..0x2584`, `0x278c..0x2a28`, `0x2b28..0x2b54`) -/

@[expose] def ct1SampledErrSubAtom : CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0x2564 }, align := 4
    bytes := [
      0x20#8, 0x23#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x43#8, 0x2a#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0x08#8, 0x00#8, 0x80#8, 0x92#8, 0x7c#8, 0x52#8, 0x01#8, 0xa9#8, 0x68#8, 0x6e#8, 0x00#8, 0xa9#8, 0x01#8, 0x02#8, 0x00#8, 0x14#8 ]
    relocs := [
      { offset := 0x4, kind := .call26, target := .atom dropGluePoly16Atom.id 0, addend := 0 },
      { offset := 0xc, kind := .call26, target := .atom dropGlueSortedSet16Atom.id 0, addend := 0 } ] }

set_option maxRecDepth 80000 in
theorem ct1SampledErrSubAtom_ok :
    checkSubCodeAtom statesRecvAtom ct1SampledErrSubAtom 0x2564 = true := by decide

@[expose] def ct1SampledJoinSubAtom : CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0x278c }, align := 4
    bytes := [
      0xe0#8, 0x63#8, 0x32#8, 0x91#8, 0xe1#8, 0x83#8, 0x0e#8, 0x91#8, 0x02#8, 0x2f#8, 0x80#8, 0x52#8, 0xf4#8, 0x83#8, 0x0e#8, 0x91#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x88#8, 0xe2#8, 0x05#8, 0x91#8, 0xbf#8, 0x02#8, 0x00#8, 0xf1#8, 0xe9#8, 0x9f#8, 0x42#8, 0xf9#8,
      0x00#8, 0x05#8, 0x40#8, 0xad#8, 0xe8#8, 0x07#8, 0x9f#8, 0x1a#8, 0xa8#8, 0x02#8, 0x08#8, 0xcb#8, 0xe9#8, 0x4b#8, 0x06#8, 0xf9#8,
      0x1f#8, 0x05#8, 0x00#8, 0xf1#8, 0xe0#8, 0x1f#8, 0x83#8, 0x3d#8, 0xe1#8, 0x23#8, 0x83#8, 0x3d#8, 0x2c#8, 0x02#8, 0x00#8, 0x54#8,
      0xf4#8, 0x13#8, 0x40#8, 0xf9#8, 0xe9#8, 0x63#8, 0x32#8, 0x91#8, 0xc8#8, 0x06#8, 0x00#8, 0xb5#8, 0xe0#8, 0x1b#8, 0xc3#8, 0x3d#8,
      0xe0#8, 0x43#8, 0x08#8, 0x91#8, 0xe1#8, 0x63#8, 0x32#8, 0x91#8, 0x02#8, 0x2f#8, 0x80#8, 0x52#8, 0xe0#8, 0xe7#8, 0x80#8, 0x3d#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x1f#8, 0xc3#8, 0x3d#8, 0xe1#8, 0x23#8, 0xc3#8, 0x3d#8, 0x16#8, 0x00#8, 0x80#8, 0x92#8,
      0xe8#8, 0x4b#8, 0x46#8, 0xf9#8, 0xe0#8, 0x07#8, 0x0f#8, 0xad#8, 0xe8#8, 0x03#8, 0x01#8, 0xf9#8, 0x4f#8, 0x00#8, 0x00#8, 0x14#8,
      0xf4#8, 0x13#8, 0x40#8, 0xf9#8, 0x1f#8, 0x09#8, 0x00#8, 0xf1#8, 0xe8#8, 0x63#8, 0x32#8, 0x91#8, 0x01#8, 0x0c#8, 0x00#8, 0x54#8,
      0xe0#8, 0x1b#8, 0xc3#8, 0x3d#8, 0x01#8, 0x01#8, 0xc0#8, 0x3d#8, 0xe8#8, 0x57#8, 0x46#8, 0xf9#8, 0xe0#8, 0xbb#8, 0x83#8, 0x3d#8,
      0xe1#8, 0xeb#8, 0x80#8, 0x3d#8, 0xe8#8, 0xdb#8, 0x01#8, 0xf9#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x40#8, 0xf9#8,
      0x1f#8, 0x09#8, 0x00#8, 0xf1#8, 0xa9#8, 0x02#8, 0x00#8, 0x54#8 ]
    relocs := [
      { offset := 0x10, kind := .call26, target := .sym extMemcpySym false, addend := 0 },
      { offset := 0x60, kind := .call26, target := .sym extMemcpySym false, addend := 0 },
      { offset := 0xa8, kind := .adrpHi21, target := .sym extMaxLogLevelFilterSym false, addend := 0 },
      { offset := 0xac, kind := .ldst64Lo12, target := .sym extMaxLogLevelFilterSym false, addend := 0 } ] }

set_option maxRecDepth 80000 in
theorem ct1SampledJoinSubAtom_ok :
    checkSubCodeAtom statesRecvAtom ct1SampledJoinSubAtom 0x278c = true := by decide

@[expose] def ct1SampledJoinLogCSubAtom : CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0x2894 }, align := 4
    bytes := [
      0xe0#8, 0xbb#8, 0xc3#8, 0x3d#8, 0xe1#8, 0xeb#8, 0xc0#8, 0x3d#8, 0x16#8, 0x00#8, 0x80#8, 0x92#8, 0xe8#8, 0xdb#8, 0x41#8, 0xf9#8,
      0x55#8, 0x01#8, 0x80#8, 0x52#8, 0x24#8, 0x00#8, 0x00#8, 0x14#8, 0xe0#8, 0x1b#8, 0xc3#8, 0x3d#8, 0x21#8, 0x01#8, 0xc0#8, 0x3d#8,
      0xe8#8, 0x57#8, 0x46#8, 0xf9#8, 0xe0#8, 0xbb#8, 0x83#8, 0x3d#8, 0xe1#8, 0xeb#8, 0x80#8, 0x3d#8, 0xe8#8, 0xdb#8, 0x01#8, 0xf9#8,
      0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x40#8, 0xf9#8, 0x1f#8, 0x09#8, 0x00#8, 0xf1#8, 0xa9#8, 0x02#8, 0x00#8, 0x54#8 ]
    relocs := [
      { offset := 0x30, kind := .adrpHi21, target := .sym extMaxLogLevelFilterSym false, addend := 0 },
      { offset := 0x34, kind := .ldst64Lo12, target := .sym extMaxLogLevelFilterSym false, addend := 0 } ] }

set_option maxRecDepth 80000 in
theorem ct1SampledJoinLogCSubAtom_ok :
    checkSubCodeAtom statesRecvAtom ct1SampledJoinLogCSubAtom 0x2894 = true := by decide

@[expose] def ct1SampledJoin2924SubAtom : CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0x2924 }, align := 4
    bytes := [
      0xe0#8, 0xbb#8, 0xc3#8, 0x3d#8, 0xe1#8, 0xeb#8, 0xc0#8, 0x3d#8, 0x16#8, 0x00#8, 0x80#8, 0x92#8, 0xe8#8, 0xdb#8, 0x41#8, 0xf9#8,
      0x75#8, 0x01#8, 0x80#8, 0x52#8, 0xe0#8, 0xe7#8, 0x80#8, 0x3d#8, 0xe1#8, 0x87#8, 0x80#8, 0x3d#8, 0xe8#8, 0x13#8, 0x01#8, 0xf9#8,
      0xf0#8, 0xcb#8, 0x40#8, 0xa9#8, 0x6c#8, 0x22#8, 0x04#8, 0x91#8, 0xea#8, 0x27#8, 0x44#8, 0xad#8, 0xef#8, 0x03#8, 0x18#8, 0xaa#8,
      0xec#8, 0x2f#8, 0x43#8, 0xad#8, 0xe2#8, 0x03#8, 0x1b#8, 0xaa#8, 0xee#8, 0x37#8, 0x42#8, 0xad#8, 0xee#8, 0x17#8, 0x40#8, 0xf9#8,
      0xe8#8, 0xef#8, 0x48#8, 0xad#8, 0xf1#8, 0x0f#8, 0x40#8, 0xf9#8, 0xef#8, 0x0f#8, 0xc0#8, 0x3d#8, 0xf1#8, 0x4f#8, 0xc0#8, 0x3d#8,
      0xff#8, 0x2b#8, 0xc0#8, 0x3d#8, 0xe3#8, 0x6b#8, 0xc0#8, 0x3d#8, 0xf5#8, 0x53#8, 0x4c#8, 0xad#8, 0xf7#8, 0x5b#8, 0x4b#8, 0xad#8,
      0xfa#8, 0x43#8, 0x4a#8, 0xad#8, 0xfc#8, 0xcb#8, 0x47#8, 0xad#8, 0xf3#8, 0x8b#8, 0x46#8, 0xad#8, 0xfe#8, 0xf7#8, 0x45#8, 0xad#8,
      0xce#8, 0x00#8, 0x00#8, 0x14#8 ]
    relocs := [] }

set_option maxRecDepth 80000 in
theorem ct1SampledJoin2924SubAtom_ok :
    checkSubCodeAtom statesRecvAtom ct1SampledJoin2924SubAtom 0x2924 = true := by decide

@[expose] def ct1SampledJoin2998SubAtom : CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0x2998 }, align := 4
    bytes := [
      0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x40#8, 0xf9#8, 0x1f#8, 0x09#8, 0x00#8, 0xf1#8, 0xa9#8, 0x02#8, 0x00#8, 0x54#8 ]
    relocs := [
      { offset := 0x0, kind := .adrpHi21, target := .sym extMaxLogLevelFilterSym false, addend := 0 },
      { offset := 0x4, kind := .ldst64Lo12, target := .sym extMaxLogLevelFilterSym false, addend := 0 } ] }

set_option maxRecDepth 80000 in
theorem ct1SampledJoin2998SubAtom_ok :
    checkSubCodeAtom statesRecvAtom ct1SampledJoin2998SubAtom 0x2998 = true := by decide

@[expose] def ct1SampledJoin29f8SubAtom : CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0x29f8 }, align := 4
    bytes := [
      0xf0#8, 0xcb#8, 0x40#8, 0xa9#8, 0x16#8, 0x00#8, 0x80#8, 0x92#8, 0xea#8, 0x27#8, 0x44#8, 0xad#8, 0x95#8, 0x01#8, 0x80#8, 0x52#8,
      0xec#8, 0x2f#8, 0x43#8, 0xad#8, 0x6c#8, 0x22#8, 0x04#8, 0x91#8, 0xee#8, 0x37#8, 0x42#8, 0xad#8, 0xef#8, 0x03#8, 0x18#8, 0xaa#8,
      0xee#8, 0x17#8, 0x40#8, 0xf9#8, 0xf1#8, 0x0f#8, 0x40#8, 0xf9#8, 0xef#8, 0x0f#8, 0xc0#8, 0x3d#8, 0x41#8, 0x00#8, 0x00#8, 0x14#8 ]
    relocs := [] }

set_option maxRecDepth 80000 in
theorem ct1SampledJoin29f8SubAtom_ok :
    checkSubCodeAtom statesRecvAtom ct1SampledJoin29f8SubAtom 0x29f8 = true := by decide

@[expose] def ct1SampledSimdTailSubAtom : CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0x2b28 }, align := 4
    bytes := [
      0xe8#8, 0xef#8, 0x48#8, 0xad#8, 0xf1#8, 0x4f#8, 0xc0#8, 0x3d#8, 0xf5#8, 0x53#8, 0x4c#8, 0xad#8, 0xff#8, 0x2b#8, 0xc0#8, 0x3d#8,
      0xe3#8, 0x6b#8, 0xc0#8, 0x3d#8, 0xf7#8, 0x5b#8, 0x4b#8, 0xad#8, 0xfa#8, 0x43#8, 0x4a#8, 0xad#8, 0xfc#8, 0xcb#8, 0x47#8, 0xad#8,
      0xf3#8, 0x8b#8, 0x46#8, 0xad#8, 0xfe#8, 0xf7#8, 0x45#8, 0xad#8, 0x5f#8, 0x00#8, 0x00#8, 0x14#8 ]
    relocs := [] }

set_option maxRecDepth 80000 in
theorem ct1SampledSimdTailSubAtom_ok :
    checkSubCodeAtom statesRecvAtom ct1SampledSimdTailSubAtom 0x2b28 = true := by decide

/-! ## 2. Pure BitVec, Ownership Conversion, & `JoinStackReadOwn` Helpers -/

theorem orr_eight_eq_add {a : BitVec 64} (halign : a.toNat % 16 = 0) :
    a ||| 8#64 = a + 8#64 := by
  apply BitVec.eq_of_toNat_eq
  have ha : a.toNat < 2 ^ 64 := a.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hlt : a.toNat + 8 < 2 ^ 64 := by omega
  have hmod8 : 8 % 2 ^ 64 = 8 := by decide
  rw [hmod8, Nat.mod_eq_of_lt hlt]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.toNat_or, Nat.testBit_or]
  have hq : a.toNat = 16 * (a.toNat / 16) := by omega
  rw [hq]
  rcases i with _ | _ | _ | _ | i'
  · simp [Nat.testBit_eq_decide_div_mod_eq]; omega
  · simp [Nat.testBit_eq_decide_div_mod_eq]; omega
  · simp [Nat.testBit_eq_decide_div_mod_eq]; omega
  · simp [Nat.testBit_eq_decide_div_mod_eq]; omega
  · have hdiv : (16 * (a.toNat / 16) + 8) / 2 ^ (i' + 4) =
        (16 * (a.toNat / 16)) / 2 ^ (i' + 4) := by
      have hp : 2 ^ (i' + 4) = 16 * 2 ^ i' := by rw [Nat.pow_add, Nat.mul_comm]
      rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have hd1 : (16 * (a.toNat / 16) + 8) / 16 = a.toNat / 16 := by omega
      have hd2 : (16 * (a.toNat / 16)) / 16 = a.toNat / 16 := by omega
      rw [hd1, hd2]
    have h8div : (8#64 : BitVec 64).toNat / 2 ^ (i' + 4) = 0 := by
      change 8 / 2 ^ (i' + 4) = 0
      apply Nat.div_eq_of_lt
      have : 16 ≤ 2 ^ (i' + 4) := Nat.le_trans (by decide : 16 ≤ 2 ^ 4)
        (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
        Nat.testBit_eq_decide_div_mod_eq]
    change (decide ((16 * (a.toNat / 16) / 2 ^ (i' + 4)) % 2 = 1) ||
        decide (((8#64 : BitVec 64).toNat / 2 ^ (i' + 4)) % 2 = 1)) =
      decide (((16 * (a.toNat / 16) + 8) / 2 ^ (i' + 4)) % 2 = 1)
    rw [h8div, hdiv]; simp

theorem polyEncoderOwn_of_tag64 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (enc : PolyEncoder) (hbnd : ptr.toNat + 0x190 ≤ 2 ^ 64) :
    (ptsToU64 ptr .full (polyEncTagWord enc) ∗ PolyEncBodyOwn block (ptr + 8#64) enc) ⊢
      PolyEncoderOwn block ptr .full enc := by
  unfold PolyEncBodyOwn PolyEncoderOwn polyEncTagWord
  rw [sepConj_comm, sepExists_sepConj_left]
  apply sepExists_elim; intro pad1
  rw [sepConj_assoc, sepConj_assoc]
  apply pure_sepConj_elim_left; intro hp1
  have h188 : (ptr + 8#64) + 0x180#64 = ptr + 0x188#64 := by rw [BitVec.add_assoc]; rfl
  have h18c : (ptr + 8#64) + 0x184#64 = ptr + 0x18c#64 := by rw [BitVec.add_assoc]; rfl
  rw [h188, h18c]
  cases enc.s with
  | points pts =>
    dsimp only
    have ht0 : ptsToU64 ptr .full 0#64 =
        (ptsToU32 ptr .full 0#32 ∗ ptsTo (ptr + 4#64) .full [0#8, 0#8, 0#8, 0#8]) := by
      change ptsTo ptr .full (leBytes64 0#64) =
        (ptsTo ptr .full (leBytes32 0#32) ∗ ptsTo (ptr + 4#64) .full [0#8, 0#8, 0#8, 0#8])
      have hb : leBytes64 0#64 = leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] := by decide
      rw [hb]; exact (ptsTo_merge_zero ptr 4 (leBytes32 0#32) [0#8, 0#8, 0#8, 0#8] rfl (by decide)).symm
    rw [ht0]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜pts.length = 16⌝ ∗
      (ptsTo (ptr + 4#64) .full [0#8, 0#8, 0#8, 0#8] ∗
       ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1 ∗
       ptsToU32 ptr .full 0#32 ∗ PointSliceOwn block (ptr + 8#64) .full pts)) ?_
    apply pure_sepConj_elim_left; intro hpts
    refine Entails.trans ?_ (sepExists_intro _ [0#8, 0#8, 0#8, 0#8])
    refine Entails.trans ?_ (sepExists_intro _ pad1)
    refine pure_sepConj_intro_left ⟨hbnd, rfl, hp1⟩ ?_
    exact sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (pure_sepConj_intro_left hpts Entails.rfl)))
  | polys polys =>
    dsimp only
    have ht1 : ptsToU64 ptr .full 1#64 =
        (ptsToU32 ptr .full 1#32 ∗ ptsTo (ptr + 4#64) .full [0#8, 0#8, 0#8, 0#8]) := by
      change ptsTo ptr .full (leBytes64 1#64) =
        (ptsTo ptr .full (leBytes32 1#32) ∗ ptsTo (ptr + 4#64) .full [0#8, 0#8, 0#8, 0#8])
      have hb : leBytes64 1#64 = leBytes32 1#32 ++ [0#8, 0#8, 0#8, 0#8] := by decide
      rw [hb]; exact (ptsTo_merge_zero ptr 4 (leBytes32 1#32) [0#8, 0#8, 0#8, 0#8] rfl (by decide)).symm
    rw [ht1]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜polys.length = 16⌝ ∗
      (ptsTo (ptr + 4#64) .full [0#8, 0#8, 0#8, 0#8] ∗
       ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1 ∗
       ptsToU32 ptr .full 1#32 ∗ PolySliceOwn block (ptr + 8#64) .full polys)) ?_
    apply pure_sepConj_elim_left; intro hpolys
    refine Entails.trans ?_ (sepExists_intro _ [0#8, 0#8, 0#8, 0#8])
    refine Entails.trans ?_ (sepExists_intro _ pad1)
    refine pure_sepConj_intro_left ⟨hbnd, rfl, hp1⟩ ?_
    exact sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (pure_sepConj_intro_left hpolys Entails.rfl)))

theorem reaches_prep_polyEncBody {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {Pall rest : SepProp}
    (selfPtr : BitVec 64) (enc : PolyEncoder) {post : BitVec 64 → SepProp}
    (hk :
      Reaches onExit pc
        ((match enc.s with
          | .points pts => ⌜pts.length = 16⌝ ∗ PointSliceOwn block (selfPtr + 8#64) .full pts
          | .polys polys => ⌜polys.length = 16⌝ ∗ PolySliceOwn block (selfPtr + 8#64) .full polys) ∗
         ptsToUninit (selfPtr + 392#64) 8 ∗ rest) post)
    (hperm : Pall ⊢ PolyEncBodyOwn block (selfPtr + 8#64) enc ∗ rest := by
      sep_frame; try exact Entails.rfl) :
    Reaches onExit pc Pall post := by
  refine Reaches.mono_pre hperm ?_
  unfold PolyEncBodyOwn
  refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro pad1
  refine reaches_pure_focus (φ := pad1.length = 4) ?_
    (hperm := by sep_frame; try exact Entails.rfl); intro hp1
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hrec8 : (ptsToU32 (selfPtr + 392#64) .full enc.idx ∗
      ptsTo (selfPtr + 396#64) .full pad1) ⊢ |==> ptsToUninit (selfPtr + 392#64) 8 :=
    bupd_uninit_join_off selfPtr (o1 := 392) (o2 := 396) (n1 := 4) (n2 := 4) (n := 8)
      (ptsTo_uninit_of_full (selfPtr + 392#64) (leBytes32 enc.idx))
      (bupd_uninit_ptsTo (selfPtr + 396#64) pad1 hp1)
  refine reaches_bupd_focus hrec8 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  exact Reaches.mono_pre (by cases enc.s <;> (dsimp only; sep_cancel)) hk

theorem reaches_prep_polyDecoder {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {Pall rest : SepProp}
    (decPtr : BitVec 64) (dec : PolyDecoder) {post : BitVec 64 → SepProp}
    (hk : dec.pts.length = 16 →
      Reaches onExit pc
        (SortedSetSliceOwn block decPtr .full dec.pts ∗
         ptsToUninit (decPtr + 0x180#64) 16 ∗ rest) post)
    (hperm : Pall ⊢ PolyDecoderOwn block decPtr .full dec ∗ rest := by
      sep_frame; try exact Entails.rfl) :
    Reaches onExit pc Pall post := by
  refine Reaches.mono_pre hperm ?_
  unfold PolyDecoderOwn
  refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro pad
  refine reaches_pure_focus
    (φ := decPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ dec.pts.length = 16 ∧ dec.ptsNeeded < 2 ^ 64 ∧ pad.length = 7)
    ?_ (hperm := by sep_frame; try exact Entails.rfl)
  intro ⟨_, hsets16, _, hpad⟩
  have hrec16 : (ptsToU64 (decPtr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
      ptsToU8 (decPtr + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8) ∗
      ptsTo (decPtr + 0x189#64) .full pad) ⊢ |==> ptsToUninit (decPtr + 0x180#64) 16 := by
    unfold Carbon.ptsToU8
    have u8 := bupd_uninit_join_off decPtr (o1 := 0x188) (o2 := 0x189) (n1 := 1) (n2 := 7) (n := 8)
      (ptsTo_uninit_of_full (decPtr + 0x188#64) [if dec.isComplete then 1#8 else 0#8])
      (bupd_uninit_ptsTo (decPtr + 0x189#64) pad hpad)
    exact Entails.trans (by sep_perm)
      (bupd_uninit_join_off decPtr (o1 := 0x180) (o2 := 0x188) (n := 16)
        (bupd_uninit_u64 (decPtr + 0x180#64) (BitVec.ofNat 64 dec.ptsNeeded)) u8)
  refine reaches_bupd_focus hrec16 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  exact Reaches.mono_pre (by sep_perm) (hk hsets16)

private theorem merge_r {base : BitVec 64} {o1 o2 n1 n2 : Nat} {b1 acc : List (BitVec 8)}
    (hb1 : b1.length = n1) (hacc : acc.length = n2)
    (ho : o1 + n1 = o2 := by decide) (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsTo (base + BitVec.ofNat 64 o1) .full b1 ∗ ptsTo (base + BitVec.ofNat 64 o2) .full acc) =
      ptsTo (base + BitVec.ofNat 64 o1) .full (b1 ++ acc) ∧
    (b1 ++ acc).length = n1 + n2 :=
  ⟨ptsTo_merge_off base o1 o2 b1 acc (by omega) (by omega), by rw [List.length_append, hb1, hacc]⟩

private theorem pair64_len (a b : BitVec 64) : (leBytes64 a ++ leBytes64 b).length = 16 := rfl
private theorem pair128_len (a b : BitVec 128) : (leBytes128 a ++ leBytes128 b).length = 32 := rfl

/-- Exact `424`-byte stack layout on `[spF + 8 .. spF + 0x1b0)` read by `0x278c..0x2994` / `0x2b50`. -/
@[expose] def JoinStackReadOwn (spF : BitVec 64) (L : Ct1TailLayout) : SepProp :=
  ptsTo (spF + 8#64) .full (leBytes64 L.w38 ++ leBytes64 L.w68) ∗
  ptsTo (spF + 24#64) .full (leBytes64 L.w20) ∗
  ptsTo (spF + 32#64) .full (leBytes64 L.w1e0) ∗
  ptsTo (spF + 40#64) .full (leBytes64 L.w18) ∗
  ptsTo (spF + 48#64) .full (leBytes128 L.qa8) ∗
  ptsTo (spF + 64#64) .full (leBytes128 L.q98 ++ leBytes128 L.q88) ∗
  ptsTo (spF + 96#64) .full (leBytes128 L.q70 ++ leBytes128 L.q58) ∗
  ptsTo (spF + 128#64) .full (leBytes128 L.q40 ++ leBytes128 L.q28) ∗
  ptsTo (spF + 160#64) .full (leBytes128 L.q1a8) ∗
  ptsTo (spF + 176#64) .full (leBytes128 L.q188 ++ leBytes128 L.q168) ∗
  ptsTo (spF + 208#64) .full (leBytes128 L.q178 ++ leBytes128 L.q198) ∗
  ptsTo (spF + 240#64) .full (leBytes128 L.q148 ++ leBytes128 L.q158) ∗
  ptsTo (spF + 272#64) .full (leBytes128 L.qb8 ++ leBytes128 L.q128) ∗
  ptsTo (spF + 304#64) .full (leBytes128 L.q138) ∗
  ptsTo (spF + 320#64) .full (leBytes128 L.q108 ++ leBytes128 L.q118) ∗
  ptsTo (spF + 352#64) .full (leBytes128 L.qf8 ++ leBytes128 L.qe8) ∗
  ptsTo (spF + 384#64) .full (leBytes128 L.qd8 ++ leBytes128 L.qc8) ∗
  ptsTo (spF + 416#64) .full (leBytes128 L.q1b8)

theorem regrid_08_20 (spF a b c : BitVec 64) :
    (ptsTo (spF + 8#64) .full (leBytes64 a) ∗
     ptsTo (spF + 16#64) .full (leBytes64 b ++ leBytes64 c)) =
      (ptsTo (spF + 8#64) .full (leBytes64 a ++ leBytes64 b) ∗
       ptsTo (spF + 24#64) .full (leBytes64 c)) := by
  rw [ptsTo_merge_off spF 8 16 (leBytes64 a) (leBytes64 b ++ leBytes64 c) rfl (by simp),
      ptsTo_merge_off spF 8 24 (leBytes64 a ++ leBytes64 b) (leBytes64 c) rfl (by simp),
      List.append_assoc]

theorem regrid_20_30 (spF a b : BitVec 64) :
    ptsTo (spF + 32#64) .full (leBytes64 a ++ leBytes64 b) =
      (ptsTo (spF + 32#64) .full (leBytes64 a) ∗ ptsTo (spF + 40#64) .full (leBytes64 b)) :=
  (ptsTo_merge_off spF 32 40 (leBytes64 a) (leBytes64 b) rfl (by simp)).symm

theorem regrid_a0_f0 (spF : BitVec 64) (qa qb qc qd qe : BitVec 128) :
    (ptsTo (spF + 160#64) .full (leBytes128 qa ++ leBytes128 qb) ∗
     ptsTo (spF + 192#64) .full (leBytes128 qc ++ leBytes128 qd) ∗
     ptsTo (spF + 224#64) .full (leBytes128 qe)) =
      (ptsTo (spF + 160#64) .full (leBytes128 qa) ∗
       ptsTo (spF + 176#64) .full (leBytes128 qb ++ leBytes128 qc) ∗
       ptsTo (spF + 208#64) .full (leBytes128 qd ++ leBytes128 qe)) := by
  rcases merge_r (base := spF) (o1 := 192) (o2 := 224) (pair128_len qc qd) (leBytes128_length qe) with ⟨w1, lw1⟩
  rcases merge_r (base := spF) (o1 := 160) (o2 := 192) (pair128_len qa qb) lw1 with ⟨w2, _⟩
  rcases merge_r (base := spF) (o1 := 176) (o2 := 208) (pair128_len qb qc) (pair128_len qd qe) with ⟨r1, lr1⟩
  rcases merge_r (base := spF) (o1 := 160) (o2 := 176) (leBytes128_length qa) lr1 with ⟨r2, _⟩
  rw [w1, w2, r1, r2]; simp only [List.append_assoc]

theorem regrid_a0_f0_str (spF : BitVec 64) (qa qb qc qd qe : BitVec 128) :
    (ptsTo (spF + 160#64) .full (leBytes128 qa) ∗
     ptsTo (spF + 176#64) .full (leBytes128 qb) ∗
     ptsTo (spF + 192#64) .full (leBytes128 qc ++ leBytes128 qd) ∗
     ptsTo (spF + 224#64) .full (leBytes128 qe)) =
      (ptsTo (spF + 160#64) .full (leBytes128 qa) ∗
       ptsTo (spF + 176#64) .full (leBytes128 qb ++ leBytes128 qc) ∗
       ptsTo (spF + 208#64) .full (leBytes128 qd ++ leBytes128 qe)) := by
  rw [← sepConj_assoc, ptsTo_merge_off spF 160 176 (leBytes128 qa) (leBytes128 qb) rfl (by simp)]
  exact regrid_a0_f0 spF qa qb qc qd qe

theorem reclaim_join_stack (spF : BitVec 64) (L : Ct1TailLayout) :
    (ptsToUninit spF 8 ∗ JoinStackReadOwn spF L) ⊢ |==> ptsToUninit spF 0x1b0 := by
  unfold JoinStackReadOwn
  rcases merge_r (base := spF) (o1 := 384) (o2 := 416) (pair128_len L.qd8 L.qc8) (leBytes128_length L.q1b8) with ⟨e1, l1⟩
  rcases merge_r (base := spF) (o1 := 352) (o2 := 384) (pair128_len L.qf8 L.qe8) l1 with ⟨e2, l2⟩
  rcases merge_r (base := spF) (o1 := 320) (o2 := 352) (pair128_len L.q108 L.q118) l2 with ⟨e3, l3⟩
  rcases merge_r (base := spF) (o1 := 304) (o2 := 320) (leBytes128_length L.q138) l3 with ⟨e4, l4⟩
  rcases merge_r (base := spF) (o1 := 272) (o2 := 304) (pair128_len L.qb8 L.q128) l4 with ⟨e5, l5⟩
  rcases merge_r (base := spF) (o1 := 240) (o2 := 272) (pair128_len L.q148 L.q158) l5 with ⟨e6, l6⟩
  rcases merge_r (base := spF) (o1 := 208) (o2 := 240) (pair128_len L.q178 L.q198) l6 with ⟨e7, l7⟩
  rcases merge_r (base := spF) (o1 := 176) (o2 := 208) (pair128_len L.q188 L.q168) l7 with ⟨e8, l8⟩
  rcases merge_r (base := spF) (o1 := 160) (o2 := 176) (leBytes128_length L.q1a8) l8 with ⟨e9, l9⟩
  rcases merge_r (base := spF) (o1 := 128) (o2 := 160) (pair128_len L.q40 L.q28) l9 with ⟨e10, l10⟩
  rcases merge_r (base := spF) (o1 := 96) (o2 := 128) (pair128_len L.q70 L.q58) l10 with ⟨e11, l11⟩
  rcases merge_r (base := spF) (o1 := 64) (o2 := 96) (pair128_len L.q98 L.q88) l11 with ⟨e12, l12⟩
  rcases merge_r (base := spF) (o1 := 48) (o2 := 64) (leBytes128_length L.qa8) l12 with ⟨e13, l13⟩
  rcases merge_r (base := spF) (o1 := 40) (o2 := 48) (leBytes64_length L.w18) l13 with ⟨e14, l14⟩
  rcases merge_r (base := spF) (o1 := 32) (o2 := 40) (leBytes64_length L.w1e0) l14 with ⟨e15, l15⟩
  rcases merge_r (base := spF) (o1 := 24) (o2 := 32) (leBytes64_length L.w20) l15 with ⟨e16, l16⟩
  rcases merge_r (base := spF) (o1 := 8) (o2 := 24) (pair64_len L.w38 L.w68) l16 with ⟨e17, l17⟩
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17]
  exact bupd_uninit_join_zero spF (n1 := 8) (n2 := 424) (n := 0x1b0)
    (bupd_intro (ptsToUninit spF 8)) (bupd_uninit_ptsTo (spF + 8#64) _ l17)

/-! ## 3. `0x2564..0x2580 -> 0x2d84`: `Ct1Sent::recv_ek` Error Drop & Return -/

theorem logFilter_le_two {logVal : BitVec 64} (h : logVal.toNat ≤ 1) :
    decide (logVal ≤ 2#64) = true :=
  decide_eq_true (by rw [BitVec.le_def]; change logVal.toNat ≤ 2; omega)

theorem reaches_drop_subAtom {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (subAtom : CodeAtom) (plSub : LinkPlacement) {Pall rest : SepProp}
    {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc rest post)
    (hperm : Pall ⊢ CodeAtomLoaded subAtom plSub ∗ rest := by sep_frame; try exact Entails.rfl) :
    Reaches onExit pc Pall post :=
  Reaches.mono_pre (Entails.trans hperm (sepConj_elim_right _ _)) hk

theorem reaches_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : ∀ rCur : MachineRegs, rCur = r → Reaches onExit pc (regsOwn rCur ∗ rest) post)
    (hperm : Pall ⊢ regsOwn r ∗ rest := by sep_frame; try exact Entails.rfl) :
    Reaches onExit pc Pall post :=
  Reaches.mono_pre hperm (hk r rfl)

theorem ct1Sampled_err_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (rb r : MachineRegs) (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (d1 : PolyDecoder) (err : Error)
    (w718 w720 w728 : BitVec 64) (Herr : SepProp)
    (physAvail slotsAvail pa sa : Nat)
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx19 : r.x19 = outPtr) (hx25 : r.x25 = selfPtr)
    (hx27 : r.x27 = w718) (hx28 : r.x28 = w720) (hx20 : r.x20 = w728)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (_hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpa : physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ pa)
    (hsa : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ sa)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hpl : SpqrRecvPlacement pl)
    (herr_rec : (ptsTo (outPtr + 8#64) .full (leBytes64 w718 ++ (leBytes64 w720 ++ leBytes64 w728)) ∗ Herr) ⊢
      SpqrErrorOwn (outPtr + 8#64) .full err)
    (hrecv_eq : States.recv K (.ct1Sampled s) msg = .error (.err err)) :
    let spF := rb.sp - 0x10a0#64
    let stackNeed := statesRecvStackNeed deps contracts
    let physNeed := statesRecvPhysNeed deps contracts (.ct1Sampled s)
    let slotsNeed := statesRecvSlotsNeed deps contracts (.ct1Sampled s)
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x2564#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
       ptsToUninit spF 0xa90 ∗ PolyDecoderOwn m.Block (spF + 0xa90#64) .full d1 ∗
       ptsToUninit (spF + 0xc20#64) 0x3e0 ∗ FrameSavedOwn rb stackNeed ∗
       ptsToU64 selfPtr .full (polyEncTagWord s.sending_ct1) ∗
       PolyEncBodyOwn m.Block (selfPtr + 8#64) s.sending_ct1 ∗
       ptsToUninit (selfPtr + 0x190#64) 0x210 ∗ Herr ∗
       MessageOwn msgPtr dqMsg msg ∗ m.Heap pa sa ∗ LogFilterOff pl dqLog logVal)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Sampled s) msg
          (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
          physAvail slotsAvail physNeed slotsNeed stackNeed).post rb rb') := by
  dsimp only
  refine reaches_with_subAtom statesRecvAtom ct1SampledErrSubAtom 0x2564 0 hcode rfl
    ct1SampledErrSubAtom_ok fun _ _ liftAtom => ?_
  have hv4 : (shiftAtomPl pl statesRecvAtom.id ct1SampledErrSubAtom.id 0x2564).veneerAt
      ct1SampledErrSubAtom.id 0x4 = none :=
    shiftAtomPl_veneer_none rfl (hpl.ven_states_recv 0x2568 (by decide))
  have hvc : (shiftAtomPl pl statesRecvAtom.id ct1SampledErrSubAtom.id 0x2564).veneerAt
      ct1SampledErrSubAtom.id 0xc = none :=
    shiftAtomPl_veneer_none rfl (hpl.ven_states_recv 0x2570 (by decide))
  have hstk : 0x10a0 ≤ statesRecvStackNeed deps contracts := by unfold statesRecvStackNeed; omega
  have hdp_sn : deps.dropPoly16SN ≤ statesRecvStackNeed deps contracts - 0x10a0 := by
    unfold statesRecvStackNeed StatesRecvArmHelpers.statesRecvMaxCalleeSN
    rw [Nat.add_sub_cancel_left]; iterate 4 apply le_max_chain
    exact Nat.le_max_left _ _
  have hds_sn : deps.dropSortedSet16SN ≤ statesRecvStackNeed deps contracts - 0x10a0 := by
    unfold statesRecvStackNeed StatesRecvArmHelpers.statesRecvMaxCalleeSN
    rw [Nat.add_sub_cancel_left]; iterate 5 apply le_max_chain
    exact Nat.le_max_left _ _
  have hp8_bnd : (selfPtr + 8#64).toNat + 0x180 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 8) (n2 := 0x180) (by omega)
  have ha90_bnd : ((rb.sp - 0x10a0#64) + 0xa90#64).toNat + 0x180 ≤ 2 ^ 64 :=
    (sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := 0xa90) (sz := 0x180)
      (by decide) (by decide) (by decide) (by decide)).1
  have hout16 : (outPtr + 16#64).toNat + 16 ≤ 2 ^ 64 ∧ (outPtr + 16#64).toNat % 8 = 0 :=
    ⟨add_ofNat_bound (n1 := 16) (n2 := 16) (by omega), add_ofNat_align8 hout_al (by decide) (by omega)⟩
  refine reaches_prep_polyEncBody selfPtr s.sending_ct1 ?_
  refine reaches_prep_polyDecoder ((rb.sp - 0x10a0#64) + 0xa90#64) d1 fun hsets16 => ?_
  refine reaches_split_uninit_focus outPtr 16 944 ?_
  refine reaches_split_uninit_focus (outPtr + 16#64) 16 928 ?_
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_mat_uninit_focus (outPtr + 32#64) 928 fun tail928 ht928 => ?_
  have hr : r = { r with
      sp := rb.sp - 0x10a0#64, x19 := outPtr, x25 := selfPtr,
      x27 := w718, x28 := w720, x20 := w728 } := by
    cases r; dsimp only at hrsp hx19 hx25 hx27 hx28 hx20 ⊢
    subst hrsp; subst hx19; subst hx25; subst hx27; subst hx28; subst hx20; rfl
  rw [hr]
  unfold FrameSavedOwn
  suffices hafter_poly : ∀ (r1 : MachineRegs) (pa1 : Nat),
      r1.sp = rb.sp - 0x10a0#64 → r1.x19 = outPtr →
      r1.x27 = w718 → r1.x28 = w720 → r1.x20 = w728 → pa ≤ pa1 →
      let plSub := shiftAtomPl pl statesRecvAtom.id ct1SampledErrSubAtom.id 0x2564
      Reaches onExit (plSub.atomAddr ct1SampledErrSubAtom.id + 8#64)
        ((CodeAtomLoaded ct1SampledErrSubAtom plSub ∗ ctx) ∗ regsOwn r1 ∗
         StackBelow (rb.sp - 0x10a0#64) (statesRecvStackNeed deps contracts - 0x10a0) ∗
         StatesRecvArmBase.SavedRegsOwn rb ∗
         ptsToUninit outPtr 16 ∗ ptsToUninit (outPtr + 16#64) 16 ∗ ptsTo (outPtr + 32#64) .full tail928 ∗
         ptsToUninit (rb.sp - 0x10a0#64) 0xa90 ∗
         SortedSetSliceOwn m.Block ((rb.sp - 0x10a0#64) + 2704#64) .full d1.pts ∗
         ptsToUninit ((rb.sp - 0x10a0#64) + 3088#64) 16 ∗
         ptsToUninit ((rb.sp - 0x10a0#64) + 0xc20#64) 0x3e0 ∗
         ptsToU64 selfPtr .full (polyEncTagWord s.sending_ct1) ∗
         ptsToUninit (selfPtr + 8#64) 0x180 ∗ ptsToUninit (selfPtr + 392#64) 8 ∗
         ptsToUninit (selfPtr + 0x190#64) 0x210 ∗ Herr ∗
         MessageOwn msgPtr dqMsg msg ∗ m.Heap pa1 sa ∗ LogFilterOff pl dqLog logVal)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp (statesRecvStackNeed deps contracts) ∗
          (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Sampled s) msg
            (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
            physAvail slotsAvail
            (statesRecvPhysNeed deps contracts (.ct1Sampled s))
            (statesRecvSlotsNeed deps contracts (.ct1Sampled s))
            (statesRecvStackNeed deps contracts)).post rb rb') by
    cases hs_enc : s.sending_ct1.s with
    | points pts =>
      dsimp only
      refine reaches_pure_focus (φ := pts.length = 16) ?_ (hperm := by sep_frame; try exact Entails.rfl)
      intro hpts16; sym_steps 1
      sym_call (liftAtom (deps.drop_poly16_pts_ok (selfPtr + 8#64) pts pa sa hpts16) (by decide))
      refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro pa1
      refine reaches_pure_focus (φ := pa ≤ pa1) ?_ (hperm := by sep_frame; try exact Entails.rfl); intro hpa1
      exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
        (hafter_poly _ pa1 rfl rfl rfl rfl rfl hpa1)
    | polys polys =>
      dsimp only
      refine reaches_pure_focus (φ := polys.length = 16) ?_ (hperm := by sep_frame; try exact Entails.rfl)
      intro hpolys16; sym_steps 1
      sym_call (liftAtom (deps.drop_poly16_polys_ok (selfPtr + 8#64) polys pa sa hpolys16) (by decide))
      refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro pa1
      refine reaches_pure_focus (φ := pa ≤ pa1) ?_ (hperm := by sep_frame; try exact Entails.rfl); intro hpa1
      exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
        (hafter_poly _ pa1 rfl rfl rfl rfl rfl hpa1)
  intro r1 pa1 hr1_sp hr1_x19 hr1_x27 hr1_x28 hr1_x20 hpa1
  have hr1 : r1 = { r1 with
      sp := rb.sp - 0x10a0#64, x19 := outPtr, x27 := w718, x28 := w720, x20 := w728 } := by
    cases r1; dsimp only at hr1_sp hr1_x19 hr1_x27 hr1_x28 hr1_x20 ⊢
    subst hr1_sp; subst hr1_x19; subst hr1_x27; subst hr1_x28; subst hr1_x20; rfl
  rw [hr1]; dsimp only
  sym_steps 1
  sym_call (liftAtom (deps.drop_sorted_set16_ok ((rb.sp - 0x10a0#64) + 2704#64) d1.pts pa1 sa hsets16) (by decide))
  refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro pa2
  refine reaches_pure_focus (φ := pa1 ≤ pa2) ?_ (hperm := by sep_frame; try exact Entails.rfl); intro hpa2
  sym_steps 4
  have hpc : (shiftAtomPl pl statesRecvAtom.id ct1SampledErrSubAtom.id 0x2564).atomAddr
      ct1SampledErrSubAtom.id + 0x820#64 = pl.atomAddr statesRecvAtom.id + 0x2d84#64 := by
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc]
  have hself_rec : (ptsToU64 selfPtr .full (polyEncTagWord s.sending_ct1) ∗
      ptsToUninit (selfPtr + 8#64) 0x180 ∗ ptsToUninit (selfPtr + 392#64) 8 ∗
      ptsToUninit (selfPtr + 0x190#64) 0x210) ⊢ |==> ptsToUninit selfPtr 0x3a0 := by
    have u1 := bupd_uninit_join_off selfPtr (o1 := 8) (o2 := 392) (n1 := 0x180) (n2 := 8) (n := 392)
      (bupd_intro _) (bupd_intro _)
    have u2 := bupd_uninit_join_off selfPtr (o1 := 8) (o2 := 400) (n1 := 392) (n2 := 0x210) (n := 920)
      u1 (bupd_intro _)
    exact Entails.trans (by sep_perm)
      (bupd_uninit_join_zero selfPtr (n1 := 8) (n2 := 920) (n := 0x3a0)
        (bupd_uninit_u64 selfPtr (polyEncTagWord s.sending_ct1)) u2)
  have hstk_rec : (ptsToUninit (rb.sp - 0x10a0#64) 0xa90 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 2704#64) 0x180 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 3088#64) 16 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 0xc20#64) 0x3e0) ⊢
      |==> ptsToUninit (rb.sp - 0x10a0#64) 0x1000 := by
    let spF := rb.sp - 0x10a0#64
    have u1 := bupd_uninit_join_off spF (o1 := 2704) (o2 := 3088) (n1 := 384) (n2 := 16) (n := 400)
      (bupd_intro _) (bupd_intro _)
    have u2 := bupd_uninit_join_off spF (o1 := 2704) (o2 := 3104) (n1 := 400) (n2 := 992) (n := 1392)
      u1 (bupd_intro _)
    exact Entails.trans (by sep_perm)
      (bupd_uninit_join_zero spF (n1 := 2704) (n2 := 1392) (n := 4096) (bupd_intro _) u2)
  refine reaches_bupd_focus hself_rec ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_bupd_focus hstk_rec ?_ (hperm := by sep_frame; try exact Entails.rfl)
  have hsp0 := ptsTo_merge_zero outPtr 8 (leBytes64 (-1#64)) (leBytes64 w718) rfl (by simp)
  sep_rw [Entails.of_eq hsp0.symm]
  have hm1 := ptsTo_merge_off outPtr 8 16 (leBytes64 w718) (leBytes64 w720 ++ leBytes64 w728) rfl (by simp)
  sep_rw [Entails.of_eq hm1]
  have hpost : (ptsTo outPtr .full (leBytes64 (-1#64)) ∗
      (ptsTo (outPtr + 8#64) .full (leBytes64 w718 ++ (leBytes64 w720 ++ leBytes64 w728)) ∗ Herr) ∗
      ptsTo (outPtr + 32#64) .full tail928 ∗
      ptsToUninit selfPtr 0x3a0 ∗ MessageOwn msgPtr dqMsg msg ∗
      m.Heap pa2 sa ∗ LogFilterOff pl dqLog logVal) ⊢
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Sampled s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.ct1Sampled s))
        (statesRecvSlotsNeed deps contracts (.ct1Sampled s))
        (statesRecvStackNeed deps contracts)).post rb rb := by
    have hres : (ptsTo outPtr .full (leBytes64 (-1#64)) ∗
        (ptsTo (outPtr + 8#64) .full (leBytes64 w718 ++ (leBytes64 w720 ++ leBytes64 w728)) ∗ Herr) ∗
        ptsTo (outPtr + 32#64) .full tail928) ⊢
        StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err err)) :=
      Entails.trans (sepConj_mono Entails.rfl (sepConj_mono herr_rec Entails.rfl))
        (Entails.trans (by sep_perm) (pack_err_result m.Block outPtr err tail928 hout_bnd ht928))
    unfold StatesRecvDefs.statesRecvSpec; dsimp only; rw [hrecv_eq]
    refine Entails.trans ?_ (sepExists_intro _ pa2)
    refine Entails.trans ?_ (sepExists_intro _ sa)
    refine pure_sepConj_intro_left ⟨by omega, hsa⟩ ?_
    refine Entails.trans
      (by sep_perm : _ ⊢
        (ptsTo outPtr .full (leBytes64 (-1#64)) ∗
         (ptsTo (outPtr + 8#64) .full (leBytes64 w718 ++ (leBytes64 w720 ++ leBytes64 w728)) ∗ Herr) ∗
         ptsTo (outPtr + 32#64) .full tail928) ∗
        (ptsToUninit selfPtr 0x3a0 ∗ MessageOwn msgPtr dqMsg msg ∗
         m.Heap pa2 sa ∗ LogFilterOff pl dqLog logVal)) ?_
    exact Entails.trans (sepConj_mono hres Entails.rfl) (by sep_perm)
  refine reaches_bupd_focus (Entails.trans hpost (bupd_intro _)) ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_drop_subAtom ct1SampledErrSubAtom
    (shiftAtomPl pl statesRecvAtom.id ct1SampledErrSubAtom.id 0x2564) ?_
  refine reaches_bind_regs fun rCur hrCur => ?_
  exact states_recv_apply_ret rb (r := rCur) (statesRecvStackNeed deps contracts)
    hsp16 hsp_bnd hstk hcode
    (by unfold FrameSavedOwn StatesRecvDefs.statesRecvSpec; dsimp only; sep_perm)
    (by rw [hrCur])


end LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledJoinAux
