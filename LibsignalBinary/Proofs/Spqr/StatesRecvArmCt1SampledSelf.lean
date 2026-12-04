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
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom

/-!
# `States::recv` `Ct1Sampled` Self-Preserving Paths (`0x1ba8..0x1cdc` & `0x2030..0x2170`)

Proves the two `928`-byte `Ct1Sampled` self-copy paths (`msg.epoch < s.uc.epoch` at `0x1ba8` and
`msg.epoch = s.uc.epoch` non-`ek` payload at `0x2030`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledSelf

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  CalleeSavedPreserved MachineRegs regsOwn StackBelow Reaches SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  sepConj_assoc sepConj_comm sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro bupd_mono bupd_trans bupd_frame_l bupd_frame_r
)
open Carbon.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Message States spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  extMemcpySym vecNoneNicheWord MessageOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesDefs (StatesOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom OptEpochSecretOwn StatesRecvResultOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (SpqrRecvPlacement LogFilterOff)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (SpqrChunkedRecvContracts)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
  sp_sub_add_bnd_al8 add_ofNat_align8 leBytes64_length leBytes128_length
  leBytes64_word64_exact leBytes128_word128_exact bs_split
  ptsTo_merge_zero ptsTo_merge_off
  reaches_reloc_focus reaches_mat_uninit_focus reaches_bupd_focus
  bupd_uninit_ptsTo bupd_uninit_u64 bupd_uninit_join_zero
  pack_optEpochSecret_none
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_veneer_none
  checkSubCodeAtom reaches_with_subAtom
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (
  spF_mod16 FrameSavedOwn EpilogueStageOwn epilogueStateBytes states_recv_ok_epilogue
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledStale (
  le_max_chain polyEncTagWord Ct1SampledTailOwn relocatable_ct1SampledTailOwn pack_statesCt1Sampled
)

attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

/-! ## 1. Sub-Atom Windows (`0x1ba8..0x1ce0` & `0x2030..0x2174`) -/

@[expose] def ct1SampledLtSubAtom : CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0x1ba8 }, align := 4
    bytes := [
      0x21#8, 0x80#8, 0xc2#8, 0x3c#8, 0x20#8, 0x10#8, 0xc0#8, 0x3d#8, 0xe0#8, 0x43#8, 0x08#8, 0x91#8, 0x22#8, 0x80#8, 0xcc#8, 0x3c#8,
      0x29#8, 0xa0#8, 0x40#8, 0xa9#8, 0xe0#8, 0x07#8, 0x04#8, 0xad#8, 0xf4#8, 0x03#8, 0x01#8, 0xaa#8, 0x02#8, 0x2f#8, 0x80#8, 0x52#8,
      0x21#8, 0x80#8, 0xc5#8, 0x3c#8, 0x20#8, 0x1c#8, 0xc0#8, 0x3d#8, 0x38#8, 0x1c#8, 0x40#8, 0xf9#8, 0xe8#8, 0xe7#8, 0x00#8, 0xf9#8,
      0x3b#8, 0x34#8, 0x40#8, 0xf9#8, 0x3a#8, 0x40#8, 0x40#8, 0xf9#8, 0xe0#8, 0x07#8, 0x03#8, 0xad#8, 0x21#8, 0x80#8, 0xc8#8, 0x3c#8,
      0x20#8, 0x80#8, 0xc9#8, 0x3c#8, 0x36#8, 0xfc#8, 0x40#8, 0xf9#8, 0x28#8, 0xe4#8, 0x41#8, 0xa9#8, 0xe0#8, 0x07#8, 0x02#8, 0xad#8,
      0x20#8, 0x80#8, 0xca#8, 0x3c#8, 0x21#8, 0x80#8, 0xcb#8, 0x3c#8, 0xe0#8, 0x0f#8, 0x80#8, 0x3d#8, 0x20#8, 0x80#8, 0xcd#8, 0x3c#8,
      0xe9#8, 0x23#8, 0x02#8, 0xa9#8, 0x2b#8, 0x28#8, 0x40#8, 0xf9#8, 0xe0#8, 0x0b#8, 0x0c#8, 0xad#8, 0x22#8, 0x80#8, 0xce#8, 0x3c#8,
      0x20#8, 0x80#8, 0xcf#8, 0x3c#8, 0x28#8, 0xa0#8, 0x07#8, 0x91#8, 0xe0#8, 0x0b#8, 0x0b#8, 0xad#8, 0x80#8, 0x0b#8, 0x40#8, 0xad#8,
      0x2a#8, 0xa4#8, 0x5c#8, 0xa9#8, 0xe0#8, 0x0b#8, 0x0a#8, 0xad#8, 0x80#8, 0x0b#8, 0x41#8, 0xad#8, 0xeb#8, 0xab#8, 0x1b#8, 0xa9#8,
      0xe9#8, 0xdb#8, 0x00#8, 0xf9#8, 0xe1#8, 0x83#8, 0x08#8, 0xad#8, 0x80#8, 0x07#8, 0x42#8, 0xad#8, 0xe2#8, 0x4f#8, 0x80#8, 0x3d#8,
      0xe0#8, 0x87#8, 0x07#8, 0xad#8, 0x80#8, 0x07#8, 0x43#8, 0xad#8, 0xe0#8, 0x07#8, 0x06#8, 0xad#8, 0x82#8, 0x07#8, 0x44#8, 0xad#8,
      0xe1#8, 0x3b#8, 0x80#8, 0x3d#8, 0x80#8, 0x07#8, 0x45#8, 0xad#8, 0x37#8, 0xf0#8, 0x5d#8, 0xa9#8, 0x21#8, 0x00#8, 0x08#8, 0x91#8,
      0xe0#8, 0x0b#8, 0x05#8, 0xad#8, 0x00#8, 0x01#8, 0xc0#8, 0x3d#8, 0xe1#8, 0x6b#8, 0x80#8, 0x3d#8, 0xe0#8, 0xe7#8, 0x80#8, 0x3d#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x88#8, 0xe2#8, 0x0d#8, 0x91#8, 0xf4#8, 0x8f#8, 0x4c#8, 0xad#8, 0xff#8, 0x7b#8, 0x45#8, 0xad#8,
      0xe2#8, 0x03#8, 0x16#8, 0xaa#8, 0xfd#8, 0x4f#8, 0x46#8, 0xad#8, 0xf2#8, 0x03#8, 0x1b#8, 0xaa#8, 0xe2#8, 0x73#8, 0x47#8, 0xad#8,
      0xf1#8, 0x03#8, 0x19#8, 0xaa#8, 0xf2#8, 0x23#8, 0x48#8, 0xad#8, 0xf0#8, 0x03#8, 0x18#8, 0xaa#8, 0xfb#8, 0x47#8, 0x49#8, 0xad#8,
      0x6c#8, 0x22#8, 0x04#8, 0x91#8, 0xfa#8, 0x43#8, 0x4a#8, 0xad#8, 0xf5#8, 0x63#8, 0xc0#8, 0x3d#8, 0xf7#8, 0x5b#8, 0x4b#8, 0xad#8,
      0xe9#8, 0x27#8, 0xc0#8, 0x3d#8, 0xef#8, 0xbb#8, 0x41#8, 0xad#8, 0xed#8, 0xb3#8, 0x42#8, 0xad#8, 0xeb#8, 0xab#8, 0x43#8, 0xad#8,
      0xef#8, 0x3b#8, 0x42#8, 0xa9#8, 0x00#8, 0x05#8, 0x40#8, 0xad#8, 0x88#8, 0xce#8, 0x41#8, 0xf9#8, 0xf4#8, 0x03#8, 0x1c#8, 0xaa#8,
      0xfc#8, 0x03#8, 0x17#8, 0xaa#8, 0x22#8, 0x01#8, 0x00#8, 0x14#8 ]
    relocs := [{ offset := 0xd0, kind := .call26, target := .sym extMemcpySym false, addend := 0 }] }

set_option maxRecDepth 80000 in
theorem ct1SampledLtSubAtom_ok :
    checkSubCodeAtom statesRecvAtom ct1SampledLtSubAtom 0x1ba8 = true := by decide

@[expose] def ct1SampledIgnSubAtom : CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0x2030 }, align := 4
    bytes := [
      0x21#8, 0x80#8, 0xc2#8, 0x3c#8, 0x20#8, 0x10#8, 0xc0#8, 0x3d#8, 0xe0#8, 0x43#8, 0x08#8, 0x91#8, 0x22#8, 0x80#8, 0xcc#8, 0x3c#8,
      0x29#8, 0xa0#8, 0x40#8, 0xa9#8, 0xe0#8, 0x07#8, 0x04#8, 0xad#8, 0xf4#8, 0x03#8, 0x01#8, 0xaa#8, 0x02#8, 0x2f#8, 0x80#8, 0x52#8,
      0x21#8, 0x80#8, 0xc5#8, 0x3c#8, 0x20#8, 0x1c#8, 0xc0#8, 0x3d#8, 0x38#8, 0x1c#8, 0x40#8, 0xf9#8, 0xe8#8, 0xe7#8, 0x00#8, 0xf9#8,
      0x3a#8, 0x34#8, 0x40#8, 0xf9#8, 0x3b#8, 0x40#8, 0x40#8, 0xf9#8, 0xe0#8, 0x07#8, 0x03#8, 0xad#8, 0x21#8, 0x80#8, 0xc8#8, 0x3c#8,
      0x20#8, 0x80#8, 0xc9#8, 0x3c#8, 0x36#8, 0xfc#8, 0x40#8, 0xf9#8, 0x28#8, 0xe4#8, 0x41#8, 0xa9#8, 0xe0#8, 0x07#8, 0x02#8, 0xad#8,
      0x20#8, 0x80#8, 0xca#8, 0x3c#8, 0x21#8, 0x80#8, 0xcb#8, 0x3c#8, 0xe0#8, 0x0f#8, 0x80#8, 0x3d#8, 0x20#8, 0x80#8, 0xcd#8, 0x3c#8,
      0xe9#8, 0x23#8, 0x02#8, 0xa9#8, 0x2b#8, 0x28#8, 0x40#8, 0xf9#8, 0xe0#8, 0x0b#8, 0x0c#8, 0xad#8, 0x22#8, 0x80#8, 0xce#8, 0x3c#8,
      0x20#8, 0x80#8, 0xcf#8, 0x3c#8, 0x28#8, 0xa0#8, 0x07#8, 0x91#8, 0xe0#8, 0x0b#8, 0x0b#8, 0xad#8, 0x80#8, 0x0b#8, 0x40#8, 0xad#8,
      0x2a#8, 0xa4#8, 0x5c#8, 0xa9#8, 0xe0#8, 0x0b#8, 0x0a#8, 0xad#8, 0x80#8, 0x0b#8, 0x41#8, 0xad#8, 0xeb#8, 0xab#8, 0x1b#8, 0xa9#8,
      0xe9#8, 0xdb#8, 0x00#8, 0xf9#8, 0xe1#8, 0x83#8, 0x08#8, 0xad#8, 0x80#8, 0x07#8, 0x42#8, 0xad#8, 0xe2#8, 0x4f#8, 0x80#8, 0x3d#8,
      0xe0#8, 0x87#8, 0x07#8, 0xad#8, 0x80#8, 0x07#8, 0x43#8, 0xad#8, 0xe0#8, 0x07#8, 0x06#8, 0xad#8, 0x82#8, 0x07#8, 0x44#8, 0xad#8,
      0xe1#8, 0x3b#8, 0x80#8, 0x3d#8, 0x80#8, 0x07#8, 0x45#8, 0xad#8, 0x3c#8, 0xdc#8, 0x5d#8, 0xa9#8, 0x21#8, 0x00#8, 0x08#8, 0x91#8,
      0xe0#8, 0x0b#8, 0x05#8, 0xad#8, 0x00#8, 0x01#8, 0xc0#8, 0x3d#8, 0xe1#8, 0x6b#8, 0x80#8, 0x3d#8, 0xe0#8, 0xe7#8, 0x80#8, 0x3d#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x88#8, 0xe2#8, 0x0d#8, 0x91#8, 0xf4#8, 0x8f#8, 0x4c#8, 0xad#8, 0xff#8, 0x7b#8, 0x45#8, 0xad#8,
      0xe2#8, 0x03#8, 0x16#8, 0xaa#8, 0xfd#8, 0x4f#8, 0x46#8, 0xad#8, 0xf2#8, 0x03#8, 0x1a#8, 0xaa#8, 0xe2#8, 0x73#8, 0x47#8, 0xad#8,
      0xfa#8, 0x03#8, 0x1b#8, 0xaa#8, 0xf2#8, 0x23#8, 0x48#8, 0xad#8, 0xf1#8, 0x03#8, 0x19#8, 0xaa#8, 0xfb#8, 0x47#8, 0x49#8, 0xad#8,
      0xf0#8, 0x03#8, 0x18#8, 0xaa#8, 0xfa#8, 0x43#8, 0x4a#8, 0xad#8, 0x6c#8, 0x22#8, 0x04#8, 0x91#8, 0xf7#8, 0x5b#8, 0x4b#8, 0xad#8,
      0xf5#8, 0x63#8, 0xc0#8, 0x3d#8, 0xef#8, 0xbb#8, 0x41#8, 0xad#8, 0xe9#8, 0x27#8, 0xc0#8, 0x3d#8, 0xed#8, 0xb3#8, 0x42#8, 0xad#8,
      0xeb#8, 0xab#8, 0x43#8, 0xad#8, 0xef#8, 0x3b#8, 0x42#8, 0xa9#8, 0x00#8, 0x05#8, 0x40#8, 0xad#8, 0x88#8, 0xce#8, 0x41#8, 0xf9#8,
      0xf4#8, 0x03#8, 0x17#8, 0xaa#8, 0xe0#8, 0x07#8, 0x0f#8, 0xad#8, 0x16#8, 0x00#8, 0x80#8, 0x92#8, 0xe8#8, 0x03#8, 0x01#8, 0xf9#8,
      0xd7#8, 0x02#8, 0x00#8, 0x14#8 ]
    relocs := [{ offset := 0xd0, kind := .call26, target := .sym extMemcpySym false, addend := 0 }] }

set_option maxRecDepth 80000 in
theorem ct1SampledIgnSubAtom_ok :
    checkSubCodeAtom statesRecvAtom ct1SampledIgnSubAtom 0x2030 = true := by decide

/-! ## 2. `920`-Byte `Ct1Sampled` Tail Chunk Layout & Scratch Regrid -/

private theorem merge_r {base : BitVec 64} {o1 o2 n1 n2 : Nat} {b1 acc : List (BitVec 8)}
    (hb1 : b1.length = n1) (hacc : acc.length = n2)
    (ho : o1 + n1 = o2 := by decide) (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsTo (base + BitVec.ofNat 64 o1) .full b1 ∗ ptsTo (base + BitVec.ofNat 64 o2) .full acc) =
      ptsTo (base + BitVec.ofNat 64 o1) .full (b1 ++ acc) ∧
    (b1 ++ acc).length = n1 + n2 :=
  ⟨ptsTo_merge_off base o1 o2 b1 acc (by omega) (by omega), by rw [List.length_append, hb1, hacc]⟩

private theorem pair64_len (a b : BitVec 64) : (leBytes64 a ++ leBytes64 b).length = 16 := rfl
private theorem pair128_len (a b : BitVec 128) : (leBytes128 a ++ leBytes128 b).length = 32 := rfl

@[simp] theorem readSlice_zero_pair64 (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold Carbon.Pure.readSlice; rw [List.drop_zero, List.take_of_length_le (by simp)]

@[simp] theorem readSlice_zero_pair128 (a b : BitVec 128) :
    Carbon.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32 = leBytes128 a ++ leBytes128 b := by
  unfold Carbon.Pure.readSlice; rw [List.drop_zero, List.take_of_length_le (by simp)]

structure Ct1TailLayout where
  (w08 w10 w18 w20 : BitVec 64) (q28 : BitVec 128) (w38 : BitVec 64) (q40 : BitVec 128)
  (w50 : BitVec 64) (q58 : BitVec 128) (w68 : BitVec 64) (q70 : BitVec 128) (w80 : BitVec 64)
  (q88 q98 qa8 qb8 qc8 qd8 qe8 qf8 q108 q118 q128 q138 q148 q158 q168 q178 q188 q198 q1a8 q1b8 : BitVec 128)
  (w1c8 w1d0 w1d8 w1e0 : BitVec 64) (b1e8 : List (BitVec 8)) (w1f8 : BitVec 64)
  (b200 : List (BitVec 8)) (q378a q378b : BitVec 128) (w398 : BitVec 64)

@[expose] def Ct1TailLayout.toBytes (L : Ct1TailLayout) : List (BitVec 8) :=
  (leBytes64 L.w08 ++ leBytes64 L.w10) ++
  ((leBytes64 L.w18 ++ leBytes64 L.w20) ++
  (leBytes128 L.q28 ++ (leBytes64 L.w38 ++ (leBytes128 L.q40 ++
  (leBytes64 L.w50 ++ (leBytes128 L.q58 ++ (leBytes64 L.w68 ++ (leBytes128 L.q70 ++
  (leBytes64 L.w80 ++ (leBytes128 L.q88 ++ (leBytes128 L.q98 ++ (leBytes128 L.qa8 ++
  (leBytes128 L.qb8 ++ (leBytes128 L.qc8 ++ (leBytes128 L.qd8 ++ (leBytes128 L.qe8 ++
  (leBytes128 L.qf8 ++ ((leBytes128 L.q108 ++ leBytes128 L.q118) ++
  ((leBytes128 L.q128 ++ leBytes128 L.q138) ++
  ((leBytes128 L.q148 ++ leBytes128 L.q158) ++
  ((leBytes128 L.q168 ++ leBytes128 L.q178) ++
  ((leBytes128 L.q188 ++ leBytes128 L.q198) ++
  ((leBytes128 L.q1a8 ++ leBytes128 L.q1b8) ++
  ((leBytes64 L.w1c8 ++ leBytes64 L.w1d0) ++
  ((leBytes64 L.w1d8 ++ leBytes64 L.w1e0) ++
  (L.b1e8 ++ (leBytes64 L.w1f8 ++
  (L.b200 ++ ((leBytes128 L.q378a ++ leBytes128 L.q378b) ++ leBytes64 L.w398)))))))))))))))))))))))))))))

@[expose] def Ct1TailChunksOwn (selfPtr : BitVec 64) (L : Ct1TailLayout) : SepProp :=
  ptsTo (selfPtr + 8#64) .full (leBytes64 L.w08 ++ leBytes64 L.w10) ∗
  ptsTo (selfPtr + 24#64) .full (leBytes64 L.w18 ++ leBytes64 L.w20) ∗
  ptsTo (selfPtr + 40#64) .full (leBytes128 L.q28) ∗ ptsTo (selfPtr + 56#64) .full (leBytes64 L.w38) ∗
  ptsTo (selfPtr + 64#64) .full (leBytes128 L.q40) ∗ ptsTo (selfPtr + 80#64) .full (leBytes64 L.w50) ∗
  ptsTo (selfPtr + 88#64) .full (leBytes128 L.q58) ∗ ptsTo (selfPtr + 104#64) .full (leBytes64 L.w68) ∗
  ptsTo (selfPtr + 112#64) .full (leBytes128 L.q70) ∗ ptsTo (selfPtr + 128#64) .full (leBytes64 L.w80) ∗
  ptsTo (selfPtr + 136#64) .full (leBytes128 L.q88) ∗ ptsTo (selfPtr + 152#64) .full (leBytes128 L.q98) ∗
  ptsTo (selfPtr + 168#64) .full (leBytes128 L.qa8) ∗ ptsTo (selfPtr + 184#64) .full (leBytes128 L.qb8) ∗
  ptsTo (selfPtr + 200#64) .full (leBytes128 L.qc8) ∗ ptsTo (selfPtr + 216#64) .full (leBytes128 L.qd8) ∗
  ptsTo (selfPtr + 232#64) .full (leBytes128 L.qe8) ∗ ptsTo (selfPtr + 248#64) .full (leBytes128 L.qf8) ∗
  ptsTo (selfPtr + 264#64) .full (leBytes128 L.q108 ++ leBytes128 L.q118) ∗
  ptsTo ((selfPtr + 264#64) + 32#64) .full (leBytes128 L.q128 ++ leBytes128 L.q138) ∗
  ptsTo ((selfPtr + 264#64) + 64#64) .full (leBytes128 L.q148 ++ leBytes128 L.q158) ∗
  ptsTo ((selfPtr + 264#64) + 96#64) .full (leBytes128 L.q168 ++ leBytes128 L.q178) ∗
  ptsTo ((selfPtr + 264#64) + 128#64) .full (leBytes128 L.q188 ++ leBytes128 L.q198) ∗
  ptsTo ((selfPtr + 264#64) + 160#64) .full (leBytes128 L.q1a8 ++ leBytes128 L.q1b8) ∗
  ptsTo (selfPtr + 456#64) .full (leBytes64 L.w1c8 ++ leBytes64 L.w1d0) ∗
  ptsTo (selfPtr + 472#64) .full (leBytes64 L.w1d8 ++ leBytes64 L.w1e0) ∗
  ptsTo (selfPtr + 488#64) .full L.b1e8 ∗ ptsTo (selfPtr + 504#64) .full (leBytes64 L.w1f8) ∗
  ptsTo (selfPtr + 512#64) .full L.b200 ∗
  ptsTo (selfPtr + 888#64) .full (leBytes128 L.q378a ++ leBytes128 L.q378b) ∗
  ptsTo (selfPtr + 920#64) .full (leBytes64 L.w398)

private theorem split_w64 {bs : List (BitVec 8)} {n : Nat} (h : bs.length = 8 + n) :
    ∃ (w : BitVec 64) (r : List (BitVec 8)), r.length = n ∧ bs = leBytes64 w ++ r :=
  ⟨word64OfBytesLE (bs.take 8) 0, bs.drop 8, by simp; omega,
   by rw [leBytes64_word64_exact (by simp; omega), List.take_append_drop]⟩

private theorem split_p64 {bs : List (BitVec 8)} {n : Nat} (h : bs.length = 16 + n) :
    ∃ (a b : BitVec 64) (r : List (BitVec 8)), r.length = n ∧ bs = (leBytes64 a ++ leBytes64 b) ++ r := by
  rcases split_w64 (bs := bs) (n := 8 + n) (by omega) with ⟨a, r1, hr1, rfl⟩
  rcases split_w64 hr1 with ⟨b, r2, hr2, rfl⟩
  exact ⟨a, b, r2, hr2, (List.append_assoc _ _ _).symm⟩

private theorem split_q128 {bs : List (BitVec 8)} {n : Nat} (h : bs.length = 16 + n) :
    ∃ (q : BitVec 128) (r : List (BitVec 8)), r.length = n ∧ bs = leBytes128 q ++ r :=
  ⟨word128OfBytesLE (bs.take 16) 0, bs.drop 16, by simp; omega,
   by rw [leBytes128_word128_exact (by simp; omega), List.take_append_drop]⟩

private theorem split_pq128 {bs : List (BitVec 8)} {n : Nat} (h : bs.length = 32 + n) :
    ∃ (a b : BitVec 128) (r : List (BitVec 8)), r.length = n ∧ bs = (leBytes128 a ++ leBytes128 b) ++ r := by
  rcases split_q128 (bs := bs) (n := 16 + n) (by omega) with ⟨a, r1, hr1, rfl⟩
  rcases split_q128 hr1 with ⟨b, r2, hr2, rfl⟩
  exact ⟨a, b, r2, hr2, (List.append_assoc _ _ _).symm⟩

private theorem ct1TailChunks_merge_hi (selfPtr : BitVec 64) (L : Ct1TailLayout)
    (h1e8 : L.b1e8.length = 16) (h200 : L.b200.length = 376) :
    let hiBytes :=
      (leBytes128 L.q108 ++ leBytes128 L.q118) ++
      ((leBytes128 L.q128 ++ leBytes128 L.q138) ++
      ((leBytes128 L.q148 ++ leBytes128 L.q158) ++
      ((leBytes128 L.q168 ++ leBytes128 L.q178) ++
      ((leBytes128 L.q188 ++ leBytes128 L.q198) ++
      ((leBytes128 L.q1a8 ++ leBytes128 L.q1b8) ++
      ((leBytes64 L.w1c8 ++ leBytes64 L.w1d0) ++
      ((leBytes64 L.w1d8 ++ leBytes64 L.w1e0) ++
      (L.b1e8 ++ (leBytes64 L.w1f8 ++
      (L.b200 ++ ((leBytes128 L.q378a ++ leBytes128 L.q378b) ++ leBytes64 L.w398)))))))))))
    (ptsTo (selfPtr + 264#64) .full (leBytes128 L.q108 ++ leBytes128 L.q118) ∗
     ptsTo ((selfPtr + 264#64) + 32#64) .full (leBytes128 L.q128 ++ leBytes128 L.q138) ∗
     ptsTo ((selfPtr + 264#64) + 64#64) .full (leBytes128 L.q148 ++ leBytes128 L.q158) ∗
     ptsTo ((selfPtr + 264#64) + 96#64) .full (leBytes128 L.q168 ++ leBytes128 L.q178) ∗
     ptsTo ((selfPtr + 264#64) + 128#64) .full (leBytes128 L.q188 ++ leBytes128 L.q198) ∗
     ptsTo ((selfPtr + 264#64) + 160#64) .full (leBytes128 L.q1a8 ++ leBytes128 L.q1b8) ∗
     ptsTo (selfPtr + 456#64) .full (leBytes64 L.w1c8 ++ leBytes64 L.w1d0) ∗
     ptsTo (selfPtr + 472#64) .full (leBytes64 L.w1d8 ++ leBytes64 L.w1e0) ∗
     ptsTo (selfPtr + 488#64) .full L.b1e8 ∗
     ptsTo (selfPtr + 504#64) .full (leBytes64 L.w1f8) ∗
     ptsTo (selfPtr + 512#64) .full L.b200 ∗
     ptsTo (selfPtr + 888#64) .full (leBytes128 L.q378a ++ leBytes128 L.q378b) ∗
     ptsTo (selfPtr + 920#64) .full (leBytes64 L.w398)) =
      ptsTo (selfPtr + 264#64) .full hiBytes ∧
    hiBytes.length = 664 := by
  dsimp only; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rcases merge_r (base := selfPtr) (o1 := 888) (o2 := 920) (pair128_len L.q378a L.q378b) (leBytes64_length L.w398) with ⟨e1, l1⟩
  rcases merge_r (base := selfPtr) (o1 := 512) (o2 := 888) h200 l1 with ⟨e2, l2⟩; rcases merge_r (base := selfPtr) (o1 := 504) (o2 := 512) (leBytes64_length L.w1f8) l2 with ⟨e3, l3⟩
  rcases merge_r (base := selfPtr) (o1 := 488) (o2 := 504) h1e8 l3 with ⟨e4, l4⟩; rcases merge_r (base := selfPtr) (o1 := 472) (o2 := 488) (pair64_len L.w1d8 L.w1e0) l4 with ⟨e5, l5⟩
  rcases merge_r (base := selfPtr) (o1 := 456) (o2 := 472) (pair64_len L.w1c8 L.w1d0) l5 with ⟨e6, l6⟩; rcases merge_r (base := selfPtr) (o1 := 424) (o2 := 456) (pair128_len L.q1a8 L.q1b8) l6 with ⟨e7, l7⟩
  rcases merge_r (base := selfPtr) (o1 := 392) (o2 := 424) (pair128_len L.q188 L.q198) l7 with ⟨e8, l8⟩; rcases merge_r (base := selfPtr) (o1 := 360) (o2 := 392) (pair128_len L.q168 L.q178) l8 with ⟨e9, l9⟩
  rcases merge_r (base := selfPtr) (o1 := 328) (o2 := 360) (pair128_len L.q148 L.q158) l9 with ⟨e10, l10⟩; rcases merge_r (base := selfPtr) (o1 := 296) (o2 := 328) (pair128_len L.q128 L.q138) l10 with ⟨e11, l11⟩
  rcases merge_r (base := selfPtr) (o1 := 264) (o2 := 296) (pair128_len L.q108 L.q118) l11 with ⟨e12, l12⟩
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]; exact ⟨rfl, l12⟩

theorem ct1TailChunks_eq_ptsTo (selfPtr : BitVec 64) (L : Ct1TailLayout)
    (h1e8 : L.b1e8.length = 16) (h200 : L.b200.length = 376) :
    Ct1TailChunksOwn selfPtr L = ptsTo (selfPtr + 8#64) .full L.toBytes := by
  unfold Ct1TailChunksOwn Ct1TailLayout.toBytes
  rcases ct1TailChunks_merge_hi selfPtr L h1e8 h200 with ⟨ehi, l12⟩; rw [ehi]
  rcases merge_r (base := selfPtr) (o1 := 248) (o2 := 264) (leBytes128_length L.qf8) l12 with ⟨e13, l13⟩; rcases merge_r (base := selfPtr) (o1 := 232) (o2 := 248) (leBytes128_length L.qe8) l13 with ⟨e14, l14⟩
  rcases merge_r (base := selfPtr) (o1 := 216) (o2 := 232) (leBytes128_length L.qd8) l14 with ⟨e15, l15⟩; rcases merge_r (base := selfPtr) (o1 := 200) (o2 := 216) (leBytes128_length L.qc8) l15 with ⟨e16, l16⟩
  rcases merge_r (base := selfPtr) (o1 := 184) (o2 := 200) (leBytes128_length L.qb8) l16 with ⟨e17, l17⟩; rcases merge_r (base := selfPtr) (o1 := 168) (o2 := 184) (leBytes128_length L.qa8) l17 with ⟨e18, l18⟩
  rcases merge_r (base := selfPtr) (o1 := 152) (o2 := 168) (leBytes128_length L.q98) l18 with ⟨e19, l19⟩; rcases merge_r (base := selfPtr) (o1 := 136) (o2 := 152) (leBytes128_length L.q88) l19 with ⟨e20, l20⟩
  rcases merge_r (base := selfPtr) (o1 := 128) (o2 := 136) (leBytes64_length L.w80) l20 with ⟨e21, l21⟩; rcases merge_r (base := selfPtr) (o1 := 112) (o2 := 128) (leBytes128_length L.q70) l21 with ⟨e22, l22⟩
  rcases merge_r (base := selfPtr) (o1 := 104) (o2 := 112) (leBytes64_length L.w68) l22 with ⟨e23, l23⟩; rcases merge_r (base := selfPtr) (o1 := 88) (o2 := 104) (leBytes128_length L.q58) l23 with ⟨e24, l24⟩
  rcases merge_r (base := selfPtr) (o1 := 80) (o2 := 88) (leBytes64_length L.w50) l24 with ⟨e25, l25⟩; rcases merge_r (base := selfPtr) (o1 := 64) (o2 := 80) (leBytes128_length L.q40) l25 with ⟨e26, l26⟩
  rcases merge_r (base := selfPtr) (o1 := 56) (o2 := 64) (leBytes64_length L.w38) l26 with ⟨e27, l27⟩; rcases merge_r (base := selfPtr) (o1 := 40) (o2 := 56) (leBytes128_length L.q28) l27 with ⟨e28, l28⟩
  rcases merge_r (base := selfPtr) (o1 := 24) (o2 := 40) (pair64_len L.w18 L.w20) l28 with ⟨e29, l29⟩; rcases merge_r (base := selfPtr) (o1 := 8) (o2 := 24) (pair64_len L.w08 L.w10) l29 with ⟨e30, _⟩
  rw [e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30]

theorem decompose_tail_920 (bs : List (BitVec 8)) (h : bs.length = 920) :
    ∃ L : Ct1TailLayout, L.b1e8.length = 16 ∧ L.b200.length = 376 ∧ bs = L.toBytes := by
  rcases split_p64 (n := 904) h with ⟨w08, w10, r1, h1, rfl⟩; rcases split_p64 (n := 888) h1 with ⟨w18, w20, r2, h2, rfl⟩
  rcases split_q128 (n := 872) h2 with ⟨q28, r3, h3, rfl⟩; rcases split_w64 (n := 864) h3 with ⟨w38, r4, h4, rfl⟩
  rcases split_q128 (n := 848) h4 with ⟨q40, r5, h5, rfl⟩; rcases split_w64 (n := 840) h5 with ⟨w50, r6, h6, rfl⟩
  rcases split_q128 (n := 824) h6 with ⟨q58, r7, h7, rfl⟩; rcases split_w64 (n := 816) h7 with ⟨w68, r8, h8, rfl⟩
  rcases split_q128 (n := 800) h8 with ⟨q70, r9, h9, rfl⟩; rcases split_w64 (n := 792) h9 with ⟨w80, r10, h10, rfl⟩
  rcases split_q128 (n := 776) h10 with ⟨q88, r11, h11, rfl⟩; rcases split_q128 (n := 760) h11 with ⟨q98, r12, h12, rfl⟩
  rcases split_q128 (n := 744) h12 with ⟨qa8, r13, h13, rfl⟩; rcases split_q128 (n := 728) h13 with ⟨qb8, r14, h14, rfl⟩
  rcases split_q128 (n := 712) h14 with ⟨qc8, r15, h15, rfl⟩; rcases split_q128 (n := 696) h15 with ⟨qd8, r16, h16, rfl⟩
  rcases split_q128 (n := 680) h16 with ⟨qe8, r17, h17, rfl⟩; rcases split_q128 (n := 664) h17 with ⟨qf8, r18, h18, rfl⟩
  rcases split_pq128 (n := 632) h18 with ⟨q108, q118, r19, h19, rfl⟩; rcases split_pq128 (n := 600) h19 with ⟨q128, q138, r20, h20, rfl⟩
  rcases split_pq128 (n := 568) h20 with ⟨q148, q158, r21, h21, rfl⟩; rcases split_pq128 (n := 536) h21 with ⟨q168, q178, r22, h22, rfl⟩
  rcases split_pq128 (n := 504) h22 with ⟨q188, q198, r23, h23, rfl⟩; rcases split_pq128 (n := 472) h23 with ⟨q1a8, q1b8, r24, h24, rfl⟩
  rcases split_p64 (n := 456) h24 with ⟨w1c8, w1d0, r25, h25, rfl⟩; rcases split_p64 (n := 440) h25 with ⟨w1d8, w1e0, r26, h26, rfl⟩
  rcases bs_split (n1 := 16) (n2 := 424) h26 with ⟨b1e8, r27, hb1e8, h27, rfl⟩; rcases split_w64 (n := 416) h27 with ⟨w1f8, r28, h28, rfl⟩
  rcases bs_split (n1 := 376) (n2 := 40) h28 with ⟨b200, r29, hb200, h29, rfl⟩; rcases split_pq128 (n := 8) h29 with ⟨q378a, q378b, r30, h30, rfl⟩
  rw [(leBytes64_word64_exact h30).symm]
  exact ⟨⟨w08, w10, w18, w20, q28, w38, q40, w50, q58, w68, q70, w80,
    q88, q98, qa8, qb8, qc8, qd8, qe8, qf8, q108, q118, q128, q138, q148, q158, q168, q178,
    q188, q198, q1a8, q1b8, w1c8, w1d0, w1d8, w1e0, b1e8, w1f8, b200, q378a, q378b,
    word64OfBytesLE r30 0⟩, hb1e8, hb200, rfl⟩

/-- Pre-`memcpy` SIMD spill layout on `[spF + 0x30 .. spF + 0x1b0)` (`384` B). -/
@[expose] def SelfScratchWriteOwn (spF : BitVec 64) (L : Ct1TailLayout) : SepProp :=
  ptsTo (spF + 48#64) .full (leBytes128 L.qa8) ∗ ptsTo (spF + 64#64) .full (leBytes128 L.q98 ++ leBytes128 L.q88) ∗
  ptsTo (spF + 96#64) .full (leBytes128 L.q70 ++ leBytes128 L.q58) ∗ ptsTo (spF + 128#64) .full (leBytes128 L.q40 ++ leBytes128 L.q28) ∗
  ptsTo (spF + 160#64) .full (leBytes128 L.q1a8 ++ leBytes128 L.q188) ∗ ptsTo (spF + 192#64) .full (leBytes128 L.q168 ++ leBytes128 L.q178) ∗
  ptsTo (spF + 224#64) .full (leBytes128 L.q198) ∗ ptsTo (spF + 240#64) .full (leBytes128 L.q148 ++ leBytes128 L.q158) ∗
  ptsTo (spF + 272#64) .full (leBytes128 L.qb8 ++ leBytes128 L.q128) ∗ ptsTo (spF + 304#64) .full (leBytes128 L.q138) ∗
  ptsTo (spF + 320#64) .full (leBytes128 L.q108 ++ leBytes128 L.q118) ∗ ptsTo (spF + 352#64) .full (leBytes128 L.qf8 ++ leBytes128 L.qe8) ∗
  ptsTo (spF + 384#64) .full (leBytes128 L.qd8 ++ leBytes128 L.qc8) ∗ ptsTo (spF + 416#64) .full (leBytes128 L.q1b8)

/-- Post-`memcpy` straddled `ldp`/`ldr` SIMD read layout on `[spF + 0x30 .. spF + 0x1b0)` (`384` B). -/
@[expose] def SelfScratchReadOwn (spF : BitVec 64) (L : Ct1TailLayout) : SepProp :=
  ptsTo (spF + 48#64) .full (leBytes128 L.qa8 ++ leBytes128 L.q98) ∗ ptsTo (spF + 80#64) .full (leBytes128 L.q88 ++ leBytes128 L.q70) ∗
  ptsTo (spF + 112#64) .full (leBytes128 L.q58 ++ leBytes128 L.q40) ∗ ptsTo (spF + 144#64) .full (leBytes128 L.q28) ∗
  ptsTo (spF + 160#64) .full (leBytes128 L.q1a8 ++ leBytes128 L.q188) ∗ ptsTo (spF + 192#64) .full (leBytes128 L.q168 ++ leBytes128 L.q178) ∗
  ptsTo (spF + 224#64) .full (leBytes128 L.q198 ++ leBytes128 L.q148) ∗ ptsTo (spF + 256#64) .full (leBytes128 L.q158 ++ leBytes128 L.qb8) ∗
  ptsTo (spF + 288#64) .full (leBytes128 L.q128 ++ leBytes128 L.q138) ∗ ptsTo (spF + 320#64) .full (leBytes128 L.q108 ++ leBytes128 L.q118) ∗
  ptsTo (spF + 352#64) .full (leBytes128 L.qf8 ++ leBytes128 L.qe8) ∗ ptsTo (spF + 384#64) .full (leBytes128 L.qd8) ∗
  ptsTo (spF + 400#64) .full (leBytes128 L.qc8 ++ leBytes128 L.q1b8)

theorem regrid_self_scratch (spF : BitVec 64) (L : Ct1TailLayout) :
    SelfScratchWriteOwn spF L = SelfScratchReadOwn spF L := by
  unfold SelfScratchWriteOwn SelfScratchReadOwn
  rcases merge_r (base := spF) (o1 := 384) (o2 := 416) (pair128_len L.qd8 L.qc8) (leBytes128_length L.q1b8) with ⟨w1, lw1⟩
  rcases merge_r (base := spF) (o1 := 352) (o2 := 384) (pair128_len L.qf8 L.qe8) lw1 with ⟨w2, lw2⟩; rcases merge_r (base := spF) (o1 := 320) (o2 := 352) (pair128_len L.q108 L.q118) lw2 with ⟨w3, lw3⟩
  rcases merge_r (base := spF) (o1 := 304) (o2 := 320) (leBytes128_length L.q138) lw3 with ⟨w4, lw4⟩; rcases merge_r (base := spF) (o1 := 272) (o2 := 304) (pair128_len L.qb8 L.q128) lw4 with ⟨w5, lw5⟩
  rcases merge_r (base := spF) (o1 := 240) (o2 := 272) (pair128_len L.q148 L.q158) lw5 with ⟨w6, lw6⟩; rcases merge_r (base := spF) (o1 := 224) (o2 := 240) (leBytes128_length L.q198) lw6 with ⟨w7, lw7⟩
  rcases merge_r (base := spF) (o1 := 192) (o2 := 224) (pair128_len L.q168 L.q178) lw7 with ⟨w8, lw8⟩; rcases merge_r (base := spF) (o1 := 160) (o2 := 192) (pair128_len L.q1a8 L.q188) lw8 with ⟨w9, lw9⟩
  rcases merge_r (base := spF) (o1 := 128) (o2 := 160) (pair128_len L.q40 L.q28) lw9 with ⟨w10, lw10⟩; rcases merge_r (base := spF) (o1 := 96) (o2 := 128) (pair128_len L.q70 L.q58) lw10 with ⟨w11, lw11⟩
  rcases merge_r (base := spF) (o1 := 64) (o2 := 96) (pair128_len L.q98 L.q88) lw11 with ⟨w12, lw12⟩; rcases merge_r (base := spF) (o1 := 48) (o2 := 64) (leBytes128_length L.qa8) lw12 with ⟨w13, _⟩
  rcases merge_r (base := spF) (o1 := 384) (o2 := 400) (leBytes128_length L.qd8) (pair128_len L.qc8 L.q1b8) with ⟨r1, lr1⟩; rcases merge_r (base := spF) (o1 := 352) (o2 := 384) (pair128_len L.qf8 L.qe8) lr1 with ⟨r2, lr2⟩
  rcases merge_r (base := spF) (o1 := 320) (o2 := 352) (pair128_len L.q108 L.q118) lr2 with ⟨r3, lr3⟩; rcases merge_r (base := spF) (o1 := 288) (o2 := 320) (pair128_len L.q128 L.q138) lr3 with ⟨r4, lr4⟩
  rcases merge_r (base := spF) (o1 := 256) (o2 := 288) (pair128_len L.q158 L.qb8) lr4 with ⟨r5, lr5⟩; rcases merge_r (base := spF) (o1 := 224) (o2 := 256) (pair128_len L.q198 L.q148) lr5 with ⟨r6, lr6⟩
  rcases merge_r (base := spF) (o1 := 192) (o2 := 224) (pair128_len L.q168 L.q178) lr6 with ⟨r7, lr7⟩; rcases merge_r (base := spF) (o1 := 160) (o2 := 192) (pair128_len L.q1a8 L.q188) lr7 with ⟨r8, lr8⟩
  rcases merge_r (base := spF) (o1 := 144) (o2 := 160) (leBytes128_length L.q28) lr8 with ⟨r9, lr9⟩; rcases merge_r (base := spF) (o1 := 112) (o2 := 144) (pair128_len L.q58 L.q40) lr9 with ⟨r10, lr10⟩
  rcases merge_r (base := spF) (o1 := 80) (o2 := 112) (pair128_len L.q88 L.q70) lr10 with ⟨r11, lr11⟩; rcases merge_r (base := spF) (o1 := 48) (o2 := 80) (pair128_len L.qa8 L.q98) lr11 with ⟨r12, _⟩
  rw [w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12]
  simp only [List.append_assoc]

theorem reclaim_self_scratch (spF : BitVec 64) (L : Ct1TailLayout) :
    (ptsToUninit spF 32 ∗
     ptsTo (spF + 32#64) .full (leBytes64 L.w08 ++ leBytes64 L.w18) ∗
     SelfScratchReadOwn spF L) ⊢ |==> ptsToUninit spF 0x1b0 := by
  unfold SelfScratchReadOwn
  rcases merge_r (base := spF) (o1 := 384) (o2 := 400) (leBytes128_length L.qd8) (pair128_len L.qc8 L.q1b8) with ⟨r1, lr1⟩
  rcases merge_r (base := spF) (o1 := 352) (o2 := 384) (pair128_len L.qf8 L.qe8) lr1 with ⟨r2, lr2⟩; rcases merge_r (base := spF) (o1 := 320) (o2 := 352) (pair128_len L.q108 L.q118) lr2 with ⟨r3, lr3⟩
  rcases merge_r (base := spF) (o1 := 288) (o2 := 320) (pair128_len L.q128 L.q138) lr3 with ⟨r4, lr4⟩; rcases merge_r (base := spF) (o1 := 256) (o2 := 288) (pair128_len L.q158 L.qb8) lr4 with ⟨r5, lr5⟩
  rcases merge_r (base := spF) (o1 := 224) (o2 := 256) (pair128_len L.q198 L.q148) lr5 with ⟨r6, lr6⟩; rcases merge_r (base := spF) (o1 := 192) (o2 := 224) (pair128_len L.q168 L.q178) lr6 with ⟨r7, lr7⟩
  rcases merge_r (base := spF) (o1 := 160) (o2 := 192) (pair128_len L.q1a8 L.q188) lr7 with ⟨r8, lr8⟩; rcases merge_r (base := spF) (o1 := 144) (o2 := 160) (leBytes128_length L.q28) lr8 with ⟨r9, lr9⟩
  rcases merge_r (base := spF) (o1 := 112) (o2 := 144) (pair128_len L.q58 L.q40) lr9 with ⟨r10, lr10⟩; rcases merge_r (base := spF) (o1 := 80) (o2 := 112) (pair128_len L.q88 L.q70) lr10 with ⟨r11, lr11⟩
  rcases merge_r (base := spF) (o1 := 48) (o2 := 80) (pair128_len L.qa8 L.q98) lr11 with ⟨r12, lr12⟩; rcases merge_r (base := spF) (o1 := 32) (o2 := 48) (pair64_len L.w08 L.w18) lr12 with ⟨r13, lr13⟩
  rw [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13]
  exact bupd_uninit_join_zero spF (n1 := 32) (n2 := 400) (n := 0x1b0)
    (bupd_intro (ptsToUninit spF 32)) (bupd_uninit_ptsTo (spF + 32#64) _ lr13)

private theorem u_split_off (base : BitVec 64) {o1 o2 n1 n2 n : Nat}
    (ho : o1 + n1 = o2 := by decide) (hn : n1 + n2 = n := by decide) (h64 : n ≤ 2 ^ 64 := by decide) :
    ptsToUninit (base + BitVec.ofNat 64 o1) n =
      (ptsToUninit (base + BitVec.ofNat 64 o1) n1 ∗ ptsToUninit (base + BitVec.ofNat 64 o2) n2) := by
  subst ho; subst hn; rw [ptsToUninit_add h64, BitVec.add_assoc, ← BitVec.ofNat_add]

private def SelfStackUninitOwn (spF : BitVec 64) : SepProp :=
  ptsToUninit spF 32 ∗ ptsToUninit (spF + 32#64) 16 ∗ ptsToUninit (spF + 48#64) 16 ∗ ptsToUninit (spF + 64#64) 32 ∗
  ptsToUninit (spF + 96#64) 32 ∗ ptsToUninit (spF + 128#64) 32 ∗ ptsToUninit (spF + 160#64) 32 ∗ ptsToUninit (spF + 192#64) 32 ∗
  ptsToUninit (spF + 224#64) 16 ∗ ptsToUninit (spF + 240#64) 32 ∗ ptsToUninit (spF + 272#64) 32 ∗ ptsToUninit (spF + 304#64) 16 ∗
  ptsToUninit (spF + 320#64) 32 ∗ ptsToUninit (spF + 352#64) 32 ∗ ptsToUninit (spF + 384#64) 32 ∗ ptsToUninit (spF + 416#64) 16 ∗
  ptsToUninit (spF + 432#64) 8 ∗ ptsToUninit (spF + 440#64) 16 ∗ ptsToUninit (spF + 456#64) 8 ∗ ptsToUninit (spF + 464#64) 16 ∗
  ptsToUninit (spF + 480#64) 32 ∗ ptsToUninit (spF + 512#64) 8 ∗ ptsToUninit (spF + 520#64) 8 ∗ ptsToUninit (spF + 528#64) 376 ∗
  ptsToUninit (spF + 904#64) 8 ∗ ptsToUninit (spF + 912#64) 16 ∗ ptsToUninit (spF + 928#64) 0xc60

private theorem selfStackUninit_eq (spF : BitVec 64) :
    ptsToUninit spF 0x1000 = SelfStackUninitOwn spF := by
  unfold SelfStackUninitOwn
  rw [show (0x1000 : Nat) = 32 + 4064 from rfl, ptsToUninit_add (by decide)]
  rw [u_split_off spF (o1 := 32) (o2 := 48) (n1 := 16) (n2 := 4048), u_split_off spF (o1 := 48) (o2 := 64) (n1 := 16) (n2 := 4032),
      u_split_off spF (o1 := 64) (o2 := 96) (n1 := 32) (n2 := 4000), u_split_off spF (o1 := 96) (o2 := 128) (n1 := 32) (n2 := 3968),
      u_split_off spF (o1 := 128) (o2 := 160) (n1 := 32) (n2 := 3936), u_split_off spF (o1 := 160) (o2 := 192) (n1 := 32) (n2 := 3904),
      u_split_off spF (o1 := 192) (o2 := 224) (n1 := 32) (n2 := 3872), u_split_off spF (o1 := 224) (o2 := 240) (n1 := 16) (n2 := 3856),
      u_split_off spF (o1 := 240) (o2 := 272) (n1 := 32) (n2 := 3824), u_split_off spF (o1 := 272) (o2 := 304) (n1 := 32) (n2 := 3792),
      u_split_off spF (o1 := 304) (o2 := 320) (n1 := 16) (n2 := 3776), u_split_off spF (o1 := 320) (o2 := 352) (n1 := 32) (n2 := 3744),
      u_split_off spF (o1 := 352) (o2 := 384) (n1 := 32) (n2 := 3712), u_split_off spF (o1 := 384) (o2 := 416) (n1 := 32) (n2 := 3680),
      u_split_off spF (o1 := 416) (o2 := 432) (n1 := 16) (n2 := 3664), u_split_off spF (o1 := 432) (o2 := 440) (n1 := 8) (n2 := 3656),
      u_split_off spF (o1 := 440) (o2 := 456) (n1 := 16) (n2 := 3640), u_split_off spF (o1 := 456) (o2 := 464) (n1 := 8) (n2 := 3632),
      u_split_off spF (o1 := 464) (o2 := 480) (n1 := 16) (n2 := 3616), u_split_off spF (o1 := 480) (o2 := 512) (n1 := 32) (n2 := 3584),
      u_split_off spF (o1 := 512) (o2 := 520) (n1 := 8) (n2 := 3576), u_split_off spF (o1 := 520) (o2 := 528) (n1 := 8) (n2 := 3568),
      u_split_off spF (o1 := 528) (o2 := 904) (n1 := 376) (n2 := 3192), u_split_off spF (o1 := 904) (o2 := 912) (n1 := 8) (n2 := 3184),
      u_split_off spF (o1 := 912) (o2 := 928) (n1 := 16) (n2 := 0xc60)]

/-! ## 3. Shared `0x2164..0x2170 -> 0x2ccc` Epilogue Handoff & Self-Preserving Paths -/

private theorem reaches_rw_focus {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B R : SepProp} {post : BitVec 64 → SepProp}
    (heq : A = B) (hk : Reaches onExit pc (B ∗ R) post)
    (hperm : P ⊢ A ∗ R := by sep_frame; exact Entails.rfl) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (heq ▸ hperm) hk

private theorem pack_self_ok_result {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {m : MallocngIface onExit pl}
    (rb rb' : MachineRegs) (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (L : Ct1TailLayout) (b1d0 : List (BitVec 8)) (H : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (h1e8 : L.b1e8.length = 16) (h200 : L.b200.length = 376) (hb1d0 : b1d0.length = 16)
    (hrec : ∀ dst : BitVec 64, dst.toNat + 920 ≤ 2 ^ 64 →
      (ptsTo dst .full L.toBytes ∗ H) ⊢ Ct1SampledTailOwn m.Block dst s)
    (hrecv_eq : States.recv K (.ct1Sampled s) msg = .ok { key := none, state := .ct1Sampled s }) :
    (ptsTo outPtr .full (leBytes64 (polyEncTagWord s.sending_ct1) ++ L.toBytes) ∗
     ptsTo (outPtr + 0x3a0#64) .full (leBytes64 vecNoneNicheWord ++ (leBytes64 L.w1e0 ++ b1d0)) ∗
     (H ∗ ptsToUninit selfPtr 0x3a0 ∗
      MessageOwn msgPtr dqMsg msg ∗ m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)) ⊢
      |==> (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Sampled s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail physNeed slotsNeed stackNeed).post rb rb' := by
  have hlen : L.toBytes.length = 920 := by
    unfold Ct1TailLayout.toBytes
    simp only [List.length_append, leBytes64_length, leBytes128_length, h1e8, h200, Nat.reduceAdd]
  rw [← ptsTo_merge_zero outPtr 8 (leBytes64 (polyEncTagWord s.sending_ct1)) L.toBytes rfl
    (by simp [hlen])]
  have hst : (ptsToU64 outPtr .full (polyEncTagWord s.sending_ct1) ∗
      (ptsTo (outPtr + 8#64) .full L.toBytes ∗ H)) ⊢
      StatesOwn m.Block outPtr .full (.ct1Sampled s) :=
    Entails.trans (sepConj_mono Entails.rfl
      (hrec (outPtr + 8#64) (add_ofNat_bound (n1 := 8) (n2 := 920) (by omega))))
      (pack_statesCt1Sampled m.Block outPtr s (by omega))
  have hsec := pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64) L.w1e0 b1d0
    (add_ofNat_bound (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb1d0
  refine Entails.trans ?_ (bupd_intro _)
  unfold StatesRecvDefs.statesRecvSpec
  dsimp only
  rw [hrecv_eq]
  unfold StatesRecvResultOwn; dsimp only
  refine Entails.trans ?_ (sepExists_intro _ physAvail)
  refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
  refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsToU64 outPtr .full (polyEncTagWord s.sending_ct1) ∗
      (ptsTo (outPtr + 8#64) .full L.toBytes ∗ H)) ∗
     ptsTo (outPtr + 0x3a0#64) .full (leBytes64 vecNoneNicheWord ++ (leBytes64 L.w1e0 ++ b1d0))) ∗
    (ptsToUninit selfPtr 0x3a0 ∗ MessageOwn msgPtr dqMsg msg ∗
     m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)) ?_
  refine Entails.trans (sepConj_mono (sepConj_mono hst hsec) Entails.rfl) ?_
  sep_perm

private theorem reaches_bind_regs0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {B : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : ∀ rCur : MachineRegs, rCur = r → Reaches onExit pc (regsOwn rCur ∗ B) post) :
    Reaches onExit pc (regsOwn r ∗ B) post :=
  hk r rfl

private theorem ct1Sampled_tail_0x2164 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (rb r : MachineRegs) (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (L : Ct1TailLayout) (b1d0 : List (BitVec 8)) (H : SepProp)
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (h1e8 : L.b1e8.length = 16) (h200 : L.b200.length = 376) (hb1d0 : b1d0.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hpl : SpqrRecvPlacement pl)
    (hrec : ∀ dst : BitVec 64, dst.toNat + 920 ≤ 2 ^ 64 →
      (ptsTo dst .full L.toBytes ∗ H) ⊢ Ct1SampledTailOwn m.Block dst s)
    (hrecv_eq : States.recv K (.ct1Sampled s) msg = .ok { key := none, state := .ct1Sampled s })
    (hr_sp : r.sp = rb.sp - 0x10a0#64) (hr_x19 : r.x19 = outPtr) (hr_x12 : r.x12 = outPtr + 0x108#64)
    (hr_x21 : r.x21 = polyEncTagWord s.sending_ct1)
    (hr_x15 : r.x15 = L.w08) (hr_x14 : r.x14 = L.w18) (hr_x17 : r.x17 = L.w20)
    (hr_x16 : r.x16 = L.w38) (hr_x18 : r.x18 = L.w68) (hr_x26 : r.x26 = L.w80)
    (hr_x28 : r.x28 = L.w1d8) (hr_x20 : r.x20 = L.w1e0) (hr_x2 : r.x2 = L.w1f8)
    (hr_x8 : r.x8 = L.w398)
    (hr_v0 : r.simd.v0 = L.q378a) (hr_v1 : r.simd.v1 = L.q378b)
    (hr_v9 : r.simd.v9 = L.q28) (hr_v10 : r.simd.v10 = L.q40)
    (hr_v11 : r.simd.v11 = L.q58) (hr_v12 : r.simd.v12 = L.q70)
    (hr_v13 : r.simd.v13 = L.q88) (hr_v14 : r.simd.v14 = L.q98)
    (hr_v15 : r.simd.v15 = L.qa8) (hr_v8 : r.simd.v8 = L.qb8)
    (hr_v20 : r.simd.v20 = L.qc8) (hr_v21 : r.simd.v21 = L.qd8)
    (hr_v22 : r.simd.v22 = L.qe8) (hr_v23 : r.simd.v23 = L.qf8)
    (hr_v26 : r.simd.v26 = L.q108) (hr_v16 : r.simd.v16 = L.q118)
    (hr_v27 : r.simd.v27 = L.q128) (hr_v17 : r.simd.v17 = L.q138)
    (hr_v28 : r.simd.v28 = L.q148) (hr_v18 : r.simd.v18 = L.q158)
    (hr_v29 : r.simd.v29 = L.q168) (hr_v19 : r.simd.v19 = L.q178)
    (hr_v30 : r.simd.v30 = L.q188) (hr_v2 : r.simd.v2 = L.q198)
    (hr_v31 : r.simd.v31 = L.q1a8) (hr_v3 : r.simd.v3 = L.q1b8) :
    let spF := rb.sp - 0x10a0#64
    let stackNeed := statesRecvStackNeed deps contracts
    let physNeed := statesRecvPhysNeed deps contracts (.ct1Sampled s)
    let slotsNeed := statesRecvSlotsNeed deps contracts (.ct1Sampled s)
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x2164#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
       ptsToUninit spF 32 ∗ ptsTo (spF + 32#64) .full (leBytes64 L.w08 ++ leBytes64 L.w18) ∗
       SelfScratchReadOwn spF L ∗ ptsToU64 (spF + 432#64) .full L.w1d0 ∗
       ptsTo (spF + 440#64) .full (leBytes64 L.w50 ++ leBytes64 L.w1c8) ∗
       ptsToU64 (spF + 456#64) .full L.w10 ∗ ptsTo (spF + 464#64) .full b1d0 ∗
       ptsToUninit (spF + 480#64) 32 ∗ ptsToUninit (spF + 512#64) 8 ∗ ptsToUninit (spF + 520#64) 8 ∗
       ptsTo (spF + 528#64) .full L.b200 ∗ ptsToUninit (spF + 904#64) 8 ∗
       ptsTo (spF + 912#64) .full L.b1e8 ∗ ptsToUninit (spF + 928#64) 0xc60 ∗ FrameSavedOwn rb stackNeed ∗
       ptsToU64 selfPtr .full (polyEncTagWord s.sending_ct1) ∗ Ct1TailChunksOwn selfPtr L ∗ H ∗
       MessageOwn msgPtr dqMsg msg ∗ m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Sampled s) msg
          (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
          physAvail slotsAvail physNeed slotsNeed stackNeed).post rb rb') := by
  dsimp only
  refine reaches_with_subAtom statesRecvAtom ct1SampledIgnSubAtom 0x2030 0x134 hcode rfl
    ct1SampledIgnSubAtom_ok fun _ _ _ => ?_
  have hstk : 0x10a0 ≤ statesRecvStackNeed deps contracts := by unfold statesRecvStackNeed; omega
  have hspF16 : (rb.sp - 0x10a0#64).toNat % 16 = 0 := spF_mod16 hsp16 hsp_bnd
  have hb480 := sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := 480) (sz := 32) (by decide) (by decide) (by decide) (by decide)
  have hb512 := sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := 512) (sz := 8) (by decide) (by decide) (by decide) (by decide)
  refine reaches_bupd_focus (reclaim_self_scratch (rb.sp - 0x10a0#64) L) ?_ (hperm := by sep_frame; try exact Entails.rfl)
  rw [ct1TailChunks_eq_ptsTo selfPtr L h1e8 h200]
  have hlen_tail : L.toBytes.length = 920 := by
    unfold Ct1TailLayout.toBytes
    simp only [List.length_append, leBytes64_length, leBytes128_length, h1e8, h200, Nat.reduceAdd]
  have hself_rec : (ptsToU64 selfPtr .full (polyEncTagWord s.sending_ct1) ∗
      ptsTo (selfPtr + 8#64) .full L.toBytes) ⊢ |==> ptsToUninit selfPtr 0x3a0 :=
    bupd_uninit_join_zero selfPtr (n1 := 8) (n2 := 920) (n := 0x3a0)
      (bupd_uninit_u64 selfPtr _) (bupd_uninit_ptsTo (selfPtr + 8#64) _ hlen_tail)
  refine reaches_bupd_focus hself_rec ?_ (hperm := by sep_frame; try exact Entails.rfl)
  have hsplit_1b8 : ptsTo ((rb.sp - 0x10a0#64) + 440#64) .full (leBytes64 L.w50 ++ leBytes64 L.w1c8) =
      (ptsTo ((rb.sp - 0x10a0#64) + 440#64) .full (leBytes64 L.w50) ∗
       ptsTo ((rb.sp - 0x10a0#64) + 448#64) .full (leBytes64 L.w1c8)) :=
    (ptsTo_merge_off (rb.sp - 0x10a0#64) 440 448 (leBytes64 L.w50) (leBytes64 L.w1c8) rfl (by simp)).symm
  sep_rw [Entails.of_eq hsplit_1b8]
  have hr : r = { r with
      sp := rb.sp - 0x10a0#64, x8 := L.w398,
      simd := { r.simd with v0 := L.q378a, v1 := L.q378b } } := by
    cases r with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ simd =>
      cases simd; dsimp only at hr_sp hr_x8 hr_v0 hr_v1 ⊢
      subst hr_sp; subst hr_x8; subst hr_v0; subst hr_v1; rfl
  rw [hr]
  sym_steps 4
  have hpc : (shiftAtomPl pl statesRecvAtom.id ct1SampledIgnSubAtom.id 0x2030).atomAddr
      ct1SampledIgnSubAtom.id + 0xc9c#64 = pl.atomAddr statesRecvAtom.id + 0x2ccc#64 := by
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc]
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
  let r' : MachineRegs := { r with
    sp := rb.sp - 0x10a0#64, x8 := L.w398, x22 := -1#64,
    simd := { r.simd with v0 := L.q378a, v1 := L.q378b } }
  refine Reaches.mono_pre
    (by unfold EpilogueStageOwn Carbon.ptsToU64; sep_frame; try exact Entails.rfl)
    (states_recv_ok_epilogue deps rb r' (statesRecvStackNeed deps contracts) outPtr
      L.w1d0 L.w50 L.w1c8 L.w10 b1d0 (leBytes128 L.q378a ++ leBytes128 L.q378b)
      L.w398 L.b200 L.b1e8
      (rest := H ∗ ptsToUninit selfPtr 0x3a0 ∗
        MessageOwn msgPtr dqMsg msg ∗ m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
      hsp16 hsp_bnd hstk rfl hr_x19 hr_x12 hout_al hout_bnd
      hb1d0 (pair128_len L.q378a L.q378b) h200 h1e8 hcode
      (hpl.ven_states_recv 0x2d5c (by decide)) ?_)
  have hep : epilogueStateBytes r' L.w1d0 L.w50 L.w1c8 L.w10
      (leBytes128 L.q378a ++ leBytes128 L.q378b) L.w398 L.b200 L.b1e8 =
      leBytes64 (polyEncTagWord s.sending_ct1) ++ L.toBytes := by
    unfold epilogueStateBytes Ct1TailLayout.toBytes; dsimp only [r']
    rw [hr_x21, hr_x15, hr_x14, hr_x17, hr_x16, hr_x18, hr_x26, hr_x28, hr_x20, hr_x2,
        hr_v9, hr_v10, hr_v11, hr_v12, hr_v13, hr_v14, hr_v15, hr_v8,
        hr_v20, hr_v21, hr_v22, hr_v23, hr_v26, hr_v16, hr_v27, hr_v17,
        hr_v28, hr_v18, hr_v29, hr_v19, hr_v30, hr_v2, hr_v31, hr_v3]
    simp only [List.append_assoc]
  rw [hep, show r'.x22 = vecNoneNicheWord from rfl, show r'.x20 = L.w1e0 from hr_x20]
  exact pack_self_ok_result rb rb outPtr selfPtr msgPtr dqMsg dqLog logVal s msg
    physAvail slotsAvail
    (statesRecvPhysNeed deps contracts (.ct1Sampled s))
    (statesRecvSlotsNeed deps contracts (.ct1Sampled s))
    (statesRecvStackNeed deps contracts)
    L b1d0 H hout_bnd h1e8 h200 hb1d0 hrec hrecv_eq

set_option maxHeartbeats 400000 in
/-- `0x2030..0x2170 -> 0x2ccc`: `Ct1Sampled` when `msg.epoch = s.uc.epoch` and `msg.payload` is
not `.ek` / `.ekCt1Ack`, returning `(States.ct1Sampled s, none)`. -/
theorem ct1Sampled_ign_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (rb r : MachineRegs) (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx19 : r.x19 = outPtr)
    (hx1 : r.x1 = selfPtr) (hx28 : r.x28 = selfPtr + 264#64)
    (hx21 : r.x21 = polyEncTagWord s.sending_ct1)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hpl : SpqrRecvPlacement pl)
    (hrecv_eq : States.recv K (.ct1Sampled s) msg = .ok { key := none, state := .ct1Sampled s }) :
    let spF := rb.sp - 0x10a0#64
    let stackNeed := statesRecvStackNeed deps contracts
    let physNeed := statesRecvPhysNeed deps contracts (.ct1Sampled s)
    let slotsNeed := statesRecvSlotsNeed deps contracts (.ct1Sampled s)
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x2030#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗ ptsToUninit spF 0x1000 ∗
       FrameSavedOwn rb stackNeed ∗
       ptsToU64 selfPtr .full (polyEncTagWord s.sending_ct1) ∗
       Ct1SampledTailOwn m.Block (selfPtr + 8#64) s ∗
       MessageOwn msgPtr dqMsg msg ∗ m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Sampled s) msg
          (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
          physAvail slotsAvail physNeed slotsNeed stackNeed).post rb rb') := by
  dsimp only
  refine reaches_with_subAtom statesRecvAtom ct1SampledIgnSubAtom 0x2030 0 hcode rfl
    ct1SampledIgnSubAtom_ok fun _ liftSym _ => ?_
  have hvd0 : (shiftAtomPl pl statesRecvAtom.id ct1SampledIgnSubAtom.id 0x2030).veneerAt
      ct1SampledIgnSubAtom.id 0xd0 = none :=
    shiftAtomPl_veneer_none rfl (hpl.ven_states_recv 0x2100 (by decide))
  have hspF16 : (rb.sp - 0x10a0#64).toNat % 16 = 0 := spF_mod16 hsp16 hsp_bnd
  have hmc_sn : 0 ≤ statesRecvStackNeed deps contracts - 0x10a0 := Nat.zero_le _
  refine reaches_reloc_focus (relocatable_ct1SampledTailOwn m.Block s)
    (add_ofNat_bound (n1 := 8) (n2 := 920) (by omega))
    (fun bs H hbs hrec => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  rcases decompose_tail_920 bs hbs with ⟨L, h1e8, h200, rfl⟩
  rw [← ct1TailChunks_eq_ptsTo selfPtr L h1e8 h200, selfStackUninit_eq (rb.sp - 0x10a0#64)]
  unfold SelfStackUninitOwn
  refine reaches_mat_uninit_focus ((rb.sp - 0x10a0#64) + 464#64) 16 ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  intro b1d0 hb1d0
  have hs_al : ∀ off sz : Nat, off % 8 = 0 → off + sz ≤ 0x3a0 → 0 < sz →
      (selfPtr + BitVec.ofNat 64 off).toNat % 8 = 0 ∧
      (selfPtr + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := fun off sz ho8 hhi _ =>
    ⟨add_ofNat_align8 hself_al ho8 (by omega), add_ofNat_bound (n1 := off) (n2 := sz) (by omega)⟩
  have hsa1 := hs_al 8 16 (by decide) (by decide) (by decide); have hsa2 := hs_al 24 16 (by decide) (by decide) (by decide); have hsa3 := hs_al 40 16 (by decide) (by decide) (by decide); have hsa4 := hs_al 56 8 (by decide) (by decide) (by decide)
  have hsa5 := hs_al 64 16 (by decide) (by decide) (by decide); have hsa6 := hs_al 80 8 (by decide) (by decide) (by decide); have hsa7 := hs_al 88 16 (by decide) (by decide) (by decide); have hsa8 := hs_al 104 8 (by decide) (by decide) (by decide)
  have hsa9 := hs_al 112 16 (by decide) (by decide) (by decide); have hsa10 := hs_al 128 8 (by decide) (by decide) (by decide); have hsa11 := hs_al 136 16 (by decide) (by decide) (by decide); have hsa12 := hs_al 152 16 (by decide) (by decide) (by decide)
  have hsa13 := hs_al 168 16 (by decide) (by decide) (by decide); have hsa14 := hs_al 184 16 (by decide) (by decide) (by decide); have hsa15 := hs_al 200 16 (by decide) (by decide) (by decide); have hsa16 := hs_al 216 16 (by decide) (by decide) (by decide)
  have hsa17 := hs_al 232 16 (by decide) (by decide) (by decide); have hsa18 := hs_al 248 16 (by decide) (by decide) (by decide); have hsa19 := hs_al 264 32 (by decide) (by decide) (by decide); have hsa25 := hs_al 456 16 (by decide) (by decide) (by decide)
  have hsa26 := hs_al 472 16 (by decide) (by decide) (by decide); have hsa27 := hs_al 488 16 (by decide) (by decide) (by decide); have hsa28 := hs_al 504 8 (by decide) (by decide) (by decide); have hsa29 := hs_al 512 376 (by decide) (by decide) (by decide)
  have hsa30 := hs_al 888 32 (by decide) (by decide) (by decide); have hsa31 := hs_al 920 8 (by decide) (by decide) (by decide)
  have hx28_al : ∀ off : Nat, off % 8 = 0 → 264 + off + 32 ≤ 0x3a0 →
      ((selfPtr + 264#64) + BitVec.ofNat 64 off).toNat + 32 ≤ 2 ^ 64 := fun off _ hhi =>
    add_ofNat_bound (ptr := selfPtr + 264#64) (n1 := off) (n2 := 32)
      (add_ofNat_bound (ptr := selfPtr) (n1 := 264) (n2 := off + 32) (by omega))
  have hx28_1 := hx28_al 32 (by decide) (by decide); have hx28_2 := hx28_al 64 (by decide) (by decide); have hx28_3 := hx28_al 96 (by decide) (by decide); have hx28_4 := hx28_al 128 (by decide) (by decide); have hx28_5 := hx28_al 160 (by decide) (by decide)
  have hsp_al : ∀ off sz : Nat, off % 8 = 0 → off + sz ≤ 0x1000 →
      ((rb.sp - 0x10a0#64) + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 ∧
      ((rb.sp - 0x10a0#64) + BitVec.ofNat 64 off).toNat % 8 = 0 := fun off sz ho8 hhi =>
    sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := off) (sz := sz) (by omega) (by decide) ho8 (by decide)
  have hsb1 := hsp_al 32 16 (by decide) (by decide); have hsb2 := hsp_al 48 16 (by decide) (by decide); have hsb3 := hsp_al 64 32 (by decide) (by decide); have hsb4 := hsp_al 96 32 (by decide) (by decide)
  have hsb5 := hsp_al 128 32 (by decide) (by decide); have hsb6 := hsp_al 160 32 (by decide) (by decide); have hsb7 := hsp_al 192 32 (by decide) (by decide); have hsb8 := hsp_al 224 16 (by decide) (by decide)
  have hsb9 := hsp_al 240 32 (by decide) (by decide); have hsb10 := hsp_al 272 32 (by decide) (by decide); have hsb11 := hsp_al 304 16 (by decide) (by decide); have hsb12 := hsp_al 320 32 (by decide) (by decide)
  have hsb13 := hsp_al 352 32 (by decide) (by decide); have hsb14 := hsp_al 384 32 (by decide) (by decide); have hsb15 := hsp_al 416 16 (by decide) (by decide); have hsb16 := hsp_al 432 8 (by decide) (by decide)
  have hsb17 := hsp_al 440 16 (by decide) (by decide); have hsb18 := hsp_al 456 8 (by decide) (by decide); have hsb19 := hsp_al 528 376 (by decide) (by decide); have hsb20 := hsp_al 912 16 (by decide) (by decide)
  have hsr1 := hsp_al 48 32 (by decide) (by decide); have hsr2 := hsp_al 80 32 (by decide) (by decide); have hsr3 := hsp_al 112 32 (by decide) (by decide); have hsr4 := hsp_al 144 16 (by decide) (by decide)
  have hsr5 := hsp_al 224 32 (by decide) (by decide); have hsr6 := hsp_al 256 32 (by decide) (by decide); have hsr7 := hsp_al 288 32 (by decide) (by decide); have hsr8 := hsp_al 384 16 (by decide) (by decide); have hsr9 := hsp_al 400 32 (by decide) (by decide)
  have hr : r = { r with
      sp := rb.sp - 0x10a0#64, x19 := outPtr, x1 := selfPtr,
      x28 := selfPtr + 264#64, x21 := polyEncTagWord s.sending_ct1 } := by
    cases r; dsimp only at hrsp hx19 hx1 hx28 hx21 ⊢
    subst hrsp; subst hx19; subst hx1; subst hx28; subst hx21; rfl
  rw [hr]
  unfold Ct1TailChunksOwn FrameSavedOwn
  sym_steps 18; sym_steps 18; sym_steps 16
  sym_call (liftSym (deps.memcpy_ok .full L.b200))
  rw [leBytes128_word128_exact h1e8]
  simp only [readSlice_zero_pair128, Carbon.word128OfBytesLE_append_leBytes128_zero,
    Carbon.word128OfBytesLE_append_leBytes128_sixteen, Carbon.word128OfBytesLE_leBytes128,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_rw_focus (regrid_self_scratch (rb.sp - 0x10a0#64) L) ?_
    (hperm := by unfold SelfScratchWriteOwn; sep_frame; try exact Entails.rfl)
  unfold SelfScratchReadOwn
  sym_steps 24
  have hpc : (shiftAtomPl pl statesRecvAtom.id ct1SampledIgnSubAtom.id 0x2030).atomAddr
      ct1SampledIgnSubAtom.id + 0x134#64 = pl.atomAddr statesRecvAtom.id + 0x2164#64 := by
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc]
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
  refine reaches_bind_regs0 fun rCur hrCur => ?_
  refine Reaches.mono_pre
    (by dsimp only [SelfScratchReadOwn, Ct1TailChunksOwn, FrameSavedOwn, Carbon.ptsToU64]
        sep_frame; try exact Entails.rfl)
    (ct1Sampled_tail_0x2164 deps contracts rb rCur outPtr selfPtr msgPtr dqMsg dqLog logVal
      s msg physAvail slotsAvail L b1d0 H hsp16 hsp_bnd hout_al hout_bnd h1e8 h200 hb1d0
      hcode hpl hrec hrecv_eq
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]))

set_option maxHeartbeats 400000 in
/-- `0x1ba8..0x1cdc -> 0x2164..0x2170 -> 0x2ccc`: `Ct1Sampled` when `msg.epoch < s.uc.epoch`,
returning `(States.ct1Sampled s, none)`. -/
theorem ct1Sampled_lt_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (rb r : MachineRegs) (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx19 : r.x19 = outPtr)
    (hx1 : r.x1 = selfPtr) (hx28 : r.x28 = selfPtr + 264#64)
    (hx21 : r.x21 = polyEncTagWord s.sending_ct1)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hpl : SpqrRecvPlacement pl)
    (hrecv_eq : States.recv K (.ct1Sampled s) msg = .ok { key := none, state := .ct1Sampled s }) :
    let spF := rb.sp - 0x10a0#64
    let stackNeed := statesRecvStackNeed deps contracts
    let physNeed := statesRecvPhysNeed deps contracts (.ct1Sampled s)
    let slotsNeed := statesRecvSlotsNeed deps contracts (.ct1Sampled s)
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x1ba8#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗ ptsToUninit spF 0x1000 ∗
       FrameSavedOwn rb stackNeed ∗
       ptsToU64 selfPtr .full (polyEncTagWord s.sending_ct1) ∗
       Ct1SampledTailOwn m.Block (selfPtr + 8#64) s ∗
       MessageOwn msgPtr dqMsg msg ∗ m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Sampled s) msg
          (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
          physAvail slotsAvail physNeed slotsNeed stackNeed).post rb rb') := by
  dsimp only
  refine reaches_with_subAtom statesRecvAtom ct1SampledLtSubAtom 0x1ba8 0 hcode rfl
    ct1SampledLtSubAtom_ok fun _ liftSym _ => ?_
  have hvd0 : (shiftAtomPl pl statesRecvAtom.id ct1SampledLtSubAtom.id 0x1ba8).veneerAt
      ct1SampledLtSubAtom.id 0xd0 = none :=
    shiftAtomPl_veneer_none rfl (hpl.ven_states_recv 0x1c78 (by decide))
  have hspF16 : (rb.sp - 0x10a0#64).toNat % 16 = 0 := spF_mod16 hsp16 hsp_bnd
  have hmc_sn : 0 ≤ statesRecvStackNeed deps contracts - 0x10a0 := Nat.zero_le _
  refine reaches_reloc_focus (relocatable_ct1SampledTailOwn m.Block s)
    (add_ofNat_bound (n1 := 8) (n2 := 920) (by omega))
    (fun bs H hbs hrec => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  rcases decompose_tail_920 bs hbs with ⟨L, h1e8, h200, rfl⟩
  rw [← ct1TailChunks_eq_ptsTo selfPtr L h1e8 h200, selfStackUninit_eq (rb.sp - 0x10a0#64)]
  unfold SelfStackUninitOwn
  refine reaches_mat_uninit_focus ((rb.sp - 0x10a0#64) + 464#64) 16 ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  intro b1d0 hb1d0
  have hs_al : ∀ off sz : Nat, off % 8 = 0 → off + sz ≤ 0x3a0 → 0 < sz →
      (selfPtr + BitVec.ofNat 64 off).toNat % 8 = 0 ∧
      (selfPtr + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := fun off sz ho8 hhi _ =>
    ⟨add_ofNat_align8 hself_al ho8 (by omega), add_ofNat_bound (n1 := off) (n2 := sz) (by omega)⟩
  have hsa1 := hs_al 8 16 (by decide) (by decide) (by decide); have hsa2 := hs_al 24 16 (by decide) (by decide) (by decide); have hsa3 := hs_al 40 16 (by decide) (by decide) (by decide); have hsa4 := hs_al 56 8 (by decide) (by decide) (by decide)
  have hsa5 := hs_al 64 16 (by decide) (by decide) (by decide); have hsa6 := hs_al 80 8 (by decide) (by decide) (by decide); have hsa7 := hs_al 88 16 (by decide) (by decide) (by decide); have hsa8 := hs_al 104 8 (by decide) (by decide) (by decide)
  have hsa9 := hs_al 112 16 (by decide) (by decide) (by decide); have hsa10 := hs_al 128 8 (by decide) (by decide) (by decide); have hsa11 := hs_al 136 16 (by decide) (by decide) (by decide); have hsa12 := hs_al 152 16 (by decide) (by decide) (by decide)
  have hsa13 := hs_al 168 16 (by decide) (by decide) (by decide); have hsa14 := hs_al 184 16 (by decide) (by decide) (by decide); have hsa15 := hs_al 200 16 (by decide) (by decide) (by decide); have hsa16 := hs_al 216 16 (by decide) (by decide) (by decide)
  have hsa17 := hs_al 232 16 (by decide) (by decide) (by decide); have hsa18 := hs_al 248 16 (by decide) (by decide) (by decide); have hsa19 := hs_al 264 32 (by decide) (by decide) (by decide); have hsa25 := hs_al 456 16 (by decide) (by decide) (by decide)
  have hsa26 := hs_al 472 16 (by decide) (by decide) (by decide); have hsa27 := hs_al 488 16 (by decide) (by decide) (by decide); have hsa28 := hs_al 504 8 (by decide) (by decide) (by decide); have hsa29 := hs_al 512 376 (by decide) (by decide) (by decide)
  have hsa30 := hs_al 888 32 (by decide) (by decide) (by decide); have hsa31 := hs_al 920 8 (by decide) (by decide) (by decide)
  have hx28_al : ∀ off : Nat, off % 8 = 0 → 264 + off + 32 ≤ 0x3a0 →
      ((selfPtr + 264#64) + BitVec.ofNat 64 off).toNat + 32 ≤ 2 ^ 64 := fun off _ hhi =>
    add_ofNat_bound (ptr := selfPtr + 264#64) (n1 := off) (n2 := 32)
      (add_ofNat_bound (ptr := selfPtr) (n1 := 264) (n2 := off + 32) (by omega))
  have hx28_1 := hx28_al 32 (by decide) (by decide); have hx28_2 := hx28_al 64 (by decide) (by decide); have hx28_3 := hx28_al 96 (by decide) (by decide); have hx28_4 := hx28_al 128 (by decide) (by decide); have hx28_5 := hx28_al 160 (by decide) (by decide)
  have hsp_al : ∀ off sz : Nat, off % 8 = 0 → off + sz ≤ 0x1000 →
      ((rb.sp - 0x10a0#64) + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 ∧
      ((rb.sp - 0x10a0#64) + BitVec.ofNat 64 off).toNat % 8 = 0 := fun off sz ho8 hhi =>
    sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := off) (sz := sz) (by omega) (by decide) ho8 (by decide)
  have hsb1 := hsp_al 32 16 (by decide) (by decide); have hsb2 := hsp_al 48 16 (by decide) (by decide); have hsb3 := hsp_al 64 32 (by decide) (by decide); have hsb4 := hsp_al 96 32 (by decide) (by decide)
  have hsb5 := hsp_al 128 32 (by decide) (by decide); have hsb6 := hsp_al 160 32 (by decide) (by decide); have hsb7 := hsp_al 192 32 (by decide) (by decide); have hsb8 := hsp_al 224 16 (by decide) (by decide)
  have hsb9 := hsp_al 240 32 (by decide) (by decide); have hsb10 := hsp_al 272 32 (by decide) (by decide); have hsb11 := hsp_al 304 16 (by decide) (by decide); have hsb12 := hsp_al 320 32 (by decide) (by decide)
  have hsb13 := hsp_al 352 32 (by decide) (by decide); have hsb14 := hsp_al 384 32 (by decide) (by decide); have hsb15 := hsp_al 416 16 (by decide) (by decide); have hsb16 := hsp_al 432 8 (by decide) (by decide)
  have hsb17 := hsp_al 440 16 (by decide) (by decide); have hsb18 := hsp_al 456 8 (by decide) (by decide); have hsb19 := hsp_al 528 376 (by decide) (by decide); have hsb20 := hsp_al 912 16 (by decide) (by decide)
  have hsr1 := hsp_al 48 32 (by decide) (by decide); have hsr2 := hsp_al 80 32 (by decide) (by decide); have hsr3 := hsp_al 112 32 (by decide) (by decide); have hsr4 := hsp_al 144 16 (by decide) (by decide)
  have hsr5 := hsp_al 224 32 (by decide) (by decide); have hsr6 := hsp_al 256 32 (by decide) (by decide); have hsr7 := hsp_al 288 32 (by decide) (by decide); have hsr8 := hsp_al 384 16 (by decide) (by decide); have hsr9 := hsp_al 400 32 (by decide) (by decide)
  have hr : r = { r with
      sp := rb.sp - 0x10a0#64, x19 := outPtr, x1 := selfPtr,
      x28 := selfPtr + 264#64, x21 := polyEncTagWord s.sending_ct1 } := by
    cases r; dsimp only at hrsp hx19 hx1 hx28 hx21 ⊢
    subst hrsp; subst hx19; subst hx1; subst hx28; subst hx21; rfl
  rw [hr]
  unfold Ct1TailChunksOwn FrameSavedOwn
  sym_steps 18; sym_steps 18; sym_steps 16
  sym_call (liftSym (deps.memcpy_ok .full L.b200))
  rw [leBytes128_word128_exact h1e8]
  simp only [readSlice_zero_pair128, Carbon.word128OfBytesLE_append_leBytes128_zero,
    Carbon.word128OfBytesLE_append_leBytes128_sixteen, Carbon.word128OfBytesLE_leBytes128,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_rw_focus (regrid_self_scratch (rb.sp - 0x10a0#64) L) ?_
    (hperm := by unfold SelfScratchWriteOwn; sep_frame; try exact Entails.rfl)
  unfold SelfScratchReadOwn
  sym_steps 25
  have hpc : (shiftAtomPl pl statesRecvAtom.id ct1SampledLtSubAtom.id 0x1ba8).atomAddr
      ct1SampledLtSubAtom.id + 0x5bc#64 = pl.atomAddr statesRecvAtom.id + 0x2164#64 := by
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc]
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
  refine reaches_bind_regs0 fun rCur hrCur => ?_
  refine Reaches.mono_pre
    (by dsimp only [SelfScratchReadOwn, Ct1TailChunksOwn, FrameSavedOwn, Carbon.ptsToU64]
        sep_frame; try exact Entails.rfl)
    (ct1Sampled_tail_0x2164 deps contracts rb rCur outPtr selfPtr msgPtr dqMsg dqLog logVal
      s msg physAvail slotsAvail L b1d0 H hsp16 hsp_bnd hout_al hout_bnd h1e8 h200 hb1d0
      hcode hpl hrec hrecv_eq
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]))

end LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledSelf
