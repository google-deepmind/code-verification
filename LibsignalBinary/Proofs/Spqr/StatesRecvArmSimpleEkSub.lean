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
public import VerifiedLibraries.RustStd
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
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleAux -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleFold

/-!
# SPQR v1.6.0 `States::recv` `ekReceivedCt1Sampled` Sub-Atoms & Ack Path (`StatesRecvArmSimpleEkSub`)

Sub-atoms, byte-slice combinators, and the `0x1858..0x1ac4 -> 0x2ccc` `recv_ct1_ack` transition
block theorem for the `ekReceivedCt1Sampled` arm of `States::recv` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleEkSub

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Dfrac SepPersistent Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_append sepConj_mono sepConj_mono_right
  sepExists_intro pure_sepConj_intro_left bupd_intro
)
open Carbon.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem Message States spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.Defs (
  extMaxLogLevelFilterSym SpqrByteVecOwn AuthenticatorOwn PolyEncoderOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound relocatable_authenticatorOwn relocatable_polyEncoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedCt1SentEkReceivedOwn UnchunkedCt2SentOwn
  ChunkedEkReceivedCt1SampledOwn ChunkedCt2SampledOwn StatesOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (statesRecvAtom)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  dropGlueChunkedEkRecvCt1SampledAtom ekRecvCt1SampledRecvCt1AckAtom
  SpqrRecvPlacement LogFilterOff
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  SpqrChunkedRecvContracts ekRecvCt1SampledRecvCt1AckSpec_frameX16 ekRecvCt1SampledRecvCt1AckSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
  leBytes128_word128_exact
  bs_split bs_words1 bs_words4 ptsTo_merge_off
  reaches_pure_focus reaches_reloc_focus
  reaches_split_uninit_focus reaches_bupd_focus
  bupd_uninit_ptsTo bupd_uninit_u64 bupd_uninit_join_off
  pack_tagged_statesOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  shiftAtomPl shiftAtomPl_veneer_none checkSubCodeAtom
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (
  FrameSavedOwn EpilogueStageOwn states_recv_ok_epilogue
  epilogueStateBytes epilogueStateBytes_length
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleAux (
  ven_statesRecv reaches_subAtom_focus
  logFilter_le_two merge_epilogue_upper_uninit spF_bounds
  RecvPostOut pack_recvPostOut_ok_none
  Words448 Words448OwnOff Words448UninitOff Words448InRegs
  words448_of_bytes words448OwnOff_eq words448OwnOff_reclaim
  words448UninitOff_eq epilogueStateBytes_eq_448
)

attribute [local simp]
  ekRecvCt1SampledRecvCt1AckSpec_frameX16 ekRecvCt1SampledRecvCt1AckSpec_frameX30

/-! ## 1. Sub-Atoms & Byte-Slice Helpers (`0x0964`, `0x1838`, `0x195c`) -/

@[expose] def ekRecvEntrySubAtom : CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0x964 }, align := 4
    bytes := [
      0xe0#8, 0x03#8, 0x01#8, 0xaa#8, 0xf8#8, 0x02#8, 0x40#8, 0xf9#8, 0x0f#8, 0xa0#8, 0xc0#8, 0xa9#8, 0x14#8, 0x04#8, 0x41#8, 0xf9#8,
      0x0a#8, 0x24#8, 0x5c#8, 0xa9#8, 0x00#8, 0x78#8, 0xc0#8, 0x3d#8, 0x0e#8, 0x44#8, 0x41#8, 0xa9#8, 0xe8#8, 0xe7#8, 0x00#8, 0xf9#8,
      0x1f#8, 0x03#8, 0x14#8, 0xeb#8, 0x08#8, 0x24#8, 0x40#8, 0xf9#8, 0x0d#8, 0x38#8, 0x44#8, 0xad#8, 0xe9#8, 0x23#8, 0x1b#8, 0xa9#8,
      0x09#8, 0xe0#8, 0x07#8, 0x91#8, 0xe8#8, 0x97#8, 0x9f#8, 0x1a#8, 0x0f#8, 0x20#8, 0x45#8, 0xad#8, 0x08#8, 0x21#8, 0x9f#8, 0x5a#8,
      0x14#8, 0x54#8, 0x46#8, 0xad#8, 0x08#8, 0x1d#8, 0x00#8, 0x72#8, 0x16#8, 0x5c#8, 0x47#8, 0xad#8, 0x09#8, 0x08#8, 0xc0#8, 0x3d#8,
      0x10#8, 0x18#8, 0x40#8, 0xf9#8, 0x0a#8, 0x80#8, 0xc3#8, 0x3c#8, 0x0b#8, 0x14#8, 0xc0#8, 0x3d#8, 0x12#8, 0x30#8, 0x40#8, 0xf9#8,
      0x0c#8, 0x80#8, 0xc6#8, 0x3c#8, 0x1a#8, 0x3c#8, 0x40#8, 0xf9#8, 0xe0#8, 0xa7#8, 0x82#8, 0x3d#8, 0x20#8, 0x01#8, 0xc0#8, 0x3d#8,
      0x02#8, 0xf8#8, 0x40#8, 0xf9#8, 0xea#8, 0xe3#8, 0x00#8, 0xf9#8, 0x9a#8, 0x43#8, 0x40#8, 0xad#8, 0xe0#8, 0xbb#8, 0x83#8, 0x3d#8,
      0x9b#8, 0x47#8, 0x41#8, 0xad#8, 0x9c#8, 0x4b#8, 0x42#8, 0xad#8, 0x9d#8, 0x4f#8, 0x43#8, 0xad#8, 0x9e#8, 0x0b#8, 0x44#8, 0xad#8,
      0x9f#8, 0x0f#8, 0x45#8, 0xad#8, 0x1c#8, 0x6c#8, 0x5d#8, 0xa9#8, 0xe0#8, 0x71#8, 0x00#8, 0x54#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8,
      0x21#8, 0x86#8, 0x00#8, 0x54#8, 0x88#8, 0x00#8, 0x80#8, 0x52#8, 0x09#8, 0x00#8, 0x80#8, 0x92#8, 0x78#8, 0x0a#8, 0x00#8, 0xf9#8,
      0x68#8, 0x22#8, 0x00#8, 0x39#8, 0x69#8, 0x02#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xd9#8, 0x08#8, 0x00#8, 0x14#8
    ]
    relocs := [
      { offset := 0xb8, kind := .call26, target := .atom dropGlueChunkedEkRecvCt1SampledAtom.id 0, addend := 0 }
    ] }

set_option maxRecDepth 80000 in
theorem ekRecvEntrySubAtom_ok :
    checkSubCodeAtom statesRecvAtom ekRecvEntrySubAtom 0x964 = true := by decide

@[expose] def ekRecvDispSubAtom : CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0x1838 }, align := 4
    bytes := [
      0xe8#8, 0x22#8, 0x40#8, 0x39#8, 0x1f#8, 0x0d#8, 0x00#8, 0x71#8, 0xc0#8, 0x00#8, 0x00#8, 0x54#8, 0x1f#8, 0x11#8, 0x00#8, 0x71#8,
      0x01#8, 0x14#8, 0x00#8, 0x54#8, 0xe8#8, 0x26#8, 0x40#8, 0x39#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0xa1#8, 0x13#8, 0x00#8, 0x54#8,
      0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x40#8, 0xf9#8, 0x1f#8, 0x09#8, 0x00#8, 0xf1#8, 0xc9#8, 0x07#8, 0x00#8, 0x54#8
    ]
    relocs := [
      { offset := 0x20, kind := .adrpHi21, target := .sym extMaxLogLevelFilterSym false, addend := 0 },
      { offset := 0x24, kind := .ldst64Lo12, target := .sym extMaxLogLevelFilterSym false, addend := 0 }
    ] }

set_option maxRecDepth 80000 in
theorem ekRecvDispSubAtom_ok :
    checkSubCodeAtom statesRecvAtom ekRecvDispSubAtom 0x1838 = true := by decide

@[expose] def ekRecvAckSelfSubAtom : CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0x195c }, align := 4
    bytes := [
      0xe8#8, 0xe7#8, 0x40#8, 0xf9#8, 0xe0#8, 0xa7#8, 0xc2#8, 0x3d#8, 0xe0#8, 0x83#8, 0x0e#8, 0x91#8, 0xe1#8, 0xbb#8, 0xc3#8, 0x3d#8,
      0xe2#8, 0x83#8, 0x04#8, 0xf9#8, 0xe1#8, 0x43#8, 0x1c#8, 0x91#8, 0xe8#8, 0x8f#8, 0x03#8, 0xf9#8, 0xe9#8, 0xa3#8, 0x5b#8, 0xa9#8,
      0xe2#8, 0x03#8, 0x18#8, 0xaa#8, 0xef#8, 0x8b#8, 0x03#8, 0xf9#8, 0xe9#8, 0xaf#8, 0x03#8, 0xf9#8, 0xee#8, 0x93#8, 0x03#8, 0xf9#8,
      0xe8#8, 0x6b#8, 0x04#8, 0xf9#8, 0xe8#8, 0xdb#8, 0x40#8, 0xf9#8, 0xf1#8, 0x97#8, 0x03#8, 0xf9#8, 0xe8#8, 0x6f#8, 0x04#8, 0xf9#8,
      0xe8#8, 0x43#8, 0x1c#8, 0x91#8, 0x08#8, 0xe1#8, 0x07#8, 0x91#8, 0xe9#8, 0xcf#8, 0x81#8, 0x3d#8, 0xca#8, 0x82#8, 0x83#8, 0x3c#8,
      0xf0#8, 0xa3#8, 0x03#8, 0xf9#8, 0xeb#8, 0xdb#8, 0x81#8, 0x3d#8, 0xcc#8, 0x82#8, 0x86#8, 0x3c#8, 0xf2#8, 0xbb#8, 0x03#8, 0xf9#8,
      0xfa#8, 0xc7#8, 0x03#8, 0xf9#8, 0xed#8, 0xe7#8, 0x81#8, 0x3d#8, 0xee#8, 0xeb#8, 0x81#8, 0x3d#8, 0xef#8, 0xef#8, 0x81#8, 0x3d#8,
      0xe8#8, 0xf3#8, 0x81#8, 0x3d#8, 0xf4#8, 0xf7#8, 0x81#8, 0x3d#8, 0xf5#8, 0xfb#8, 0x81#8, 0x3d#8, 0xf6#8, 0xff#8, 0x81#8, 0x3d#8,
      0xf7#8, 0x03#8, 0x82#8, 0x3d#8, 0xf0#8, 0x0b#8, 0x82#8, 0x3d#8, 0xfa#8, 0x07#8, 0x82#8, 0x3d#8, 0xf1#8, 0x13#8, 0x82#8, 0x3d#8,
      0xfb#8, 0x0f#8, 0x82#8, 0x3d#8, 0xf2#8, 0x1b#8, 0x82#8, 0x3d#8, 0xfc#8, 0x17#8, 0x82#8, 0x3d#8, 0xf3#8, 0x23#8, 0x82#8, 0x3d#8,
      0xfd#8, 0x1f#8, 0x82#8, 0x3d#8, 0xe2#8, 0x2b#8, 0x82#8, 0x3d#8, 0xfe#8, 0x27#8, 0x82#8, 0x3d#8, 0xe3#8, 0x33#8, 0x82#8, 0x3d#8,
      0xff#8, 0x2f#8, 0x82#8, 0x3d#8, 0xfc#8, 0x73#8, 0x04#8, 0xf9#8, 0xfb#8, 0x77#8, 0x04#8, 0xf9#8, 0xe0#8, 0x3f#8, 0x82#8, 0x3d#8,
      0x01#8, 0x01#8, 0x80#8, 0x3d#8, 0xf4#8, 0x8f#8, 0x04#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xd7#8, 0x41#8, 0xf9#8,
      0xef#8, 0xd3#8, 0x41#8, 0xf9#8, 0x95#8, 0x01#8, 0x80#8, 0x52#8, 0xee#8, 0xdb#8, 0x41#8, 0xf9#8, 0xf1#8, 0xdf#8, 0x41#8, 0xf9#8,
      0x6c#8, 0x22#8, 0x04#8, 0x91#8, 0xe8#8, 0xe7#8, 0x00#8, 0xf9#8, 0xe8#8, 0xf7#8, 0x41#8, 0xf9#8, 0x16#8, 0x00#8, 0x80#8, 0x92#8,
      0xe9#8, 0xf3#8, 0xc0#8, 0x3d#8, 0x2a#8, 0x83#8, 0xc3#8, 0x3c#8, 0xf0#8, 0xeb#8, 0x41#8, 0xf9#8, 0xe8#8, 0xdf#8, 0x00#8, 0xf9#8,
      0xe8#8, 0xb3#8, 0x42#8, 0xf9#8, 0xeb#8, 0xff#8, 0xc0#8, 0x3d#8, 0x2c#8, 0x83#8, 0xc6#8, 0x3c#8, 0xf2#8, 0x03#8, 0x42#8, 0xf9#8,
      0xfa#8, 0x0f#8, 0x42#8, 0xf9#8, 0xed#8, 0x0b#8, 0xc1#8, 0x3d#8, 0xee#8, 0x0f#8, 0xc1#8, 0x3d#8, 0xef#8, 0x13#8, 0xc1#8, 0x3d#8,
      0xe8#8, 0x17#8, 0xc1#8, 0x3d#8, 0xf4#8, 0x1b#8, 0xc1#8, 0x3d#8, 0xf5#8, 0x1f#8, 0xc1#8, 0x3d#8, 0xf6#8, 0x23#8, 0xc1#8, 0x3d#8,
      0xf7#8, 0x27#8, 0xc1#8, 0x3d#8, 0xf0#8, 0x2f#8, 0xc1#8, 0x3d#8, 0xfa#8, 0x2b#8, 0xc1#8, 0x3d#8, 0xf1#8, 0x37#8, 0xc1#8, 0x3d#8,
      0xfb#8, 0x33#8, 0xc1#8, 0x3d#8, 0xf2#8, 0x3f#8, 0xc1#8, 0x3d#8, 0xfc#8, 0x3b#8, 0xc1#8, 0x3d#8, 0xf3#8, 0x47#8, 0xc1#8, 0x3d#8,
      0xfd#8, 0x43#8, 0xc1#8, 0x3d#8, 0xe2#8, 0x4f#8, 0xc1#8, 0x3d#8, 0xfe#8, 0x4b#8, 0xc1#8, 0x3d#8, 0xe3#8, 0x57#8, 0xc1#8, 0x3d#8,
      0xff#8, 0x53#8, 0xc1#8, 0x3d#8, 0xe8#8, 0xe3#8, 0x00#8, 0xf9#8, 0x82#8, 0x04#8, 0x00#8, 0x14#8, 0x28#8, 0xa0#8, 0x07#8, 0x91#8,
      0x20#8, 0x80#8, 0xc0#8, 0x3d#8, 0x55#8, 0x01#8, 0x80#8, 0x52#8, 0x01#8, 0x01#8, 0xc0#8, 0x3d#8, 0x28#8, 0x08#8, 0x41#8, 0xf9#8,
      0xf4#8, 0x03#8, 0x1b#8, 0xaa#8, 0xe0#8, 0x87#8, 0x80#8, 0x3d#8, 0x16#8, 0x00#8, 0x80#8, 0x92#8, 0xe1#8, 0xe7#8, 0x80#8, 0x3d#8,
      0xe8#8, 0x13#8, 0x01#8, 0xf9#8, 0x77#8, 0x04#8, 0x00#8, 0x14#8
    ]
    relocs := [
      { offset := 0xc8, kind := .call26, target := .atom ekRecvCt1SampledRecvCt1AckAtom.id 0, addend := 0 }
    ] }

set_option maxRecDepth 80000 in
theorem ekRecvAckSelfSubAtom_ok :
    checkSubCodeAtom statesRecvAtom ekRecvAckSelfSubAtom 0x195c = true := by decide

theorem readSlice16_pair64 (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold Carbon.Pure.readSlice; simp

theorem word64_pair64_lo (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a :=
  Carbon.word64OfBytesLE_append_leBytes64_zero a (leBytes64 b)

theorem word64_pair64_hi (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by
  rw [Carbon.word64OfBytesLE_append_leBytes64_eight, Carbon.word64OfBytesLE_leBytes64]

theorem epoch_eq_decide {a b : BitVec 64} (h : a = b) :
    decide (b < a) = false ∧ decide (b ≤ a) = true ∧ decide (a ≤ b) = true ∧ (a == b) = true := by
  subst h
  exact ⟨decide_eq_false (BitVec.lt_irrefl _), decide_eq_true (BitVec.le_refl _),
    decide_eq_true (BitVec.le_refl _), beq_self_eq_true _⟩

theorem reaches_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : ∀ rCur : MachineRegs, rCur = r → Reaches onExit pc (A ∗ regsOwn rCur ∗ B) post) :
    Reaches onExit pc (A ∗ regsOwn r ∗ B) post :=
  hk r rfl

theorem split_72_slots {bs : List (BitVec 8)} (h : bs.length = 72) :
    ∃ (e0 e8 e16 e24 : BitVec 64) (eq32 : BitVec 128) (e48 : BitVec 64) (eq56 : BitVec 128),
      bs = (leBytes64 e0 ++ (leBytes64 e8 ++ (leBytes64 e16 ++ leBytes64 e24))) ++
        (leBytes128 eq32 ++ (leBytes64 e48 ++ leBytes128 eq56)) := by
  rcases bs_split (bs := bs) (n1 := 32) (n2 := 40) (by omega) with ⟨lo32, hi40, hlo32, hhi40, rfl⟩
  rcases bs_words4 hlo32 with ⟨e0, e8, e16, e24, rfl⟩
  rcases bs_split (bs := hi40) (n1 := 16) (n2 := 24) (by omega) with ⟨bq32, r24, hq32, hr24, rfl⟩
  rcases bs_split (bs := r24) (n1 := 8) (n2 := 16) (by omega) with ⟨bw48, bq56, hw48, hq56, rfl⟩
  rcases bs_words1 hw48 with ⟨e48, rfl⟩
  exact ⟨e0, e8, e16, e24, word128OfBytesLE bq32 0, e48, word128OfBytesLE bq56 0,
    by rw [leBytes128_word128_exact hq32, leBytes128_word128_exact hq56]⟩

theorem take464_of_448 (tag w1c0 : BitVec 64) (u : Words448) (suf : List (BitVec 8)) :
    (leBytes64 tag ++ u.toBytes ++ ((leBytes64 w1c0 ++ suf))).take (8 + 456) =
      leBytes64 tag ++ (u.toBytes ++ leBytes64 w1c0) := by
  let p := leBytes64 tag ++ (u.toBytes ++ leBytes64 w1c0)
  have hp : p.length = 8 + 456 := by simp [p, Words448.toBytes_length]
  have hall : leBytes64 tag ++ u.toBytes ++ (leBytes64 w1c0 ++ suf) = p ++ suf := by
    dsimp only [p]; simp only [List.append_assoc]
  rw [hall, ← hp, List.take_left]

theorem take536_of_448 (tag e0 e8 e16 e24 e48 ep : BitVec 64) (eq32 eq56 : BitVec 128)
    (u : Words448) (suf : List (BitVec 8)) :
    (leBytes64 tag ++ u.toBytes ++
      ((leBytes64 e0 ++ leBytes64 e8) ++
       ((leBytes64 e16 ++ leBytes64 e24) ++
        (leBytes128 eq32 ++ (leBytes64 e48 ++ ((leBytes128 eq56 ++ (leBytes64 ep ++ suf)))))))).take (8 + 528) =
      leBytes64 tag ++ (u.toBytes ++
        (((leBytes64 e0 ++ (leBytes64 e8 ++ (leBytes64 e16 ++ leBytes64 e24))) ++
          (leBytes128 eq32 ++ (leBytes64 e48 ++ leBytes128 eq56))) ++ leBytes64 ep)) := by
  let p := leBytes64 tag ++ (u.toBytes ++
    (((leBytes64 e0 ++ (leBytes64 e8 ++ (leBytes64 e16 ++ leBytes64 e24))) ++
      (leBytes128 eq32 ++ (leBytes64 e48 ++ leBytes128 eq56))) ++ leBytes64 ep))
  have hp : p.length = 8 + 528 := by simp [p, Words448.toBytes_length]
  have hall : leBytes64 tag ++ u.toBytes ++
      ((leBytes64 e0 ++ leBytes64 e8) ++
       ((leBytes64 e16 ++ leBytes64 e24) ++
        (leBytes128 eq32 ++ (leBytes64 e48 ++ ((leBytes128 eq56 ++ (leBytes64 ep ++ suf))))))) = p ++ suf := by
    dsimp only [p]; simp only [List.append_assoc]
  rw [hall, ← hp, List.take_left]

theorem ekRecv_ack_ok_of_nonpanic {F : ShaCompress} {K : MlKem}
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (heq : msg.epoch = s.uc.epoch)
    (hack : (match msg.payload with | .ct1Ack true => true | .ekCt1Ack _ => true | _ => false) = true)
    (hnp : (!(States.recv K (.ekReceivedCt1Sampled s) msg).isPanic) = true) :
    ∃ s', s.recv_ct1_ack K msg.epoch = .ok s' ∧
      States.recv K (.ekReceivedCt1Sampled s) msg = .ok { key := none, state := .ct2Sampled s' } := by
  rcases msg with ⟨ep, pay⟩; dsimp only at heq hack hnp ⊢
  have hlt1 : ¬ (ep > s.epoch) := by
    change ¬ (s.uc.epoch < ep); rw [heq]; exact BitVec.lt_irrefl _
  have hlt2 : ¬ (ep < s.epoch) := by
    change ¬ (ep < s.uc.epoch); rw [heq]; exact BitVec.lt_irrefl _
  dsimp only [States.recv] at hnp ⊢
  simp only [hlt1, hlt2, ↓reduceIte] at hnp ⊢
  cases pay with
  | ct1Ack b =>
    cases b
    · cases hack
    · dsimp only at hnp ⊢
      cases hr : s.recv_ct1_ack K ep with
      | error e => rw [hr] at hnp; cases hnp
      | ok s' => exact ⟨s', rfl, rfl⟩
  | ekCt1Ack _ =>
    dsimp only at hnp ⊢
    cases hr : s.recv_ct1_ack K ep with
    | error e => rw [hr] at hnp; cases hnp
    | ok s' => exact ⟨s', rfl, rfl⟩
  | _ => cases hack

theorem pack_chunkedEkRecvOwn {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F))
    (bsEnc bsAuth bsEs bsEk bsCt1 : List (BitVec 8))
    (Henc Hauth Hes Hek Hct1 : SepProp)
    (hbnd : ptr.toNat + 528 ≤ 2 ^ 64)
    (hbsEnc : bsEnc.length = 400) (hbsAuth : bsAuth.length = 48)
    (hbsEs : bsEs.length = 24) (hbsEk : bsEk.length = 24) (hbsCt1 : bsCt1.length = 24)
    (hrecEnc : ∀ d, d.toNat + 400 ≤ 2 ^ 64 → ptsTo d .full bsEnc ∗ Henc ⊢ PolyEncoderOwn block d .full s.sending_ct1)
    (hrecAuth : ∀ d, d.toNat + 48 ≤ 2 ^ 64 → ptsTo d .full bsAuth ∗ Hauth ⊢ AuthenticatorOwn block d .full s.uc.auth)
    (hrecEs : ∀ d, d.toNat + 24 ≤ 2 ^ 64 → ptsTo d .full bsEs ∗ Hes ⊢ SpqrByteVecOwn block d .full s.uc.es)
    (hrecEk : ∀ d, d.toNat + 24 ≤ 2 ^ 64 → ptsTo d .full bsEk ∗ Hek ⊢ SpqrByteVecOwn block d .full s.uc.ek)
    (hrecCt1 : ∀ d, d.toNat + 24 ≤ 2 ^ 64 → ptsTo d .full bsCt1 ∗ Hct1 ⊢ SpqrByteVecOwn block d .full s.uc.ct1) :
    (ptsTo ptr .full ((bsEnc ++ bsAuth) ++ ((bsEs ++ (bsEk ++ bsCt1)) ++ leBytes64 s.uc.epoch)) ∗
     (Henc ∗ Hauth ∗ Hes ∗ Hek ∗ Hct1)) ⊢
      ChunkedEkReceivedCt1SampledOwn block ptr .full s := by
  have hsplit :
      ptsTo ptr .full ((bsEnc ++ bsAuth) ++ ((bsEs ++ (bsEk ++ bsCt1)) ++ leBytes64 s.uc.epoch)) =
      (ptsTo ptr .full bsEnc ∗ ptsTo (ptr + 400#64) .full bsAuth ∗
       ptsTo (ptr + 448#64) .full bsEs ∗ ptsTo (ptr + 472#64) .full bsEk ∗
       ptsTo (ptr + 496#64) .full bsCt1 ∗ ptsToU64 (ptr + 520#64) .full s.uc.epoch) := by
    unfold ptsToU64; simp only [List.append_assoc]
    rw [ptsTo_append (by simp [hbsEnc, hbsAuth, hbsEs, hbsEk, hbsCt1]), show bsEnc.length = 400 from hbsEnc,
        ← ptsTo_merge_off ptr 400 448 bsAuth _ (by simp [hbsAuth]) (by simp [hbsAuth, hbsEs, hbsEk, hbsCt1]),
        ← ptsTo_merge_off ptr 448 472 bsEs _ (by simp [hbsEs]) (by simp [hbsEs, hbsEk, hbsCt1]),
        ← ptsTo_merge_off ptr 472 496 bsEk _ (by simp [hbsEk]) (by simp [hbsEk, hbsCt1]),
        ← ptsTo_merge_off ptr 496 520 bsCt1 _ (by simp [hbsCt1]) (by simp [hbsCt1])]
  rw [hsplit]
  unfold ChunkedEkReceivedCt1SampledOwn UnchunkedCt1SentEkReceivedOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have he := hrecEnc ptr (by omega)
  have ha := hrecAuth (ptr + 400#64) (add_ofNat_bound (n1 := 400) (n2 := 48) (by omega))
  have hs1 := hrecEs (ptr + 448#64) (add_ofNat_bound (n1 := 448) (n2 := 24) (by omega))
  have hk1 := hrecEk (ptr + 472#64) (add_ofNat_bound (n1 := 472) (n2 := 24) (by omega))
  have hc1 := hrecCt1 (ptr + 496#64) (add_ofNat_bound (n1 := 496) (n2 := 24) (by omega))
  have hb_uc : (ptr + 400#64).toNat + 0x80 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 400) (n2 := 128) (by omega)
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo ptr .full bsEnc ∗ Henc) ∗
    ((ptsTo (ptr + 400#64) .full bsAuth ∗ Hauth) ∗
     (ptsTo (ptr + 448#64) .full bsEs ∗ Hes) ∗
     (ptsTo (ptr + 472#64) .full bsEk ∗ Hek) ∗
     (ptsTo (ptr + 496#64) .full bsCt1 ∗ Hct1) ∗
     ptsToU64 (ptr + 520#64) .full s.uc.epoch)) ?_
  refine Entails.trans (sepConj_mono he
    (sepConj_mono ha (sepConj_mono hs1 (sepConj_mono hk1 (sepConj_mono hc1 Entails.rfl))))) ?_
  exact pure_sepConj_intro_left hbnd (sepConj_mono_right _ (pure_sepConj_intro_left hb_uc Entails.rfl))

/-! ## 2. Block Theorem: `recv_ct1_ack` Join (`0x1858..0x1ac4 -> 0x2ccc`) -/

theorem ekRecv_ack_1858_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (msgPred msgTail : SepProp)
    (physAvail slotsAvail : Nat)
    (rb rA : MachineRegs)
    (spill424 b1d0 b1e0 : List (BitVec 8)) (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (u : Words448) (e0 e8 e16 e24 e48 : BitVec 64) (eq32 eq56 : BitVec 128)
    (bsEnc bsAuth bsEs bsEk bsCt1 : List (BitVec 8))
    (Henc Hauth Hes Hek Hct1 selfSlots : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hpl : SpqrRecvPlacement pl)
    (hstk : 0x10a0 ≤ statesRecvStackNeed deps contracts)
    (hekAck_sub : contracts.ekRecvAckSN ≤ statesRecvStackNeed deps contracts - 0x10a0)
    (hsp16 : rb.sp.toNat % 16 = 0)
    (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hout_al : outPtr.toNat % 8 = 0)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hnpanic : (!(States.recv K (.ekReceivedCt1Sampled s) msg).isPanic) = true)
    (hphys_le : statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s) ≤ physAvail)
    (hslots_le : statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s) ≤ slotsAvail)
    (hlog_le : logVal.toNat ≤ 1)
    (hmsg48 : msgPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hmsg_eq : msgPred = (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgTail))
    (hspill : spill424.length = 424)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hbsEnc : bsEnc.length = 400) (hbsAuth : bsAuth.length = 48)
    (hbsEs : bsEs.length = 24) (hbsEk : bsEk.length = 24) (hbsCt1 : bsCt1.length = 24)
    (hu_eq : bsEnc ++ bsAuth = u.toBytes)
    (he72_eq : bsEs ++ (bsEk ++ bsCt1) =
      (leBytes64 e0 ++ (leBytes64 e8 ++ (leBytes64 e16 ++ leBytes64 e24))) ++
      (leBytes128 eq32 ++ (leBytes64 e48 ++ leBytes128 eq56)))
    (hrecEnc : ∀ d, d.toNat + 400 ≤ 2 ^ 64 → ptsTo d .full bsEnc ∗ Henc ⊢ PolyEncoderOwn m.Block d .full s.sending_ct1)
    (hrecAuth : ∀ d, d.toNat + 48 ≤ 2 ^ 64 → ptsTo d .full bsAuth ∗ Hauth ⊢ AuthenticatorOwn m.Block d .full s.uc.auth)
    (hrecEs : ∀ d, d.toNat + 24 ≤ 2 ^ 64 → ptsTo d .full bsEs ∗ Hes ⊢ SpqrByteVecOwn m.Block d .full s.uc.es)
    (hrecEk : ∀ d, d.toNat + 24 ≤ 2 ^ 64 → ptsTo d .full bsEk ∗ Hek ⊢ SpqrByteVecOwn m.Block d .full s.uc.ek)
    (hrecCt1 : ∀ d, d.toNat + 24 ≤ 2 ^ 64 → ptsTo d .full bsCt1 ∗ Hct1 ⊢ SpqrByteVecOwn m.Block d .full s.uc.ct1)
    (hself_rec_all : selfSlots ⊢ |==> ptsToUninit selfPtr 928)
    (ha90_rec :
      (ptsTo ((rb.sp - 0x10a0#64) + 2704#64) .full (leBytes128 eq32) ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 2720#64) 1088 ∗
       ptsTo ((rb.sp - 0x10a0#64) + 3808#64) .full (leBytes128 eq56) ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 3824#64) 272) ⊢
        |==> ptsToUninit ((rb.sp - 0x10a0#64) + 0xa90#64) 0x570)
    (heq : msg.epoch = s.uc.epoch)
    (hack : (match msg.payload with | .ct1Ack true => true | .ekCt1Ack _ => true | _ => false) = true)
    (hrsp : rA.sp = rb.sp - 0x10a0#64) (hx2 : rA.x2 = e48) (hx19 : rA.x19 = outPtr)
    (hx20 : rA.x20 = s.uc.epoch) (hx22 : rA.x22 = (rb.sp - 0x10a0#64) + 0x710#64)
    (hx24 : rA.x24 = msg.epoch) (hx25 : rA.x25 = (rb.sp - 0x10a0#64) + 0x3a0#64)
    (hx27 : rA.x27 = e24) (hx28 : rA.x28 = e16)
    (hregsA : Words448InRegs rA u.w72 u.w8 u) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x1858#64)
      (ctx ∗ regsOwn rA ∗ msgTail ∗
        (ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ spill424) ∗
         EpilogueStageOwn (rb.sp - 0x10a0#64) e8 u.w72 e0 u.w8 b1d0 b1e0 w200 b210 b390 ∗
         ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0x370 ∗
         ptsToUninit ((rb.sp - 0x10a0#64) + 0x710#64) 0x380 ∗
         ptsTo ((rb.sp - 0x10a0#64) + 2704#64) .full (leBytes128 eq32) ∗
         ptsToUninit ((rb.sp - 0x10a0#64) + 2720#64) 1088 ∗
         ptsTo ((rb.sp - 0x10a0#64) + 3808#64) .full (leBytes128 eq56) ∗
         ptsToUninit ((rb.sp - 0x10a0#64) + 3824#64) 272 ∗
         FrameSavedOwn rb (statesRecvStackNeed deps contracts) ∗
         ptsToUninit outPtr 960 ∗ selfSlots ∗ (Henc ∗ Hauth ∗ Hes ∗ Hek ∗ Hct1) ∗
         ptsToU64 msgPtr dqMsg msg.epoch ∗ m.Heap physAvail slotsAvail ∗
         ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (statesRecvStackNeed deps contracts) ∗
        RecvPostOut m.Heap m.Block outPtr selfPtr (States.recv K (.ekReceivedCt1Sampled s) msg) msgPred
          (LogFilterOff pl dqLog logVal) physAvail slotsAvail
          (statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s))
          (statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s))) := by
  rcases spF_bounds hsp16 hsp_bnd with ⟨hspF_bnd, hspF16⟩
  rcases ekRecv_ack_ok_of_nonpanic s msg heq hack hnpanic with ⟨s', hack_ok, hrecv⟩
  rcases hregsA with ⟨hw0, hw8, hw16, hw24, hq32, hw48, hq56, _,
    hq80, hw96, hq104, hw120, hq128, hq144, hq160, hq176,
    hq192, hq208, hq224, hq240, hq256, hq272, hq288, hq304,
    hq320, hq336, hq352, hq368, hq384, hq400, hq416, hq432⟩
  have hrA_eq : rA = { rA with
      sp := rb.sp - 0x10a0#64, x2 := e48, x14 := u.w16, x15 := u.w0, x16 := u.w48, x17 := u.w24,
      x18 := u.w96, x19 := outPtr, x20 := s.uc.epoch, x22 := (rb.sp - 0x10a0#64) + 0x710#64,
      x24 := msg.epoch, x25 := (rb.sp - 0x10a0#64) + 0x3a0#64, x26 := u.w120, x27 := e24, x28 := e16,
      simd := { rA.simd with
        v9 := u.q32, v10 := u.q56, v11 := u.q80, v12 := u.q104,
        v13 := u.q128, v14 := u.q144, v15 := u.q160, v8 := u.q176,
        v20 := u.q192, v21 := u.q208, v22 := u.q224, v23 := u.q240,
        v26 := u.q256, v16 := u.q272, v27 := u.q288, v17 := u.q304,
        v28 := u.q320, v18 := u.q336, v29 := u.q352, v19 := u.q368,
        v30 := u.q384, v2 := u.q400, v31 := u.q416, v3 := u.q432 } } := by
    cases rA; cases ‹Carbon.SimdRegs›; dsimp only at *
    rw [hrsp, hx2, hw16, hw0, hw48, hw24, hw96, hx19, hx20, hx22, hx24, hx25, hw120, hx27, hx28,
        hq32, hq56, hq80, hq104, hq128, hq144, hq160, hq176,
        hq192, hq208, hq224, hq240, hq256, hq272, hq288, hq304,
        hq320, hq336, hq352, hq368, hq384, hq400, hq416, hq432]
  rw [hrA_eq]
  have hd_log := logFilter_le_two hlog_le
  refine reaches_subAtom_focus statesRecvAtom ekRecvDispSubAtom 0x1838 0x20 hcode rfl
    ekRecvDispSubAtom_ok fun hsubD _ _ => ?_
  have hsym_log : pl.symAddr extMaxLogLevelFilterSym =
      (shiftAtomPl pl statesRecvAtom.id ekRecvDispSubAtom.id 0x1838).symAddr
        "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" := rfl
  rw [hsym_log]; sym_steps 4; rw [← hsym_log]
  have hpc_195c : (shiftAtomPl pl statesRecvAtom.id ekRecvDispSubAtom.id 0x1838).atomAddr
      ekRecvDispSubAtom.id + 0x124#64 = pl.atomAddr statesRecvAtom.id + 0x195c#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc_195c]
  refine reaches_bupd_focus (A := selfSlots) hself_rec_all ?_ (by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus ((rb.sp - 0x10a0#64) + 928#64) 456 424 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus ((rb.sp - 0x10a0#64) + 1808#64) 448 448 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus (((rb.sp - 0x10a0#64) + 1808#64) + 448#64) 8 440 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus ((((rb.sp - 0x10a0#64) + 1808#64) + 448#64) + 8#64) 8 432 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus (((((rb.sp - 0x10a0#64) + 1808#64) + 448#64) + 8#64) + 8#64) 8 424 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus ((((((rb.sp - 0x10a0#64) + 1808#64) + 448#64) + 8#64) + 8#64) + 8#64) 8 416 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus (((((((rb.sp - 0x10a0#64) + 1808#64) + 448#64) + 8#64) + 8#64) + 8#64) + 8#64) 16 400 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus ((((((((rb.sp - 0x10a0#64) + 1808#64) + 448#64) + 8#64) + 8#64) + 8#64) + 8#64) + 16#64) 8 392 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus (((((((((rb.sp - 0x10a0#64) + 1808#64) + 448#64) + 8#64) + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) 16 376 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus ((((((((((rb.sp - 0x10a0#64) + 1808#64) + 448#64) + 8#64) + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) + 16#64) 8 368 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sep_rw [Entails.of_eq (words448UninitOff_eq (rb.sp - 0x10a0#64) 0x710)]
  refine reaches_subAtom_focus statesRecvAtom ekRecvAckSelfSubAtom 0x195c 0 hcode rfl
    ekRecvAckSelfSubAtom_ok fun hsubA _ liftAtomA => ?_
  have hvenC8 : (shiftAtomPl pl statesRecvAtom.id ekRecvAckSelfSubAtom.id 0x195c).veneerAt
      ekRecvAckSelfSubAtom.id 0xc8 = none := shiftAtomPl_veneer_none rfl (ven_statesRecv hpl 0x1a24)
  unfold Words448UninitOff EpilogueStageOwn FrameSavedOwn
  sym_steps 10; simp (config := { failIfUnchanged := false }) only [Nat.reduceAdd]
  sym_steps 10
  sym_steps 10
  sym_steps 10
  sym_steps 10
  refine reaches_bupd_focus
    (A := ptsTo ((rb.sp - 0x10a0#64) + 2704#64) .full (leBytes128 eq32) ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 2720#64) 1088 ∗
       ptsTo ((rb.sp - 0x10a0#64) + 3808#64) .full (leBytes128 eq56) ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 3824#64) 272)
    ha90_rec ?_ (by sep_frame; try exact Entails.rfl)
  fold_words448 (rb.sp - 0x10a0#64) 0x710 u
  have hm80 :
      (Words448OwnOff (rb.sp - 0x10a0#64) 0x710 u ∗
       ptsTo ((rb.sp - 0x10a0#64) + 2256#64) .full (leBytes64 e0) ∗
       ptsTo ((rb.sp - 0x10a0#64) + 2264#64) .full (leBytes64 e8) ∗
       ptsTo ((rb.sp - 0x10a0#64) + 2272#64) .full (leBytes64 e16) ∗
       ptsTo ((rb.sp - 0x10a0#64) + 2280#64) .full (leBytes64 e24) ∗
       ptsTo ((rb.sp - 0x10a0#64) + 2288#64) .full (leBytes128 eq32) ∗
       ptsTo ((rb.sp - 0x10a0#64) + 2304#64) .full (leBytes64 e48) ∗
       ptsTo ((rb.sp - 0x10a0#64) + 2312#64) .full (leBytes128 eq56) ∗
       ptsTo ((rb.sp - 0x10a0#64) + 2328#64) .full (leBytes64 s.uc.epoch)) =
      ptsTo ((rb.sp - 0x10a0#64) + 1808#64) .full
        ((bsEnc ++ bsAuth) ++ ((bsEs ++ (bsEk ++ bsCt1)) ++ leBytes64 s.uc.epoch)) := by
    rw [words448OwnOff_eq (rb.sp - 0x10a0#64) 0x710 u, ← hu_eq, he72_eq,
        ← ptsTo_merge_off (rb.sp - 0x10a0#64) 1808 2208 bsEnc bsAuth
          (by simp [hbsEnc]) (by simp [hbsEnc, hbsAuth])]
    simp only [List.append_assoc]
    rw [← ptsTo_merge_off (rb.sp - 0x10a0#64) 1808 2208 bsEnc _
          (by simp [hbsEnc]) (by simp [hbsEnc, hbsAuth]),
        ← ptsTo_merge_off (rb.sp - 0x10a0#64) 2208 2256 bsAuth _
          (by simp [hbsAuth]) (by simp [hbsAuth]),
        ← ptsTo_merge_off (rb.sp - 0x10a0#64) 2256 2264 (leBytes64 e0) _ rfl (by simp),
        ← ptsTo_merge_off (rb.sp - 0x10a0#64) 2264 2272 (leBytes64 e8) _ rfl (by simp),
        ← ptsTo_merge_off (rb.sp - 0x10a0#64) 2272 2280 (leBytes64 e16) _ rfl (by simp),
        ← ptsTo_merge_off (rb.sp - 0x10a0#64) 2280 2288 (leBytes64 e24) _ rfl (by simp),
        ← ptsTo_merge_off (rb.sp - 0x10a0#64) 2288 2304 (leBytes128 eq32) _ rfl (by simp),
        ← ptsTo_merge_off (rb.sp - 0x10a0#64) 2304 2312 (leBytes64 e48) _ rfl (by simp),
        ← ptsTo_merge_off (rb.sp - 0x10a0#64) 2312 2328 (leBytes128 eq56) _ rfl (by simp)]
    simp only [Carbon.sepConj_assoc]
  have hpack_710 := pack_chunkedEkRecvOwn m.Block ((rb.sp - 0x10a0#64) + 1808#64) s bsEnc bsAuth bsEs bsEk bsCt1
    Henc Hauth Hes Hek Hct1 (add_ofNat_bound (n1 := 1808) (n2 := 528) (by omega))
    hbsEnc hbsAuth hbsEs hbsEk hbsCt1 hrecEnc hrecAuth hrecEs hrecEk hrecCt1
  have hlog_fold : ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ⊢ LogFilterOff pl dqLog logVal :=
    pure_sepConj_intro_left hlog_le Entails.rfl
  sep_rw [Entails.of_eq hm80]
  sep_rw [hpack_710]
  sep_rw [hlog_fold]
  have hpn_le : contracts.ekRecvAckPN s.uc.ct1.length ≤ physAvail := by
    simpa [statesRecvPhysNeed] using hphys_le
  have hsl_le : contracts.ekRecvAckSlN ≤ slotsAvail := by
    simpa [statesRecvSlotsNeed] using hslots_le
  sym_call (liftAtomA (contracts.ek_recv_ack_ok ((rb.sp - 0x10a0#64) + 928#64) ((rb.sp - 0x10a0#64) + 1808#64)
    s msg.epoch s' dqLog logVal physAvail slotsAvail) (by decide))
  refine StatesRecvArmHelpers.reaches_open_exists fun physAfter => ?_
  refine StatesRecvArmHelpers.reaches_open_exists fun slotsAfter => ?_
  refine reaches_pure_focus
    (φ := physAvail - contracts.ekRecvAckPN s.uc.ct1.length ≤ physAfter ∧
          slotsAvail - contracts.ekRecvAckSlN ≤ slotsAfter)
    (hperm := by sep_frame; try exact Entails.rfl) fun hbudget => ?_
  unfold ChunkedCt2SampledOwn UnchunkedCt2SentOwn
  refine reaches_pure_focus (φ := ((rb.sp - 0x10a0#64) + 928#64).toNat + 0x1c8 ≤ 2 ^ 64)
    (hperm := by sep_frame; try exact Entails.rfl) fun _ => ?_
  refine reaches_pure_focus (φ := (((rb.sp - 0x10a0#64) + 928#64) + 0x190#64).toNat + 0x38 ≤ 2 ^ 64)
    (hperm := by sep_frame; try exact Entails.rfl) fun _ => ?_
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_reloc_focus (ptr := (rb.sp - 0x10a0#64) + 928#64) (relocatable_polyEncoderOwn m.Block s'.sending_ct2)
    (add_ofNat_bound (n1 := 928) (n2 := 400) (by omega)) (hperm := by sep_frame; try exact Entails.rfl)
    fun bsEnc' Henc' hbsEnc' hrecEnc' => ?_
  refine reaches_reloc_focus (ptr := (rb.sp - 0x10a0#64) + 1328#64) (relocatable_authenticatorOwn m.Block s'.uc.auth)
    (add_ofNat_bound (n1 := 1328) (n2 := 48) (by omega)) (hperm := by sep_frame; try exact Entails.rfl)
    fun bsAuth' Hauth' hbsAuth' hrecAuth' => ?_
  rcases words448_of_bytes (bs := bsEnc' ++ bsAuth') (by simp [hbsEnc', hbsAuth']) with ⟨u', hu'_eq⟩
  have hm3a0 : (ptsTo ((rb.sp - 0x10a0#64) + 928#64) .full bsEnc' ∗
      ptsTo ((rb.sp - 0x10a0#64) + 1328#64) .full bsAuth') = Words448OwnOff (rb.sp - 0x10a0#64) 0x3a0 u' := by
    rw [ptsTo_merge_off (rb.sp - 0x10a0#64) 928 1328 bsEnc' bsAuth'
          (by simp [hbsEnc']) (by simp [hbsEnc', hbsAuth']),
        hu'_eq, ← words448OwnOff_eq (rb.sp - 0x10a0#64) 0x3a0 u']
  sep_rw [Entails.of_eq hm3a0]
  unfold Words448OwnOff
  sym_steps 10; simp (config := { failIfUnchanged := false }) only [Nat.reduceAdd]
  sym_steps 10
  sym_steps 10
  sym_steps 10
  refine reaches_bind_regs fun rCur hrCur => ?_
  have hpc_ep : (shiftAtomPl pl statesRecvAtom.id ekRecvAckSelfSubAtom.id 0x195c).atomAddr
      ekRecvAckSelfSubAtom.id + 0x1370#64 = pl.atomAddr statesRecvAtom.id + 0x2ccc#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc_ep]
  have h3a0_rec :
      (Words448OwnOff (rb.sp - 0x10a0#64) 0x3a0 u' ∗
       ptsToU64 ((rb.sp - 0x10a0#64) + 1376#64) .full s'.uc.epoch ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 1384#64) 424) ⊢
        |==> ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0x370 := by
    have k1 := bupd_uninit_join_off (rb.sp - 0x10a0#64) (o1 := 1376) (o2 := 1384) (n1 := 8) (n2 := 424) (n := 432)
      (bupd_uninit_u64 _ s'.uc.epoch) (bupd_intro _)
    exact bupd_uninit_join_off (rb.sp - 0x10a0#64) (o1 := 928) (o2 := 1376) (n1 := 448) (n2 := 432) (n := 880)
      (words448OwnOff_reclaim (rb.sp - 0x10a0#64) 0x3a0 u') k1
  have h710_rec :
      (ptsToUninit ((rb.sp - 0x10a0#64) + 1808#64) 0x210 ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 2336#64) 368) ⊢
        |==> ptsToUninit ((rb.sp - 0x10a0#64) + 0x710#64) 0x380 :=
    bupd_uninit_join_off (rb.sp - 0x10a0#64) (o1 := 1808) (o2 := 2336) (n1 := 528) (n2 := 368) (n := 896)
      (bupd_intro _) (bupd_intro _)
  fold_words448 (rb.sp - 0x10a0#64) 0x3a0 u'
  sep_rw [h3a0_rec]
  sep_rw [h710_rec]
  sep_rw [bupd_uninit_ptsTo (rb.sp - 0x10a0#64) (leBytes64 0#64 ++ spill424) (n := 0x1b0) (by simp [hspill])]
  refine Reaches.mono_pre ?_
    (states_recv_ok_epilogue deps rb rCur (statesRecvStackNeed deps contracts) outPtr
      e8 u'.w72 s'.uc.epoch u'.w8 b1d0 b1e0 w200 b210 b390
      (rest := (Henc' ∗ Hauth') ∗ ptsToUninit selfPtr 928 ∗ msgPred ∗
        m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal)
      hsp16 hsp_bnd hstk (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      hout_al hout_bnd hb1d0 hb1e0 hb210 hb390 hcode (ven_statesRecv hpl 0x2d5c)
      (pack_recvPostOut_ok_none m.Heap m.Block outPtr selfPtr rCur
        e8 u'.w72 s'.uc.epoch u'.w8 b1d0 b1e0 w200 b210 b390 (.ct2Sampled s')
        msgPred (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s))
        (statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s))
        physAfter slotsAfter
        hrecv (by rw [hrCur]; dsimp only; decide) hbudget.1 hbudget.2 hout_bnd hb1d0 ?_))
  · rw [← merge_epilogue_upper_uninit (rb.sp - 0x10a0#64)]
    unfold FrameSavedOwn EpilogueStageOwn ptsToU64; rw [hmsg_eq]
    exact Entails.trans (pure_sepConj_intro_left hmsg48 Entails.rfl) (by sep_frame)
  · have h448 := epilogueStateBytes_eq_448 rCur e8 u'.w72 s'.uc.epoch u'.w8 b1e0 w200 b210 b390 u'
      (by rw [hrCur]; exact
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    have hx21_cur : rCur.x21 = 12#64 := by rw [hrCur]; rfl
    have hlen_ep := epilogueStateBytes_length rCur e8 u'.w72 s'.uc.epoch u'.w8 b1e0 w200 b210 b390 hb1e0 hb210 hb390
    let pay456 := (bsEnc' ++ bsAuth') ++ leBytes64 s'.uc.epoch
    refine pack_tagged_statesOwn m.Block outPtr 12#64 456 (.ct2Sampled s') _ pay456 (Henc' ∗ Hauth')
      hlen_ep (by decide) (by simp [pay456, hbsEnc', hbsAuth'])
      (by
        rw [h448, hx21_cur]; simp only [List.append_assoc] at *
        simpa only [pay456, ← hu'_eq, List.append_assoc] using take464_of_448 12#64 s'.uc.epoch u' _)
      ?_
    unfold StatesOwn ChunkedCt2SampledOwn UnchunkedCt2SentOwn; dsimp only [Nat.reduceAdd]
    refine Entails.trans ?_ (sepExists_intro
      (fun tl => ⌜outPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tl.length = 464⌝ ∗
        ptsToU64 outPtr .full 12#64 ∗
        (⌜(outPtr + 8#64).toNat + 0x1c8 ≤ 2 ^ 64⌝ ∗
         PolyEncoderOwn m.Block (outPtr + 8#64) .full s'.sending_ct2 ∗
         (⌜((outPtr + 8#64) + 0x190#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗
          AuthenticatorOwn m.Block ((outPtr + 8#64) + 0x190#64) .full s'.uc.auth ∗
          ptsToU64 (((outPtr + 8#64) + 0x190#64) + 0x30#64) .full s'.uc.epoch)) ∗
        ptsTo (outPtr + 0x1d0#64) .full tl)
      ((epilogueStateBytes rCur e8 u'.w72 s'.uc.epoch u'.w8 b1e0 w200 b210 b390).drop 464))
    refine pure_sepConj_intro_left ⟨by omega, by simp [hlen_ep]⟩ ?_
    have hout_split :
        ptsTo (outPtr + 8#64) .full pay456 =
        (ptsTo (outPtr + 8#64) .full bsEnc' ∗
         ptsTo ((outPtr + 8#64) + 0x190#64) .full bsAuth' ∗
         ptsToU64 (((outPtr + 8#64) + 0x190#64) + 0x30#64) .full s'.uc.epoch) := by
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; dsimp only [pay456]
      rw [List.append_assoc,
          ← ptsTo_merge_off outPtr 8 408 bsEnc' _ (by simp [hbsEnc']) (by simp [hbsEnc', hbsAuth']),
          ← ptsTo_merge_off outPtr 408 456 bsAuth' _ (by simp [hbsAuth']) (by simp [hbsAuth'])]
      rfl
    rw [hout_split]
    have he := hrecEnc' (outPtr + 8#64) (add_ofNat_bound (n1 := 8) (n2 := 400) (by omega))
    have ha := hrecAuth' ((outPtr + 8#64) + 0x190#64) (by
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      exact add_ofNat_bound (n1 := 408) (n2 := 48) (by omega))
    have hb1 : (outPtr + 8#64).toNat + 0x1c8 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 8) (n2 := 0x1c8) (by omega)
    have hb2 : ((outPtr + 8#64) + 0x190#64).toNat + 0x38 ≤ 2 ^ 64 := by
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      exact add_ofNat_bound (n1 := 408) (n2 := 0x38) (by omega)
    have hbuild :
        ((ptsTo (outPtr + 8#64) .full bsEnc' ∗ Henc') ∗
         (ptsTo ((outPtr + 8#64) + 0x190#64) .full bsAuth' ∗ Hauth') ∗
         ptsToU64 (((outPtr + 8#64) + 0x190#64) + 0x30#64) .full s'.uc.epoch) ⊢
        (⌜(outPtr + 8#64).toNat + 0x1c8 ≤ 2 ^ 64⌝ ∗
         PolyEncoderOwn m.Block (outPtr + 8#64) .full s'.sending_ct2 ∗
         (⌜((outPtr + 8#64) + 0x190#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗
          AuthenticatorOwn m.Block ((outPtr + 8#64) + 0x190#64) .full s'.uc.auth ∗
          ptsToU64 (((outPtr + 8#64) + 0x190#64) + 0x30#64) .full s'.uc.epoch)) :=
      Entails.trans (sepConj_mono he (sepConj_mono ha Entails.rfl))
        (pure_sepConj_intro_left hb1 (sepConj_mono_right _ (pure_sepConj_intro_left hb2 Entails.rfl)))
    let tailDrop := (epilogueStateBytes rCur e8 u'.w72 s'.uc.epoch u'.w8 b1e0 w200 b210 b390).drop 464
    have hstep :
        (ptsToU64 outPtr .full 12#64 ∗
         (((ptsTo (outPtr + 8#64) .full bsEnc' ∗ Henc') ∗
           (ptsTo ((outPtr + 8#64) + 0x190#64) .full bsAuth' ∗ Hauth') ∗
           ptsToU64 (((outPtr + 8#64) + 0x190#64) + 0x30#64) .full s'.uc.epoch) ∗
          ptsTo (outPtr + 0x1d0#64) .full tailDrop)) ⊢
        (ptsToU64 outPtr .full 12#64 ∗
         (⌜(outPtr + 8#64).toNat + 0x1c8 ≤ 2 ^ 64⌝ ∗
          PolyEncoderOwn m.Block (outPtr + 8#64) .full s'.sending_ct2 ∗
          (⌜((outPtr + 8#64) + 0x190#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗
           AuthenticatorOwn m.Block ((outPtr + 8#64) + 0x190#64) .full s'.uc.auth ∗
           ptsToU64 (((outPtr + 8#64) + 0x190#64) + 0x30#64) .full s'.uc.epoch)) ∗
         ptsTo (outPtr + 0x1d0#64) .full tailDrop) :=
      sepConj_mono_right _ (sepConj_mono hbuild Entails.rfl)
    change (ptsToU64 outPtr .full 12#64 ∗
        ((ptsTo (outPtr + 8#64) .full bsEnc' ∗ ptsTo ((outPtr + 8#64) + 0x190#64) .full bsAuth' ∗
          ptsToU64 (((outPtr + 8#64) + 0x190#64) + 0x30#64) .full s'.uc.epoch) ∗ (Henc' ∗ Hauth')) ∗
        ptsTo (outPtr + 0x1d0#64) .full tailDrop) ⊢ _
    exact Entails.trans (by dsimp only [tailDrop]; sep_perm) hstep

end LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleEkSub
