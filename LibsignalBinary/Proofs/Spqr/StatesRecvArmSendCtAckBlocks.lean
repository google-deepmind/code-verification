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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAux -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtPack -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtNoHdrBlocks -- proof-setup: allow-public-import
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::recv` `ct1Acknowledged` Sub-Atoms & Leaf Blocks (`StatesRecvArmSendCtAckBlocks`)

Sub-atom windows (`0x01e8`, `0x0cbc`, `0x2b54`, `0x2c1c`), `epoch >` drop block (`0x0224`), and
`epoch <` / non-`.ek` self-return block (`0x0ea0`) for `States.ct1Acknowledged` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAckBlocks

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepPersistent SepProp StackBelow
  CodeAtomLoaded
  ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn
  sepConj_assoc sepConj_mono bupd_intro
)
open Carbon.ObjLink (CodeAtom LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Error MlKem States spqrAuthApi spqrPolyApi)
open LibsignalBinary.Proofs.Spqr.Defs (
  extMaxLogLevelFilterSym extMemcpySym vecNoneNicheWord
  AuthenticatorOwn PolyDecoderOwn SortedSetSliceOwn SpqrByteVecOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedCt1SentOwn dropGlueSpec_frameX16 dropGlueSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (StatesRecvResultOwn statesRecvAtom)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  ct1AckRecvEkChunkAtom dropGlueSortedSet16Atom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  DropVecSlot
  bupd_uninit_join_off bupd_uninit_join_zero bupd_uninit_ptsTo bupd_uninit_u64
  extractLsb'_append64_hi extractLsb'_append64_lo
  leBytes64_length leBytes128_append64_simp
  pack_epochOutOfRange_result ptsTo_merge_off
  reaches_bupd_focus reaches_open_exists reaches_prep_epochOutOfRange_out
  reaches_pure_focus spqrByteVecOwn_to_dropVecSlot
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  checkSubCodeAtom reaches_with_subAtom shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_veneer_none
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (
  EpilogueStageOwn FrameSavedOwn SavedRegsOwn
  epilogueStateBytes_length spF_mod16 states_recv_apply_ret states_recv_ok_epilogue
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAux (
  Ct1SentVecs78 WordsOwn epilogue_take_528 polyDecoderOwn_drop_prep
  ptsTo_eq_wordsOwn_zero readSlice_pair64 wordsOwn_bupd_uninit_zero
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtPack (
  Ct1AckTy pack_ct1Ack_state_none
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtNoHdrBlocks (reaches_subAtom_focus)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30

theorem readSlice_pair128 (a b : BitVec 128) :
    Carbon.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32 =
      leBytes128 a ++ leBytes128 b := by
  unfold Carbon.Pure.readSlice Arm64.leBytes128 Arm64.leBytes64; rfl

attribute [local simp] readSlice_pair128

/-! ## 1. Sub-Atom Windows (`ct1Acknowledged`) -/

@[expose] def subCt1AckEntry : CodeAtom :=
  { id := { unit := "__states_recv_sub_ct1ack", idx := 1 }
    align := 4
    bytes := [
      0xe0#8, 0x83#8, 0x0e#8, 0x91#8, 0xf4#8, 0x03#8, 0x01#8, 0xaa#8, 0x21#8, 0x20#8, 0x00#8, 0x91#8, 0x02#8, 0x42#8, 0x80#8, 0x52#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x0f#8, 0x42#8, 0xf9#8, 0xe2#8, 0x02#8, 0x40#8, 0xf9#8, 0x5f#8, 0x00#8, 0x08#8, 0xeb#8,
      0xe9#8, 0x03#8, 0x08#8, 0xaa#8, 0xe8#8, 0x97#8, 0x9f#8, 0x1a#8, 0x08#8, 0x21#8, 0x9f#8, 0x5a#8, 0x08#8, 0x1d#8, 0x00#8, 0x72#8,
      0x20#8, 0x55#8, 0x00#8, 0x54#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0x01#8, 0x64#8, 0x00#8, 0x54#8, 0x88#8, 0x00#8, 0x80#8, 0x52#8,
      0xe1#8, 0xd3#8, 0x41#8, 0xf9#8, 0x62#8, 0x0a#8, 0x00#8, 0xf9#8, 0x68#8, 0x22#8, 0x00#8, 0x39#8, 0x08#8, 0x00#8, 0x80#8, 0x92#8,
      0x68#8, 0x02#8, 0x00#8, 0xf9#8, 0x81#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0xd7#8, 0x41#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe1#8, 0xdf#8, 0x41#8, 0xf9#8, 0x81#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0xe3#8, 0x41#8, 0xf9#8,
      0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe1#8, 0xeb#8, 0x41#8, 0xf9#8, 0x81#8, 0x00#8, 0x00#8, 0xb4#8,
      0xe0#8, 0xef#8, 0x41#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe1#8, 0xf7#8, 0x41#8, 0xf9#8,
      0x81#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0xfb#8, 0x41#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0xe1#8, 0x03#8, 0x42#8, 0xf9#8, 0x81#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x07#8, 0x42#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x83#8, 0x0e#8, 0x91#8, 0x00#8, 0x01#8, 0x02#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0xb7#8, 0x0a#8, 0x00#8, 0x14#8
    ]
    relocs := [
      { offset := 0x10, kind := .call26, target := .sym extMemcpySym false, addend := 0 },
      { offset := 0x60, kind := .call26, target := .sym rustDeallocSym false, addend := 0 },
      { offset := 0x74, kind := .call26, target := .sym rustDeallocSym false, addend := 0 },
      { offset := 0x88, kind := .call26, target := .sym rustDeallocSym false, addend := 0 },
      { offset := 0x9c, kind := .call26, target := .sym rustDeallocSym false, addend := 0 },
      { offset := 0xb0, kind := .call26, target := .sym rustDeallocSym false, addend := 0 },
      { offset := 0xbc, kind := .call26, target := .atom dropGlueSortedSet16Atom.id 0, addend := 0 }
    ] }

set_option maxRecDepth 80000 in
theorem subCt1AckEntry_ok :
    checkSubCodeAtom statesRecvAtom subCt1AckEntry 0x1e8 = true := by decide

@[expose] def subCt1AckMid : CodeAtom :=
  { id := { unit := "__states_recv_sub_ct1ack", idx := 2 }
    align := 4
    bytes := [
      0xe8#8, 0x22#8, 0x40#8, 0x39#8, 0x08#8, 0x05#8, 0x1f#8, 0x12#8, 0x1f#8, 0x09#8, 0x00#8, 0x71#8, 0xc1#8, 0x0e#8, 0x00#8, 0x54#8,
      0xe0#8, 0x43#8, 0x1c#8, 0x91#8, 0x81#8, 0x22#8, 0x00#8, 0x91#8, 0xe3#8, 0x2a#8, 0x00#8, 0x91#8, 0xf4#8, 0x43#8, 0x1c#8, 0x91#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x8b#8, 0x43#8, 0xf9#8, 0xef#8, 0x8f#8, 0x43#8, 0xf9#8, 0xe9#8, 0x93#8, 0x43#8, 0xf9#8,
      0xee#8, 0x97#8, 0x43#8, 0xf9#8, 0x1f#8, 0x09#8, 0x00#8, 0xb1#8, 0xe9#8, 0xe7#8, 0x00#8, 0xf9#8, 0x80#8, 0x54#8, 0x00#8, 0x54#8,
      0xe0#8, 0xcf#8, 0xc1#8, 0x3d#8, 0xc1#8, 0x82#8, 0xc3#8, 0x3c#8, 0x8d#8, 0xe2#8, 0x07#8, 0x91#8, 0xb1#8, 0x01#8, 0xc0#8, 0x3d#8,
      0xed#8, 0x6b#8, 0x44#8, 0xf9#8, 0x1f#8, 0x05#8, 0x00#8, 0xb1#8, 0xe0#8, 0x6b#8, 0x80#8, 0x3d#8, 0xe0#8, 0xdb#8, 0xc1#8, 0x3d#8,
      0xeb#8, 0xb3#8, 0x43#8, 0xf9#8, 0xf0#8, 0x3f#8, 0xc2#8, 0x3d#8, 0xeb#8, 0xb7#8, 0x1b#8, 0xa9#8, 0xed#8, 0x6f#8, 0x44#8, 0xf9#8,
      0xe0#8, 0x07#8, 0x08#8, 0xad#8, 0xc1#8, 0x82#8, 0xc6#8, 0x3c#8, 0xe0#8, 0xe7#8, 0xc1#8, 0x3d#8, 0xf1#8, 0x9b#8, 0x43#8, 0xf9#8,
      0xc9#8, 0x82#8, 0xc2#8, 0x3c#8, 0xe9#8, 0xa3#8, 0x43#8, 0xf9#8, 0xe0#8, 0x07#8, 0x07#8, 0xad#8, 0xe1#8, 0xeb#8, 0xc1#8, 0x3d#8,
      0xe0#8, 0xef#8, 0xc1#8, 0x3d#8, 0xf0#8, 0xa7#8, 0x43#8, 0xf9#8, 0xea#8, 0xd7#8, 0xc1#8, 0x3d#8, 0xea#8, 0xaf#8, 0x43#8, 0xf9#8,
      0xe0#8, 0x07#8, 0x06#8, 0xad#8, 0xe0#8, 0xf3#8, 0xc1#8, 0x3d#8, 0xc1#8, 0x82#8, 0xcc#8, 0x3c#8, 0xcb#8, 0x82#8, 0xc5#8, 0x3c#8,
      0xeb#8, 0xbb#8, 0x43#8, 0xf9#8, 0xe0#8, 0x2f#8, 0x80#8, 0x3d#8, 0xc0#8, 0x82#8, 0xcd#8, 0x3c#8, 0xf2#8, 0xbf#8, 0x43#8, 0xf9#8,
      0xec#8, 0xe3#8, 0xc1#8, 0x3d#8, 0xec#8, 0xc7#8, 0x43#8, 0xf9#8, 0xe0#8, 0xcb#8, 0x43#8, 0xf9#8, 0xe0#8, 0x07#8, 0x0c#8, 0xad#8,
      0xc1#8, 0x82#8, 0xce#8, 0x3c#8, 0xc0#8, 0x82#8, 0xcf#8, 0x3c#8, 0xcd#8, 0x82#8, 0xc8#8, 0x3c#8, 0xce#8, 0x82#8, 0xc9#8, 0x3c#8,
      0xcf#8, 0x82#8, 0xca#8, 0x3c#8, 0xe0#8, 0x07#8, 0x0b#8, 0xad#8, 0xc8#8, 0x82#8, 0xcb#8, 0x3c#8, 0xfc#8, 0x73#8, 0x44#8, 0xf9#8,
      0xf0#8, 0x8f#8, 0x83#8, 0x3d#8, 0xf4#8, 0x77#8, 0x44#8, 0xf9#8, 0xe2#8, 0x83#8, 0x44#8, 0xf9#8, 0xf1#8, 0x87#8, 0x83#8, 0x3d#8,
      0xf6#8, 0xf7#8, 0xc1#8, 0x3d#8, 0xf7#8, 0xfb#8, 0xc1#8, 0x3d#8, 0xed#8, 0xdb#8, 0x00#8, 0xf9#8, 0xed#8, 0x8f#8, 0x44#8, 0xf9#8,
      0xf8#8, 0xff#8, 0xc1#8, 0x3d#8, 0xf9#8, 0x03#8, 0xc2#8, 0x3d#8, 0xf0#8, 0x0b#8, 0xc2#8, 0x3d#8, 0xfa#8, 0x07#8, 0xc2#8, 0x3d#8,
      0xf1#8, 0x13#8, 0xc2#8, 0x3d#8, 0xfb#8, 0x0f#8, 0xc2#8, 0x3d#8, 0xf2#8, 0x1b#8, 0xc2#8, 0x3d#8, 0xfc#8, 0x17#8, 0xc2#8, 0x3d#8,
      0xf3#8, 0x23#8, 0xc2#8, 0x3d#8, 0xfd#8, 0x1f#8, 0xc2#8, 0x3d#8, 0xf4#8, 0x2b#8, 0xc2#8, 0x3d#8, 0xfe#8, 0x27#8, 0xc2#8, 0x3d#8,
      0xf5#8, 0x33#8, 0xc2#8, 0x3d#8, 0xff#8, 0x2f#8, 0xc2#8, 0x3d#8, 0xed#8, 0x13#8, 0x07#8, 0xf9#8, 0x40#8, 0x07#8, 0x40#8, 0xad#8,
      0x44#8, 0x0f#8, 0x43#8, 0xad#8, 0x45#8, 0x0b#8, 0x44#8, 0xad#8, 0xe0#8, 0x07#8, 0x0a#8, 0xad#8, 0x40#8, 0x07#8, 0x41#8, 0xad#8,
      0x46#8, 0x1f#8, 0x45#8, 0xad#8, 0xe0#8, 0x07#8, 0x09#8, 0xad#8, 0x41#8, 0x03#8, 0x42#8, 0xad#8, 0x60#8, 0xe9#8, 0x00#8, 0x54#8,
      0xe8#8, 0x8f#8, 0xc3#8, 0x3d#8, 0xed#8, 0x13#8, 0x47#8, 0xf9#8, 0xf1#8, 0x03#8, 0x0e#8, 0xaa#8, 0xeb#8, 0x2b#8, 0x48#8, 0xad#8,
      0x75#8, 0x01#8, 0x80#8, 0x52#8, 0xe8#8, 0xe7#8, 0x80#8, 0x3d#8, 0xe8#8, 0x87#8, 0xc3#8, 0x3d#8, 0xf0#8, 0x03#8, 0x09#8, 0xaa#8,
      0xed#8, 0x33#8, 0x47#8, 0xad#8, 0xf2#8, 0x03#8, 0x0b#8, 0xaa#8, 0xef#8, 0x3b#8, 0x46#8, 0xad#8, 0xfa#8, 0x03#8, 0x0c#8, 0xaa#8,
      0xe8#8, 0x87#8, 0x80#8, 0x3d#8, 0xee#8, 0xe7#8, 0x40#8, 0xf9#8, 0x82#8, 0x1e#8, 0xb4#8, 0x4e#8, 0xe9#8, 0x6b#8, 0xc0#8, 0x3d#8,
      0xe8#8, 0x2f#8, 0xc0#8, 0x3d#8, 0xd4#8, 0x1e#8, 0xb6#8, 0x4e#8, 0xed#8, 0x13#8, 0x01#8, 0xf9#8, 0x16#8, 0x1f#8, 0xb8#8, 0x4e#8,
      0xa3#8, 0x1e#8, 0xb5#8, 0x4e#8, 0xea#8, 0xdf#8, 0x00#8, 0xf9#8, 0xf5#8, 0x1e#8, 0xb7#8, 0x4e#8, 0x37#8, 0x1f#8, 0xb9#8, 0x4e#8,
      0xef#8, 0xe7#8, 0x00#8, 0xf9#8, 0xef#8, 0x03#8, 0x08#8, 0xaa#8, 0x6c#8, 0x22#8, 0x04#8, 0x91#8, 0x16#8, 0x00#8, 0x80#8, 0x92#8,
      0x8c#8, 0x07#8, 0x00#8, 0x14#8, 0xea#8, 0xd7#8, 0x41#8, 0xf9#8, 0xef#8, 0xd3#8, 0x41#8, 0xf9#8, 0x75#8, 0x01#8, 0x80#8, 0x52#8,
      0xee#8, 0xdb#8, 0x41#8, 0xf9#8, 0xf1#8, 0xdf#8, 0x41#8, 0xf9#8, 0x6c#8, 0x22#8, 0x04#8, 0x91#8, 0xeb#8, 0xf7#8, 0x41#8, 0xf9#8,
      0xfa#8, 0x03#8, 0x09#8, 0xaa#8, 0xe9#8, 0xf3#8, 0xc0#8, 0x3d#8, 0x2a#8, 0x83#8, 0xc3#8, 0x3c#8, 0x16#8, 0x00#8, 0x80#8, 0x92#8,
      0x88#8, 0xa2#8, 0x07#8, 0x91#8, 0xf0#8, 0xeb#8, 0x41#8, 0xf9#8, 0x00#8, 0x01#8, 0xc0#8, 0x3d#8, 0xe8#8, 0xb3#8, 0x42#8, 0xf9#8,
      0xeb#8, 0xff#8, 0xc0#8, 0x3d#8, 0xf2#8, 0x03#8, 0x42#8, 0xf9#8, 0x2c#8, 0x83#8, 0xc6#8, 0x3c#8, 0xed#8, 0x0b#8, 0xc1#8, 0x3d#8,
      0xe8#8, 0x2b#8, 0x1c#8, 0xa9#8, 0xe8#8, 0xb7#8, 0x42#8, 0xf9#8, 0xee#8, 0x0f#8, 0xc1#8, 0x3d#8, 0xe0#8, 0xe7#8, 0x80#8, 0x3d#8,
      0x80#8, 0x82#8, 0xc0#8, 0x3d#8, 0xef#8, 0x13#8, 0xc1#8, 0x3d#8, 0xe8#8, 0x2f#8, 0x1b#8, 0xa9#8, 0x88#8, 0x0a#8, 0x41#8, 0xf9#8,
      0xe8#8, 0x17#8, 0xc1#8, 0x3d#8, 0xf4#8, 0x1b#8, 0xc1#8, 0x3d#8, 0xf5#8, 0x1f#8, 0xc1#8, 0x3d#8, 0xf6#8, 0x23#8, 0xc1#8, 0x3d#8,
      0xf7#8, 0x27#8, 0xc1#8, 0x3d#8, 0xf0#8, 0x2f#8, 0xc1#8, 0x3d#8, 0xfa#8, 0x2b#8, 0xc1#8, 0x3d#8, 0xf1#8, 0x37#8, 0xc1#8, 0x3d#8,
      0xfb#8, 0x33#8, 0xc1#8, 0x3d#8, 0xf2#8, 0x3f#8, 0xc1#8, 0x3d#8, 0xfc#8, 0x3b#8, 0xc1#8, 0x3d#8, 0xf3#8, 0x47#8, 0xc1#8, 0x3d#8,
      0xfd#8, 0x43#8, 0xc1#8, 0x3d#8, 0xe2#8, 0x4f#8, 0xc1#8, 0x3d#8, 0xfe#8, 0x4b#8, 0xc1#8, 0x3d#8, 0xe3#8, 0x57#8, 0xc1#8, 0x3d#8,
      0xff#8, 0x53#8, 0xc1#8, 0x3d#8, 0xfc#8, 0xbb#8, 0x42#8, 0xf9#8, 0xf4#8, 0xbf#8, 0x42#8, 0xf9#8, 0xe2#8, 0xcb#8, 0x42#8, 0xf9#8,
      0xe8#8, 0x13#8, 0x01#8, 0xf9#8, 0xe0#8, 0x87#8, 0x80#8, 0x3d#8, 0x5a#8, 0x07#8, 0x00#8, 0x14#8
    ]
    relocs := [
      { offset := 0x20, kind := .call26, target := .atom ct1AckRecvEkChunkAtom.id 0, addend := 0 }
    ] }

set_option maxRecDepth 80000 in
theorem subCt1AckMid_ok :
    checkSubCodeAtom statesRecvAtom subCt1AckMid 0xcbc = true := by decide

@[expose] def subCt1AckLog : CodeAtom :=
  { id := { unit := "__states_recv_sub_ct1ack", idx := 3 }
    align := 4
    bytes := [
      0xe7#8, 0x6b#8, 0x80#8, 0x3d#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0xfa#8, 0x03#8, 0x00#8, 0xaa#8, 0xe6#8, 0x17#8, 0x05#8, 0xad#8,
      0xe4#8, 0x0f#8, 0x06#8, 0xad#8, 0xe2#8, 0x07#8, 0x07#8, 0xad#8, 0xe0#8, 0x43#8, 0x80#8, 0x3d#8, 0x08#8, 0x01#8, 0x40#8, 0xf9#8,
      0x1f#8, 0x09#8, 0x00#8, 0xf1#8, 0x29#8, 0x05#8, 0x00#8, 0x54#8
    ]
    relocs := [
      { offset := 0x4, kind := .adrpHi21, target := .sym extMaxLogLevelFilterSym false, addend := 0 },
      { offset := 0x1c, kind := .ldst64Lo12, target := .sym extMaxLogLevelFilterSym false, addend := 0 }
    ] }

set_option maxRecDepth 80000 in
theorem subCt1AckLog_ok :
    checkSubCodeAtom statesRecvAtom subCt1AckLog 0x2b54 = true := by decide

@[expose] def subCt1AckDone : CodeAtom :=
  { id := { unit := "__states_recv_sub_ct1ack", idx := 4 }
    align := 4
    bytes := [
      0xe8#8, 0xdb#8, 0x40#8, 0xf9#8, 0xf5#8, 0x53#8, 0x4c#8, 0xad#8, 0xf7#8, 0x5b#8, 0x4b#8, 0xad#8, 0x95#8, 0x01#8, 0x80#8, 0x52#8,
      0xfa#8, 0x43#8, 0x4a#8, 0xad#8, 0x6c#8, 0x22#8, 0x04#8, 0x91#8, 0xfb#8, 0x47#8, 0x49#8, 0xad#8, 0x16#8, 0x00#8, 0x80#8, 0x92#8,
      0xfc#8, 0xcb#8, 0x47#8, 0xad#8, 0xff#8, 0x2b#8, 0xc0#8, 0x3d#8, 0xe3#8, 0x6b#8, 0xc0#8, 0x3d#8, 0xe8#8, 0xe3#8, 0x00#8, 0xf9#8,
      0xf3#8, 0x8b#8, 0x46#8, 0xad#8, 0xfe#8, 0xf7#8, 0x45#8, 0xad#8, 0x1e#8, 0x00#8, 0x00#8, 0x14#8
    ]
    relocs := [] }

set_option maxRecDepth 80000 in
theorem subCt1AckDone_ok :
    checkSubCodeAtom statesRecvAtom subCt1AckDone 0x2c1c = true := by decide

/-! ## 2. Factored `epoch >` Drop Block (`0x0224`) & Self-Return Block (`0x0ea0`) -/

private theorem split_b210_24 (spF : BitVec 64) {b210 : List (BitVec 8)} (hb : b210.length = 376) :
    ptsTo (spF + 0x210#64) .full b210 =
      (ptsTo (spF + 0x210#64) .full (b210.take 16) ∗
       ptsTo (spF + 0x220#64) .full ((b210.drop 16).take 8) ∗
       ptsTo (spF + 0x228#64) .full (b210.drop 24)) := by
  have hb_eq : b210 = b210.take 16 ++ ((b210.drop 16).take 8 ++ b210.drop 24) := by
    conv_lhs => rw [← List.take_append_drop 16 b210, ← List.take_append_drop 8 (b210.drop 16)]
    rw [List.drop_drop]
  have hm2 :
      (ptsTo (spF + 0x220#64) .full ((b210.drop 16).take 8) ∗
       ptsTo (spF + 0x228#64) .full (b210.drop 24)) =
        ptsTo (spF + 0x220#64) .full ((b210.drop 16).take 8 ++ b210.drop 24) :=
    ptsTo_merge_off spF 0x220 0x228 ((b210.drop 16).take 8) (b210.drop 24)
      (by simp [hb]) (by simp [hb])
  have hm1 :
      (ptsTo (spF + 0x210#64) .full (b210.take 16) ∗
       ptsTo (spF + 0x220#64) .full ((b210.drop 16).take 8 ++ b210.drop 24)) =
        ptsTo (spF + 0x210#64) .full (b210.take 16 ++ ((b210.drop 16).take 8 ++ b210.drop 24)) :=
    ptsTo_merge_off spF 0x210 0x220 (b210.take 16) ((b210.drop 16).take 8 ++ b210.drop 24)
      (by simp [hb]) (by simp [hb])
  rw [hm2, hm1, ← hb_eq]

theorem merge_b210_24 (spF : BitVec 64) (w0 w1 w2 : BitVec 64)
    {tail352 : List (BitVec 8)} (ht : tail352.length = 352) :
    (ptsTo (spF + 0x210#64) .full (leBytes128 (w1 ++ w0)) ∗
     (ptsTo (spF + 0x220#64) .full (leBytes64 w2) ∗
      ptsTo (spF + 0x228#64) .full tail352)) =
    ptsTo (spF + 0x210#64) .full
      ((leBytes64 w0 ++ leBytes64 w1) ++ (leBytes64 w2 ++ tail352)) := by
  rw [leBytes128_append64_simp]
  have hm2 := ptsTo_merge_off spF 0x220 0x228 (leBytes64 w2) tail352
    (by simp only [leBytes64_length]) (by simp only [leBytes64_length, ht]; omega)
  have hm1 := ptsTo_merge_off spF 0x210 0x220 (leBytes64 w0 ++ leBytes64 w1)
    (leBytes64 w2 ++ tail352)
    (by simp only [List.length_append, leBytes64_length])
    (by simp only [List.length_append, leBytes64_length, ht]; omega)
  rw [hm2, hm1]

set_option maxHeartbeats 400000 in
theorem ct1Ack_epoch_gt {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed : Nat) (outPtr epMsg : BitVec 64)
    (s : Ct1AckTy F) (physAvail slotsAvail : Nat) (rest postOut : SepProp)
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat) (hstk : 0x10a0 ≤ stackNeed)
    (hsn_dealloc : deps.deallocSN ≤ stackNeed - 0x10a0)
    (hsn_drop : deps.dropSortedSet16SN ≤ stackNeed - 0x10a0)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx19 : r.x19 = outPtr) (hx2 : r.x2 = epMsg)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hv248 : pl.veneerAt statesRecvAtom.id 0x248 = none)
    (hv25c : pl.veneerAt statesRecvAtom.id 0x25c = none)
    (hv270 : pl.veneerAt statesRecvAtom.id 0x270 = none)
    (hv284 : pl.veneerAt statesRecvAtom.id 0x284 = none)
    (hv298 : pl.veneerAt statesRecvAtom.id 0x298 = none)
    (hv2a4 : pl.veneerAt statesRecvAtom.id 0x2a4 = none)
    (hpost : ∀ pa' : Nat, physAvail ≤ pa' →
      (StatesRecvResultOwn (F := F) m.Block outPtr .full
        (.error (.err (.epochOutOfRange epMsg))) ∗
       m.Heap pa' slotsAvail ∗ rest) ⊢ postOut) :
    let spF := rb.sp - 0x10a0#64
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x0224#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
       ptsToUninit spF 0x3a0 ∗
       Ct1SentVecs78 m.Block (spF + 0x3a0#64) s.uc ∗
       ptsToUninit (spF + 0x418#64) 8 ∗
       PolyDecoderOwn m.Block (spF + 0x420#64) .full s.receiving_ek ∗
       ptsToUninit (spF + 0x5b0#64) 0xa50 ∗
       FrameSavedOwn rb stackNeed ∗ m.Heap physAvail slotsAvail ∗ rest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ postOut) := by
  intro spF
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp16 hsp_bnd
  have hr_eq : r = { r with sp := spF, x19 := outPtr, x2 := epMsg } := by
    cases r; dsimp [spF] at hrsp hx19 hx2 ⊢; simp [hrsp, hx19, hx2]
  have hfs : FrameSavedOwn rb stackNeed = (SavedRegsOwn rb ∗ StackBelow spF (stackNeed - 0x10a0)) := rfl
  rw [hr_eq, hfs]
  unfold Ct1SentVecs78 AuthenticatorOwn
  refine reaches_pure_focus (φ := (spF + 0x3a0#64).toNat + 48 ≤ 2 ^ 64) (fun _ => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_bupd_focus (spqrByteVecOwn_to_dropVecSlot m.Block (spF + 0x3a0#64) s.uc.auth.rootKey)
    ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_open_exists (fun cap1 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_open_exists (fun ptr1 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_bupd_focus (spqrByteVecOwn_to_dropVecSlot m.Block (spF + 0x3b8#64) s.uc.auth.macKey)
    ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_open_exists (fun cap2 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_open_exists (fun ptr2 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_bupd_focus (spqrByteVecOwn_to_dropVecSlot m.Block (spF + 0x3d0#64) s.uc.hdr)
    ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_open_exists (fun cap3 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_open_exists (fun ptr3 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_bupd_focus (spqrByteVecOwn_to_dropVecSlot m.Block (spF + 0x3e8#64) s.uc.es)
    ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_open_exists (fun cap4 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_open_exists (fun ptr4 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_bupd_focus (spqrByteVecOwn_to_dropVecSlot m.Block (spF + 0x400#64) s.uc.ct1)
    ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_open_exists (fun cap5 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_open_exists (fun ptr5 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_bupd_focus (polyDecoderOwn_drop_prep m.Block (spF + 0x420#64) s.receiving_ek)
    ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_pure_focus (φ := s.receiving_ek.pts.length = 16 ∧ (spF + 0x420#64).toNat + 0x190 ≤ 2 ^ 64)
    (fun ⟨hpts16, hbnd_dec⟩ => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_prep_epochOutOfRange_out outPtr (fun pad7 pad8 tail928 hp7 hp8 ht928 => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_subAtom_focus statesRecvAtom subCt1AckEntry 0x01e8 0x3c hcode rfl subCt1AckEntry_ok
    (fun hsub liftSym liftAtom => ?_)
  have hv60 : (shiftAtomPl pl statesRecvAtom.id subCt1AckEntry.id 0x01e8).veneerAt
      subCt1AckEntry.id 0x60 = none := shiftAtomPl_veneer_none rfl hv248
  have hv74 : (shiftAtomPl pl statesRecvAtom.id subCt1AckEntry.id 0x01e8).veneerAt
      subCt1AckEntry.id 0x74 = none := shiftAtomPl_veneer_none rfl hv25c
  have hv88 : (shiftAtomPl pl statesRecvAtom.id subCt1AckEntry.id 0x01e8).veneerAt
      subCt1AckEntry.id 0x88 = none := shiftAtomPl_veneer_none rfl hv270
  have hv9c : (shiftAtomPl pl statesRecvAtom.id subCt1AckEntry.id 0x01e8).veneerAt
      subCt1AckEntry.id 0x9c = none := shiftAtomPl_veneer_none rfl hv284
  have hvb0 : (shiftAtomPl pl statesRecvAtom.id subCt1AckEntry.id 0x01e8).veneerAt
      subCt1AckEntry.id 0xb0 = none := shiftAtomPl_veneer_none rfl hv298
  have hvbc : (shiftAtomPl pl statesRecvAtom.id subCt1AckEntry.id 0x01e8).veneerAt
      subCt1AckEntry.id 0xbc = none := shiftAtomPl_veneer_none rfl hv2a4
  sym_steps 6
  have h4_eq : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)) = 4#8 := rfl
  rw [h4_eq]
  let fSlots : SepProp :=
    ptsToU64 (spF + 0x3a0#64) .full cap1 ∗ ptsToU64 (spF + 0x3a8#64) .full ptr1 ∗
    ptsToU64 (spF + 0x3b8#64) .full cap2 ∗ ptsToU64 (spF + 0x3c0#64) .full ptr2 ∗
    ptsToU64 (spF + 0x3d0#64) .full cap3 ∗ ptsToU64 (spF + 0x3d8#64) .full ptr3 ∗
    ptsToU64 (spF + 0x3e8#64) .full cap4 ∗ ptsToU64 (spF + 0x3f0#64) .full ptr4 ∗
    ptsToU64 (spF + 0x400#64) .full cap5 ∗ ptsToU64 (spF + 0x408#64) .full ptr5
  let fTail : SepProp :=
    ptsToUninit (spF + 0x3b0#64) 8 ∗ ptsToUninit (spF + 0x3c8#64) 8 ∗
    ptsToUninit (spF + 0x3e0#64) 8 ∗ ptsToUninit (spF + 0x3f8#64) 8 ∗
    ptsToUninit (spF + 0x410#64) 8 ∗ ptsToUninit (spF + 0x418#64) 8 ∗
    SortedSetSliceOwn m.Block (spF + 0x420#64) .full s.receiving_ek.pts ∗
    ptsToUninit (spF + 0x5a0#64) 16 ∗ ptsToUninit (spF + 0x5b0#64) 0xa50 ∗
    ptsToUninit spF 0x3a0 ∗ SavedRegsOwn rb ∗
    ptsTo outPtr .full (leBytes64 0xffffffffffffffff#64) ∗ ptsTo (outPtr + 8#64) .full [4#8] ∗
    ptsTo (outPtr + 9#64) .full pad7 ∗ ptsTo (outPtr + 0x10#64) .full (leBytes64 epMsg) ∗
    ptsTo (outPtr + 0x18#64) .full pad8 ∗ ptsTo (outPtr + 0x20#64) .full tail928 ∗ rest
  suffices hj1 : ∀ {P : SepProp} {r1 : MachineRegs},
      (P ⊢ (CodeAtomLoaded subCt1AckEntry (shiftAtomPl pl statesRecvAtom.id subCt1AckEntry.id 0x01e8) ∗ ctx) ∗
           regsOwn r1 ∗ StackBelow spF (stackNeed - 0x10a0) ∗ fSlots ∗
           DropVecSlot m.Block cap2 ptr2 ∗ DropVecSlot m.Block cap3 ptr3 ∗
           DropVecSlot m.Block cap4 ptr4 ∗ DropVecSlot m.Block cap5 ptr5 ∗
           m.Heap physAvail slotsAvail ∗ fTail) →
      r1.sp = spF →
      Reaches onExit ((shiftAtomPl pl statesRecvAtom.id subCt1AckEntry.id 0x01e8).atomAddr
          subCt1AckEntry.id + 0x64#64) P
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ postOut) by
    by_cases hc1 : cap1 = 0#64
    · have h := @hj1; dsimp only [fSlots] at h; rw [hc1] at h ⊢
      have hd : DropVecSlot m.Block 0#64 ptr1 = Carbon.emp := rfl; rw [hd]
      sym_steps 1
      exact h (by dsimp only [fTail]; sep_frame; try sep_cancel) rfl
    · simp only [DropVecSlot, hc1, ↓reduceIte]
      refine reaches_pure_focus (φ := ptr1 ≠ 0#64) (fun hp1 => ?_)
        (hperm := by sep_frame; try exact Entails.rfl)
      refine Reaches.mono_pre
        (show _ ⊢ (CodeAtomLoaded subCt1AckEntry (shiftAtomPl pl statesRecvAtom.id subCt1AckEntry.id 0x01e8) ∗ ctx) ∗ _
          by sep_frame; try exact Entails.rfl) ?_
      have hbeq : (cap1 == 0#64) = false := beq_false_of_ne hc1
      sym_steps 3
      sym_call (liftSym (deps.dealloc_no_refund_ok ptr1 cap1.toNat physAvail slotsAvail))
      exact hj1 (by dsimp only [fSlots, fTail, DropVecSlot]; sep_frame; try sep_cancel) rfl
  intro P1 r1 hp1 hr1; refine Reaches.mono_pre hp1 ?_
  have hr1_eq : r1 = { r1 with sp := spF } := by cases r1; dsimp at hr1 ⊢; simp [hr1]
  rw [hr1_eq]; dsimp only [fSlots]; sym_steps 1
  suffices hj2 : ∀ {P : SepProp} {r2 : MachineRegs},
      (P ⊢ (CodeAtomLoaded subCt1AckEntry (shiftAtomPl pl statesRecvAtom.id subCt1AckEntry.id 0x01e8) ∗ ctx) ∗
           regsOwn r2 ∗ StackBelow spF (stackNeed - 0x10a0) ∗ fSlots ∗
           DropVecSlot m.Block cap3 ptr3 ∗ DropVecSlot m.Block cap4 ptr4 ∗
           DropVecSlot m.Block cap5 ptr5 ∗ m.Heap physAvail slotsAvail ∗ fTail) →
      r2.sp = spF →
      Reaches onExit ((shiftAtomPl pl statesRecvAtom.id subCt1AckEntry.id 0x01e8).atomAddr
          subCt1AckEntry.id + 0x78#64) P
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ postOut) by
    by_cases hc2 : cap2 = 0#64
    · have h := @hj2; dsimp only [fSlots] at h; rw [hc2] at h ⊢
      have hd : DropVecSlot m.Block 0#64 ptr2 = Carbon.emp := rfl; rw [hd]
      sym_steps 1
      exact h (by sep_frame; try sep_cancel) rfl
    · simp only [DropVecSlot, hc2, ↓reduceIte]
      refine reaches_pure_focus (φ := ptr2 ≠ 0#64) (fun _ => ?_)
        (hperm := by sep_frame; try exact Entails.rfl)
      refine Reaches.mono_pre
        (show _ ⊢ (CodeAtomLoaded subCt1AckEntry (shiftAtomPl pl statesRecvAtom.id subCt1AckEntry.id 0x01e8) ∗ ctx) ∗ _
          by sep_frame; try exact Entails.rfl) ?_
      have hbeq : (cap2 == 0#64) = false := beq_false_of_ne hc2
      sym_steps 3
      sym_call (liftSym (deps.dealloc_no_refund_ok ptr2 cap2.toNat physAvail slotsAvail))
      exact hj2 (by dsimp only [fSlots, DropVecSlot]; sep_frame; try sep_cancel) rfl
  intro P2 r2 hp2 hr2; refine Reaches.mono_pre hp2 ?_
  have hr2_eq : r2 = { r2 with sp := spF } := by cases r2; dsimp at hr2 ⊢; simp [hr2]
  rw [hr2_eq]; dsimp only [fSlots]; sym_steps 1
  suffices hj3 : ∀ {P : SepProp} {r3 : MachineRegs},
      (P ⊢ (CodeAtomLoaded subCt1AckEntry (shiftAtomPl pl statesRecvAtom.id subCt1AckEntry.id 0x01e8) ∗ ctx) ∗
           regsOwn r3 ∗ StackBelow spF (stackNeed - 0x10a0) ∗ fSlots ∗
           DropVecSlot m.Block cap4 ptr4 ∗ DropVecSlot m.Block cap5 ptr5 ∗
           m.Heap physAvail slotsAvail ∗ fTail) →
      r3.sp = spF →
      Reaches onExit ((shiftAtomPl pl statesRecvAtom.id subCt1AckEntry.id 0x01e8).atomAddr
          subCt1AckEntry.id + 0x8c#64) P
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ postOut) by
    by_cases hc3 : cap3 = 0#64
    · have h := @hj3; dsimp only [fSlots] at h; rw [hc3] at h ⊢
      have hd : DropVecSlot m.Block 0#64 ptr3 = Carbon.emp := rfl; rw [hd]
      sym_steps 1
      exact h (by sep_frame; try sep_cancel) rfl
    · simp only [DropVecSlot, hc3, ↓reduceIte]
      refine reaches_pure_focus (φ := ptr3 ≠ 0#64) (fun _ => ?_)
        (hperm := by sep_frame; try exact Entails.rfl)
      refine Reaches.mono_pre
        (show _ ⊢ (CodeAtomLoaded subCt1AckEntry (shiftAtomPl pl statesRecvAtom.id subCt1AckEntry.id 0x01e8) ∗ ctx) ∗ _
          by sep_frame; try exact Entails.rfl) ?_
      have hbeq : (cap3 == 0#64) = false := beq_false_of_ne hc3
      sym_steps 3
      sym_call (liftSym (deps.dealloc_no_refund_ok ptr3 cap3.toNat physAvail slotsAvail))
      exact hj3 (by dsimp only [fSlots, DropVecSlot]; sep_frame; try sep_cancel) rfl
  intro P3 r3 hp3 hr3; refine Reaches.mono_pre hp3 ?_
  have hr3_eq : r3 = { r3 with sp := spF } := by cases r3; dsimp at hr3 ⊢; simp [hr3]
  rw [hr3_eq]; dsimp only [fSlots]; sym_steps 1
  suffices hj4 : ∀ {P : SepProp} {r4 : MachineRegs},
      (P ⊢ (CodeAtomLoaded subCt1AckEntry (shiftAtomPl pl statesRecvAtom.id subCt1AckEntry.id 0x01e8) ∗ ctx) ∗
           regsOwn r4 ∗ StackBelow spF (stackNeed - 0x10a0) ∗ fSlots ∗
           DropVecSlot m.Block cap5 ptr5 ∗ m.Heap physAvail slotsAvail ∗ fTail) →
      r4.sp = spF →
      Reaches onExit ((shiftAtomPl pl statesRecvAtom.id subCt1AckEntry.id 0x01e8).atomAddr
          subCt1AckEntry.id + 0xa0#64) P
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ postOut) by
    by_cases hc4 : cap4 = 0#64
    · have h := @hj4; dsimp only [fSlots] at h; rw [hc4] at h ⊢
      have hd : DropVecSlot m.Block 0#64 ptr4 = Carbon.emp := rfl; rw [hd]
      sym_steps 1
      exact h (by sep_frame; try sep_cancel) rfl
    · simp only [DropVecSlot, hc4, ↓reduceIte]
      refine reaches_pure_focus (φ := ptr4 ≠ 0#64) (fun _ => ?_)
        (hperm := by sep_frame; try exact Entails.rfl)
      refine Reaches.mono_pre
        (show _ ⊢ (CodeAtomLoaded subCt1AckEntry (shiftAtomPl pl statesRecvAtom.id subCt1AckEntry.id 0x01e8) ∗ ctx) ∗ _
          by sep_frame; try exact Entails.rfl) ?_
      have hbeq : (cap4 == 0#64) = false := beq_false_of_ne hc4
      sym_steps 3
      sym_call (liftSym (deps.dealloc_no_refund_ok ptr4 cap4.toNat physAvail slotsAvail))
      exact hj4 (by dsimp only [fSlots, DropVecSlot]; sep_frame; try sep_cancel) rfl
  intro P4 r4 hp4 hr4; refine Reaches.mono_pre hp4 ?_
  have hr4_eq : r4 = { r4 with sp := spF } := by cases r4; dsimp at hr4 ⊢; simp [hr4]
  rw [hr4_eq]; dsimp only [fSlots]; sym_steps 1
  suffices hj5 : ∀ {P : SepProp} {r5 : MachineRegs},
      (P ⊢ (CodeAtomLoaded subCt1AckEntry (shiftAtomPl pl statesRecvAtom.id subCt1AckEntry.id 0x01e8) ∗ ctx) ∗
           regsOwn r5 ∗ StackBelow spF (stackNeed - 0x10a0) ∗ fSlots ∗
           m.Heap physAvail slotsAvail ∗ fTail) →
      r5.sp = spF →
      Reaches onExit ((shiftAtomPl pl statesRecvAtom.id subCt1AckEntry.id 0x01e8).atomAddr
          subCt1AckEntry.id + 0xb4#64) P
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ postOut) by
    by_cases hc5 : cap5 = 0#64
    · have h := @hj5; dsimp only [fSlots] at h; rw [hc5] at h ⊢
      have hd : DropVecSlot m.Block 0#64 ptr5 = Carbon.emp := rfl; rw [hd]
      sym_steps 1
      exact h (by sep_frame; try sep_cancel) rfl
    · simp only [DropVecSlot, hc5, ↓reduceIte]
      refine reaches_pure_focus (φ := ptr5 ≠ 0#64) (fun _ => ?_)
        (hperm := by sep_frame; try exact Entails.rfl)
      refine Reaches.mono_pre
        (show _ ⊢ (CodeAtomLoaded subCt1AckEntry (shiftAtomPl pl statesRecvAtom.id subCt1AckEntry.id 0x01e8) ∗ ctx) ∗ _
          by sep_frame; try exact Entails.rfl) ?_
      have hbeq : (cap5 == 0#64) = false := beq_false_of_ne hc5
      sym_steps 3
      sym_call (liftSym (deps.dealloc_no_refund_ok ptr5 cap5.toNat physAvail slotsAvail))
      exact hj5 (by dsimp only [fSlots]; sep_frame; try sep_cancel) rfl
  intro P5 r5 hp5 hr5; refine Reaches.mono_pre hp5 ?_
  have hr5_eq : r5 = { r5 with sp := spF } := by cases r5; dsimp at hr5 ⊢; simp [hr5]
  rw [hr5_eq]; dsimp only [fSlots, fTail]
  sym_steps 2
  have hdec_bnd180 : (spF + 0x420#64).toNat + 0x180 ≤ 2 ^ 64 := by omega
  sym_call (liftAtom (deps.drop_sorted_set16_ok (spF + 0x420#64) s.receiving_ek.pts
    physAvail slotsAvail hpts16) (by decide))
  sym_steps 1
  rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; simp only [← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_open_exists (fun pa' => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_pure_focus (φ := physAvail ≤ pa') (fun hpa' => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  have hu1 := bupd_uninit_join_off (o1 := 0x3a0) (o2 := 0x3a8) (n1 := 8) (n2 := 16) (n := 24) spF
    (bupd_uninit_u64 (spF + 0x3a0#64) cap1)
    (bupd_uninit_join_off (o1 := 0x3a8) (o2 := 0x3b0) (n1 := 8) (n2 := 8) (n := 16) spF
      (bupd_uninit_u64 (spF + 0x3a8#64) ptr1) (bupd_intro (ptsToUninit (spF + 0x3b0#64) 8)))
  have hu2 := bupd_uninit_join_off (o1 := 0x3b8) (o2 := 0x3c0) (n1 := 8) (n2 := 16) (n := 24) spF
    (bupd_uninit_u64 (spF + 0x3b8#64) cap2)
    (bupd_uninit_join_off (o1 := 0x3c0) (o2 := 0x3c8) (n1 := 8) (n2 := 8) (n := 16) spF
      (bupd_uninit_u64 (spF + 0x3c0#64) ptr2) (bupd_intro (ptsToUninit (spF + 0x3c8#64) 8)))
  have hu3 := bupd_uninit_join_off (o1 := 0x3d0) (o2 := 0x3d8) (n1 := 8) (n2 := 16) (n := 24) spF
    (bupd_uninit_u64 (spF + 0x3d0#64) cap3)
    (bupd_uninit_join_off (o1 := 0x3d8) (o2 := 0x3e0) (n1 := 8) (n2 := 8) (n := 16) spF
      (bupd_uninit_u64 (spF + 0x3d8#64) ptr3) (bupd_intro (ptsToUninit (spF + 0x3e0#64) 8)))
  have hu4 := bupd_uninit_join_off (o1 := 0x3e8) (o2 := 0x3f0) (n1 := 8) (n2 := 16) (n := 24) spF
    (bupd_uninit_u64 (spF + 0x3e8#64) cap4)
    (bupd_uninit_join_off (o1 := 0x3f0) (o2 := 0x3f8) (n1 := 8) (n2 := 8) (n := 16) spF
      (bupd_uninit_u64 (spF + 0x3f0#64) ptr4) (bupd_intro (ptsToUninit (spF + 0x3f8#64) 8)))
  have hu5 := bupd_uninit_join_off (o1 := 0x400) (o2 := 0x408) (n1 := 8) (n2 := 16) (n := 24) spF
    (bupd_uninit_u64 (spF + 0x400#64) cap5)
    (bupd_uninit_join_off (o1 := 0x408) (o2 := 0x410) (n1 := 8) (n2 := 8) (n := 16) spF
      (bupd_uninit_u64 (spF + 0x408#64) ptr5) (bupd_intro (ptsToUninit (spF + 0x410#64) 8)))
  have hu_dec := bupd_uninit_join_off (o1 := 0x420) (o2 := 0x5a0) (n1 := 0x180) (n2 := 0xa60)
    (n := 0xbe0) spF (bupd_intro (ptsToUninit (spF + 0x420#64) 0x180))
    (bupd_uninit_join_off (o1 := 0x5a0) (o2 := 0x5b0) (n1 := 16) (n2 := 0xa50) (n := 0xa60) spF
      (bupd_intro (ptsToUninit (spF + 0x5a0#64) 16))
      (bupd_intro (ptsToUninit (spF + 0x5b0#64) 0xa50)))
  have hu_3a0 := bupd_uninit_join_off (o1 := 0x3a0) (o2 := 0x3b8) (n1 := 24) (n2 := 0xc48) (n := 0xc60) spF hu1
    (bupd_uninit_join_off (o1 := 0x3b8) (o2 := 0x3d0) (n1 := 24) (n2 := 0xc30) (n := 0xc48) spF hu2
      (bupd_uninit_join_off (o1 := 0x3d0) (o2 := 0x3e8) (n1 := 24) (n2 := 0xc18) (n := 0xc30) spF hu3
        (bupd_uninit_join_off (o1 := 0x3e8) (o2 := 0x400) (n1 := 24) (n2 := 0xc00) (n := 0xc18) spF hu4
          (bupd_uninit_join_off (o1 := 0x400) (o2 := 0x418) (n1 := 24) (n2 := 0xbe8) (n := 0xc00) spF hu5
            (bupd_uninit_join_off (o1 := 0x418) (o2 := 0x420) (n1 := 8) (n2 := 0xbe0) (n := 0xbe8) spF
              (bupd_intro (ptsToUninit (spF + 0x418#64) 8)) hu_dec)))))
  have hu_all := bupd_uninit_join_zero (n1 := 0x3a0) (n2 := 0xc60) (n := 0x1000) spF
    (bupd_intro (ptsToUninit spF 0x3a0)) hu_3a0
  refine reaches_bupd_focus hu_all ?_ (hperm := by sep_frame; try exact Entails.rfl)
  have hout_pack := pack_epochOutOfRange_result (F := F) m.Block outPtr epMsg pad7 pad8 tail928
    hout_bnd hp7 hp8 ht928
  dsimp only [ptsToU64, ptsToU8, vecNoneNicheWord] at hout_pack
  have hpost' := hpost pa' hpa'
  exact states_recv_apply_ret rb stackNeed hsp16 hsp_bnd hstk hcode
    (by
      dsimp only [FrameSavedOwn]
      refine Entails.trans ?_
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl hpost'))))
      refine Entails.trans ?_
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono hout_pack Entails.rfl)))))
      sep_frame; try sep_cancel) rfl

set_option maxHeartbeats 400000 in
theorem ct1Ack_self_0ea0 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed : Nat) (outPtr selfPtr : BitVec 64)
    (s : Ct1AckTy F) (fullBs tailSelf : List (BitVec 8)) (Hrec rest postOut : SepProp)
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat) (hstk : 0x10a0 ≤ stackNeed)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx19 : r.x19 = outPtr) (hx20 : r.x20 = selfPtr)
    (hx25 : r.x25 = (rb.sp - 0x10a0#64) + 0x3a0#64) (hx9 : r.x9 = word64OfBytesLE fullBs 120)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hfull : fullBs.length = 528) (htself : tailSelf.length = 392)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none)
    (hrec : ∀ dst : BitVec 64, dst.toNat + 528 ≤ 2 ^ 64 →
      (ptsTo dst .full fullBs ∗ Hrec) ⊢
        UnchunkedCt1SentOwn m.Block dst .full s.uc ∗
        PolyDecoderOwn m.Block (dst + 0x80#64) .full s.receiving_ek)
    (hpost : (StatesRecvResultOwn (F := F) m.Block outPtr .full
        (.ok { key := none, state := .ct1Acknowledged s }) ∗
        ptsToUninit selfPtr 0x3a0 ∗ rest) ⊢ postOut) :
    let spF := rb.sp - 0x10a0#64
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x0ea0#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
       EpilogueStageOwn spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
       ptsToUninit spF 0x1b0 ∗
       ptsTo (spF + 0x3a0#64) .full fullBs ∗ ptsToUninit (spF + 0x5b0#64) 0xa50 ∗
       ptsToU64 selfPtr .full 11#64 ∗ ptsTo (selfPtr + 8#64) .full fullBs ∗
       ptsTo (selfPtr + 0x218#64) .full tailSelf ∗
       FrameSavedOwn rb stackNeed ∗ Hrec ∗ rest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ postOut) := by
  intro spF
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp16 hsp_bnd
  have hr_eq : r =
      { r with
        sp := spF, x19 := outPtr, x20 := selfPtr,
        x25 := spF + 0x3a0#64, x9 := word64OfBytesLE fullBs 120 } := by
    cases r; dsimp [spF] at hrsp hx19 hx20 hx25 hx9 ⊢; simp [hrsp, hx19, hx20, hx25, hx9]
  have ht16 : (b210.take 16).length = 16 := by simp [hb210]
  have ht8 : ((b210.drop 16).take 8).length = 8 := by simp [hb210]
  have ht352 : (b210.drop 24).length = 352 := by simp [hb210]
  rw [hr_eq,
      ptsTo_eq_wordsOwn_zero (spF + 0x3a0#64) 66 (by decide) hfull,
      ptsTo_eq_wordsOwn_zero (selfPtr + 8#64) 66 (by decide) hfull]
  dsimp only [WordsOwn, EpilogueStageOwn, Nat.reduceAdd]
  rw [split_b210_24 spF hb210]
  simp only [BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_with_subAtom statesRecvAtom subCt1AckMid 0x0cbc 0x1e4 hcode rfl subCt1AckMid_ok
    fun hsub _ _ => ?_
  sym_steps 10; try simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, BitVec.or_self, BitVec.zero_or, BitVec.or_zero]
  sym_steps 10; try simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, BitVec.or_self, BitVec.zero_or, BitVec.or_zero]
  sym_steps 10; try simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, BitVec.or_self, BitVec.zero_or, BitVec.or_zero]
  sym_steps 10; try simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, BitVec.or_self, BitVec.zero_or, BitVec.or_zero]
  sym_steps 10; try simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, BitVec.or_self, BitVec.zero_or, BitVec.or_zero]
  rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; simp only [← BitVec.ofNat_add, Nat.reduceAdd]
  have hrecl_3a0 := bupd_uninit_join_off (o1 := 0x3a0) (o2 := 0x5b0) (n1 := 528) (n2 := 0xa50)
    (n := 0xc60) spF (wordsOwn_bupd_uninit_zero (spF + 0x3a0#64) 66 (by decide) hfull)
    (bupd_intro (ptsToUninit (spF + 0x5b0#64) 0xa50))
  have hrecl_self := bupd_uninit_join_zero (n1 := 8) (n2 := 920) (n := 0x3a0) selfPtr
    (bupd_uninit_u64 selfPtr 11#64)
    (bupd_uninit_join_off (o1 := 8) (o2 := 0x218) (n1 := 528) (n2 := 392) (n := 920) selfPtr
      (wordsOwn_bupd_uninit_zero (selfPtr + 8#64) 66 (by decide) hfull)
      (bupd_uninit_ptsTo (selfPtr + 0x218#64) tailSelf htself))
  refine reaches_bupd_focus hrecl_3a0 ?_ (hperm := by
    dsimp only [WordsOwn, Nat.reduceAdd]
    simp only [BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sep_frame; try exact Entails.rfl)
  refine reaches_bupd_focus hrecl_self ?_ (hperm := by
    dsimp only [WordsOwn, Nat.reduceAdd]
    simp only [BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sep_frame; try exact Entails.rfl)
  have hm210 := merge_b210_24 spF (word64OfBytesLE fullBs 504) (word64OfBytesLE fullBs 512)
    (word64OfBytesLE fullBs 520) ht352
  have hb210' :
      ((leBytes64 (word64OfBytesLE fullBs 504) ++ leBytes64 (word64OfBytesLE fullBs 512)) ++
       (leBytes64 (word64OfBytesLE fullBs 520) ++ b210.drop 24)).length = 376 := by
    simp only [List.length_append, leBytes64_length, ht352]
  have hb390' :
      (leBytes64 (word64OfBytesLE fullBs 480) ++ leBytes64 (word64OfBytesLE fullBs 488)).length = 16 := by
    simp only [List.length_append, leBytes64_length]
  refine Reaches.mono_pre
    (show _ ⊢ _ by
      dsimp only [EpilogueStageOwn]
      sep_rw [Entails.of_eq hm210]
      rw [leBytes128_append64_simp]
      sep_cancel)
    (states_recv_ok_epilogue (rest := Hrec ∗ ptsToUninit selfPtr 0x3a0 ∗ rest) deps rb _ stackNeed outPtr
      (word64OfBytesLE fullBs 456) (word64OfBytesLE fullBs 72)
      (word64OfBytesLE fullBs 448) (word64OfBytesLE fullBs 8)
      b1d0 b1e0 w200
      ((leBytes64 (word64OfBytesLE fullBs 504) ++ leBytes64 (word64OfBytesLE fullBs 512)) ++
       (leBytes64 (word64OfBytesLE fullBs 520) ++ b210.drop 24))
      (leBytes64 (word64OfBytesLE fullBs 480) ++ leBytes64 (word64OfBytesLE fullBs 488))
      hsp16 hsp_bnd hstk rfl rfl rfl hout_al hout_bnd hb1d0 hb1e0 hb210' hb390' hcode hven2d5c ?_)
  refine Entails.trans ?_ (bupd_intro postOut)
  refine Entails.trans ?_ hpost
  refine pack_ct1Ack_state_none m.Block outPtr _ s _ fullBs b1d0 Hrec
    (ptsToUninit selfPtr 0x3a0 ∗ rest)
    hout_bnd (epilogueStateBytes_length _ _ _ _ _ _ _ _ _ hb1e0 hb210' hb390') hfull hb1d0 ?_ hrec
  exact epilogue_take_528 _ fullBs 11#64
    (word64OfBytesLE fullBs 456) (word64OfBytesLE fullBs 72)
    (word64OfBytesLE fullBs 448) (word64OfBytesLE fullBs 8)
    b1e0 w200 (b210.drop 24)
    (leBytes64 (word64OfBytesLE fullBs 480) ++ leBytes64 (word64OfBytesLE fullBs 488))
    hfull
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAckBlocks
