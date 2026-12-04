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
# SPQR v1.6.0 `States::recv` `ct2Sampled` Sub-Atoms & Next-Epoch Block (`StatesRecvArmSimpleCt2Sub`)

Sub-atoms, byte-slice helpers, and the `0x08a0..0x0960 -> 0x0ad0 -> 0x2ccc` `recv_next_epoch`
transition block theorem for the `ct2Sampled` arm of `States::recv` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleCt2Sub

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
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Message States spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord extMaxLogLevelFilterSym AuthenticatorOwn PolyEncoderOwn MessageOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound relocatable_authenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedKeysUnsampledOwn UnchunkedCt2SentOwn ChunkedCt2SampledOwn StatesOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (statesRecvAtom)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  ct2SampledRecvNextEpochAtom dropGlueChunkedCt2SampledAtom SpqrRecvPlacement LogFilterOff
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  SpqrChunkedRecvContracts ct2SampledRecvNextEpochSpec_frameX16 ct2SampledRecvNextEpochSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed leBytes128_length leBytes128_word128_exact
  bs_split bs_words4 ptsTo_merge_off
  reaches_open_exists reaches_pure_focus reaches_reloc_focus reaches_split_uninit_focus
  bupd_uninit_ptsTo bupd_uninit_u64 bupd_uninit_join_zero bupd_uninit_join_off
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
  ven_statesRecv reaches_subAtom_focus merge_epilogue_upper_uninit spF_bounds
  messageOwn_eq pack_recvPostOut_ok_none
  Words448 Words448OwnOff Words448UninitOff Words448LdpQOwnOff
  words448OwnOff_eq words448OwnOff_reclaim words448UninitOff_eq words448LdpQOwnOff_eq
)

attribute [local simp]
  ct2SampledRecvNextEpochSpec_frameX16 ct2SampledRecvNextEpochSpec_frameX30

/-! ## 1. Sub-Atoms (`0x06f8..0x07a0`, `0x08a0..0x0964`, `0x0ad0..0x0ae4`, `0x1ce0..0x1d28`) -/

@[expose] def ct2SampledEntrySubAtom : CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0x6f8 }, align := 4
    bytes := [
      0x2f#8, 0x8c#8, 0x40#8, 0xf8#8, 0x29#8, 0xe0#8, 0x40#8, 0xf9#8, 0xf8#8, 0x02#8, 0x40#8, 0xf9#8, 0x28#8, 0xb8#8, 0x40#8, 0xa9#8,
      0x2d#8, 0x38#8, 0x44#8, 0xad#8, 0x31#8, 0x0c#8, 0x40#8, 0xf9#8, 0x1f#8, 0x03#8, 0x09#8, 0xeb#8, 0x29#8, 0x08#8, 0xc0#8, 0x3d#8,
      0x30#8, 0x18#8, 0x40#8, 0xf9#8, 0xe9#8, 0x23#8, 0x1c#8, 0xa9#8, 0xe8#8, 0x97#8, 0x9f#8, 0x1a#8, 0x2a#8, 0x80#8, 0xc3#8, 0x3c#8,
      0x08#8, 0x21#8, 0x9f#8, 0x5a#8, 0x29#8, 0x24#8, 0x40#8, 0xf9#8, 0x2b#8, 0x14#8, 0xc0#8, 0x3d#8, 0x08#8, 0x1d#8, 0x00#8, 0x12#8,
      0x32#8, 0x30#8, 0x40#8, 0xf9#8, 0x2c#8, 0x80#8, 0xc6#8, 0x3c#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0x3a#8, 0x3c#8, 0x40#8, 0xf9#8,
      0xe9#8, 0xdf#8, 0x00#8, 0xf9#8, 0x2f#8, 0x20#8, 0x45#8, 0xad#8, 0x34#8, 0x54#8, 0x46#8, 0xad#8, 0x36#8, 0x5c#8, 0x47#8, 0xad#8,
      0x9a#8, 0x43#8, 0x40#8, 0xad#8, 0x9b#8, 0x47#8, 0x41#8, 0xad#8, 0x9c#8, 0x4b#8, 0x42#8, 0xad#8, 0x9d#8, 0x4f#8, 0x43#8, 0xad#8,
      0x9e#8, 0x0b#8, 0x44#8, 0xad#8, 0x9f#8, 0x0f#8, 0x45#8, 0xad#8, 0x41#8, 0x1b#8, 0x00#8, 0x54#8, 0xe8#8, 0xe3#8, 0x40#8, 0xf9#8,
      0x1f#8, 0x05#8, 0x00#8, 0xb1#8, 0xc0#8, 0x32#8, 0x01#8, 0x54#8, 0xe8#8, 0xe3#8, 0x40#8, 0xf9#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8,
      0x1f#8, 0x03#8, 0x08#8, 0xeb#8, 0xa1#8, 0xaa#8, 0x00#8, 0x54#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x40#8, 0xf9#8,
      0x1f#8, 0x09#8, 0x00#8, 0xf1#8, 0x29#8, 0x08#8, 0x00#8, 0x54#8
    ]
    relocs := [
      { offset := 0x98, kind := .adrpHi21, target := .sym extMaxLogLevelFilterSym false, addend := 0 },
      { offset := 0x9c, kind := .ldst64Lo12, target := .sym extMaxLogLevelFilterSym false, addend := 0 }
    ] }

set_option maxRecDepth 80000 in
theorem ct2SampledEntrySubAtom_ok :
    checkSubCodeAtom statesRecvAtom ct2SampledEntrySubAtom 0x6f8 = true := by decide

@[expose] def ct2SampledCallSubAtom : CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0x8a0 }, align := 4
    bytes := [
      0xe8#8, 0xe7#8, 0x40#8, 0xf9#8, 0xe0#8, 0x83#8, 0x0e#8, 0x91#8, 0xe1#8, 0x43#8, 0x1c#8, 0x91#8, 0xe2#8, 0x03#8, 0x18#8, 0xaa#8,
      0xef#8, 0x8b#8, 0x03#8, 0xf9#8, 0xe8#8, 0x8f#8, 0x03#8, 0xf9#8, 0xe9#8, 0xa3#8, 0x5b#8, 0xa9#8, 0xee#8, 0x93#8, 0x03#8, 0xf9#8,
      0xe9#8, 0xaf#8, 0x03#8, 0xf9#8, 0xf1#8, 0x97#8, 0x03#8, 0xf9#8, 0xe9#8, 0xcf#8, 0x81#8, 0x3d#8, 0xca#8, 0x82#8, 0x83#8, 0x3c#8,
      0xf0#8, 0xa3#8, 0x03#8, 0xf9#8, 0xeb#8, 0xdb#8, 0x81#8, 0x3d#8, 0xcc#8, 0x82#8, 0x86#8, 0x3c#8, 0xf2#8, 0xbb#8, 0x03#8, 0xf9#8,
      0xfa#8, 0xc7#8, 0x03#8, 0xf9#8, 0xed#8, 0xe7#8, 0x81#8, 0x3d#8, 0xee#8, 0xeb#8, 0x81#8, 0x3d#8, 0xef#8, 0xef#8, 0x81#8, 0x3d#8,
      0xe8#8, 0xf3#8, 0x81#8, 0x3d#8, 0xf4#8, 0xf7#8, 0x81#8, 0x3d#8, 0xf5#8, 0xfb#8, 0x81#8, 0x3d#8, 0xf6#8, 0xff#8, 0x81#8, 0x3d#8,
      0xf7#8, 0x03#8, 0x82#8, 0x3d#8, 0xf0#8, 0x0b#8, 0x82#8, 0x3d#8, 0xfa#8, 0x07#8, 0x82#8, 0x3d#8, 0xf1#8, 0x13#8, 0x82#8, 0x3d#8,
      0xfb#8, 0x0f#8, 0x82#8, 0x3d#8, 0xf2#8, 0x1b#8, 0x82#8, 0x3d#8, 0xfc#8, 0x17#8, 0x82#8, 0x3d#8, 0xf3#8, 0x23#8, 0x82#8, 0x3d#8,
      0xfd#8, 0x1f#8, 0x82#8, 0x3d#8, 0xe2#8, 0x2b#8, 0x82#8, 0x3d#8, 0xfe#8, 0x27#8, 0x82#8, 0x3d#8, 0xe3#8, 0x33#8, 0x82#8, 0x3d#8,
      0xff#8, 0x2f#8, 0x82#8, 0x3d#8, 0xe8#8, 0x6b#8, 0x04#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xd7#8, 0x41#8, 0xf9#8,
      0xef#8, 0xd3#8, 0x41#8, 0xf9#8, 0x16#8, 0x00#8, 0x80#8, 0x92#8, 0xee#8, 0xdb#8, 0x41#8, 0xf9#8, 0xf1#8, 0xdf#8, 0x41#8, 0xf9#8,
      0x55#8, 0x00#8, 0x80#8, 0x52#8, 0xe9#8, 0xf3#8, 0xc0#8, 0x3d#8, 0xf0#8, 0xeb#8, 0x41#8, 0xf9#8, 0xe8#8, 0xe7#8, 0x00#8, 0xf9#8,
      0x5c#8, 0x00#8, 0x00#8, 0x14#8
    ]
    relocs := [
      { offset := 0x98, kind := .call26, target := .atom ct2SampledRecvNextEpochAtom.id 0, addend := 0 }
    ] }

set_option maxRecDepth 80000 in
theorem ct2SampledCallSubAtom_ok :
    checkSubCodeAtom statesRecvAtom ct2SampledCallSubAtom 0x8a0 = true := by decide

@[expose] def ct2JoinSubAtom : CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0xad0 }, align := 4
    bytes := [
      0x6c#8, 0x22#8, 0x04#8, 0x91#8, 0x7e#8, 0x08#8, 0x00#8, 0x14#8,
      0x16#8, 0x00#8, 0x80#8, 0x92#8, 0x95#8, 0x01#8, 0x80#8, 0x52#8,
      0x7b#8, 0x08#8, 0x00#8, 0x14#8
    ]
    relocs := [] }

set_option maxRecDepth 80000 in
theorem ct2JoinSubAtom_ok :
    checkSubCodeAtom statesRecvAtom ct2JoinSubAtom 0xad0 = true := by decide

@[expose] def ct2SampledDropSubAtom : CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0x1ce0 }, align := 4
    bytes := [
      0x88#8, 0x00#8, 0x80#8, 0x52#8, 0x09#8, 0x00#8, 0x80#8, 0x92#8, 0x78#8, 0x0a#8, 0x00#8, 0xf9#8, 0x68#8, 0x22#8, 0x00#8, 0x39#8,
      0xe0#8, 0x03#8, 0x01#8, 0xaa#8, 0x69#8, 0x02#8, 0x00#8, 0xf9#8, 0xff#8, 0x07#8, 0x40#8, 0x91#8, 0xf4#8, 0x4f#8, 0x49#8, 0xa9#8,
      0xf6#8, 0x57#8, 0x48#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x47#8, 0xa9#8, 0xfa#8, 0x67#8, 0x46#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x45#8, 0xa9#8,
      0xfd#8, 0x7b#8, 0x44#8, 0xa9#8, 0xe9#8, 0x23#8, 0x43#8, 0x6d#8, 0xeb#8, 0x2b#8, 0x42#8, 0x6d#8, 0xed#8, 0x33#8, 0x41#8, 0x6d#8,
      0xef#8, 0x3b#8, 0xca#8, 0x6c#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8
    ]
    relocs := [
      { offset := 0x44, kind := .jump26, target := .atom dropGlueChunkedCt2SampledAtom.id 0, addend := 0 }
    ] }

set_option maxRecDepth 80000 in
theorem ct2SampledDropSubAtom_ok :
    checkSubCodeAtom statesRecvAtom ct2SampledDropSubAtom 0x1ce0 = true := by decide

/-! ## 2. Arithmetic & Panic-Freedom Lemmas -/

@[local simp] theorem zeroExtend128_truncate64 (v : BitVec 128) :
    (BitVec.zeroExtend 128 (v.truncate 64)).truncate 64 = v.truncate 64 := by
  ext i hi; simp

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

theorem epilogueStateBytes_take64 (r : MachineRegs) (w1b0 w1b8 w1c0 w1c8 : BitVec 64)
    (b1e0 : List (BitVec 8)) (w200 : BitVec 64) (b210 b390 : List (BitVec 8)) :
    (epilogueStateBytes r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390).take (8 + 56) =
      leBytes64 r.x21 ++ (((leBytes64 r.x15 ++ (leBytes64 w1c8 ++ (leBytes64 r.x14 ++ leBytes64 r.x17))) ++
        leBytes128 r.simd.v9) ++ leBytes64 r.x16) := by
  let p := leBytes64 r.x21 ++ (((leBytes64 r.x15 ++ (leBytes64 w1c8 ++ (leBytes64 r.x14 ++ leBytes64 r.x17))) ++
    leBytes128 r.simd.v9) ++ leBytes64 r.x16)
  have hp : p.length = 8 + 56 := by simp [p]
  have hall : epilogueStateBytes r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390 =
      p ++ (leBytes128 r.simd.v10 ++ (leBytes64 w1b8 ++ (leBytes128 r.simd.v11 ++ (leBytes64 r.x18 ++
      (leBytes128 r.simd.v12 ++ (leBytes64 r.x26 ++ (leBytes128 r.simd.v13 ++ (leBytes128 r.simd.v14 ++
      (leBytes128 r.simd.v15 ++ (leBytes128 r.simd.v8 ++ (leBytes128 r.simd.v20 ++ (leBytes128 r.simd.v21 ++
      (leBytes128 r.simd.v22 ++ (leBytes128 r.simd.v23 ++ ((leBytes128 r.simd.v26 ++ leBytes128 r.simd.v16) ++
      ((leBytes128 r.simd.v27 ++ leBytes128 r.simd.v17) ++ ((leBytes128 r.simd.v28 ++ leBytes128 r.simd.v18) ++
      ((leBytes128 r.simd.v29 ++ leBytes128 r.simd.v19) ++ ((leBytes128 r.simd.v30 ++ leBytes128 r.simd.v2) ++
      ((leBytes128 r.simd.v31 ++ leBytes128 r.simd.v3) ++ ((leBytes64 w1c0 ++ leBytes64 w1b0) ++
      ((leBytes64 r.x28 ++ leBytes64 r.x20) ++ (b390 ++ (leBytes64 r.x2 ++ (b210 ++ (b1e0 ++ leBytes64 w200)))))))))))))))))))))))))) := by
    unfold epilogueStateBytes; dsimp only [p]; simp only [List.append_assoc]
  rw [hall, ← hp, List.take_left]

theorem take464_of_448 (tag w1c0 : BitVec 64) (u : StatesRecvArmSimpleAux.Words448)
    (suf : List (BitVec 8)) :
    (leBytes64 tag ++ u.toBytes ++ (leBytes64 w1c0 ++ suf)).take (8 + 456) =
      leBytes64 tag ++ (u.toBytes ++ leBytes64 w1c0) := by
  let p := leBytes64 tag ++ (u.toBytes ++ leBytes64 w1c0)
  have hp : p.length = 8 + 456 := by simp [p, StatesRecvArmSimpleAux.Words448.toBytes_length]
  have hall : leBytes64 tag ++ u.toBytes ++ (leBytes64 w1c0 ++ suf) = p ++ suf := by
    dsimp only [p]; simp only [List.append_assoc]
  rw [hall, ← hp, List.take_left]

theorem reaches_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : ∀ rCur : MachineRegs, rCur = r → Reaches onExit pc (A ∗ regsOwn rCur ∗ B) post) :
    Reaches onExit pc (A ∗ regsOwn r ∗ B) post :=
  hk r rfl

theorem add1_ne_zero_of_lt {a b : BitVec 64} (h : a < b) :
    (a + 1#64 == 0#64) = false ∧ a + 1#64 ≠ 0#64 := by
  rw [BitVec.lt_def] at h
  have hb := b.isLt
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  have hne : a + 1#64 ≠ 0#64 := fun e => by
    have ht := congrArg BitVec.toNat e
    rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)] at ht
    change a.toNat + 1 = 0 at ht; omega
  exact ⟨beq_false_of_ne hne, hne⟩


theorem ct2_recv_next_ok_of_nonpanic {F : ShaCompress} {K : MlKem}
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi)
    (hgt : s.uc.epoch < msg.epoch) (heq1 : msg.epoch = s.uc.epoch + 1#64)
    (hnp : (!(States.recv K (.ct2Sampled s) msg).isPanic) = true) :
    ∃ s', s.recv_next_epoch msg.epoch = .ok s' ∧
      States.recv K (.ct2Sampled s) msg = .ok { key := none, state := .keysUnsampled s' } := by
  have hgt' : msg.epoch > s.epoch := hgt
  have hbeq : (msg.epoch == s.epoch + 1#64) = true := beq_iff_eq.mpr heq1
  dsimp only [States.recv] at hnp ⊢
  simp only [hgt', hbeq, ↓reduceIte] at hnp ⊢
  cases hr : s.recv_next_epoch msg.epoch with
  | error e => rw [hr] at hnp; cases hnp
  | ok s' => exact ⟨s', rfl, rfl⟩

/-! ## 3. Block Theorem (`0x08a0..0x0960 -> 0x0ad0 -> 0x2ccc`) -/

theorem ct2_next_8a0_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (rb r8a0 : MachineRegs) (w1b0 : BitVec 64)
    (spill424 b1d0 b1e0 : List (BitVec 8)) (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (u : Words448) (bsEnc bsAuth tail : List (BitVec 8)) (Henc Hauth : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl) (hpl : SpqrRecvPlacement pl)
    (hstk : 0x10a0 ≤ statesRecvStackNeed deps contracts)
    (hct2Next_sub : contracts.ct2NextSN ≤ statesRecvStackNeed deps contracts - 0x10a0)
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hlog_le : logVal.toNat ≤ 1) (hmsg48 : msgPtr.toNat + 0x30 ≤ 2 ^ 64)
    (htail : tail.length = 464) (hspill : spill424.length = 424)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hbsEnc : bsEnc.length = 400) (hbsAuth : bsAuth.length = 48)
    (hu_eq : bsEnc ++ bsAuth = u.toBytes)
    (hrecEnc : ∀ d, d.toNat + 400 ≤ 2 ^ 64 → ptsTo d .full bsEnc ∗ Henc ⊢ PolyEncoderOwn m.Block d .full s.sending_ct2)
    (hrecAuth : ∀ d, d.toNat + 48 ≤ 2 ^ 64 → ptsTo d .full bsAuth ∗ Hauth ⊢ AuthenticatorOwn m.Block d .full s.uc.auth)
    (hnext : s.recv_next_epoch msg.epoch = .ok s')
    (hrecv : States.recv K (.ct2Sampled s) msg = .ok { key := none, state := .keysUnsampled s' })
    (hrsp : r8a0.sp = rb.sp - 0x10a0#64) (hx19 : r8a0.x19 = outPtr)
    (hx22 : r8a0.x22 = (rb.sp - 0x10a0#64) + 0x710#64) (hx24 : r8a0.x24 = msg.epoch)
    (hregs : StatesRecvArmSimpleAux.Words448InRegs r8a0 u.w72 u.w8 u) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x8a0#64)
      (ctx ∗ regsOwn r8a0 ∗ ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ spill424) ∗
       EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 u.w72 s.uc.epoch u.w8 b1d0 b1e0 w200 b210 b390 ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0x370 ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 0x710#64) 0x380 ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 0xa90#64) 0x570 ∗
       FrameSavedOwn rb (statesRecvStackNeed deps contracts) ∗
       ptsToU64 selfPtr .full 12#64 ∗ ptsToUninit outPtr 960 ∗
       Words448LdpQOwnOff selfPtr 8 u ∗ Henc ∗ Hauth ∗
       ptsToU64 (selfPtr + 456#64) .full s.uc.epoch ∗ ptsTo (selfPtr + 464#64) .full tail ∗
       ptsToU64 msgPtr dqMsg msg.epoch ∗ StatesRecvArmSimpleAux.MsgPayloadOwn msgPtr dqMsg msg.payload ∗
       m.Heap physAvail slotsAvail ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (statesRecvStackNeed deps contracts) ∗
        StatesRecvArmSimpleAux.RecvPostOut m.Heap m.Block outPtr selfPtr
          (States.recv K (.ct2Sampled s) msg) (MessageOwn msgPtr dqMsg msg)
          (LogFilterOff pl dqLog logVal) physAvail slotsAvail 0 0) := by
  rcases spF_bounds hsp16 hsp_bnd with ⟨hspF_bnd, hspF16⟩
  have hmsg_eq := messageOwn_eq msgPtr dqMsg msg
  rcases hregs with ⟨hw0, _, hw16, hw24, hq32, hw48, hq56, _,
    hq80, hw96, hq104, hw120, hq128, hq144, hq160, hq176,
    hq192, hq208, hq224, hq240, hq256, hq272, hq288, hq304,
    hq320, hq336, hq352, hq368, hq384, hq400, hq416, hq432⟩
  have hr_eq : r8a0 = { r8a0 with
      sp := rb.sp - 0x10a0#64, x14 := u.w16, x15 := u.w0, x16 := u.w48, x17 := u.w24,
      x18 := u.w96, x19 := outPtr, x22 := (rb.sp - 0x10a0#64) + 0x710#64,
      x24 := msg.epoch, x26 := u.w120,
      simd := { r8a0.simd with
        v9 := u.q32, v10 := u.q56, v11 := u.q80, v12 := u.q104,
        v13 := u.q128, v14 := u.q144, v15 := u.q160, v8 := u.q176,
        v20 := u.q192, v21 := u.q208, v22 := u.q224, v23 := u.q240,
        v26 := u.q256, v16 := u.q272, v27 := u.q288, v17 := u.q304,
        v28 := u.q320, v18 := u.q336, v29 := u.q352, v19 := u.q368,
        v30 := u.q384, v2 := u.q400, v31 := u.q416, v3 := u.q432 } } := by
    cases r8a0; cases ‹Carbon.SimdRegs›; dsimp only at *
    rw [hrsp, hw16, hw0, hw48, hw24, hw96, hx19, hx22, hx24, hw120,
        hq32, hq56, hq80, hq104, hq128, hq144, hq160, hq176,
        hq192, hq208, hq224, hq240, hq256, hq272, hq288, hq304,
        hq320, hq336, hq352, hq368, hq384, hq400, hq416, hq432]
  rw [hr_eq]
  have hself_rec :
      (ptsToU64 selfPtr .full 12#64 ∗ Words448LdpQOwnOff selfPtr 8 u ∗
       ptsToU64 (selfPtr + 456#64) .full s.uc.epoch ∗ ptsTo (selfPtr + 464#64) .full tail) ⊢
        |==> ptsToUninit selfPtr 928 := by
    rw [← words448LdpQOwnOff_eq selfPtr 8 u]
    have j1 := bupd_uninit_join_off selfPtr (o1 := 456) (o2 := 464) (n1 := 8) (n2 := 464) (n := 472)
      (bupd_uninit_u64 _ s.uc.epoch) (bupd_uninit_ptsTo _ tail htail)
    have j2 := bupd_uninit_join_off selfPtr (o1 := 8) (o2 := 456) (n1 := 448) (n2 := 472) (n := 920)
      (words448OwnOff_reclaim selfPtr 8 u) j1
    exact bupd_uninit_join_zero selfPtr (n1 := 8) (n2 := 920) (n := 928) (bupd_uninit_u64 _ 12#64) j2
  sep_rw [hself_rec]
  refine reaches_split_uninit_focus ((rb.sp - 0x10a0#64) + 0x3a0#64) 56 824 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus ((rb.sp - 0x10a0#64) + 0x710#64) 448 448 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus (((rb.sp - 0x10a0#64) + 0x710#64) + 448#64) 8 440 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sep_rw [Entails.of_eq (words448UninitOff_eq (rb.sp - 0x10a0#64) 0x710)]
  refine reaches_subAtom_focus statesRecvAtom ct2SampledCallSubAtom 0x8a0 0 hcode rfl
    ct2SampledCallSubAtom_ok fun hsubC _ liftAtomC => ?_
  have hven98 : (shiftAtomPl pl statesRecvAtom.id ct2SampledCallSubAtom.id 0x8a0).veneerAt
      ct2SampledCallSubAtom.id 0x98 = none := shiftAtomPl_veneer_none rfl (ven_statesRecv hpl 0x938)
  unfold Words448UninitOff EpilogueStageOwn FrameSavedOwn
  sym_steps 10; simp only [Nat.reduceAdd]
  sym_steps 10
  sym_steps 10
  sym_steps 8
  fold_words448 (rb.sp - 0x10a0#64) 0x710 u
  have hrec_710 :
      (Words448OwnOff (rb.sp - 0x10a0#64) 0x710 u ∗ Henc ∗ Hauth ∗
       ptsTo ((rb.sp - 0x10a0#64) + 2256#64) .full (leBytes64 s.uc.epoch)) ⊢
      ChunkedCt2SampledOwn m.Block ((rb.sp - 0x10a0#64) + 1808#64) .full s := by
    rw [words448OwnOff_eq (rb.sp - 0x10a0#64) 0x710 u, ← hu_eq,
        ← ptsTo_merge_off (rb.sp - 0x10a0#64) 1808 2208 bsEnc bsAuth (by simp [hbsEnc]) (by simp [hbsEnc, hbsAuth])]
    unfold ChunkedCt2SampledOwn UnchunkedCt2SentOwn ptsToU64
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    have he := hrecEnc ((rb.sp - 0x10a0#64) + 1808#64) (add_ofNat_bound (n1 := 1808) (n2 := 400) (by omega))
    have ha := hrecAuth ((rb.sp - 0x10a0#64) + 2208#64) (add_ofNat_bound (n1 := 2208) (n2 := 48) (by omega))
    have hb1 : ((rb.sp - 0x10a0#64) + 1808#64).toNat + 456 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 1808) (n2 := 456) (by omega)
    have hb2 : ((rb.sp - 0x10a0#64) + 2208#64).toNat + 56 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 2208) (n2 := 56) (by omega)
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo ((rb.sp - 0x10a0#64) + 1808#64) .full bsEnc ∗ Henc) ∗
      (ptsTo ((rb.sp - 0x10a0#64) + 2208#64) .full bsAuth ∗ Hauth) ∗
      ptsTo ((rb.sp - 0x10a0#64) + 2256#64) .full (leBytes64 s.uc.epoch)) ?_
    exact Entails.trans (sepConj_mono he (sepConj_mono ha Entails.rfl))
      (pure_sepConj_intro_left hb1 (sepConj_mono_right _ (pure_sepConj_intro_left hb2 Entails.rfl)))
  sep_rw [hrec_710]
  sym_call (liftAtomC (contracts.ct2_next_ok ((rb.sp - 0x10a0#64) + 928#64) ((rb.sp - 0x10a0#64) + 1808#64)
    s msg.epoch s' physAvail slotsAvail) (by decide))
  refine reaches_open_exists fun physAfter => ?_
  refine reaches_pure_focus (φ := physAvail ≤ physAfter)
    (hperm := by sep_frame; try exact Entails.rfl) fun hpa_le => ?_
  unfold UnchunkedKeysUnsampledOwn
  refine reaches_pure_focus (φ := ((rb.sp - 0x10a0#64) + 928#64).toNat + 0x38 ≤ 2 ^ 64)
    (hperm := by sep_frame; try exact Entails.rfl) fun _ => ?_
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_reloc_focus (ptr := (rb.sp - 0x10a0#64) + 928#64)
    (relocatable_authenticatorOwn m.Block s'.uc.auth) (add_ofNat_bound (n1 := 928) (n2 := 48) (by omega))
    (hperm := by sep_frame; try exact Entails.rfl) fun bsAuth' Hauth' hbsAuth' hrecAuth' => ?_
  rcases bs_split (bs := bsAuth') (n1 := 32) (n2 := 16) (by omega) with ⟨alo, ahi, halo, hahi, rfl⟩
  rcases bs_words4 halo with ⟨a0, a8, a16, a24, rfl⟩
  let aq32 := word128OfBytesLE ahi 0
  have hahi_eq : ahi = leBytes128 aq32 := (leBytes128_word128_exact hahi).symm
  rw [hahi_eq] at hrecAuth' ⊢
  have hsplit_3a0 :
      ptsTo ((rb.sp - 0x10a0#64) + 928#64) .full
        ((leBytes64 a0 ++ (leBytes64 a8 ++ (leBytes64 a16 ++ leBytes64 a24))) ++ leBytes128 aq32) =
      (ptsTo ((rb.sp - 0x10a0#64) + 928#64) .full (leBytes64 a0) ∗
       ptsTo ((rb.sp - 0x10a0#64) + 936#64) .full (leBytes64 a8) ∗
       ptsTo ((rb.sp - 0x10a0#64) + 944#64) .full (leBytes64 a16) ∗
       ptsTo ((rb.sp - 0x10a0#64) + 952#64) .full (leBytes64 a24) ∗
       ptsTo ((rb.sp - 0x10a0#64) + 960#64) .full (leBytes128 aq32)) := by
    simp only [List.append_assoc]
    rw [← ptsTo_merge_off (rb.sp - 0x10a0#64) 928 936 (leBytes64 a0) _ rfl (by simp),
        ← ptsTo_merge_off (rb.sp - 0x10a0#64) 936 944 (leBytes64 a8) _ rfl (by simp),
        ← ptsTo_merge_off (rb.sp - 0x10a0#64) 944 952 (leBytes64 a16) _ rfl (by simp),
        ← ptsTo_merge_off (rb.sp - 0x10a0#64) 952 960 (leBytes64 a24) _ rfl (by simp)]
  rw [hsplit_3a0]
  sym_steps 10
  have hpc_ad0 : (shiftAtomPl pl statesRecvAtom.id ct2SampledCallSubAtom.id 0x8a0).atomAddr
      ct2SampledCallSubAtom.id + 0x230#64 = pl.atomAddr statesRecvAtom.id + 0xad0#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc_ad0]
  refine reaches_subAtom_focus statesRecvAtom ct2JoinSubAtom 0xad0 0 hcode rfl ct2JoinSubAtom_ok fun hsubJ _ _ => ?_
  sym_steps 2
  refine reaches_bind_regs fun rCur hrCur => ?_
  have hpc_ep : (shiftAtomPl pl statesRecvAtom.id ct2JoinSubAtom.id 0xad0).atomAddr
      ct2JoinSubAtom.id + 0x21fc#64 = pl.atomAddr statesRecvAtom.id + 0x2ccc#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc_ep]
  have h3a0_rec :
      (ptsTo ((rb.sp - 0x10a0#64) + 928#64) .full (leBytes64 a0) ∗
       ptsTo ((rb.sp - 0x10a0#64) + 936#64) .full (leBytes64 a8) ∗
       ptsTo ((rb.sp - 0x10a0#64) + 944#64) .full (leBytes64 a16) ∗
       ptsTo ((rb.sp - 0x10a0#64) + 952#64) .full (leBytes64 a24) ∗
       ptsTo ((rb.sp - 0x10a0#64) + 960#64) .full (leBytes128 aq32) ∗
       ptsToU64 ((rb.sp - 0x10a0#64) + 976#64) .full s'.uc.epoch ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 984#64) 824) ⊢
        |==> ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0x370 := by
    have k1 := bupd_uninit_join_off (rb.sp - 0x10a0#64) (o1 := 976) (o2 := 984) (n1 := 8) (n2 := 824) (n := 832) (bupd_uninit_u64 _ s'.uc.epoch) (bupd_intro _)
    have k2 := bupd_uninit_join_off (rb.sp - 0x10a0#64) (o1 := 960) (o2 := 976) (n1 := 16) (n2 := 832) (n := 848) (bupd_uninit_ptsTo _ _ (leBytes128_length aq32)) k1
    have k3 := bupd_uninit_join_off (rb.sp - 0x10a0#64) (o1 := 952) (o2 := 960) (n1 := 8) (n2 := 848) (n := 856) (bupd_uninit_u64 _ a24) k2
    have k4 := bupd_uninit_join_off (rb.sp - 0x10a0#64) (o1 := 944) (o2 := 952) (n1 := 8) (n2 := 856) (n := 864) (bupd_uninit_u64 _ a16) k3
    have k5 := bupd_uninit_join_off (rb.sp - 0x10a0#64) (o1 := 936) (o2 := 944) (n1 := 8) (n2 := 864) (n := 872) (bupd_uninit_u64 _ a8) k4
    exact bupd_uninit_join_off (rb.sp - 0x10a0#64) (o1 := 928) (o2 := 936) (n1 := 8) (n2 := 872) (n := 880) (bupd_uninit_u64 _ a0) k5
  have h710_rec : (ptsToUninit ((rb.sp - 0x10a0#64) + 1808#64) 0x1c8 ∗ ptsToUninit ((rb.sp - 0x10a0#64) + 2264#64) 440) ⊢
      |==> ptsToUninit ((rb.sp - 0x10a0#64) + 0x710#64) 0x380 :=
    bupd_uninit_join_off (rb.sp - 0x10a0#64) (o1 := 1808) (o2 := 2264) (n1 := 456) (n2 := 440) (n := 896) (bupd_intro _) (bupd_intro _)
  sep_rw [h3a0_rec]
  sep_rw [h710_rec]
  sep_rw [bupd_uninit_ptsTo (rb.sp - 0x10a0#64) (leBytes64 0#64 ++ spill424) (n := 0x1b0) (by simp [hspill])]
  refine Reaches.mono_pre ?_
    (states_recv_ok_epilogue deps rb rCur (statesRecvStackNeed deps contracts) outPtr
      w1b0 u.w72 s.uc.epoch a8 b1d0 b1e0 w200 b210 b390
      (rest := Hauth' ∗ ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
        m.Heap physAfter slotsAvail ∗ LogFilterOff pl dqLog logVal)
      hsp16 hsp_bnd hstk (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      hout_al hout_bnd hb1d0 hb1e0 hb210 hb390 hcode (ven_statesRecv hpl 0x2d5c)
      (pack_recvPostOut_ok_none m.Heap m.Block outPtr selfPtr rCur
        w1b0 u.w72 s.uc.epoch a8 b1d0 b1e0 w200 b210 b390 (.keysUnsampled s')
        (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail 0 0 physAfter slotsAvail
        hrecv (by rw [hrCur]; dsimp only; decide) (Nat.le_trans (Nat.sub_le _ _) hpa_le) (Nat.sub_le _ _) hout_bnd hb1d0 ?_))
  · rw [← merge_epilogue_upper_uninit (rb.sp - 0x10a0#64), hmsg_eq]
    unfold FrameSavedOwn EpilogueStageOwn LogFilterOff ptsToU64
    exact Entails.trans (pure_sepConj_intro_left hmsg48
      (pure_sepConj_intro_left hlog_le Entails.rfl)) (by sep_frame)
  · let bsAuthNew := (leBytes64 a0 ++ (leBytes64 a8 ++ (leBytes64 a16 ++ leBytes64 a24))) ++ leBytes128 aq32
    let pay56 := bsAuthNew ++ leBytes64 s'.uc.epoch
    have hlen_ep := epilogueStateBytes_length rCur w1b0 u.w72 s.uc.epoch a8 b1e0 w200 b210 b390 hb1e0 hb210 hb390
    refine pack_tagged_statesOwn m.Block outPtr 2#64 56 (.keysUnsampled s') _ pay56 Hauth'
      hlen_ep (by decide) (by simp [pay56, bsAuthNew])
      (by rw [epilogueStateBytes_take64, hrCur]; rfl) ?_
    unfold StatesOwn UnchunkedKeysUnsampledOwn; dsimp only [pay56, Nat.reduceAdd]
    rw [ptsTo_append (by simp [bsAuthNew]), show (bsAuthNew.length : Nat) = 48 by simp [bsAuthNew]]
    refine Entails.trans ?_ (sepExists_intro
      (fun tl => ⌜outPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tl.length = 864⌝ ∗
        ptsToU64 outPtr .full 2#64 ∗
        (⌜(outPtr + 8#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗
         AuthenticatorOwn m.Block (outPtr + 8#64) .full s'.uc.auth ∗
         ptsToU64 ((outPtr + 8#64) + 0x30#64) .full s'.uc.epoch) ∗
        ptsTo (outPtr + 0x40#64) .full tl)
      ((epilogueStateBytes rCur w1b0 u.w72 s.uc.epoch a8 b1e0 w200 b210 b390).drop 64))
    refine pure_sepConj_intro_left ⟨by omega, by simp [hlen_ep]⟩ ?_
    have huc : ((ptsTo (outPtr + 8#64) .full bsAuthNew ∗ Hauth') ∗
        ptsTo ((outPtr + 8#64) + 0x30#64) .full (leBytes64 s'.uc.epoch)) ⊢
        (⌜(outPtr + 8#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗
         AuthenticatorOwn m.Block (outPtr + 8#64) .full s'.uc.auth ∗
         ptsToU64 ((outPtr + 8#64) + 0x30#64) .full s'.uc.epoch) :=
      pure_sepConj_intro_left (add_ofNat_bound (n1 := 8) (n2 := 0x38) (by omega))
        (sepConj_mono
          (by dsimp only [bsAuthNew]; simpa [List.append_assoc] using
            hrecAuth' (outPtr + 8#64) (add_ofNat_bound (n1 := 8) (n2 := 48) (by omega)))
          Entails.rfl)
    let tailDrop := (epilogueStateBytes rCur w1b0 u.w72 s.uc.epoch a8 b1e0 w200 b210 b390).drop 64
    have hstep :
        (ptsToU64 outPtr .full 2#64 ∗
         (((ptsTo (outPtr + 8#64) .full bsAuthNew ∗ Hauth') ∗
           ptsTo ((outPtr + 8#64) + 0x30#64) .full (leBytes64 s'.uc.epoch)) ∗
          ptsTo (outPtr + 0x40#64) .full tailDrop)) ⊢
        (ptsToU64 outPtr .full 2#64 ∗
         (⌜(outPtr + 8#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗
          AuthenticatorOwn m.Block (outPtr + 8#64) .full s'.uc.auth ∗
          ptsToU64 ((outPtr + 8#64) + 0x30#64) .full s'.uc.epoch) ∗
         ptsTo (outPtr + 0x40#64) .full tailDrop) :=
      sepConj_mono_right _ (sepConj_mono huc Entails.rfl)
    change (ptsToU64 outPtr .full 2#64 ∗
        ((ptsTo (outPtr + 8#64) .full bsAuthNew ∗
          ptsTo ((outPtr + 8#64) + 0x30#64) .full (leBytes64 s'.uc.epoch)) ∗ Hauth') ∗
        ptsTo (outPtr + 0x40#64) .full tailDrop) ⊢ _
    exact Entails.trans (by dsimp only [tailDrop]; sep_perm) hstep

end LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleCt2Sub
