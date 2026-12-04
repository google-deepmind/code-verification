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

/-!
# SPQR v1.6.0 `States::recv` Arm: `headerReceived` (`StatesRecvArmSimpleHdr`)

ARM64 separation-logic proof for the `headerReceived` (`tagWord = 8`, `0x0674`) arm of
`States::recv` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleHdr

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Dfrac SepPersistent Entails MachineRegs CalleeSavedPreserved AbiCallOk
  ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_append sepConj_mono sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro
)
open Carbon.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem Message States spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord extMemcpySym extMaxLogLevelFilterSym
  SpqrByteVecOwn AuthenticatorOwn SortedSetSliceOwn PolyDecoderOwn MessageOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound relocatable_spqrByteVecOwn relocatable_authenticatorOwn relocatable_polyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedHeaderReceivedOwn StatesOwn dropGlueSpec dropGlueSpec_frameX16 dropGlueSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (statesRecvAtom statesRecvSpec)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  dropGlueSortedSet16Atom SpqrRecvPlacement SpqrRecvCodeCtx LogFilterOff StatesWf
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (SpqrChunkedRecvContracts)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed sp_sub_add_bnd_al8
  leBytes64_length leBytes128_length leBytes128_word128_exact
  bs_split bs_words1 bs_words4 ptsTo_merge_off
  epoch_gt_decide DropVecSlot
  reaches_open_exists reaches_pure_focus reaches_reloc_focus
  reaches_split_uninit_focus reaches_bupd_focus
  bupd_uninit_ptsTo bupd_uninit_u64 bupd_uninit_join_zero bupd_uninit_join_off
  reaches_prep_epochOutOfRange_out pack_tagged_statesOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  shiftAtomPl shiftAtomPl_veneer_none checkSubCodeAtom
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (
  FrameSavedOwn EpilogueStageOwn states_recv_apply_ret states_recv_ok_epilogue
  epilogueStateBytes epilogueStateBytes_length ValidRecvTagEntry
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleAux (
  codeCtx_statesRecv ven_statesRecv reaches_drop_vec_off reaches_subAtom_focus
  stackNeed_ge_frame callee_simple_stack_bounds epoch_le_decide
  reclaim_prologue_frame merge_epilogue_upper_uninit spF_bounds
  messageOwn_eq pack_recvPostOut_epochErr pack_recvPostOut_ok_none
  states_recv_arm_enter
  Words448 Words448OwnOff words448OwnOff_eq words448OwnOff_reclaim epilogueStateBytes_eq_448
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30

/-! ## 1. Sub-Atoms (`0x0674..0x06f8` & `0x0a34..0x0ae4`) -/

@[expose] def hdrRecvEntrySubAtom : CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0x674 }, align := 4
    bytes := [
      0xe0#8, 0x43#8, 0x1c#8, 0x91#8, 0x21#8, 0x20#8, 0x00#8, 0x91#8, 0x02#8, 0x3c#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0xe9#8, 0xaf#8, 0x43#8, 0xf9#8, 0xe8#8, 0x02#8, 0x40#8, 0xf9#8, 0x1f#8, 0x01#8, 0x09#8, 0xeb#8, 0xe9#8, 0xdf#8, 0x00#8, 0xf9#8,
      0x09#8, 0x1d#8, 0x00#8, 0x54#8, 0xe1#8, 0x8b#8, 0x43#8, 0xf9#8, 0x89#8, 0x00#8, 0x80#8, 0x52#8, 0x68#8, 0x0a#8, 0x00#8, 0xf9#8,
      0x08#8, 0x00#8, 0x80#8, 0x92#8, 0x69#8, 0x22#8, 0x00#8, 0x39#8, 0x68#8, 0x02#8, 0x00#8, 0xf9#8, 0x81#8, 0x00#8, 0x00#8, 0xb4#8,
      0xe0#8, 0x8f#8, 0x43#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe1#8, 0x97#8, 0x43#8, 0xf9#8,
      0x81#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x9b#8, 0x43#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0xe1#8, 0xa3#8, 0x43#8, 0xf9#8, 0x81#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0xa7#8, 0x43#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x43#8, 0x1c#8, 0x91#8, 0x00#8, 0x41#8, 0x01#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0xa4#8, 0x09#8, 0x00#8, 0x14#8
    ]
    relocs := [
      { offset := 0xc, kind := .call26, target := .sym extMemcpySym false, addend := 0 },
      { offset := 0x48, kind := .call26, target := .sym rustDeallocSym false, addend := 0 },
      { offset := 0x5c, kind := .call26, target := .sym rustDeallocSym false, addend := 0 },
      { offset := 0x70, kind := .call26, target := .sym rustDeallocSym false, addend := 0 },
      { offset := 0x7c, kind := .call26, target := .atom dropGlueSortedSet16Atom.id 0, addend := 0 }
    ] }

set_option maxRecDepth 80000 in
private theorem hdrRecvEntrySubAtom_ok :
    checkSubCodeAtom statesRecvAtom hdrRecvEntrySubAtom 0x674 = true := by decide

@[expose] def hdrCt2JoinSubAtom : CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0xa34 }, align := 4
    bytes := [
      0xe8#8, 0x6f#8, 0x44#8, 0xf9#8, 0xe9#8, 0x6b#8, 0x44#8, 0xf9#8, 0x15#8, 0x01#8, 0x80#8, 0x52#8, 0xee#8, 0x93#8, 0x43#8, 0xf9#8,
      0xf1#8, 0x97#8, 0x43#8, 0xf9#8, 0xe9#8, 0xcf#8, 0xc1#8, 0x3d#8, 0xe8#8, 0xdb#8, 0x00#8, 0xf9#8, 0xe8#8, 0x8f#8, 0x43#8, 0xf9#8,
      0xf0#8, 0xa3#8, 0x43#8, 0xf9#8, 0xca#8, 0x82#8, 0xc3#8, 0x3c#8, 0xeb#8, 0xdb#8, 0xc1#8, 0x3d#8, 0xcc#8, 0x82#8, 0xc6#8, 0x3c#8,
      0x16#8, 0x00#8, 0x80#8, 0x92#8, 0xf2#8, 0xbb#8, 0x43#8, 0xf9#8, 0xfa#8, 0xc7#8, 0x43#8, 0xf9#8, 0xed#8, 0xe7#8, 0xc1#8, 0x3d#8,
      0xee#8, 0xeb#8, 0xc1#8, 0x3d#8, 0xef#8, 0xef#8, 0xc1#8, 0x3d#8, 0xe8#8, 0xf3#8, 0xc1#8, 0x3d#8, 0xf4#8, 0xf7#8, 0xc1#8, 0x3d#8,
      0xf5#8, 0xfb#8, 0xc1#8, 0x3d#8, 0xf6#8, 0xff#8, 0xc1#8, 0x3d#8, 0xf7#8, 0x03#8, 0xc2#8, 0x3d#8, 0xf0#8, 0x0b#8, 0xc2#8, 0x3d#8,
      0xfa#8, 0x07#8, 0xc2#8, 0x3d#8, 0xf1#8, 0x13#8, 0xc2#8, 0x3d#8, 0xfb#8, 0x0f#8, 0xc2#8, 0x3d#8, 0xf2#8, 0x1b#8, 0xc2#8, 0x3d#8,
      0xfc#8, 0x17#8, 0xc2#8, 0x3d#8, 0xf3#8, 0x23#8, 0xc2#8, 0x3d#8, 0xfd#8, 0x1f#8, 0xc2#8, 0x3d#8, 0xe2#8, 0x2b#8, 0xc2#8, 0x3d#8,
      0xfe#8, 0x27#8, 0xc2#8, 0x3d#8, 0xe3#8, 0x33#8, 0xc2#8, 0x3d#8, 0xff#8, 0x2f#8, 0xc2#8, 0x3d#8, 0xfc#8, 0x73#8, 0x44#8, 0xf9#8,
      0xf4#8, 0x77#8, 0x44#8, 0xf9#8, 0xef#8, 0x8b#8, 0x43#8, 0xf9#8, 0xe9#8, 0x23#8, 0x1c#8, 0xa9#8, 0x6c#8, 0x22#8, 0x04#8, 0x91#8,
      0x7e#8, 0x08#8, 0x00#8, 0x14#8, 0x16#8, 0x00#8, 0x80#8, 0x92#8, 0x95#8, 0x01#8, 0x80#8, 0x52#8, 0x7b#8, 0x08#8, 0x00#8, 0x14#8
    ]
    relocs := [] }

set_option maxRecDepth 80000 in
private theorem hdrCt2JoinSubAtom_ok :
    checkSubCodeAtom statesRecvAtom hdrCt2JoinSubAtom 0xa34 = true := by decide

/-! ## 2. `Words448` / `PolyDecoderOwn` Layout & Reclaim Helpers -/

private theorem bs_qwords4 {bs : List (BitVec 8)} (h : bs.length = 64) :
    ∃ q0 q1 q2 q3 : BitVec 128,
      bs = (leBytes128 q0 ++ leBytes128 q1) ++ (leBytes128 q2 ++ leBytes128 q3) := by
  rcases bs_split (bs := bs) (n1 := 16) (n2 := 48) (by omega) with ⟨b0, r1, hb0, hr1, rfl⟩
  rcases bs_split (bs := r1) (n1 := 16) (n2 := 32) (by omega) with ⟨b1, r2, hb1, hr2, rfl⟩
  rcases bs_split (bs := r2) (n1 := 16) (n2 := 16) (by omega) with ⟨b2, b3, hb2, hb3, rfl⟩
  exact ⟨word128OfBytesLE b0 0, word128OfBytesLE b1 0, word128OfBytesLE b2 0, word128OfBytesLE b3 0,
    by rw [leBytes128_word128_exact hb0, leBytes128_word128_exact hb1,
           leBytes128_word128_exact hb2, leBytes128_word128_exact hb3]; simp [List.append_assoc]⟩

private theorem words448_of_hdr {lo72 mid368 : List (BitVec 8)} (ep : BitVec 64)
    (hlo : lo72.length = 72) (hmid : mid368.length = 368) :
    ∃ u : Words448, u.w72 = ep ∧ (lo72 ++ leBytes64 ep) ++ mid368 = u.toBytes := by
  rcases bs_split (bs := lo72) (n1 := 32) (n2 := 40) (by omega) with ⟨lo0, lo1, hlo0, hlo1, rfl⟩
  rcases bs_words4 hlo0 with ⟨w0, w8, w16, w24, rfl⟩
  rcases bs_split (bs := lo1) (n1 := 16) (n2 := 24) (by omega) with ⟨bq32, lo2, hq32, hlo2, rfl⟩
  rcases bs_split (bs := lo2) (n1 := 8) (n2 := 16) (by omega) with ⟨bw48, bq56, hw48, hq56, rfl⟩
  rcases bs_words1 hw48 with ⟨w48, rfl⟩
  rcases bs_split (bs := mid368) (n1 := 48) (n2 := 320) (by omega) with ⟨mlo, hi, hmlo, hhi, rfl⟩
  rcases bs_split (bs := mlo) (n1 := 16) (n2 := 32) (by omega) with ⟨bq80, ml1, hq80, hml1, rfl⟩
  rcases bs_split (bs := ml1) (n1 := 8) (n2 := 24) (by omega) with ⟨bw96, ml2, hw96, hml2, rfl⟩
  rcases bs_split (bs := ml2) (n1 := 16) (n2 := 8) (by omega) with ⟨bq104, bw120, hq104, hw120, rfl⟩
  rcases bs_words1 hw96 with ⟨w96, rfl⟩; rcases bs_words1 hw120 with ⟨w120, rfl⟩
  rcases bs_split (bs := hi) (n1 := 64) (n2 := 256) (by omega) with ⟨c0, r0, hc0, hr0, rfl⟩
  rcases bs_split (bs := r0) (n1 := 64) (n2 := 192) (by omega) with ⟨c1, r1, hc1, hr1, rfl⟩
  rcases bs_split (bs := r1) (n1 := 64) (n2 := 128) (by omega) with ⟨c2, r2, hc2, hr2, rfl⟩
  rcases bs_split (bs := r2) (n1 := 64) (n2 := 64) (by omega) with ⟨c3, c4, hc3, hc4, rfl⟩
  rcases bs_qwords4 hc0 with ⟨q128, q144, q160, q176, rfl⟩
  rcases bs_qwords4 hc1 with ⟨q192, q208, q224, q240, rfl⟩
  rcases bs_qwords4 hc2 with ⟨q256, q272, q288, q304, rfl⟩
  rcases bs_qwords4 hc3 with ⟨q320, q336, q352, q368, rfl⟩
  rcases bs_qwords4 hc4 with ⟨q384, q400, q416, q432, rfl⟩
  refine ⟨⟨w0, w8, w16, w24, word128OfBytesLE bq32 0, w48, word128OfBytesLE bq56 0,
    ep, word128OfBytesLE bq80 0, w96, word128OfBytesLE bq104 0, w120,
    q128, q144, q160, q176, q192, q208, q224, q240,
    q256, q272, q288, q304, q320, q336, q352, q368, q384, q400, q416, q432⟩, rfl, ?_⟩
  rw [← leBytes128_word128_exact hq32, ← leBytes128_word128_exact hq56,
      ← leBytes128_word128_exact hq80, ← leBytes128_word128_exact hq104]
  simp [Words448.toBytes, List.append_assoc]

private theorem take488_of_448 (tag d0 d8 d16 d24 : BitVec 64) (u : Words448)
    (suf : List (BitVec 8)) :
    (leBytes64 tag ++ u.toBytes ++ ((leBytes64 d0 ++ leBytes64 d8) ++
      ((leBytes64 d16 ++ leBytes64 d24) ++ suf))).take (8 + 480) =
      leBytes64 tag ++ (u.toBytes ++ (leBytes64 d0 ++ (leBytes64 d8 ++ (leBytes64 d16 ++ leBytes64 d24)))) := by
  let p := leBytes64 tag ++ (u.toBytes ++ (leBytes64 d0 ++ (leBytes64 d8 ++ (leBytes64 d16 ++ leBytes64 d24))))
  have hp : p.length = 8 + 480 := by simp [p, Words448.toBytes_length]
  have hall : leBytes64 tag ++ u.toBytes ++ ((leBytes64 d0 ++ leBytes64 d8) ++
      ((leBytes64 d16 ++ leBytes64 d24) ++ suf)) = p ++ suf := by
    dsimp only [p]; simp only [List.append_assoc]
  rw [hall, ← hp, List.take_left]

private theorem reaches_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : ∀ rCur : MachineRegs, rCur = r → Reaches onExit pc (A ∗ regsOwn rCur ∗ B) post) :
    Reaches onExit pc (A ∗ regsOwn r ∗ B) post :=
  hk r rfl

private theorem reaches_bind_regs2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A1 A2 B : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : ∀ rCur : MachineRegs, rCur = r → Reaches onExit pc (A1 ∗ A2 ∗ regsOwn rCur ∗ B) post) :
    Reaches onExit pc (A1 ∗ A2 ∗ regsOwn r ∗ B) post :=
  hk r rfl

private theorem reaches_bind_regs3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A1 A2 A3 B : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : ∀ rCur : MachineRegs, rCur = r → Reaches onExit pc (A1 ∗ A2 ∗ A3 ∗ regsOwn rCur ∗ B) post) :
    Reaches onExit pc (A1 ∗ A2 ∗ A3 ∗ regsOwn r ∗ B) post :=
  hk r rfl

private theorem polyDecoder_to_sortedSets (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dec : CryptoVerification.LibsignalSpqrV1.PolyDecoder) :
    PolyDecoderOwn block ptr .full dec ⊢
      |==> (⌜dec.pts.length = 16⌝ ∗
        SortedSetSliceOwn block ptr .full dec.pts ∗ ptsToUninit (ptr + 0x180#64) 16) := by
  unfold PolyDecoderOwn
  apply sepExists_elim; intro pad
  apply pure_sepConj_elim_left; rintro ⟨_, hpts16, _, hpad7⟩
  have htl16 : (ptsToU64 (ptr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
      ptsToU8 (ptr + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8) ∗
      ptsTo (ptr + 0x189#64) .full pad) ⊢ |==> ptsToUninit (ptr + 0x180#64) 16 := by
    have j1 := bupd_uninit_join_off ptr (o1 := 0x188) (o2 := 0x189) (n1 := 1) (n2 := 7) (n := 8)
      (bupd_uninit_ptsTo _ [if dec.isComplete then 1#8 else 0#8] rfl) (bupd_uninit_ptsTo _ pad hpad7)
    exact bupd_uninit_join_off ptr (o1 := 0x180) (o2 := 0x188) (n1 := 8) (n2 := 8) (n := 16)
      (bupd_uninit_u64 _ _) j1
  refine Entails.trans (by sep_perm : _ ⊢
    SortedSetSliceOwn block ptr .full dec.pts ∗
    (ptsToU64 (ptr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
     ptsToU8 (ptr + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8) ∗
     ptsTo (ptr + 0x189#64) .full pad)) ?_
  refine Entails.trans (sepConj_mono_right _ htl16) ?_
  refine Entails.trans (Carbon.bupd_frame_l _ _) ?_
  exact Carbon.bupd_mono (pure_sepConj_intro_left hpts16 Entails.rfl)

private theorem reclaim_drop710_a (spF rCap rPtr mCap mPtr : BitVec 64) :
    (ptsToU64 (spF + 1808#64) .full rCap ∗ ptsToU64 (spF + 1816#64) .full rPtr ∗
     ptsToUninit (spF + 1824#64) 8 ∗
     ptsToU64 (spF + 1832#64) .full mCap ∗ ptsToU64 (spF + 1840#64) .full mPtr ∗
     ptsToUninit (spF + 1848#64) 8) ⊢ |==> ptsToUninit (spF + 1808#64) 48 := by
  have j0 := bupd_uninit_join_off spF (o1 := 1840) (o2 := 1848) (n1 := 8) (n2 := 8) (n := 16) (bupd_uninit_u64 _ mPtr) (bupd_intro _)
  have j1 := bupd_uninit_join_off spF (o1 := 1832) (o2 := 1840) (n1 := 8) (n2 := 16) (n := 24) (bupd_uninit_u64 _ mCap) j0
  have j2 := bupd_uninit_join_off spF (o1 := 1824) (o2 := 1832) (n1 := 8) (n2 := 24) (n := 32) (bupd_intro _) j1
  have j3 := bupd_uninit_join_off spF (o1 := 1816) (o2 := 1824) (n1 := 8) (n2 := 32) (n := 40) (bupd_uninit_u64 _ rPtr) j2
  exact Entails.trans (by sep_perm)
    (bupd_uninit_join_off spF (o1 := 1808) (o2 := 1816) (n1 := 8) (n2 := 40) (n := 48) (bupd_uninit_u64 _ rCap) j3)

private theorem reclaim_drop710_b (spF hCap hPtr ep : BitVec 64) :
    (ptsToU64 (spF + 1856#64) .full hCap ∗ ptsToU64 (spF + 1864#64) .full hPtr ∗
     ptsToUninit (spF + 1872#64) 8 ∗ ptsToU64 (spF + 1880#64) .full ep) ⊢
      |==> ptsToUninit (spF + 1856#64) 32 := by
  have j0 := bupd_uninit_join_off spF (o1 := 1872) (o2 := 1880) (n1 := 8) (n2 := 8) (n := 16) (bupd_intro _) (bupd_uninit_u64 _ ep)
  have j1 := bupd_uninit_join_off spF (o1 := 1864) (o2 := 1872) (n1 := 8) (n2 := 16) (n := 24) (bupd_uninit_u64 _ hPtr) j0
  exact Entails.trans (by sep_perm)
    (bupd_uninit_join_off spF (o1 := 1856) (o2 := 1864) (n1 := 8) (n2 := 24) (n := 32) (bupd_uninit_u64 _ hCap) j1)

private theorem reclaim_drop710_c (spF : BitVec 64) :
    (ptsToUninit (spF + 1808#64) 48 ∗ ptsToUninit (spF + 1856#64) 32 ∗
     ptsToUninit (spF + 1888#64) 0x180 ∗ ptsToUninit (spF + 2272#64) 16 ∗
     ptsToUninit (spF + 2288#64) 416) ⊢ |==> ptsToUninit (spF + 0x710#64) 0x380 := by
  have j0 := bupd_uninit_join_off spF (o1 := 2272) (o2 := 2288) (n1 := 16) (n2 := 416) (n := 432) (bupd_intro _) (bupd_intro _)
  have j1 := bupd_uninit_join_off spF (o1 := 1888) (o2 := 2272) (n1 := 384) (n2 := 432) (n := 816) (bupd_intro _) j0
  have j2 := bupd_uninit_join_off spF (o1 := 1856) (o2 := 1888) (n1 := 32) (n2 := 816) (n := 848) (bupd_intro _) j1
  exact Entails.trans (by sep_perm)
    (bupd_uninit_join_off spF (o1 := 1808) (o2 := 1856) (n1 := 48) (n2 := 848) (n := 896) (bupd_intro _) j2)

private theorem hdr_drop_set_cont {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (rb rS : MachineRegs) (spill424 : List (BitVec 8))
    (w1b0 w1c0 w1c8 : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (rCap rPtr mCap mPtr hCap hPtr : BitVec 64) (pad7 pad8 tail928 : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl) (hpl : SpqrRecvPlacement pl)
    (hstk : 0x10a0 ≤ statesRecvStackNeed deps contracts)
    (hdropSet_sub : deps.dropSortedSet16SN ≤ statesRecvStackNeed deps contracts - 0x10a0)
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64) (hlog_le : logVal.toNat ≤ 1)
    (hmsg48 : msgPtr.toNat + 0x30 ≤ 2 ^ 64) (hpts16 : s.receiving_ek.pts.length = 16)
    (hspill : spill424.length = 424) (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hp7 : pad7.length = 7) (hp8 : pad8.length = 8) (ht928 : tail928.length = 928)
    (hrecv : States.recv K (.headerReceived s) msg = .error (.err (.epochOutOfRange msg.epoch)))
    (liftAtom : ∀ {aid : Carbon.ObjLink.AtomId} {spec : Carbon.AbiSpec},
      AbiCallOk onExit (pl.atomAddr aid) ctx spec → aid ≠ hdrRecvEntrySubAtom.id →
      AbiCallOk onExit ((shiftAtomPl pl statesRecvAtom.id hdrRecvEntrySubAtom.id 0x674).atomAddr aid)
        (CodeAtomLoaded hdrRecvEntrySubAtom (shiftAtomPl pl statesRecvAtom.id hdrRecvEntrySubAtom.id 0x674) ∗ ctx) spec)
    (hsub : (CodeAtomLoaded hdrRecvEntrySubAtom (shiftAtomPl pl statesRecvAtom.id hdrRecvEntrySubAtom.id 0x674) ∗ ctx) ⊢
      CodeAtomLoaded hdrRecvEntrySubAtom (shiftAtomPl pl statesRecvAtom.id hdrRecvEntrySubAtom.id 0x674))
    (hrspS : rS.sp = rb.sp - 0x10a0#64) :
    Reaches onExit ((shiftAtomPl pl statesRecvAtom.id hdrRecvEntrySubAtom.id 0x674).atomAddr hdrRecvEntrySubAtom.id + 0x74#64)
      ((CodeAtomLoaded hdrRecvEntrySubAtom (shiftAtomPl pl statesRecvAtom.id hdrRecvEntrySubAtom.id 0x674) ∗ ctx) ∗
       regsOwn rS ∗
       (ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ spill424) ∗
        EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 s.uc.epoch w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
        ptsToUninit ((rb.sp - 0x10a0#64) + 928#64) 0x370 ∗
        ptsToUninit ((rb.sp - 0x10a0#64) + 2704#64) 0x570 ∗
        FrameSavedOwn rb (statesRecvStackNeed deps contracts) ∗
        ptsToU64 ((rb.sp - 0x10a0#64) + 1808#64) .full rCap ∗ ptsToU64 ((rb.sp - 0x10a0#64) + 1816#64) .full rPtr ∗
        ptsToUninit ((rb.sp - 0x10a0#64) + 1824#64) 8 ∗
        ptsToU64 ((rb.sp - 0x10a0#64) + 1832#64) .full mCap ∗ ptsToU64 ((rb.sp - 0x10a0#64) + 1840#64) .full mPtr ∗
        ptsToUninit ((rb.sp - 0x10a0#64) + 1848#64) 8 ∗
        ptsToU64 ((rb.sp - 0x10a0#64) + 1856#64) .full hCap ∗ ptsToU64 ((rb.sp - 0x10a0#64) + 1864#64) .full hPtr ∗
        ptsToUninit ((rb.sp - 0x10a0#64) + 1872#64) 8 ∗
        ptsToU64 ((rb.sp - 0x10a0#64) + 1880#64) .full s.uc.epoch ∗
        SortedSetSliceOwn m.Block ((rb.sp - 0x10a0#64) + 1888#64) .full s.receiving_ek.pts ∗
        ptsToUninit ((rb.sp - 0x10a0#64) + 2272#64) 16 ∗ ptsToUninit ((rb.sp - 0x10a0#64) + 2288#64) 416 ∗
        (ptsToU64 outPtr .full vecNoneNicheWord ∗
         ptsToU8 (outPtr + 8#64) .full 4#8 ∗ ptsTo (outPtr + 9#64) .full pad7 ∗
         ptsToU64 (outPtr + 0x10#64) .full msg.epoch ∗
         ptsTo (outPtr + 0x18#64) .full pad8 ∗ ptsTo (outPtr + 0x20#64) .full tail928) ∗
        ptsToUninit selfPtr 928 ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗
        StatesRecvArmSimpleAux.MsgPayloadOwn msgPtr dqMsg msg.payload ∗
        m.Heap physAvail slotsAvail ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (statesRecvStackNeed deps contracts) ∗
        StatesRecvArmSimpleAux.RecvPostOut m.Heap m.Block outPtr selfPtr
          (States.recv K (.headerReceived s) msg) (MessageOwn msgPtr dqMsg msg)
          (LogFilterOff pl dqLog logVal) physAvail slotsAvail 0 0) := by
  have hven7c : (shiftAtomPl pl statesRecvAtom.id hdrRecvEntrySubAtom.id 0x674).veneerAt
      hdrRecvEntrySubAtom.id 0x7c = none := shiftAtomPl_veneer_none rfl (ven_statesRecv hpl 0x6f0)
  have hrS : rS = { rS with sp := rb.sp - 0x10a0#64 } := by cases rS; dsimp only at hrspS ⊢; subst hrspS; rfl
  rw [hrS]; unfold FrameSavedOwn
  have h760 := sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := 1888) (sz := 0x180) (by decide) (by decide) (by decide) (by decide)
  sym_steps 2
  sym_call (liftAtom (deps.drop_sorted_set16_ok ((rb.sp - 0x10a0#64) + 1888#64)
    s.receiving_ek.pts physAvail slotsAvail hpts16) (by decide))
  refine reaches_open_exists fun physAfter => ?_
  refine reaches_pure_focus (φ := physAvail ≤ physAfter)
    (hperm := by sep_frame; try exact Entails.rfl) fun hpa_le => ?_
  sym_steps 1
  have hpc_ret : (shiftAtomPl pl statesRecvAtom.id hdrRecvEntrySubAtom.id 0x674).atomAddr
      hdrRecvEntrySubAtom.id + 0x2710#64 = pl.atomAddr statesRecvAtom.id + 0x2d84#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc_ret]
  sep_rw [reclaim_drop710_a (rb.sp - 0x10a0#64) rCap rPtr mCap mPtr]
  sep_rw [reclaim_drop710_b (rb.sp - 0x10a0#64) hCap hPtr s.uc.epoch]
  sep_rw [reclaim_drop710_c (rb.sp - 0x10a0#64)]
  sep_rw [reclaim_prologue_frame (rb.sp - 0x10a0#64) spill424 w1b0 s.uc.epoch w1c0 w1c8 b1d0 b1e0 w200 b210 b390
    hspill hb1d0 hb1e0 hb210 hb390]
  have hmsg_eq := messageOwn_eq msgPtr dqMsg msg
  have hpack_err := pack_recvPostOut_epochErr (F := F) m.Heap m.Block outPtr selfPtr msg.epoch
    pad7 pad8 tail928 (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail 0 0 physAfter slotsAvail
    hrecv (Nat.le_trans (Nat.sub_le _ _) hpa_le) (Nat.sub_le _ _) hout_bnd hp7 hp8 ht928
  have hpost :
      ((ptsToU64 outPtr .full vecNoneNicheWord ∗
        ptsToU8 (outPtr + 8#64) .full 4#8 ∗ ptsTo (outPtr + 9#64) .full pad7 ∗
        ptsToU64 (outPtr + 0x10#64) .full msg.epoch ∗
        ptsTo (outPtr + 0x18#64) .full pad8 ∗ ptsTo (outPtr + 0x20#64) .full tail928) ∗
       ptsToUninit selfPtr 928 ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗
       StatesRecvArmSimpleAux.MsgPayloadOwn msgPtr dqMsg msg.payload ∗
       m.Heap physAfter slotsAvail ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal) ⊢
      StatesRecvArmSimpleAux.RecvPostOut m.Heap m.Block outPtr selfPtr
        (States.recv K (.headerReceived s) msg) (MessageOwn msgPtr dqMsg msg)
        (LogFilterOff pl dqLog logVal) physAvail slotsAvail 0 0 := by
    have hm_fold : (ptsToU64 msgPtr dqMsg msg.epoch ∗
        StatesRecvArmSimpleAux.MsgPayloadOwn msgPtr dqMsg msg.payload) ⊢
        MessageOwn msgPtr dqMsg msg := by
      rw [hmsg_eq]; exact pure_sepConj_intro_left hmsg48 Entails.rfl
    have hl_fold : ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ⊢
        LogFilterOff pl dqLog logVal := pure_sepConj_intro_left hlog_le Entails.rfl
    sep_rw [hm_fold]; sep_rw [hl_fold]
    exact Entails.trans (by sep_perm) hpack_err
  exact states_recv_apply_ret rb (statesRecvStackNeed deps contracts) hsp16 hsp_bnd hstk hcode
    (postOut := _) (by unfold FrameSavedOwn; sep_rw [hpost]; sep_frame) rfl

/-! ## 3. Arm 2: `arm_headerReceived_ok` (`tagWord = 8#64`, `0x0674`) -/

theorem arm_headerReceived_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (_hwf : StatesWf (.headerReceived s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.headerReceived s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.headerReceived s))
        (statesRecvSlotsNeed deps contracts (.headerReceived s))
        (statesRecvStackNeed deps contracts)) := by
  have hcode := codeCtx_statesRecv hctx
  have hstk := stackNeed_ge_frame deps contracts
  rcases callee_simple_stack_bounds deps contracts with ⟨hdeal_sub, _, hdropSet_sub, _, _, _, _⟩
  refine states_recv_arm_enter deps contracts outPtr selfPtr msgPtr dqLog logVal
    (.headerReceived s) msg (MessageOwn msgPtr dqMsg msg)
    (∃ₛ tail : List (BitVec 8), ⌜tail.length = 440⌝ ∗
      UnchunkedHeaderReceivedOwn m.Block (selfPtr + 8#64) .full s.uc ∗
      PolyDecoderOwn m.Block (selfPtr + 0x58#64) .full s.receiving_ek ∗
      ptsTo (selfPtr + 0x1e8#64) .full tail)
    8#64 0x0674#64 physAvail slotsAvail hctx (by unfold ValidRecvTagEntry; decide)
    (by
      unfold StatesOwn; apply sepExists_elim; intro tail
      apply pure_sepConj_elim_left; rintro ⟨_, htl⟩
      exact sepConj_mono_right _
        (Entails.trans (pure_sepConj_intro_left htl Entails.rfl)
          (sepExists_intro
            (fun tl => ⌜tl.length = 440⌝ ∗
              UnchunkedHeaderReceivedOwn m.Block (selfPtr + 8#64) .full s.uc ∗
              PolyDecoderOwn m.Block (selfPtr + 0x58#64) .full s.receiving_ek ∗
              ptsTo (selfPtr + 0x1e8#64) .full tl) tail))) ?_
  intro rb hsp16 _ hout_al hout_bnd _ hself_al hself_bnd
    _ hmsg_al hmsg_bnd _ _ _ hlog_le
    w8 w9 w10 w11 ps0 spill424 w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
    hspill hb1d0 hb1e0 hb210 hb390 hsp_bnd
  rcases spF_bounds hsp16 hsp_bnd with ⟨hspF_bnd, hspF16⟩
  have h710_bnd : ((rb.sp - 0x10a0#64) + 0x710#64).toNat + 480 ≤ 2 ^ 64 :=
    (sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := 0x710) (sz := 480)
      (by decide) (by decide) (by decide) (by decide)).1
  have hself8_bnd : (selfPtr + 8#64).toNat + 480 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 8) (n2 := 480) (by omega)
  refine reaches_open_exists fun tail => ?_
  refine reaches_pure_focus (φ := tail.length = 440) (hperm := by sep_frame; try exact Entails.rfl) fun htail => ?_
  unfold UnchunkedHeaderReceivedOwn
  refine reaches_pure_focus (φ := (selfPtr + 8#64).toNat + 0x50 ≤ 2 ^ 64) (hperm := by sep_frame; try exact Entails.rfl) fun _ => ?_
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  let msgFull := MessageOwn msgPtr dqMsg msg
  have hmsg_eq := messageOwn_eq msgPtr dqMsg msg; rw [hmsg_eq]
  refine reaches_pure_focus (φ := msgPtr.toNat + 0x30 ≤ 2 ^ 64) (hperm := by sep_frame; try exact Entails.rfl) fun hmsg48 => ?_
  -- Relocate `auth` (`48` B), `hdr` (`24` B), and `receiving_ek` (`400` B) for `bl memcpy` (`0x0680`)
  refine reaches_reloc_focus (ptr := selfPtr + 8#64) (relocatable_authenticatorOwn m.Block s.uc.auth)
    (add_ofNat_bound (n1 := 8) (n2 := 48) (by omega)) (hperm := by sep_frame; try exact Entails.rfl)
    fun bsAuth Hauth hbsAuth hrecAuth => ?_
  refine reaches_reloc_focus (ptr := selfPtr + 56#64) (relocatable_spqrByteVecOwn m.Block s.uc.hdr)
    (add_ofNat_bound (n1 := 56) (n2 := 24) (by omega)) (hperm := by sep_frame; try exact Entails.rfl)
    fun bsHdr Hhdr hbsHdr hrecHdr => ?_
  refine reaches_reloc_focus (ptr := selfPtr + 88#64) (relocatable_polyDecoderOwn m.Block s.receiving_ek)
    (add_ofNat_bound (n1 := 88) (n2 := 400) (by omega)) (hperm := by sep_frame; try exact Entails.rfl)
    fun bsDec Hdec hbsDec hrecDec => ?_
  let full480 := ((bsAuth ++ bsHdr) ++ leBytes64 s.uc.epoch) ++ bsDec
  have hfull480_len : full480.length = 480 := by simp [full480, hbsAuth, hbsHdr, hbsDec]
  have hm_self480 :
      (ptsTo (selfPtr + 8#64) .full bsAuth ∗ ptsTo (selfPtr + 56#64) .full bsHdr ∗
       ptsToU64 (selfPtr + 80#64) .full s.uc.epoch ∗ ptsTo (selfPtr + 88#64) .full bsDec) =
      ptsTo (selfPtr + 8#64) .full full480 := by
    unfold ptsToU64; dsimp only [full480]; simp only [List.append_assoc]
    rw [← ptsTo_merge_off selfPtr 8 56 bsAuth _ (by simp [hbsAuth]) (by simp [hbsAuth, hbsHdr, hbsDec]),
        ← ptsTo_merge_off selfPtr 56 80 bsHdr _ (by simp [hbsHdr]) (by simp [hbsHdr, hbsDec]),
        ← ptsTo_merge_off selfPtr 80 88 (leBytes64 s.uc.epoch) bsDec rfl (by simp [hbsDec])]
  sep_rw [Entails.of_eq hm_self480]
  refine reaches_split_uninit_focus ((rb.sp - 0x10a0#64) + 1808#64) 480 416 ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_subAtom_focus statesRecvAtom hdrRecvEntrySubAtom 0x674 0 hcode rfl
    hdrRecvEntrySubAtom_ok fun hsub liftSym liftAtom => ?_
  have hven0c : (shiftAtomPl pl statesRecvAtom.id hdrRecvEntrySubAtom.id 0x674).veneerAt
      hdrRecvEntrySubAtom.id 0xc = none := shiftAtomPl_veneer_none rfl (ven_statesRecv hpl 0x680)
  have hven48 : (shiftAtomPl pl statesRecvAtom.id hdrRecvEntrySubAtom.id 0x674).veneerAt
      hdrRecvEntrySubAtom.id 0x48 = none := shiftAtomPl_veneer_none rfl (ven_statesRecv hpl 0x6bc)
  have hven5c : (shiftAtomPl pl statesRecvAtom.id hdrRecvEntrySubAtom.id 0x674).veneerAt
      hdrRecvEntrySubAtom.id 0x5c = none := shiftAtomPl_veneer_none rfl (ven_statesRecv hpl 0x6d0)
  have hven70 : (shiftAtomPl pl statesRecvAtom.id hdrRecvEntrySubAtom.id 0x674).veneerAt
      hdrRecvEntrySubAtom.id 0x70 = none := shiftAtomPl_veneer_none rfl (ven_statesRecv hpl 0x6e4)
  have hven7c : (shiftAtomPl pl statesRecvAtom.id hdrRecvEntrySubAtom.id 0x674).veneerAt
      hdrRecvEntrySubAtom.id 0x7c = none := shiftAtomPl_veneer_none rfl (ven_statesRecv hpl 0x6f0)
  unfold FrameSavedOwn EpilogueStageOwn
  sym_steps 3
  sym_call (liftSym (deps.memcpy_ok .full full480))
  have hself_rec :
      (ptsToU64 selfPtr .full 8#64 ∗ ptsTo (selfPtr + 8#64) .full full480 ∗
       ptsTo (selfPtr + 488#64) .full tail) ⊢ |==> ptsToUninit selfPtr 928 := by
    have j1 := bupd_uninit_join_off selfPtr (o1 := 8) (o2 := 488) (n1 := 480) (n2 := 440) (n := 920)
      (bupd_uninit_ptsTo _ full480 hfull480_len) (bupd_uninit_ptsTo _ tail htail)
    exact bupd_uninit_join_zero selfPtr (n1 := 8) (n2 := 920) (n := 928) (bupd_uninit_u64 _ 8#64) j1
  refine reaches_bupd_focus hself_rec ?_ (hperm := by sep_frame; try exact Entails.rfl)
  have hsplit_710 :
      ptsTo ((rb.sp - 0x10a0#64) + 1808#64) .full full480 =
      (ptsTo ((rb.sp - 0x10a0#64) + 1808#64) .full bsAuth ∗
       ptsTo ((rb.sp - 0x10a0#64) + 1856#64) .full bsHdr ∗
       ptsToU64 ((rb.sp - 0x10a0#64) + 1880#64) .full s.uc.epoch ∗
       ptsTo ((rb.sp - 0x10a0#64) + 1888#64) .full bsDec) := by
    unfold ptsToU64; dsimp only [full480]; simp only [List.append_assoc]
    rw [← ptsTo_merge_off (rb.sp - 0x10a0#64) 1808 1856 bsAuth _ (by simp [hbsAuth]) (by simp [hbsAuth, hbsHdr, hbsDec]),
        ← ptsTo_merge_off (rb.sp - 0x10a0#64) 1856 1880 bsHdr _ (by simp [hbsHdr]) (by simp [hbsHdr, hbsDec]),
        ← ptsTo_merge_off (rb.sp - 0x10a0#64) 1880 1888 (leBytes64 s.uc.epoch) bsDec rfl (by simp [hbsDec])]
  rw [hsplit_710]
  -- `0x684..0x690`: load `s.uc.epoch` (`[sp+0x758]`) & `msg.epoch` (`[x23]`), `cmp`, store `[sp+0x1b8]`
  sym_steps 4
  by_cases hgt : s.uc.epoch < msg.epoch
  · -- Branch 1: `s.uc.epoch < msg.epoch` -> drop 3 byte vecs + `SortedSetSliceOwn` (`16` sets) -> `0x2d84`
    have hrecv : States.recv K (.headerReceived s) msg = .error (.err (.epochOutOfRange msg.epoch)) := by
      unfold States.recv; change (if s.uc.epoch < msg.epoch then _ else _) = _; simp only [hgt, ↓reduceIte]
    have hd_ls : decide (msg.epoch ≤ s.uc.epoch) = false := (epoch_gt_decide hgt).2.2.1
    sym_steps 1
    -- Reconstruct `auth`, `hdr`, and `receiving_ek` at `spF + 1808..2288`
    have ha710 := hrecAuth ((rb.sp - 0x10a0#64) + 1808#64) (add_ofNat_bound (n1 := 1808) (n2 := 48) (by omega))
    have hh740 := hrecHdr ((rb.sp - 0x10a0#64) + 1856#64) (add_ofNat_bound (n1 := 1856) (n2 := 24) (by omega))
    have hd760 := hrecDec ((rb.sp - 0x10a0#64) + 1888#64) (add_ofNat_bound (n1 := 1888) (n2 := 400) (by omega))
    refine Reaches.mono_pre (by sep_rw [ha710]; sep_rw [hh740]; sep_rw [hd760]; exact Entails.rfl) ?_
    unfold AuthenticatorOwn
    refine reaches_pure_focus (φ := ((rb.sp - 0x10a0#64) + 1808#64).toNat + 48 ≤ 2 ^ 64)
      (hperm := by sep_frame; try exact Entails.rfl) fun _ => ?_
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine reaches_drop_vec_off m.Block (rb.sp - 0x10a0#64) 1808 1816 1824 s.uc.auth.rootKey fun rCap rPtr => ?_
    refine reaches_drop_vec_off m.Block (rb.sp - 0x10a0#64) 1832 1840 1848 s.uc.auth.macKey fun mCap mPtr => ?_
    refine reaches_drop_vec_off m.Block (rb.sp - 0x10a0#64) 1856 1864 1872 s.uc.hdr fun hCap hPtr => ?_
    refine reaches_bupd_focus
      (A := PolyDecoderOwn m.Block ((rb.sp - 0x10a0#64) + 1888#64) .full s.receiving_ek)
      (polyDecoder_to_sortedSets m.Block ((rb.sp - 0x10a0#64) + 1888#64) s.receiving_ek) ?_
      (by sep_frame; try exact Entails.rfl)
    refine reaches_pure_focus (φ := s.receiving_ek.pts.length = 16)
      (hperm := by sep_frame; try exact Entails.rfl) fun hpts16 => ?_
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine reaches_prep_epochOutOfRange_out outPtr fun pad7 pad8 tail928 hp7 hp8 ht928 => ?_
    sym_steps 6
    let outDone := ptsToU64 outPtr .full vecNoneNicheWord ∗
      ptsToU8 (outPtr + 8#64) .full 4#8 ∗ ptsTo (outPtr + 9#64) .full pad7 ∗
      ptsToU64 (outPtr + 0x10#64) .full msg.epoch ∗
      ptsTo (outPtr + 0x18#64) .full pad8 ∗ ptsTo (outPtr + 0x20#64) .full tail928
    let baseInv := ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ spill424) ∗
      EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 s.uc.epoch w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 928#64) 0x370 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 2704#64) 0x570 ∗
      FrameSavedOwn rb (statesRecvStackNeed deps contracts) ∗
      ptsToU64 ((rb.sp - 0x10a0#64) + 1808#64) .full rCap ∗ ptsToU64 ((rb.sp - 0x10a0#64) + 1816#64) .full rPtr ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 1824#64) 8 ∗
      ptsToU64 ((rb.sp - 0x10a0#64) + 1832#64) .full mCap ∗ ptsToU64 ((rb.sp - 0x10a0#64) + 1840#64) .full mPtr ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 1848#64) 8 ∗
      ptsToU64 ((rb.sp - 0x10a0#64) + 1856#64) .full hCap ∗ ptsToU64 ((rb.sp - 0x10a0#64) + 1864#64) .full hPtr ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 1872#64) 8 ∗
      ptsToU64 ((rb.sp - 0x10a0#64) + 1880#64) .full s.uc.epoch ∗
      SortedSetSliceOwn m.Block ((rb.sp - 0x10a0#64) + 1888#64) .full s.receiving_ek.pts ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 2272#64) 16 ∗ ptsToUninit ((rb.sp - 0x10a0#64) + 2288#64) 416 ∗
      outDone ∗ ptsToUninit selfPtr 928 ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗
      StatesRecvArmSimpleAux.MsgPayloadOwn msgPtr dqMsg msg.payload ∗
      m.Heap physAvail slotsAvail ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal
    -- Continuation 3 (`0x6e8`): drop `SortedSetSliceOwn` (`16` sets) and jump to `0x2d84`
    let postErr : BitVec 64 → SepProp := fun pc' =>
      ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (statesRecvStackNeed deps contracts) ∗
        StatesRecvArmSimpleAux.RecvPostOut m.Heap m.Block outPtr selfPtr
          (States.recv K (.headerReceived s) msg) msgFull (LogFilterOff pl dqLog logVal) physAvail slotsAvail 0 0
    have hset_cont : ∀ rS : MachineRegs, rS.sp = rb.sp - 0x10a0#64 →
        Reaches onExit ((shiftAtomPl pl statesRecvAtom.id hdrRecvEntrySubAtom.id 0x674).atomAddr hdrRecvEntrySubAtom.id + 0x74#64)
          ((CodeAtomLoaded hdrRecvEntrySubAtom (shiftAtomPl pl statesRecvAtom.id hdrRecvEntrySubAtom.id 0x674) ∗ ctx) ∗
           regsOwn rS ∗ baseInv) postErr :=
      fun rS hrspS => hdr_drop_set_cont deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal
        s msg physAvail slotsAvail rb rS spill424 w1b0 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
        rCap rPtr mCap mPtr hCap hPtr pad7 pad8 tail928 hcode hpl hstk hdropSet_sub hsp16 hsp_bnd
        hout_bnd hlog_le hmsg48 hpts16 hspill hb1d0 hb1e0 hb210 hb390 hp7 hp8 ht928 hrecv liftAtom hsub hrspS
    -- Continuation 2 (`0x6d4`): drop `hCap / hPtr` then `hset_cont`
    have hh_cont : ∀ rH : MachineRegs, rH.sp = rb.sp - 0x10a0#64 →
        Reaches onExit ((shiftAtomPl pl statesRecvAtom.id hdrRecvEntrySubAtom.id 0x674).atomAddr hdrRecvEntrySubAtom.id + 0x60#64)
          ((CodeAtomLoaded hdrRecvEntrySubAtom (shiftAtomPl pl statesRecvAtom.id hdrRecvEntrySubAtom.id 0x674) ∗ ctx) ∗
           regsOwn rH ∗ DropVecSlot m.Block hCap hPtr ∗ baseInv) postErr := by
      intro rH hrspH
      have hrH : rH = { rH with sp := rb.sp - 0x10a0#64 } := by cases rH; dsimp only at hrspH ⊢; subst hrspH; rfl
      rw [hrH]; dsimp only [baseInv]; unfold FrameSavedOwn
      by_cases hh0 : hCap = 0#64
      · subst hh0; unfold DropVecSlot; simp only [↓reduceIte]
        sym_steps 2; refine reaches_bind_regs fun rCur hrCur => ?_
        exact Reaches.mono_pre (by dsimp only [baseInv]; unfold FrameSavedOwn; sep_frame) (hset_cont rCur (by rw [hrCur]))
      · have hbeq_h : (hCap == 0#64) = false := beq_false_of_ne hh0
        unfold DropVecSlot; simp only [hh0, ↓reduceIte]
        refine reaches_pure_focus (φ := hPtr ≠ 0#64) (hperm := by sep_frame; try exact Entails.rfl) fun hh_nz => ?_
        sym_steps 4
        sym_call (liftSym (deps.dealloc_no_refund_ok hPtr hCap.toNat physAvail slotsAvail))
        refine reaches_bind_regs2 fun rCur hrCur => ?_
        exact Reaches.mono_pre (by dsimp only [baseInv]; unfold FrameSavedOwn; sep_frame) (hset_cont rCur (by rw [hrCur]))
    -- Continuation 1 (`0x6c0`): drop `mCap / mPtr` then `hh_cont`
    have hm_cont : ∀ rM : MachineRegs, rM.sp = rb.sp - 0x10a0#64 →
        Reaches onExit ((shiftAtomPl pl statesRecvAtom.id hdrRecvEntrySubAtom.id 0x674).atomAddr hdrRecvEntrySubAtom.id + 0x4c#64)
          ((CodeAtomLoaded hdrRecvEntrySubAtom (shiftAtomPl pl statesRecvAtom.id hdrRecvEntrySubAtom.id 0x674) ∗ ctx) ∗
           regsOwn rM ∗ DropVecSlot m.Block mCap mPtr ∗ DropVecSlot m.Block hCap hPtr ∗ baseInv) postErr := by
      intro rM hrspM
      have hrM : rM = { rM with sp := rb.sp - 0x10a0#64 } := by cases rM; dsimp only at hrspM ⊢; subst hrspM; rfl
      rw [hrM]; dsimp only [baseInv]; unfold FrameSavedOwn
      by_cases hm0 : mCap = 0#64
      · subst hm0; unfold DropVecSlot; simp only [↓reduceIte]
        sym_steps 2; refine reaches_bind_regs fun rCur hrCur => ?_
        exact Reaches.mono_pre (by dsimp only [baseInv]; unfold FrameSavedOwn DropVecSlot; sep_frame) (hh_cont rCur (by rw [hrCur]))
      · have hbeq_m : (mCap == 0#64) = false := beq_false_of_ne hm0
        unfold DropVecSlot; simp only [hm0, ↓reduceIte]
        refine reaches_pure_focus (φ := mPtr ≠ 0#64) (hperm := by sep_frame; try exact Entails.rfl) fun hm_nz => ?_
        sym_steps 4
        sym_call (liftSym (deps.dealloc_no_refund_ok mPtr mCap.toNat physAvail slotsAvail))
        refine reaches_bind_regs2 fun rCur hrCur => ?_
        exact Reaches.mono_pre (by dsimp only [baseInv]; unfold FrameSavedOwn DropVecSlot; sep_frame) (hh_cont rCur (by rw [hrCur]))
    -- Drop `rCap / rPtr` (`0x6b0..0x6bc`) then `hm_cont`
    by_cases hr0 : rCap = 0#64
    · subst hr0; unfold DropVecSlot; simp only [↓reduceIte]
      sym_steps 1; refine reaches_bind_regs fun rCur hrCur => ?_
      exact Reaches.mono_pre
        (by dsimp only [baseInv]; unfold EpilogueStageOwn FrameSavedOwn DropVecSlot outDone ptsToU64 ptsToU8 vecNoneNicheWord; sep_frame)
        (hm_cont rCur (by rw [hrCur]))
    · have hbeq_r : (rCap == 0#64) = false := beq_false_of_ne hr0
      unfold DropVecSlot; simp only [hr0, ↓reduceIte]
      refine reaches_pure_focus (φ := rPtr ≠ 0#64) (hperm := by sep_frame; try exact Entails.rfl) fun hr_nz => ?_
      sym_steps 3
      sym_call (liftSym (deps.dealloc_no_refund_ok rPtr rCap.toNat physAvail slotsAvail))
      refine reaches_bind_regs3 fun rCur hrCur => ?_
      exact Reaches.mono_pre
        (by dsimp only [baseInv]; unfold EpilogueStageOwn FrameSavedOwn DropVecSlot outDone ptsToU64 ptsToU8 vecNoneNicheWord; sep_frame)
        (hm_cont rCur (by rw [hrCur]))
  · -- Branch 2: `msg.epoch ≤ s.uc.epoch` -> `0xa34..0xad4 -> 0x2ccc` returning `(.headerReceived s, none)`
    have hrecv : States.recv K (.headerReceived s) msg = .ok { key := none, state := .headerReceived s } := by
      unfold States.recv; change (if s.uc.epoch < msg.epoch then _ else _) = _; simp only [hgt, ↓reduceIte]
    have hd_ls : decide (msg.epoch ≤ s.uc.epoch) = true := epoch_le_decide hgt
    sym_steps 1
    have hpc_a34 : (shiftAtomPl pl statesRecvAtom.id hdrRecvEntrySubAtom.id 0x674).atomAddr
        hdrRecvEntrySubAtom.id + 0x3c0#64 = pl.atomAddr statesRecvAtom.id + 0xa34#64 := by
      rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc_a34]
    rcases bs_split (bs := bsDec) (n1 := 368) (n2 := 32) (by omega) with ⟨mid368, hi32, hmid368, hhi32, rfl⟩
    rcases words448_of_hdr s.uc.epoch (lo72 := bsAuth ++ bsHdr) (mid368 := mid368)
      (by simp [hbsAuth, hbsHdr]) hmid368 with ⟨u, hu_w72, hu_eq⟩
    rcases bs_words4 hhi32 with ⟨d0, d8, d16, d24, rfl⟩
    have hm_710 :
        (ptsTo ((rb.sp - 0x10a0#64) + 1808#64) .full bsAuth ∗
         ptsTo ((rb.sp - 0x10a0#64) + 1856#64) .full bsHdr ∗
         ptsToU64 ((rb.sp - 0x10a0#64) + 1880#64) .full s.uc.epoch ∗
         ptsTo ((rb.sp - 0x10a0#64) + 1888#64) .full (mid368 ++ (leBytes64 d0 ++ (leBytes64 d8 ++ (leBytes64 d16 ++ leBytes64 d24))))) =
        (Words448OwnOff (rb.sp - 0x10a0#64) 0x710 u ∗
         ptsToU64 ((rb.sp - 0x10a0#64) + 2256#64) .full d0 ∗
         ptsToU64 ((rb.sp - 0x10a0#64) + 2264#64) .full d8 ∗
         ptsToU64 ((rb.sp - 0x10a0#64) + 2272#64) .full d16 ∗
         ptsToU64 ((rb.sp - 0x10a0#64) + 2280#64) .full d24) := by
      rw [words448OwnOff_eq (rb.sp - 0x10a0#64) 0x710 u, ← hu_eq]
      unfold ptsToU64; simp only [List.append_assoc]
      rw [← ptsTo_merge_off (rb.sp - 0x10a0#64) 1888 2256 mid368 _ (by simp [hmid368]) (by simp [hmid368]),
          ← ptsTo_merge_off (rb.sp - 0x10a0#64) 2256 2264 (leBytes64 d0) _ rfl (by simp),
          ← ptsTo_merge_off (rb.sp - 0x10a0#64) 2264 2272 (leBytes64 d8) _ rfl (by simp),
          ← ptsTo_merge_off (rb.sp - 0x10a0#64) 2272 2280 (leBytes64 d16) _ rfl (by simp),
          ← ptsTo_merge_off (rb.sp - 0x10a0#64) 1808 1856 bsAuth _ (by simp [hbsAuth]) (by simp [hbsAuth, hbsHdr, hmid368]),
          ← ptsTo_merge_off (rb.sp - 0x10a0#64) 1856 1880 bsHdr _ (by simp [hbsHdr]) (by simp [hbsHdr, hmid368]),
          ← ptsTo_merge_off (rb.sp - 0x10a0#64) 1880 1888 (leBytes64 s.uc.epoch) _ rfl (by simp [hmid368])]
      simp only [Carbon.sepConj_assoc]
    sep_rw [Entails.of_eq hm_710]
    refine reaches_subAtom_focus statesRecvAtom hdrCt2JoinSubAtom 0xa34 0 hcode rfl
      hdrCt2JoinSubAtom_ok fun hsubJ _ _ => ?_
    unfold Words448OwnOff
    sym_steps 10; try simp only [Nat.reduceAdd]
    sym_steps 10; try simp only [Nat.reduceAdd]
    sym_steps 10; try simp only [Nat.reduceAdd]
    sym_steps 11; try simp only [Nat.reduceAdd]
    refine reaches_bind_regs fun rCur hrCur => ?_
    have hpc_ep : (shiftAtomPl pl statesRecvAtom.id hdrCt2JoinSubAtom.id 0xa34).atomAddr
        hdrCt2JoinSubAtom.id + 0x2298#64 = pl.atomAddr statesRecvAtom.id + 0x2ccc#64 := by
      rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc_ep]
    have h710_rec :
        (Words448OwnOff (rb.sp - 0x10a0#64) 0x710 u ∗
         ptsToU64 ((rb.sp - 0x10a0#64) + 2256#64) .full d0 ∗
         ptsToU64 ((rb.sp - 0x10a0#64) + 2264#64) .full d8 ∗
         ptsToU64 ((rb.sp - 0x10a0#64) + 2272#64) .full d16 ∗
         ptsToU64 ((rb.sp - 0x10a0#64) + 2280#64) .full d24 ∗
         ptsToUninit ((rb.sp - 0x10a0#64) + 2288#64) 416) ⊢
          |==> ptsToUninit ((rb.sp - 0x10a0#64) + 0x710#64) 0x380 := by
      have k0 := bupd_uninit_join_off (rb.sp - 0x10a0#64) (o1 := 2280) (o2 := 2288) (n1 := 8) (n2 := 416) (n := 424) (bupd_uninit_u64 _ d24) (bupd_intro _)
      have k1 := bupd_uninit_join_off (rb.sp - 0x10a0#64) (o1 := 2272) (o2 := 2280) (n1 := 8) (n2 := 424) (n := 432) (bupd_uninit_u64 _ d16) k0
      have k2 := bupd_uninit_join_off (rb.sp - 0x10a0#64) (o1 := 2264) (o2 := 2272) (n1 := 8) (n2 := 432) (n := 440) (bupd_uninit_u64 _ d8) k1
      have k3 := bupd_uninit_join_off (rb.sp - 0x10a0#64) (o1 := 2256) (o2 := 2264) (n1 := 8) (n2 := 440) (n := 448) (bupd_uninit_u64 _ d0) k2
      exact bupd_uninit_join_off (rb.sp - 0x10a0#64) (o1 := 1808) (o2 := 2256) (n1 := 448) (n2 := 448) (n := 896)
        (words448OwnOff_reclaim (rb.sp - 0x10a0#64) 0x710 u) k3
    refine reaches_bupd_focus h710_rec ?_
      (by unfold Words448OwnOff; try simp only [Nat.reduceAdd]; sep_frame; try exact Entails.rfl)
    refine reaches_bupd_focus
      (bupd_uninit_ptsTo (rb.sp - 0x10a0#64) (leBytes64 0#64 ++ spill424) (by simp [hspill]) :
        ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ spill424) ⊢ |==> ptsToUninit (rb.sp - 0x10a0#64) 0x1b0) ?_
      (hperm := by sep_frame; try exact Entails.rfl)
    refine Reaches.mono_pre ?_
      (states_recv_ok_epilogue deps rb rCur (statesRecvStackNeed deps contracts) outPtr
        d8 s.uc.epoch d0 u.w8 b1d0 b1e0 w200 b210 b390
        (rest := ((Hauth ∗ Hhdr) ∗ Hdec) ∗ ptsToUninit selfPtr 928 ∗ msgFull ∗
          m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
        hsp16 hsp_bnd hstk (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
        hout_al hout_bnd hb1d0 hb1e0 hb210 hb390 hcode (ven_statesRecv hpl 0x2d5c)
        (pack_recvPostOut_ok_none m.Heap m.Block outPtr selfPtr rCur
          d8 s.uc.epoch d0 u.w8 b1d0 b1e0 w200 b210 b390 (.headerReceived s)
          msgFull (LogFilterOff pl dqLog logVal) physAvail slotsAvail 0 0 physAvail slotsAvail
          hrecv (by rw [hrCur]; dsimp only; decide) (Nat.sub_le _ _) (Nat.sub_le _ _) hout_bnd hb1d0 ?_))
    · rw [← merge_epilogue_upper_uninit (rb.sp - 0x10a0#64)]
      unfold FrameSavedOwn EpilogueStageOwn LogFilterOff ptsToU64
      dsimp only [msgFull]; rw [hmsg_eq]
      exact Entails.trans (pure_sepConj_intro_left hmsg48
        (pure_sepConj_intro_left hlog_le Entails.rfl)) (by sep_frame)
    · have h448 := epilogueStateBytes_eq_448 rCur d8 s.uc.epoch d0 u.w8 b1e0 w200 b210 b390 u
        (by
          rw [hrCur]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hu_w72.symm, rfl, rfl, rfl, rfl,
                 rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                 rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      have hx21_cur : rCur.x21 = 8#64 := by rw [hrCur]; rfl
      have hx28_cur : rCur.x28 = d16 := by rw [hrCur]
      have hx20_cur : rCur.x20 = d24 := by rw [hrCur]
      have hlen_ep := epilogueStateBytes_length rCur d8 s.uc.epoch d0 u.w8 b1e0 w200 b210 b390 hb1e0 hb210 hb390
      refine pack_tagged_statesOwn m.Block outPtr 8#64 480 (.headerReceived s) _ full480 ((Hauth ∗ Hhdr) ∗ Hdec)
        hlen_ep (by decide) hfull480_len
        (by
          rw [h448, hx21_cur, hx28_cur, hx20_cur]
          simpa only [full480, ← hu_eq, List.append_assoc] using take488_of_448 8#64 d0 d8 d16 d24 u _)
        ?_
      unfold StatesOwn UnchunkedHeaderReceivedOwn; dsimp only [Nat.reduceAdd]
      refine Entails.trans ?_ (sepExists_intro
        (fun tl => ⌜outPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tl.length = 440⌝ ∗
          ptsToU64 outPtr .full 8#64 ∗
          (⌜(outPtr + 8#64).toNat + 0x50 ≤ 2 ^ 64⌝ ∗
           AuthenticatorOwn m.Block (outPtr + 8#64) .full s.uc.auth ∗
           SpqrByteVecOwn m.Block ((outPtr + 8#64) + 0x30#64) .full s.uc.hdr ∗
           ptsToU64 ((outPtr + 8#64) + 0x48#64) .full s.uc.epoch) ∗
          PolyDecoderOwn m.Block (outPtr + 0x58#64) .full s.receiving_ek ∗
          ptsTo (outPtr + 0x1e8#64) .full tl)
        ((epilogueStateBytes rCur d8 s.uc.epoch d0 u.w8 b1e0 w200 b210 b390).drop 488))
      refine pure_sepConj_intro_left ⟨by omega, by simp [hlen_ep]⟩ ?_
      have hout_split :
          ptsTo (outPtr + 8#64) .full full480 =
          (ptsTo (outPtr + 8#64) .full bsAuth ∗
           ptsTo ((outPtr + 8#64) + 0x30#64) .full bsHdr ∗
           ptsToU64 (((outPtr + 8#64) + 0x48#64)) .full s.uc.epoch ∗
           ptsTo (outPtr + 0x58#64) .full (mid368 ++ (leBytes64 d0 ++ (leBytes64 d8 ++ (leBytes64 d16 ++ leBytes64 d24))))) := by
        unfold ptsToU64; dsimp only [full480]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, List.append_assoc]
        rw [← ptsTo_merge_off outPtr 8 56 bsAuth _ (by simp [hbsAuth]) (by simp [hbsAuth, hbsHdr, hmid368]),
            ← ptsTo_merge_off outPtr 56 80 bsHdr _ (by simp [hbsHdr]) (by simp [hbsHdr, hmid368]),
            ← ptsTo_merge_off outPtr 80 88 (leBytes64 s.uc.epoch) _ rfl (by simp [hmid368])]
      rw [hout_split]
      have ha_out := hrecAuth (outPtr + 8#64) (add_ofNat_bound (n1 := 8) (n2 := 48) (by omega))
      have hh_out := hrecHdr ((outPtr + 8#64) + 0x30#64) (by
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        exact add_ofNat_bound (n1 := 56) (n2 := 24) (by omega))
      have hd_out := hrecDec (outPtr + 0x58#64) (add_ofNat_bound (n1 := 88) (n2 := 400) (by omega))
      have hb_uc : (outPtr + 8#64).toNat + 0x50 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 8) (n2 := 80) (by omega)
      have hbuild :
          (((ptsTo (outPtr + 8#64) .full bsAuth ∗ Hauth) ∗
            ((ptsTo ((outPtr + 8#64) + 0x30#64) .full bsHdr ∗ Hhdr) ∗
             ptsToU64 ((outPtr + 8#64) + 0x48#64) .full s.uc.epoch)) ∗
           (ptsTo (outPtr + 0x58#64) .full (mid368 ++ (leBytes64 d0 ++ (leBytes64 d8 ++ (leBytes64 d16 ++ leBytes64 d24)))) ∗ Hdec)) ⊢
          ((⌜(outPtr + 8#64).toNat + 0x50 ≤ 2 ^ 64⌝ ∗
            AuthenticatorOwn m.Block (outPtr + 8#64) .full s.uc.auth ∗
            SpqrByteVecOwn m.Block ((outPtr + 8#64) + 0x30#64) .full s.uc.hdr ∗
            ptsToU64 ((outPtr + 8#64) + 0x48#64) .full s.uc.epoch) ∗
           PolyDecoderOwn m.Block (outPtr + 0x58#64) .full s.receiving_ek) := by
        refine sepConj_mono ?_ hd_out
        exact Entails.trans (sepConj_mono ha_out (sepConj_mono hh_out Entails.rfl))
          (pure_sepConj_intro_left hb_uc Entails.rfl)
      let bsDec' := mid368 ++ (leBytes64 d0 ++ (leBytes64 d8 ++ (leBytes64 d16 ++ leBytes64 d24)))
      let tailDrop := (epilogueStateBytes rCur d8 s.uc.epoch d0 u.w8 b1e0 w200 b210 b390).drop 488
      have hstep :
          (ptsToU64 outPtr .full 8#64 ∗
           (((ptsTo (outPtr + 8#64) .full bsAuth ∗ Hauth) ∗
             ((ptsTo ((outPtr + 8#64) + 0x30#64) .full bsHdr ∗ Hhdr) ∗
              ptsToU64 ((outPtr + 8#64) + 0x48#64) .full s.uc.epoch)) ∗
            (ptsTo (outPtr + 0x58#64) .full bsDec' ∗ Hdec)) ∗
           ptsTo (outPtr + 0x1e8#64) .full tailDrop) ⊢
          (ptsToU64 outPtr .full 8#64 ∗
           (⌜(outPtr + 8#64).toNat + 0x50 ≤ 2 ^ 64⌝ ∗
            AuthenticatorOwn m.Block (outPtr + 8#64) .full s.uc.auth ∗
            SpqrByteVecOwn m.Block ((outPtr + 8#64) + 0x30#64) .full s.uc.hdr ∗
            ptsToU64 ((outPtr + 8#64) + 0x48#64) .full s.uc.epoch) ∗
           PolyDecoderOwn m.Block (outPtr + 0x58#64) .full s.receiving_ek ∗
           ptsTo (outPtr + 0x1e8#64) .full tailDrop) :=
        sepConj_mono_right _ (Entails.trans (sepConj_mono hbuild Entails.rfl)
          (Entails.of_eq (Carbon.sepConj_assoc _ _ _)))
      change (ptsToU64 outPtr .full 8#64 ∗
          ((ptsTo (outPtr + 8#64) .full bsAuth ∗ ptsTo ((outPtr + 8#64) + 0x30#64) .full bsHdr ∗
            ptsToU64 ((outPtr + 8#64) + 0x48#64) .full s.uc.epoch ∗
            ptsTo (outPtr + 0x58#64) .full bsDec') ∗ ((Hauth ∗ Hhdr) ∗ Hdec)) ∗
          ptsTo (outPtr + 0x1e8#64) .full tailDrop) ⊢ _
      exact Entails.trans (by dsimp only [bsDec', tailDrop]; sep_perm) hstep

end LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleHdr
