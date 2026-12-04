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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm7a
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm7c
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 7 `Ok` Stage Tail (`StatesFromPbArm7f`)

Proves slice-merge lemmas (`arm7_merge_250`, `arm7_merge_360`, `arm7_merge_770`) and the post-stage
tail `arm7_ok_tail_1e70` (`0x1e70..0x1ecc -> 0x26d0`) for jump-table Arm `7` (`ct1Sampled`) in
`LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm7f

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_append
)
open Carbon.Pure (readSlice writeSlice readSlice_length)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  PolyEncoder PolyDecoder V1State States spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Spqr.StatesDefs (StatesResultOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  statesFromPbAtom SpqrStatesFromPbPlacement SpqrStatesFromPbDeps
  add_ofNat_bound
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (
  reaches_bupd_in reaches_rw_in forget_u64
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (
  polyEncTag64 PolyEncCoreHeap PolyDecCoreHeap
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (
  shiftStatesAt shiftStatesAt_addr flatMap_leBytes32_len statesCodeAtomLoaded_subslice
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (
  SretWritten OkStageOwn OkStageGaps exec_ok_26d0
  leBytes64_word64_readSlice8 leBytes128_word128_readSlice16
  leBytes128_word128_readSlice32_lo leBytes128_word128_readSlice32_hi
  leBytes128_word128_readSlice32_pair readSlice_adj_append
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ArmEntryBounds)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  statesFromPbPhysNeed statesFromPbSlotsNeed statesSubStackNeed
  CsStatesFrame StatesCalleeSavedSlots StatesPostGoal
  csStatesFrame_step csStatesFrame_call
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm7a (
  bupd_uninit_pts bupd_uninit_pair
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm7c (
  writeSlice_0_then_15_of_23 arm7_sret_enc_bytes_eq arm7_pack_ok
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

private def arm7TailStageWords : List (BitVec 32) :=
  [0x910e43e8#32, 0xaa1b03e9#32, 0x3dc007e4#32, 0x91052108#32, 0xa946fbf2#32, 0xad400500#32, 0xf9427fe8#32,
   0xa9449be7#32, 0x3dc00fe3#32, 0xa945efe3#32, 0xf94007e4#32, 0xf9403ff1#32, 0xf9405bf0#32, 0xf9407fec#32,
   0xf94017e5#32, 0x3d81dfe0#32, 0x3d81e3e1#32, 0xa9498bef#32, 0xf903cbe8#32, 0xa94807e0#32, 0xa94cabeb#32,
   0xa94e3bed#32, 0x14000201#32]

private def arm7TailStageAtom : CodeAtom :=
  { id := { unit := "_spqr_arm7Tail", idx := 0 }, align := 4,
    bytes := arm7TailStageWords.flatMap leBytes32, relocs := [] }

set_option maxRecDepth 65536 in
private theorem codeAtomLoaded_arm7TailStage {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded arm7TailStageAtom (shiftStatesAt pl 0x1e74#64) :=
  statesCodeAtomLoaded_subslice (off := 0x1e74) (nw := 23) (by omega) rfl rfl
    (flatMap_leBytes32_len arm7TailStageWords) (by decide) (by omega) (by decide)

theorem with_cur_rb {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp}
    {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (hk : (rbCur : MachineRegs) → rbCur = rb → Reaches onExit pc (ctx ∗ regsOwn rbCur ∗ P) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  hk rb rfl

private theorem writeSlice_0_then_7_of_15 (bs p0 p7 : List (BitVec 8))
    (hbs : bs.length = 15) (hp0 : p0.length = 8) (hp7 : p7.length = 8) :
    writeSlice (writeSlice bs 0 p0) 7 p7 = p0.take 7 ++ p7 := by
  unfold writeSlice
  have hw1 : (bs.take 0 ++ p0 ++ bs.drop (0 + p0.length)).take 7 = p0.take 7 := by
    rw [List.take_zero, List.nil_append, List.take_append_of_le_length (by omega)]
  have hw2 : (bs.take 0 ++ p0 ++ bs.drop (0 + p0.length)).drop (7 + p7.length) = [] := by
    rw [List.take_zero, List.nil_append, List.drop_eq_nil_of_le]
    simp [hbs, hp0, hp7]
  rw [hw1, hw2, List.append_nil]

theorem arm7_merge_250 (sp0 : BitVec 64) (b250_0 b267 dec392 enc392 : List (BitVec 8))
    (hb250 : b250_0.length = 23) (hb267 : b267.length = 9)
    (hdec : dec392.length = 392) (henc : enc392.length = 392) :
    (ptsTo (sp0 + 0x250#64) .full
      (writeSlice (writeSlice b250_0 0 (leBytes128 (word128OfBytesLE (readSlice dec392 1 16) 0))) 15
        (leBytes64 (word64OfBytesLE (readSlice dec392 16 8) 0))) ∗
      ptsTo (sp0 + 0x267#64) .full b267 ∗
      ptsTo (sp0 + 0x270#64) .full
        (leBytes128 (word128OfBytesLE (readSlice enc392 160 16) 0) ++
          leBytes128 (word128OfBytesLE (readSlice enc392 176 16) 0)) ∗
      ptsTo (sp0 + 0x290#64) .full
        (leBytes128 (word128OfBytesLE (readSlice enc392 192 16) 0) ++
          leBytes128 (word128OfBytesLE (readSlice enc392 208 16) 0)) ∗
      ptsTo (sp0 + 0x2b0#64) .full
        (leBytes128 (word128OfBytesLE (readSlice enc392 224 16) 0) ++
          leBytes128 (word128OfBytesLE (readSlice enc392 240 16) 0)) ∗
      ptsTo (sp0 + 0x2d0#64) .full
        (leBytes128 (word128OfBytesLE (readSlice enc392 256 16) 0)) ∗
      ptsTo (sp0 + 0x2e0#64) .full
        (leBytes128 (word128OfBytesLE (readSlice enc392 272 32) 0) ++
          leBytes128 (word128OfBytesLE (readSlice enc392 272 32) 16)) ∗
      ptsTo (sp0 + 0x300#64) .full
        (leBytes128 (word128OfBytesLE (readSlice enc392 304 32) 0) ++
          leBytes128 (word128OfBytesLE (readSlice enc392 304 32) 16)) ∗
      ptsTo (sp0 + 0x320#64) .full
        (leBytes128 (word128OfBytesLE (readSlice enc392 336 32) 0) ++
          leBytes128 (word128OfBytesLE (readSlice enc392 336 32) 16)) ∗
      ptsTo (sp0 + 0x340#64) .full
        (leBytes128 (word128OfBytesLE (readSlice enc392 368 16) 0)) ∗
      ptsToU64 (sp0 + 0x350#64) .full (word64OfBytesLE (readSlice enc392 384 8) 0)) =
      ptsTo (sp0 + 0x250#64) .full ((readSlice dec392 1 23 ++ b267) ++ readSlice enc392 160 232) := by
  dsimp only [ptsToU64]
  rw [leBytes128_word128_readSlice16 dec392 1 (by omega),
    leBytes64_word64_readSlice8 dec392 16 (by omega),
    writeSlice_0_then_15_of_23 b250_0 _ _ hb250 (readSlice_length (by omega)) (readSlice_length (by omega)),
    show (readSlice dec392 1 16).take 15 = readSlice dec392 1 15 by
      unfold readSlice; rw [List.take_take]; simp,
    readSlice_adj_append dec392 1 15 8 (by omega),
    leBytes128_word128_readSlice16 enc392 160 (by omega),
    leBytes128_word128_readSlice16 enc392 176 (by omega),
    leBytes128_word128_readSlice16 enc392 192 (by omega),
    leBytes128_word128_readSlice16 enc392 208 (by omega),
    leBytes128_word128_readSlice16 enc392 224 (by omega),
    leBytes128_word128_readSlice16 enc392 240 (by omega),
    leBytes128_word128_readSlice16 enc392 256 (by omega),
    leBytes128_word128_readSlice32_pair enc392 272 (by omega),
    leBytes128_word128_readSlice32_pair enc392 304 (by omega),
    leBytes128_word128_readSlice32_pair enc392 336 (by omega),
    leBytes128_word128_readSlice16 enc392 368 (by omega),
    leBytes64_word64_readSlice8 enc392 384 (by omega),
    readSlice_adj_append enc392 160 16 16 (by omega),
    readSlice_adj_append enc392 192 16 16 (by omega),
    readSlice_adj_append enc392 224 16 16 (by omega)]
  have hlen : ∀ o n, o + n ≤ 392 → (readSlice enc392 o n).length = n := fun o n _ =>
    readSlice_length (by omega)
  have mstep : ∀ (o1 o2 a1 a2 n1 n2 : Nat) (_ : o1 + n1 = o2) (_ : a1 + n1 = a2) (_ : a2 + n2 ≤ 392),
      (ptsTo (sp0 + BitVec.ofNat 64 o1) .full (readSlice enc392 a1 n1) ∗
        ptsTo (sp0 + BitVec.ofNat 64 o2) .full (readSlice enc392 a2 n2)) =
        ptsTo (sp0 + BitVec.ofNat 64 o1) .full (readSlice enc392 a1 (n1 + n2)) := by
    intro o1 o2 a1 a2 n1 n2 ho ha _
    subst ha
    have hp := ptsTo_append (addr := sp0 + BitVec.ofNat 64 o1) (dq := .full)
      (bs1 := readSlice enc392 a1 n1) (bs2 := readSlice enc392 (a1 + n1) n2)
      (by rw [hlen a1 n1 (by omega), hlen (a1 + n1) n2 (by omega)]; omega)
    rw [hlen a1 n1 (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, ho,
      readSlice_adj_append enc392 a1 n1 n2 (by omega)] at hp
    exact hp.symm
  rw [mstep 0x340 0x350 368 384 16 8 rfl rfl (by decide),
    mstep 0x320 0x340 336 368 32 24 rfl rfl (by decide),
    mstep 0x300 0x320 304 336 32 56 rfl rfl (by decide),
    mstep 0x2e0 0x300 272 304 32 88 rfl rfl (by decide),
    mstep 0x2d0 0x2e0 256 272 16 120 rfl rfl (by decide),
    mstep 0x2b0 0x2d0 224 256 32 136 rfl rfl (by decide),
    mstep 0x290 0x2b0 192 224 32 168 rfl rfl (by decide),
    mstep 0x270 0x290 160 192 32 200 rfl rfl (by decide)]
  have hl23 : (readSlice dec392 1 23).length = 23 := readSlice_length (by omega)
  have hp267 := ptsTo_append (addr := sp0 + 0x267#64) (dq := .full)
    (bs1 := b267) (bs2 := readSlice enc392 160 232)
    (by rw [hb267, hlen 160 232 (by decide)]; decide)
  rw [hb267] at hp267; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hp267
  have hp250 := ptsTo_append (addr := sp0 + 0x250#64) (dq := .full)
    (bs1 := readSlice dec392 1 23) (bs2 := b267 ++ readSlice enc392 160 232)
    (by rw [hl23]; simp [hb267, hlen 160 232 (by decide)])
  rw [hl23] at hp250; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hp250
  rw [← hp267, ← hp250, List.append_assoc]

theorem arm7_merge_360 (sp0 : BitVec 64) (b360_0 b377 b380_0 b38f enc392 : List (BitVec 8))
    (hb360 : b360_0.length = 23) (hb377 : b377.length = 9)
    (hb380 : b380_0.length = 15) (hb38f : b38f.length = 1) (henc : enc392.length = 392) :
    (ptsTo (sp0 + 0x360#64) .full
      (writeSlice (writeSlice b360_0 0 (leBytes128 (word128OfBytesLE (readSlice enc392 137 16) 0))) 15
        (leBytes64 (word64OfBytesLE (readSlice enc392 152 8) 0))) ∗
      ptsTo (sp0 + 0x377#64) .full b377 ∗
      ptsTo (sp0 + 0x380#64) .full
        (writeSlice (writeSlice b380_0 0 (leBytes64 (word64OfBytesLE (readSlice enc392 113 8) 0))) 7
          (leBytes64 (word64OfBytesLE (readSlice enc392 120 8) 0))) ∗
      ptsTo (sp0 + 0x38f#64) .full b38f) =
      ptsTo (sp0 + 0x360#64) .full
        (readSlice enc392 137 23 ++ b377 ++ readSlice enc392 113 15 ++ b38f) := by
  rw [leBytes128_word128_readSlice16 enc392 137 (by omega),
    leBytes64_word64_readSlice8 enc392 152 (by omega),
    writeSlice_0_then_15_of_23 b360_0 _ _ hb360 (readSlice_length (by omega)) (readSlice_length (by omega)),
    show (readSlice enc392 137 16).take 15 = readSlice enc392 137 15 by
      unfold readSlice; rw [List.take_take]; simp,
    readSlice_adj_append enc392 137 15 8 (by omega),
    leBytes64_word64_readSlice8 enc392 113 (by omega),
    leBytes64_word64_readSlice8 enc392 120 (by omega),
    writeSlice_0_then_7_of_15 b380_0 _ _ hb380 (readSlice_length (by omega)) (readSlice_length (by omega)),
    show (readSlice enc392 113 8).take 7 = readSlice enc392 113 7 by
      unfold readSlice; rw [List.take_take]; simp,
    readSlice_adj_append enc392 113 7 8 (by omega)]
  have hl23 : (readSlice enc392 137 23).length = 23 := readSlice_length (by omega)
  have hl15 : (readSlice enc392 113 15).length = 15 := readSlice_length (by omega)
  have hp380 := ptsTo_append (addr := sp0 + 0x380#64) (dq := .full)
    (bs1 := readSlice enc392 113 15) (bs2 := b38f) (by rw [hl15, hb38f]; decide)
  rw [hl15] at hp380; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hp380
  have hp377 := ptsTo_append (addr := sp0 + 0x377#64) (dq := .full)
    (bs1 := b377) (bs2 := readSlice enc392 113 15 ++ b38f)
    (by rw [hb377, List.length_append, hl15, hb38f]; decide)
  rw [hb377] at hp377; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hp377
  have hp360 := ptsTo_append (addr := sp0 + 0x360#64) (dq := .full)
    (bs1 := readSlice enc392 137 23) (bs2 := b377 ++ (readSlice enc392 113 15 ++ b38f))
    (by rw [hl23]; simp [hb377, hl15, hb38f])
  rw [hl23] at hp360; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hp360
  rw [← hp380, ← hp377, ← hp360]; simp only [List.append_assoc]

private theorem arm7_merge_770 (sp0 : BitVec 64) (dec40 : List (BitVec 8)) (hd40 : dec40.length = 40) :
    (ptsTo (sp0 + 0x770#64) .full (leBytes128 (word128OfBytesLE (readSlice dec40 0 32) 0)) ∗
      ptsTo (sp0 + 0x780#64) .full (leBytes128 (word128OfBytesLE (readSlice dec40 0 32) 16)) ∗
      ptsToU64 (sp0 + 0x790#64) .full (word64OfBytesLE (readSlice dec40 32 8) 0)) =
      ptsTo (sp0 + 0x770#64) .full dec40 := by
  dsimp only [ptsToU64]
  rw [leBytes128_word128_readSlice32_lo dec40 0 (by omega),
    leBytes128_word128_readSlice32_hi dec40 0 (by omega),
    leBytes64_word64_readSlice8 dec40 32 (by omega)]
  have h16a : (readSlice dec40 0 16).length = 16 := readSlice_length (by omega)
  have h16b : (readSlice dec40 16 16).length = 16 := readSlice_length (by omega)
  have h8 : (readSlice dec40 32 8).length = 8 := readSlice_length (by omega)
  have hp780 := ptsTo_append (addr := sp0 + 0x780#64) (dq := .full)
    (bs1 := readSlice dec40 16 16) (bs2 := readSlice dec40 32 8) (by rw [h16b, h8]; decide)
  rw [h16b, readSlice_adj_append dec40 16 16 8 (by omega)] at hp780
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hp780
  have hp770 := ptsTo_append (addr := sp0 + 0x770#64) (dq := .full)
    (bs1 := readSlice dec40 0 16) (bs2 := readSlice dec40 16 24)
    (by rw [h16a, readSlice_length (show 16 + 24 ≤ dec40.length by omega)]; decide)
  rw [h16a, readSlice_adj_append dec40 0 16 24 (by omega)] at hp770
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hp770
  rw [← hp780, ← hp770]
  have hfull : readSlice dec40 0 40 = dec40 := by
    unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hd40)]
  rw [hfull]

private theorem arm7_reclaim_0_94 (sp0 w08 w28 w78 : BitVec 64)
    (s10 s30 s48 s58 s68 s80 : List (BitVec 8))
    (hs10 : s10.length = 16) (hs30 : s30.length = 16) (hs48 : s48.length = 16)
    (hs58 : s58.length = 16) (hs68 : s68.length = 16) (hs80 : s80.length = 16) :
    (ptsToUninit sp0 8 ∗ ptsToU64 (sp0 + 0x08#64) .full w08 ∗
      ptsTo (sp0 + 0x10#64) .full s10 ∗ ptsToUninit (sp0 + 0x20#64) 8 ∗
      ptsToU64 (sp0 + 0x28#64) .full w28 ∗ ptsTo (sp0 + 0x30#64) .full s30 ∗
      ptsToUninit (sp0 + 0x40#64) 8 ∗ ptsTo (sp0 + 0x48#64) .full s48 ∗
      ptsTo (sp0 + 0x58#64) .full s58 ∗ ptsTo (sp0 + 0x68#64) .full s68 ∗
      ptsToU64 (sp0 + 0x78#64) .full w78 ∗ ptsTo (sp0 + 0x80#64) .full s80 ∗
      ptsToUninit (sp0 + 0x90#64) 4) ⊢ |==> ptsToUninit sp0 0x94 := by
  have p80 := bupd_uninit_pair (sp0 + 0x80#64) 16 4 20 (bupd_uninit_pts _ s80 16 hs80)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
      Carbon.bupd_intro (ptsToUninit (sp0 + 0x90#64) 4))
  have p78 := bupd_uninit_pair (sp0 + 0x78#64) 8 20 28 (forget_u64 _ w78)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p80)
  have p68 := bupd_uninit_pair (sp0 + 0x68#64) 16 28 44 (bupd_uninit_pts _ s68 16 hs68)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p78)
  have p58 := bupd_uninit_pair (sp0 + 0x58#64) 16 44 60 (bupd_uninit_pts _ s58 16 hs58)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p68)
  have p48 := bupd_uninit_pair (sp0 + 0x48#64) 16 60 76 (bupd_uninit_pts _ s48 16 hs48)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p58)
  have p40 := bupd_uninit_pair (sp0 + 0x40#64) 8 76 84 (Carbon.bupd_intro _)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p48)
  have p30 := bupd_uninit_pair (sp0 + 0x30#64) 16 84 100 (bupd_uninit_pts _ s30 16 hs30)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p40)
  have p28 := bupd_uninit_pair (sp0 + 0x28#64) 8 100 108 (forget_u64 _ w28)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p30)
  have p20 := bupd_uninit_pair (sp0 + 0x20#64) 8 108 116 (Carbon.bupd_intro _)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p28)
  have p10 := bupd_uninit_pair (sp0 + 0x10#64) 16 116 132 (bupd_uninit_pts _ s10 16 hs10)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p20)
  have p08 := bupd_uninit_pair (sp0 + 0x08#64) 8 132 140 (forget_u64 _ w08)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p10)
  exact bupd_uninit_pair sp0 8 140 0x94 (Carbon.bupd_intro _) p08

private theorem forget_pair64 (addr a b : BitVec 64) :
    ptsTo addr .full (leBytes64 a ++ leBytes64 b) ⊢ |==> ptsToUninit addr 0x10 :=
  bupd_uninit_pts addr (leBytes64 a ++ leBytes64 b) 0x10 (by simp)

theorem getD0_singleton_of_len1 (xs : List (BitVec 8)) (h : xs.length = 1) :
    [xs.getD 0 0#8] = xs := by
  rcases xs with _ | ⟨_, _ | _⟩ <;> simp at h ⊢

private theorem leBytes128_append64 (hi lo : BitVec 64) :
    leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi := by
  have hlo : (hi ++ lo).extractLsb' 0 64 = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
    rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append]
    simp [hi_lt]
  have hhi : (hi ++ lo).extractLsb' 64 64 = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi_lt, show ¬(64 + i < 64) by omega]
  unfold leBytes128; rw [hlo, hhi]

theorem arm7_ok_tail_1e70 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrRk ptrMk ptrHdr ptrEs ptrCt1 : BitVec 64)
    (capRk capMk capHdr capEs capCt1 capDec0 : Nat)
    (uc : Ct1Sent (spqrAuthApi F)) (enc : PolyEncoder) (dec : PolyDecoder)
    (core388 encPad4 decMid376 b94 bbc s100 s250 s360 dec40 : List (BitVec 8))
    (wDecDone : BitVec 64) (pb : V1State) (physAvail slotsAvail pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hres : States.from_pb spqrPolyApi (spqrAuthApi F) pb =
      .ok (.ct1Sampled { uc := uc, sending_ct1 := enc, receiving_ek := dec }))
    (hcore : core388.length = 388) (hencPad4 : encPad4.length = 4) (hdecMid : decMid376.length = 376)
    (hb94 : b94.length = 4) (hbbc : bbc.length = 4)
    (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108)
    (hs360 : s360.length = 0x30) (hd40 : dec40.length = 40)
    (hb94_0 : [b94.getD 0 0#8] = readSlice decMid376 0 1)
    (hbbc_0 : [bbc.getD 0 0#8] = readSlice (core388 ++ encPad4) 136 1)
    (hs100_eq : s100 = readSlice decMid376 24 328)
    (hs250_lo : s250.take 23 = readSlice decMid376 1 23)
    (hs250_hi : s250.drop 0x20 = readSlice (core388 ++ encPad4) 160 232)
    (hs360_lo : s360.take 23 = readSlice (core388 ++ encPad4) 137 23)
    (hs360_hi : readSlice s360 0x20 15 = readSlice (core388 ++ encPad4) 113 15)
    (hd40_eq : dec40 = readSlice decMid376 352 24 ++
      (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDecDone))
    (hwDone : wDecDone.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (hrk_le : uc.auth.rootKey.length ≤ capRk) (hcrk63 : capRk < 2 ^ 63)
    (hprk_ne : ptrRk ≠ 0#64) (hprk_bnd : ptrRk.toNat + capRk ≤ 2 ^ 64)
    (hmk_le : uc.auth.macKey.length ≤ capMk) (hcmk63 : capMk < 2 ^ 63)
    (hpmk_ne : ptrMk ≠ 0#64) (hpmk_bnd : ptrMk.toNat + capMk ≤ 2 ^ 64)
    (hh_le : uc.hdr.length ≤ capHdr) (hch63 : capHdr < 2 ^ 63)
    (hph_ne : ptrHdr ≠ 0#64) (hph_bnd : ptrHdr.toNat + capHdr ≤ 2 ^ 64)
    (hes_le : uc.es.length ≤ capEs) (hces63 : capEs < 2 ^ 63)
    (hpes_ne : ptrEs ≠ 0#64) (hpes_bnd : ptrEs.toNat + capEs ≤ 2 ^ 64)
    (hct1_le : uc.ct1.length ≤ capCt1) (hcc63 : capCt1 < 2 ^ 63)
    (hpct1_ne : ptrCt1 ≠ 0#64) (hpct1_bnd : ptrCt1.toNat + capCt1 ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx0 : rb.x0 = (rb0.sp - 0x980#64) + 0x100#64)
    (hx1 : rb.x1 = (rb0.sp - 0x980#64) + 0x390#64)
    (hx2 : rb.x2 = 0x148#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = polyEncTag64 enc)
    (hx21_b : [rb.x21.truncate 8] = readSlice (core388 ++ encPad4) 112 1)
    (hx22 : rb.x22 = BitVec.ofNat 64 uc.hdr.length)
    (hx23 : rb.x23 = (rb0.sp - 0x980#64) + 0x360#64)
    (hx24 : rb.x24 = BitVec.ofNat 64 capMk)
    (hx25 : rb.x25 = (rb0.sp - 0x980#64) + 0x250#64)
    (hx26 : rb.x26 = ptrHdr)
    (hx27 : rb.x27 = word64OfBytesLE (readSlice (core388 ++ encPad4) 8 8) 0)
    (hx28_7 : (leBytes64 rb.x28).take 7 = readSlice (core388 ++ encPad4) 89 7)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    let enc392 := core388 ++ encPad4
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1e70#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 8 ∗
        ptsToU64 (sp0 + 0x08#64) .full (word64OfBytesLE (readSlice enc392 128 8) 0) ∗
        ptsTo (sp0 + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch) ∗
        ptsToUninit (sp0 + 0x20#64) 8 ∗
        ptsToU64 (sp0 + 0x28#64) .full (BitVec.ofNat 64 capRk) ∗
        ptsTo (sp0 + 0x30#64) .full (leBytes128 (word128OfBytesLE (readSlice enc392 96 16) 0)) ∗
        ptsToUninit (sp0 + 0x40#64) 8 ∗
        ptsTo (sp0 + 0x48#64) .full
          (leBytes64 (word64OfBytesLE (readSlice enc392 40 8) 0) ++
            leBytes64 (BitVec.zeroExtend 64 ((readSlice enc392 88 1).getD 0 0#8))) ∗
        ptsTo (sp0 + 0x58#64) .full
          (leBytes64 (word64OfBytesLE (readSlice enc392 80 8) 0) ++ leBytes64 ptrEs) ∗
        ptsTo (sp0 + 0x68#64) .full
          (leBytes64 (word64OfBytesLE (readSlice enc392 0 8) 0) ++
            leBytes64 (word64OfBytesLE (readSlice enc392 24 8) 0)) ∗
        ptsToU64 (sp0 + 0x78#64) .full ptrCt1 ∗
        ptsTo (sp0 + 0x80#64) .full
          (leBytes64 (word64OfBytesLE (readSlice enc392 72 8) 0) ++
            leBytes64 (word64OfBytesLE (readSlice enc392 64 8) 0)) ∗
        ptsToUninit (sp0 + 0x90#64) 4 ∗
        ptsTo (sp0 + 0x94#64) .full b94 ∗
        ptsTo (sp0 + 0x98#64) .full
          (leBytes64 (word64OfBytesLE (readSlice enc392 56 8) 0) ++ leBytes64 (BitVec.ofNat 64 capEs)) ∗
        ptsToU64 (sp0 + 0xa8#64) .full (BitVec.ofNat 64 capDec0) ∗
        ptsToU64 (sp0 + 0xb0#64) .full (word64OfBytesLE (readSlice enc392 32 8) 0) ∗
        ptsToUninit (sp0 + 0xb8#64) 4 ∗
        ptsTo (sp0 + 0xbc#64) .full bbc ∗
        ptsToU64 (sp0 + 0xc0#64) .full (BitVec.ofNat 64 capHdr) ∗
        ptsTo (sp0 + 0xc8#64) .full
          (leBytes64 ptrRk ++ leBytes64 (BitVec.ofNat 64 uc.auth.macKey.length)) ∗
        ptsToU64 (sp0 + 0xd8#64) .full (BitVec.ofNat 64 capCt1) ∗
        ptsTo (sp0 + 0xe0#64) .full
          (leBytes64 (word64OfBytesLE (readSlice enc392 48 8) 0) ++
            leBytes64 (BitVec.ofNat 64 uc.es.length)) ∗
        ptsToU64 (sp0 + 0xf0#64) .full (BitVec.ofNat 64 uc.auth.rootKey.length) ∗
        ptsToU64 (sp0 + 0xf8#64) .full (word64OfBytesLE (readSlice enc392 16 8) 0) ∗
        ptsToUninit (sp0 + 0x100#64) 0x148 ∗
        ptsToUninit (sp0 + 0x248#64) 8 ∗
        ptsTo (sp0 + 0x250#64) .full s250 ∗
        ptsToUninit (sp0 + 0x358#64) 8 ∗
        ptsTo (sp0 + 0x360#64) .full s360 ∗
        ptsTo (sp0 + 0x390#64) .full s100 ∗
        ptsTo (sp0 + 0x4d8#64) .full dec40 ∗
        ptsToUninit (sp0 + 0x500#64) 0x270 ∗
        ptsToUninit (sp0 + 0x770#64) 16 ∗
        ptsToUninit (sp0 + 0x780#64) 16 ∗
        ptsToUninit (sp0 + 0x790#64) 8 ∗
        ptsToUninit (sp0 + 0x798#64) 0x178 ∗
        ptsToU64 (sp0 + 0x918#64) .full ptrMk ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        PolyEncCoreHeap m.Block enc core388 ∗
        (if capRk = 0 then emp else ptsTo ptrRk .full uc.auth.rootKey ∗
          ptsToUninit (ptrRk + BitVec.ofNat 64 uc.auth.rootKey.length) (capRk - uc.auth.rootKey.length) ∗ m.Block ptrRk capRk) ∗
        (if capMk = 0 then emp else ptsTo ptrMk .full uc.auth.macKey ∗
          ptsToUninit (ptrMk + BitVec.ofNat 64 uc.auth.macKey.length) (capMk - uc.auth.macKey.length) ∗ m.Block ptrMk capMk) ∗
        (if capHdr = 0 then emp else ptsTo ptrHdr .full uc.hdr ∗
          ptsToUninit (ptrHdr + BitVec.ofNat 64 uc.hdr.length) (capHdr - uc.hdr.length) ∗ m.Block ptrHdr capHdr) ∗
        (if capEs = 0 then emp else ptsTo ptrEs .full uc.es ∗
          ptsToUninit (ptrEs + BitVec.ofNat 64 uc.es.length) (capEs - uc.es.length) ∗ m.Block ptrEs capEs) ∗
        (if capCt1 = 0 then emp else ptsTo ptrCt1 .full uc.ct1 ∗
          ptsToUninit (ptrCt1 + BitVec.ofNat 64 uc.ct1.length) (capCt1 - uc.ct1.length) ∗ m.Block ptrCt1 capCt1) ∗
        PolyDecCoreHeap m.Block dec capDec0 decMid376 ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only []
  have _hsp0_16 := hb.sp0_align16
  have hsp0_bnd := hb.sp0_bound
  have _hven1e70 := hpl.ven_states_from_pb 0x1e70 (by decide)
  have hven27e8 := hpl.ven_states_from_pb 0x27e8 (by decide)
  have henc392 : (core388 ++ encPad4).length = 392 := by simp [hcore, hencPad4]
  have _h100_bnd : ((rb0.sp - 0x980#64) + 0x100#64).toNat + s100.length ≤ 2 ^ 64 := by
    rw [hs100]; exact add_ofNat_bound hsp0_bnd (by decide)
  have _h390_bnd : ((rb0.sp - 0x980#64) + 0x390#64).toNat + s100.length ≤ 2 ^ 64 := by
    rw [hs100]; exact add_ofNat_bound hsp0_bnd (by decide)
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64,
        x0 := (rb0.sp - 0x980#64) + 0x100#64,
        x1 := (rb0.sp - 0x980#64) + 0x390#64,
        x2 := 0x148#64, x19 := sretPtr, x20 := polyEncTag64 enc,
        x22 := BitVec.ofNat 64 uc.hdr.length,
        x23 := (rb0.sp - 0x980#64) + 0x360#64,
        x24 := BitVec.ofNat 64 capMk,
        x25 := (rb0.sp - 0x980#64) + 0x250#64,
        x26 := ptrHdr,
        x27 := word64OfBytesLE (readSlice (core388 ++ encPad4) 8 8) 0,
        x29 := (rb0.sp - 0x980#64) + 0x920#64 } := by
    cases rb; dsimp only at hsp hx0 hx1 hx2 hx19 hx20 hx22 hx23 hx24 hx25 hx26 hx27 hx29 ⊢
    subst hsp hx2 hx19 hx20 hx22 hx24 hx26 hx27; rw [hx0, hx1, hx23, hx25, hx29]
  conv in regsOwn _ => rw [hrb]
  sym_call (deps.memcpy_ok .full s100)
  have hcs1 := csStatesFrame_call hcsF ‹CalleeSavedPreserved _ _›
  have hsub : ctx ⊢ CodeAtomLoaded arm7TailStageAtom (shiftStatesAt pl 0x1e74#64) :=
    hcode.trans codeAtomLoaded_arm7TailStage
  have hcode_box : True ∧ (ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) := ⟨trivial, hcode⟩
  clear hcode
  rw [← shiftStatesAt_addr pl (id := arm7TailStageAtom.id) 0x1e74#64 0x0000#64 0x1e74#64]
  have h390_148 : ((rb0.sp - 0x980#64) + 0x390#64) + 0x148#64 = (rb0.sp - 0x980#64) + 0x4d8#64 := by
    rw [BitVec.add_assoc]; rfl
  sym_steps to 0x085c
  rw [shiftStatesAt_addr pl (id := arm7TailStageAtom.id) 0x1e74#64 0x085c#64 0x26d0#64]
  refine with_cur_rb fun rbCur hrbCur => ?_
  refine reaches_rw_in (Entails.of_eq (arm7_merge_770 (rb0.sp - 0x980#64) dec40 hd40))
    (by sep_frame; exact Entails.rfl) ?_
  have hr0_94 := arm7_reclaim_0_94 (rb0.sp - 0x980#64)
    (word64OfBytesLE (readSlice (core388 ++ encPad4) 128 8) 0)
    (BitVec.ofNat 64 capRk) ptrCt1
    (leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch)
    (leBytes128 (word128OfBytesLE (readSlice (core388 ++ encPad4) 96 16) 0))
    (leBytes64 (word64OfBytesLE (readSlice (core388 ++ encPad4) 40 8) 0) ++
      leBytes64 (BitVec.zeroExtend 64 ((readSlice (core388 ++ encPad4) 88 1).getD 0 0#8)))
    (leBytes64 (word64OfBytesLE (readSlice (core388 ++ encPad4) 80 8) 0) ++ leBytes64 ptrEs)
    (leBytes64 (word64OfBytesLE (readSlice (core388 ++ encPad4) 0 8) 0) ++
      leBytes64 (word64OfBytesLE (readSlice (core388 ++ encPad4) 24 8) 0))
    (leBytes64 (word64OfBytesLE (readSlice (core388 ++ encPad4) 72 8) 0) ++
      leBytes64 (word64OfBytesLE (readSlice (core388 ++ encPad4) 64 8) 0))
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hrb0 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0xb0#64) 8 4 0x0c
    (forget_u64 _ (word64OfBytesLE (readSlice (core388 ++ encPad4) 32 8) 0))
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
      Carbon.bupd_intro (ptsToUninit ((rb0.sp - 0x980#64) + 0xb8#64) 4))
  have hr4d8 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x4d8#64) 40 0x270 0x298
    (bupd_uninit_pts _ dec40 40 hd40)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
      Carbon.bupd_intro (ptsToUninit ((rb0.sp - 0x980#64) + 0x500#64) 0x270))
  have hr390 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x390#64) 0x148 0x298 0x3e0
    (bupd_uninit_pts _ s100 0x148 hs100)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using hr4d8)
  refine reaches_bupd_in hr0_94 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_pair64 ((rb0.sp - 0x980#64) + 0x98#64) _ _)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in hrb0 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_pair64 ((rb0.sp - 0x980#64) + 0xc8#64) _ _)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_pair64 ((rb0.sp - 0x980#64) + 0xe0#64) _ _)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xf8#64) _)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in hr390 (by sep_frame; exact Entails.rfl) ?_
  have hcsCur : CsStatesFrame rb0 rbCur := by subst hrbCur; exact csStatesFrame_step hcs1 _
  set R_heap : SepProp :=
    PolyEncCoreHeap m.Block enc core388 ∗
    (if capRk = 0 then emp else ptsTo ptrRk .full uc.auth.rootKey ∗
      ptsToUninit (ptrRk + BitVec.ofNat 64 uc.auth.rootKey.length) (capRk - uc.auth.rootKey.length) ∗ m.Block ptrRk capRk) ∗
    (if capMk = 0 then emp else ptsTo ptrMk .full uc.auth.macKey ∗
      ptsToUninit (ptrMk + BitVec.ofNat 64 uc.auth.macKey.length) (capMk - uc.auth.macKey.length) ∗ m.Block ptrMk capMk) ∗
    (if capHdr = 0 then emp else ptsTo ptrHdr .full uc.hdr ∗
      ptsToUninit (ptrHdr + BitVec.ofNat 64 uc.hdr.length) (capHdr - uc.hdr.length) ∗ m.Block ptrHdr capHdr) ∗
    (if capEs = 0 then emp else ptsTo ptrEs .full uc.es ∗
      ptsToUninit (ptrEs + BitVec.ofNat 64 uc.es.length) (capEs - uc.es.length) ∗ m.Block ptrEs capEs) ∗
    (if capCt1 = 0 then emp else ptsTo ptrCt1 .full uc.ct1 ∗
      ptsToUninit (ptrCt1 + BitVec.ofNat 64 uc.ct1.length) (capCt1 - uc.ct1.length) ∗ m.Block ptrCt1 capCt1) ∗
    PolyDecCoreHeap m.Block dec capDec0 decMid376
  have hpackCur : (SretWritten sretPtr rbCur b94 (BitVec.ofNat 64 capDec0) bbc
      (BitVec.ofNat 64 capHdr) (BitVec.ofNat 64 capCt1) (BitVec.ofNat 64 uc.auth.rootKey.length)
      s100 s250 s360 dec40 ptrMk ∗ R_heap) ⊢
      StatesResultOwn (F := F) m.Block sretPtr .full
        (States.from_pb spqrPolyApi (spqrAuthApi F) pb) := by
    subst hrbCur
    refine arm7_pack_ok m sretPtr ptrRk ptrMk ptrHdr ptrEs ptrCt1
      capRk capMk capHdr capEs capCt1 capDec0 uc enc dec
      core388 encPad4 decMid376 wDecDone _
      b94 (BitVec.ofNat 64 capDec0) bbc (BitVec.ofNat 64 capHdr) (BitVec.ofNat 64 capCt1)
      (BitVec.ofNat 64 uc.auth.rootKey.length) s100 s250 s360 dec40 ptrMk pb
      hb.hsret_bnd hcore hencPad4 hdecMid hs250 hs360
      hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
      hh_le hch63 hph_ne hph_bnd hes_le hces63 hpes_ne hpes_bnd
      hct1_le hcc63 hpct1_ne hpct1_bnd hres
      rfl ?_ rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl
      (leBytes128_append64 uc.epoch (BitVec.ofNat 64 uc.ct1.length))
      rfl hb94_0 hs250_lo hs100_eq hd40_eq hwDone
    refine arm7_sret_enc_bytes_eq _ bbc s250 s360 (core388 ++ encPad4) henc392
      (leBytes64_word64_readSlice8 _ 0 (by omega))
      (leBytes64_word64_readSlice8 _ 8 (by omega))
      (leBytes64_word64_readSlice8 _ 16 (by omega))
      (leBytes64_word64_readSlice8 _ 24 (by omega))
      (leBytes64_word64_readSlice8 _ 32 (by omega))
      (leBytes64_word64_readSlice8 _ 40 (by omega))
      (leBytes64_word64_readSlice8 _ 48 (by omega))
      (leBytes64_word64_readSlice8 _ 56 (by omega))
      (leBytes64_word64_readSlice8 _ 64 (by omega))
      (leBytes64_word64_readSlice8 _ 72 (by omega))
      (leBytes64_word64_readSlice8 _ 80 (by omega))
      ?_ hx28_7
      (leBytes128_word128_readSlice16 _ 96 (by omega))
      hx21_b hs360_hi
      (leBytes64_word64_readSlice8 _ 128 (by omega))
      hbbc_0 hs360_lo hs250_hi
    have htr8 : ∀ b : BitVec 8, (BitVec.zeroExtend 64 b).truncate 8 = b := fun b => by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    rw [htr8]
    exact getD0_singleton_of_len1 _ (readSlice_length (by omega))
  exact Reaches.mono_pre (by
      dsimp only [OkStageOwn, OkStageGaps, R_heap, ptsToU64]
      try simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      sep_perm)
    (exec_ok_26d0 deps rb0 rbCur pbPtr sretPtr pb
      b94 (BitVec.ofNat 64 capDec0) bbc (BitVec.ofNat 64 capHdr) (BitVec.ofNat 64 capCt1)
      (BitVec.ofNat 64 uc.auth.rootKey.length) s100 s250 s360 dec40 ptrMk R_heap
      physAvail slotsAvail (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
      (statesSubStackNeed deps) pa sa hcode_box.2 hven27e8
      hb.hsp0 hb.hsp980 hb.hsret_al hb.hsret_bnd
      hb94 hbbc hs100 hs250 hs360 hd40 hcsCur
      (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
      (by subst hrbCur; rfl) (by subst hrbCur; rfl) hpa hsa hpackCur)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm7f
