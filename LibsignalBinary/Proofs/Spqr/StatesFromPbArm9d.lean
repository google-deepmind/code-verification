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
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc
import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm9b
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm9c
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 9 Post-`PolyDecoder` Continuation (`StatesFromPbArm9d`)

Proves `arm9_ok_0bb4` (`0x0bb4..0x0cec -> 0x26d0` on `Ok` and `0x0bb4 -> 0x2050` on `Err`) for
jump-table Arm `9` in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm9d

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc emp_sepConj sepConj_mono_left sepExists_sepConj_left
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
)
open Carbon.Pure (readSlice writeSlice readSlice_length)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  PolyDecoder PolynomialError V1State States spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord PolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (StatesResultOwn PolyDecoderFromPbOutOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  statesFromPbAtom SpqrStatesFromPbPlacement SpqrStatesFromPbDeps
  add_ofNat_bound ofNat64_ne_nicheMinus1 leBytes64_length
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (
  reaches_bupd_in reaches_rw_in forget_u64 reclaim_ite_buf cmn_minus1_beq_iff
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (PolyDecCoreHeap unpack_polyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (
  shiftStatesAt shiftStatesAt_addr flatMap_leBytes32_len statesCodeAtomLoaded_subslice
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (
  SretWritten OkStageOwn OkStageGaps exec_ok_26d0
  leBytes64_word64_readSlice8 leBytes128_word128_readSlice16
  readSlice_adj_append truncate8_word32_exact4
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (
  ArmEntryBounds materialize_bytes_in
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  statesFromPbPhysNeed statesFromPbSlotsNeed statesSubStackNeed
  CsStatesFrame StatesCalleeSavedSlots StatesPostGoal csStatesFrame_step
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm9b (arm9_err_drop_uc_2050)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm9c (
  truncate8_eq_extractLsb0 v3_fmov_ins_leBytes128
  writeSlice_0_then_15_of_23 writeSlice_7_then_0_of_15 arm9_pack_ok
)

private def arm9OkStageWords : List (BitVec 32) :=
  [0xf943bbe4#32, 0xb100049f#32, 0x5400a4a0#32, 0x911dc3e8#32, 0x3dc21be1#32, 0x3dc213e2#32, 0x3cc09100#32,
   0xf943c7e8#32, 0xaa1603e9#32, 0x3dc203e3#32, 0x3dc1fbe4#32, 0xaa1a03ed#32, 0x3d80dbe0#32, 0x3dc217e0#32,
   0xf94467ec#32, 0xf800f288#32, 0xf9443be8#32, 0xf9447fef#32, 0xad1987e0#32, 0x3dc207e0#32, 0x3dc20be1#32,
   0xf901abe8#32, 0x395de3e8#32, 0xf9443fe5#32, 0xad1787e0#32, 0x3dc20fe0#32, 0x3dc1f3e1#32, 0xb900bfe8#32,
   0xf94447e8#32, 0xf94443eb#32, 0xad188be0#32, 0x3dc1f7e0#32, 0x3dc1efe2#32, 0xf9007be8#32, 0xf9444fe8#32,
   0xf9444bf8#32, 0x3d80bbe3#32, 0x9e670123#32, 0x910023e9#32, 0xf81f83a8#32, 0xf94457e8#32, 0xf84ff129#32,
   0xad1503e1#32, 0x3dc1ffe0#32, 0x3dc1e7e1#32, 0x4e181f63#32, 0xaa0c03fb#32, 0xf90063e8#32, 0xf9446fe8#32,
   0xad1603e4#32, 0x3dc1ebe0#32, 0xf8027289#32, 0xaa0d03e9#32, 0x52800174#32, 0xf9006fe8#32, 0x9105e2e8#32,
   0x910d83f7#32, 0x3dc00104#32, 0xa94fa3ec#32, 0xf94453ea#32, 0xf9445bfa#32, 0xf9445ff6#32, 0xf94463e2#32,
   0xf9446bee#32, 0xf94473f1#32, 0xf90057ef#32, 0xf94073ed#32, 0xf9404fef#32, 0xf9405bf0#32, 0xf94027e7#32,
   0xb940ebf5#32, 0xad1383e1#32, 0xa9450fe6#32, 0x3d80a7e2#32, 0xa946fbf2#32, 0xf901c3e8#32, 0xa94807e0#32,
   0xd348fcdc#32, 0x14000679#32]

private def arm9OkStageAtom : CodeAtom :=
  { id := { unit := "_spqr_arm9OkStage", idx := 0 }, align := 4,
    bytes := arm9OkStageWords.flatMap leBytes32, relocs := [] }

set_option maxRecDepth 65536 in
private theorem codeAtomLoaded_arm9OkStage {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded arm9OkStageAtom (shiftStatesAt pl 0x0bb4#64) :=
  statesCodeAtomLoaded_subslice (off := 0x0bb4) (nw := 79) (by omega) rfl rfl
    (flatMap_leBytes32_len arm9OkStageWords) (by decide) (by omega) (by decide)

private theorem with_cur_rb {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp}
    {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (hk : (rbCur : MachineRegs) → rbCur = rb → Reaches onExit pc (ctx ∗ regsOwn rbCur ∗ P) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  hk rb rfl

private theorem bupd_uninit_pts (addr : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (h : bs.length = n) : ptsTo addr .full bs ⊢ |==> ptsToUninit addr n := by
  subst h; exact ptsTo_uninit_of_full addr bs

private theorem bupd_uninit_u64 (addr : BitVec 64) (w : BitVec 64) :
    ptsToU64 addr .full w ⊢ |==> ptsToUninit addr 8 := forget_u64 addr w

private theorem bupd_uninit_u8 (addr : BitVec 64) (b : BitVec 8) :
    ptsToU8 addr .full b ⊢ |==> ptsToUninit addr 1 := ptsTo_uninit_of_full addr [b]

private theorem bupd_uninit_pair (base : BitVec 64) {P Q : SepProp} (n1 n2 n : Nat)
    (hp : P ⊢ |==> ptsToUninit base n1)
    (hq : Q ⊢ |==> ptsToUninit (base + BitVec.ofNat 64 n1) n2)
    (hn : n1 + n2 = n := by decide) (h64 : n ≤ 2 ^ 64 := by decide) :
    (P ∗ Q) ⊢ |==> ptsToUninit base n := by
  subst hn
  refine Entails.trans (Carbon.sepConj_mono hp hq) ?_
  refine Entails.trans (Carbon.bupd_frame_r (ptsToUninit base n1) _) ?_
  refine Entails.trans (Carbon.bupd_mono (Carbon.bupd_frame_l (ptsToUninit base n1) _)) ?_
  rw [ptsToUninit_add h64]; exact Entails.of_eq (Carbon.bupd_trans _)

theorem merge_u8_pad7 (addr : BitVec 64) (b : BitVec 8) (pad7 : List (BitVec 8))
    (hp7 : pad7.length = 7) :
    (ptsToU8 addr .full b ∗ ptsTo (addr + 1#64) .full pad7) =
      ptsToU64 addr .full (word64OfBytesLE ([b] ++ pad7) 0) ∧
      (word64OfBytesLE ([b] ++ pad7) 0).truncate 8 = b := by
  have hlen : ([b] ++ pad7).length = 8 := by simp [hp7]
  have hle : leBytes64 (word64OfBytesLE ([b] ++ pad7) 0) = [b] ++ pad7 := by
    rw [Carbon.Pure.leBytes64_word64OfBytesLE (by omega)]
    exact List.take_of_length_le (Nat.le_of_eq hlen)
  constructor
  · dsimp only [ptsToU8, ptsToU64]
    have hp := ptsTo_append (addr := addr) (dq := .full) (bs1 := [b]) (bs2 := pad7)
      (by simp [hp7])
    rw [hle]
    exact hp.symm
  · have h0 : (leBytes64 (word64OfBytesLE ([b] ++ pad7) 0))[0]? = some b := by rw [hle]; rfl
    have hex : (leBytes64 (word64OfBytesLE ([b] ++ pad7) 0))[0]? =
        some ((word64OfBytesLE ([b] ++ pad7) 0).extractLsb' 0 8) := rfl
    exact (truncate8_eq_extractLsb0 _).trans (Option.some.inj (hex.symm.trans h0))

private theorem word64OfBytesLE_append_8 (xs ys : List (BitVec 8)) (h : xs.length = 8) :
    word64OfBytesLE (xs ++ ys) 0 = word64OfBytesLE xs 0 := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try simp at h
  rfl

private theorem arm9_merge_250 (sp0 : BitVec 64) (s250_lo mid376 : List (BitVec 8)) (wPts : BitVec 64)
    (hs250_lo : s250_lo.length = 32) (hmid : mid376.length = 376) :
    let mid384 := mid376 ++ leBytes64 wPts
    (ptsTo (sp0 + 0x250#64) .full s250_lo ∗
      (ptsTo (sp0 + 0x270#64) .full
        (leBytes128 (word128OfBytesLE (readSlice mid384 24 16) 0) ++
          leBytes128 (word128OfBytesLE (readSlice mid384 40 16) 0)) ∗
        ptsTo (sp0 + 0x290#64) .full (leBytes128 (word128OfBytesLE (readSlice mid384 56 16) 0)) ∗
        ptsTo (sp0 + 0x2a0#64) .full
          (leBytes128 (word128OfBytesLE (readSlice mid384 72 16) 0) ++
            leBytes128 (word128OfBytesLE (readSlice mid384 88 16) 0)) ∗
        ptsTo (sp0 + 0x2c0#64) .full
          (leBytes128 (word128OfBytesLE (readSlice mid384 104 16) 0) ++
            leBytes128 (word128OfBytesLE (readSlice mid384 120 16) 0)) ∗
        ptsTo (sp0 + 0x2e0#64) .full (leBytes128 (word128OfBytesLE (readSlice mid384 136 16) 0)) ∗
        ptsTo (sp0 + 0x2f0#64) .full
          (leBytes128 (word128OfBytesLE (readSlice mid384 152 16) 0) ++
            leBytes128 (word128OfBytesLE (readSlice mid384 168 16) 0)) ∗
        ptsTo (sp0 + 0x310#64) .full
          (leBytes128 (word128OfBytesLE (readSlice mid384 184 16) 0) ++
            leBytes128 (word128OfBytesLE (readSlice mid384 200 16) 0)) ∗
        ptsTo (sp0 + 0x330#64) .full
          (leBytes128 (word128OfBytesLE (readSlice mid384 216 16) 0) ++
            leBytes128 (word128OfBytesLE (readSlice mid384 232 16) 0)) ∗
        ptsToU64 (sp0 + 0x350#64) .full (word64OfBytesLE (readSlice mid384 248 8) 0))) =
      ptsTo (sp0 + 0x250#64) .full (s250_lo ++ readSlice mid376 24 232) := by
  intro mid384
  have hm384_len : mid384.length = 384 := by simp [mid384, hmid]
  have hrs_m : ∀ o n, o + n ≤ 376 → readSlice mid384 o n = readSlice mid376 o n := fun o n h => by
    unfold readSlice
    have hd : mid384.drop o = mid376.drop o ++ leBytes64 wPts := by
      dsimp only [mid384]; rw [List.drop_append_of_le_length (by omega)]
    rw [hd, List.take_append_of_le_length (by simp [hmid]; omega)]
  dsimp only [ptsToU64]
  rw [leBytes128_word128_readSlice16 mid384 24 (by omega), leBytes128_word128_readSlice16 mid384 40 (by omega),
    leBytes128_word128_readSlice16 mid384 56 (by omega), leBytes128_word128_readSlice16 mid384 72 (by omega),
    leBytes128_word128_readSlice16 mid384 88 (by omega), leBytes128_word128_readSlice16 mid384 104 (by omega),
    leBytes128_word128_readSlice16 mid384 120 (by omega), leBytes128_word128_readSlice16 mid384 136 (by omega),
    leBytes128_word128_readSlice16 mid384 152 (by omega), leBytes128_word128_readSlice16 mid384 168 (by omega),
    leBytes128_word128_readSlice16 mid384 184 (by omega), leBytes128_word128_readSlice16 mid384 200 (by omega),
    leBytes128_word128_readSlice16 mid384 216 (by omega), leBytes128_word128_readSlice16 mid384 232 (by omega),
    leBytes64_word64_readSlice8 mid384 248 (by omega),
    readSlice_adj_append mid384 24 16 16 (by omega),
    readSlice_adj_append mid384 72 16 16 (by omega),
    readSlice_adj_append mid384 104 16 16 (by omega),
    readSlice_adj_append mid384 152 16 16 (by omega),
    readSlice_adj_append mid384 184 16 16 (by omega),
    readSlice_adj_append mid384 216 16 16 (by omega)]
  have hlen : ∀ o n, o + n ≤ 384 → (readSlice mid384 o n).length = n := fun o n h => readSlice_length (by omega)
  have mstep : ∀ (o1 o2 a1 a2 n1 n2 : Nat) (_ : o1 + n1 = o2) (_ : a1 + n1 = a2) (_ : a2 + n2 ≤ 384),
      (ptsTo (sp0 + BitVec.ofNat 64 o1) .full (readSlice mid384 a1 n1) ∗
        ptsTo (sp0 + BitVec.ofNat 64 o2) .full (readSlice mid384 a2 n2)) =
        ptsTo (sp0 + BitVec.ofNat 64 o1) .full (readSlice mid384 a1 (n1 + n2)) := by
    intro o1 o2 a1 a2 n1 n2 ho ha hb
    subst ha
    have hp := ptsTo_append (addr := sp0 + BitVec.ofNat 64 o1) (dq := .full)
      (bs1 := readSlice mid384 a1 n1) (bs2 := readSlice mid384 (a1 + n1) n2)
      (by rw [hlen a1 n1 (by omega), hlen (a1 + n1) n2 (by omega)]; omega)
    rw [hlen a1 n1 (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, ho,
      readSlice_adj_append mid384 a1 n1 n2 (by omega)] at hp
    exact hp.symm
  rw [mstep 0x330 0x350 216 248 32 8 rfl rfl (by decide),
    mstep 0x310 0x330 184 216 32 40 rfl rfl (by decide),
    mstep 0x2f0 0x310 152 184 32 72 rfl rfl (by decide),
    mstep 0x2e0 0x2f0 136 152 16 104 rfl rfl (by decide),
    mstep 0x2c0 0x2e0 104 136 32 120 rfl rfl (by decide),
    mstep 0x2a0 0x2c0 72 104 32 152 rfl rfl (by decide),
    mstep 0x290 0x2a0 56 72 16 184 rfl rfl (by decide),
    mstep 0x270 0x290 24 56 32 200 rfl rfl (by decide),
    hrs_m 24 232 (by decide)]
  have hp0 := ptsTo_append (addr := sp0 + 0x250#64) (dq := .full)
    (bs1 := s250_lo) (bs2 := readSlice mid376 24 232)
    (by rw [hs250_lo, readSlice_length (show 24 + 232 ≤ mid376.length by omega)]; decide)
  rw [hs250_lo] at hp0
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hp0
  exact hp0.symm

private theorem arm9_merge_360 (sp0 : BitVec 64) (b360_0 b377 b380_0 b38f mid376 : List (BitVec 8))
    (wPts wRk wCt1 wEp : BitVec 64)
    (hb360_0 : b360_0.length = 23) (hb377 : b377.length = 9)
    (hb380_0 : b380_0.length = 15) (hb38f : b38f.length = 1) (hmid : mid376.length = 376) :
    let mid384 := mid376 ++ leBytes64 wPts
    let f8_23 := leBytes64 wRk ++ (leBytes64 wCt1).drop 1 ++ leBytes64 wEp
    (ptsTo (sp0 + 0x360#64) .full
      (writeSlice (writeSlice b360_0 0 (leBytes128 (word128OfBytesLE (readSlice mid384 1 16) 0))) 15
        (leBytes64 (word64OfBytesLE (readSlice mid384 16 8) 0))) ∗
      (ptsTo (sp0 + 0x377#64) .full b377 ∗
        (ptsTo (sp0 + 0x380#64) .full
          (writeSlice (writeSlice b380_0 7 (leBytes64 (word64OfBytesLE (readSlice f8_23 15 8) 0))) 0
            (leBytes64 (word64OfBytesLE (readSlice f8_23 8 8) 0))) ∗
          ptsTo (sp0 + 0x38f#64) .full b38f))) =
      ptsTo (sp0 + 0x360#64) .full
        (readSlice mid376 1 23 ++ b377 ++ ((leBytes64 wCt1).drop 1 ++ leBytes64 wEp) ++ b38f) := by
  intro mid384 f8_23
  have hm384_len : mid384.length = 384 := by simp [mid384, hmid]
  have hf8_len : f8_23.length = 23 := by simp [f8_23]
  have hrs_m : ∀ o n, o + n ≤ 376 → readSlice mid384 o n = readSlice mid376 o n := fun o n h => by
    unfold readSlice
    have hd : mid384.drop o = mid376.drop o ++ leBytes64 wPts := by
      dsimp only [mid384]; rw [List.drop_append_of_le_length (by omega)]
    rw [hd, List.take_append_of_le_length (by simp [hmid]; omega)]
  have hf8_15_8 : readSlice f8_23 15 8 = leBytes64 wEp := by
    unfold readSlice; dsimp only [f8_23]
    rw [List.drop_append, List.drop_of_length_le (by simp), List.nil_append,
      show (15 - (leBytes64 wRk ++ (leBytes64 wCt1).drop 1).length : Nat) = 0 by simp,
      List.drop_zero, List.take_of_length_le (by simp)]
  have hf8_8_8 : readSlice f8_23 8 8 = (leBytes64 wCt1).drop 1 ++ (leBytes64 wEp).take 1 := by
    unfold readSlice; dsimp only [f8_23]
    rw [List.append_assoc, List.drop_append, List.drop_of_length_le (by simp), List.nil_append,
      show (8 - (leBytes64 wRk).length : Nat) = 0 by simp,
      List.drop_zero, List.take_append, List.take_of_length_le (by simp),
      show (8 - ((leBytes64 wCt1).drop 1).length : Nat) = 1 by simp]
  rw [leBytes128_word128_readSlice16 mid384 1 (by omega),
    leBytes64_word64_readSlice8 mid384 16 (by omega),
    writeSlice_0_then_15_of_23 b360_0 _ _ hb360_0 (readSlice_length (by omega)) (readSlice_length (by omega)),
    show (readSlice mid384 1 16).take 15 = readSlice mid384 1 15 by
      unfold readSlice; rw [List.take_take]; simp,
    readSlice_adj_append mid384 1 15 8 (by omega), hrs_m 1 23 (by decide),
    leBytes64_word64_readSlice8 f8_23 15 (by omega), leBytes64_word64_readSlice8 f8_23 8 (by omega),
    hf8_15_8, hf8_8_8,
    writeSlice_7_then_0_of_15 b380_0 _ _ hb380_0 (by simp) (by simp),
    List.append_assoc ((leBytes64 wCt1).drop 1),
    List.take_append_drop 1 (leBytes64 wEp)]
  have hl23 : (readSlice mid376 1 23).length = 23 := readSlice_length (by omega)
  have hl15 : ((leBytes64 wCt1).drop 1 ++ leBytes64 wEp).length = 15 := by simp
  have hp380 := ptsTo_append (addr := sp0 + 0x380#64) (dq := .full)
    (bs1 := (leBytes64 wCt1).drop 1 ++ leBytes64 wEp) (bs2 := b38f)
    (by rw [hl15, hb38f]; decide)
  rw [hl15] at hp380; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hp380
  have hp377 := ptsTo_append (addr := sp0 + 0x377#64) (dq := .full)
    (bs1 := b377) (bs2 := ((leBytes64 wCt1).drop 1 ++ leBytes64 wEp) ++ b38f)
    (by rw [hb377]; simp [hb38f])
  rw [hb377] at hp377; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hp377
  have hp360 := ptsTo_append (addr := sp0 + 0x360#64) (dq := .full)
    (bs1 := readSlice mid376 1 23)
    (bs2 := b377 ++ (((leBytes64 wCt1).drop 1 ++ leBytes64 wEp) ++ b38f))
    (by rw [hl23]; simp [hb377, hb38f])
  rw [hl23] at hp360; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hp360
  rw [← hp380, ← hp377, ← hp360]
  simp only [List.append_assoc]

private theorem arm9_merge_f8 (sp0 : BitVec 64) (s100_hi : List (BitVec 8))
    (wRk wCt1 wEp : BitVec 64) (hs100_hi : s100_hi.length = 313) :
    (ptsTo (sp0 + 0xf8#64) .full (leBytes64 wRk ++ (leBytes64 wCt1).drop 1 ++ leBytes64 wEp) ∗
      ptsTo (sp0 + 0x10f#64) .full s100_hi) =
      (ptsToU64 (sp0 + 0xf8#64) .full wRk ∗
        ptsTo (sp0 + 0x100#64) .full (((leBytes64 wCt1).drop 1 ++ leBytes64 wEp) ++ s100_hi)) := by
  dsimp only [ptsToU64]
  have hp100 := ptsTo_append (addr := sp0 + 0x100#64) (dq := .full)
    (bs1 := (leBytes64 wCt1).drop 1 ++ leBytes64 wEp) (bs2 := s100_hi)
    (by simp [hs100_hi])
  have hl15 : ((leBytes64 wCt1).drop 1 ++ leBytes64 wEp).length = 15 := by simp
  rw [hl15] at hp100; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hp100
  rw [List.append_assoc,
    ptsTo_append (addr := sp0 + 0xf8#64)
      (bs1 := leBytes64 wRk) (bs2 := (leBytes64 wCt1).drop 1 ++ leBytes64 wEp) (by simp),
    leBytes64_length, sepConj_assoc]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [← hp100]

/-- `0x0bb4..0x0cec`: checks `PolyDecoderFromPbOutOwn` (`Err` -> `arm9_err_drop_uc_2050`; `Ok` ->
`arm9_pack_ok` + `exec_ok_26d0`). -/
theorem arm9_ok_0bb4 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrRk ptrMk ptrHdr ptrEs ptrCt1 : BitVec 64)
    (capRk capMk capHdr capEs capCt1 : Nat) (uc : Ct1Sent (spqrAuthApi F))
    (eb4 : List (BitVec 8))
    (decRes : Except PolynomialError PolyDecoder) (pb : V1State) (physAvail slotsAvail pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (heb4 : eb4.length = 4) (heb4_0 : eb4.getD 0 0#8 = (BitVec.ofNat 64 uc.ct1.length).truncate 8)
    (herr_dec : ∀ e, decRes = .error e →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hok_dec : ∀ dec, decRes = .ok dec →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb =
        .ok (.ct1Acknowledged { uc := uc, receiving_ek := dec }))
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
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 0x980#64) + 0x360#64)
    (hx22 : rb.x22 = BitVec.ofNat 64 capCt1) (hx23 : rb.x23 = (rb0.sp - 0x980#64) + 0x770#64)
    (hx25 : rb.x25 = (rb0.sp - 0x980#64) + 0x250#64)
    (hx26 : rb.x26 = ptrRk) (hx27 : rb.x27 = ptrCt1) (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0bb4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit sp0 0x48 ∗
        ptsToU64 (sp0 + 0x48#64) .full (BitVec.ofNat 64 uc.auth.macKey.length) ∗
        ptsToU64 (sp0 + 0x50#64) .full (BitVec.ofNat 64 uc.es.length) ∗
        ptsToU64 (sp0 + 0x58#64) .full ptrEs ∗ ptsToUninit (sp0 + 0x60#64) 8 ∗
        ptsToU64 (sp0 + 0x68#64) .full (BitVec.ofNat 64 capRk) ∗
        ptsToU64 (sp0 + 0x70#64) .full (BitVec.ofNat 64 capMk) ∗
        ptsToUninit (sp0 + 0x78#64) 8 ∗
        ptsToU64 (sp0 + 0x80#64) .full (BitVec.ofNat 64 capEs) ∗
        ptsToU64 (sp0 + 0x88#64) .full (BitVec.ofNat 64 uc.hdr.length) ∗
        ptsToUninit (sp0 + 0x90#64) 8 ∗ ptsToU64 (sp0 + 0x98#64) .full ptrHdr ∗
        ptsToUninit (sp0 + 0xa0#64) 0x10 ∗ ptsToU64 (sp0 + 0xb0#64) .full ptrMk ∗
        ptsToUninit (sp0 + 0xb8#64) 0x28 ∗ ptsToU64 (sp0 + 0xe0#64) .full (BitVec.ofNat 64 capHdr) ∗
        ptsTo (sp0 + 0xe8#64) .full eb4 ∗
        ptsToUninit (sp0 + 0xec#64) 12 ∗
        ptsTo (sp0 + 0xf8#64) .full
          (leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length) ++
            (leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ leBytes64 uc.epoch) ∗
        ptsToUninit (sp0 + 0x10f#64) 0x661 ∗
        PolyDecoderFromPbOutOwn m.Block (sp0 + 0x770#64) decRes ∗
        ptsToUninit (sp0 + 0x900#64) 0x10 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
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
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only []
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound
  have hsub : ctx ⊢ CodeAtomLoaded arm9OkStageAtom (shiftStatesAt pl 0x0bb4#64) :=
    hcode.trans codeAtomLoaded_arm9OkStage
  have hcode_box : True ∧ (ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) := ⟨trivial, hcode⟩
  clear hcode
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x19 := sretPtr,
        x20 := (rb0.sp - 0x980#64) + 0x360#64, x22 := BitVec.ofNat 64 capCt1,
        x23 := (rb0.sp - 0x980#64) + 0x770#64, x25 := (rb0.sp - 0x980#64) + 0x250#64,
        x26 := ptrRk, x27 := ptrCt1, x29 := (rb0.sp - 0x980#64) + 0x920#64 } := by
    cases rb; dsimp only at hsp hx19 hx20 hx22 hx23 hx25 hx26 hx27 hx29 ⊢
    subst hsp hx19 hx22 hx26 hx27; rw [hx20, hx23, hx25, hx29]
  conv in regsOwn _ => rw [hrb]
  rw [← shiftStatesAt_addr pl (id := arm9OkStageAtom.id) 0x0bb4#64 0x0000#64 0x0bb4#64]
  rcases decRes with polyErr | dec
  · dsimp only [PolyDecoderFromPbOutOwn]
    refine Reaches.mono_pre
      (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x190 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun _ => ?_)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sym_steps to 0x0008
    sym_branch hbr
    rw [shiftStatesAt_addr pl (id := arm9OkStageAtom.id) 0x0bb4#64 0x149c#64 0x2050#64]
    refine with_cur_rb fun rbCur hrbCur => ?_
    have p48_50 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x48#64) 8 8 0x10
      (bupd_uninit_u64 _ (BitVec.ofNat 64 uc.auth.macKey.length))
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
        bupd_uninit_u64 ((rb0.sp - 0x980#64) + 0x50#64) (BitVec.ofNat 64 uc.es.length))
    have hb58 := bupd_uninit_pair (rb0.sp - 0x980#64) 0x48 0x10 0x58 (Carbon.bupd_intro _) p48_50
    have hb88 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x88#64) 8 8 0x10
      (bupd_uninit_u64 _ (BitVec.ofNat 64 uc.hdr.length))
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
        Carbon.bupd_intro (ptsToUninit ((rb0.sp - 0x980#64) + 0x90#64) 8))
    have h779 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x779#64) 391 16 407
      (Carbon.bupd_intro _)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
        Carbon.bupd_intro (ptsToUninit ((rb0.sp - 0x980#64) + 0x900#64) 0x10))
    have h778 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x778#64) 1 407 408
      (bupd_uninit_u8 _ (StatesDefs.polyErrTagByte polyErr))
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using h779)
    have h770 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x770#64) 8 408 416
      (bupd_uninit_u64 _ vecNoneNicheWord)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using h778)
    have h10f := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x10f#64) 0x661 416 2049
      (Carbon.bupd_intro _)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using h770)
    have hf8 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0xf8#64) 23 2049 2072
      (bupd_uninit_pts _
        (leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length) ++
          (leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ leBytes64 uc.epoch) 23 (by simp))
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using h10f)
    have hec := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0xec#64) 12 2072 2084
      (Carbon.bupd_intro _)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using hf8)
    have hbe8 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0xe8#64) 4 2084 0x828
      (bupd_uninit_pts _ eb4 4 heb4)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using hec)
    refine reaches_bupd_in hb58 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in hb88 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in hbe8 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (reclaim_ite_buf m ptrRk uc.auth.rootKey capRk hrk_le (by omega)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (reclaim_ite_buf m ptrMk uc.auth.macKey capMk hmk_le (by omega)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (reclaim_ite_buf m ptrHdr uc.hdr capHdr hh_le (by omega)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (reclaim_ite_buf m ptrEs uc.es capEs hes_le (by omega)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (reclaim_ite_buf m ptrCt1 uc.ct1 capCt1 hct1_le (by omega)) (by sep_frame; exact Entails.rfl) ?_
    have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
    have hcsCur : CsStatesFrame rb0 rbCur := by subst hrbCur; exact csStatesFrame_step hcsF _
    exact Reaches.mono_pre (by sep_perm)
      (arm9_err_drop_uc_2050 deps rb0 rbCur pbPtr sretPtr ptrRk ptrMk ptrHdr ptrEs ptrCt1
        capRk capMk capHdr capEs capCt1 pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps) pa sa
        hpl hcode_box.2 hb.hsp0 hb.hsp980 hb.hsret_bnd hsn (herr_dec polyErr rfl)
        hcrk63 hprk_ne hcmk63 hpmk_ne hch63 hph_ne hces63 hpes_ne hcc63 hpct1_ne
        hcsCur (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
        (by subst hrbCur; rfl) (by subst hrbCur; rfl) hpa hsa)
  · dsimp only [PolyDecoderFromPbOutOwn]
    refine Reaches.mono_pre
      (show _ ⊢ PolyDecoderOwn m.Block ((rb0.sp - 0x980#64) + 0x770#64) .full dec ∗ _ by sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre
      (sepConj_mono_left _ (unpack_polyDecoderOwn m.Block ((rb0.sp - 0x980#64) + 0x770#64) dec)) ?_
    simp only [sepExists_sepConj_left]
    refine Reaches.exists_left fun cap0 => Reaches.exists_left fun mid376 => Reaches.exists_left fun pad7 => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x190 ≤ 2 ^ 64 ∧
          cap0 < 2 ^ 63 ∧ mid376.length = 376 ∧ pad7.length = 7⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨_, hc0_63, hmid, hpad7⟩ => ?_)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    set mid384 := mid376 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded)
    have hm384_len : mid384.length = 384 := by simp [mid384, hmid]
    set f8_23 := leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length) ++
      (leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ leBytes64 uc.epoch
    have hf8_len : f8_23.length = 23 := by simp [f8_23]
    have hm384 : (ptsTo ((rb0.sp - 0x980#64) + 0x778#64) .full mid376 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0x8f0#64) .full (BitVec.ofNat 64 dec.ptsNeeded)) =
        ptsTo ((rb0.sp - 0x980#64) + 0x778#64) .full mid384 := by
      dsimp only [mid384, ptsToU64]
      have hp := ptsTo_append (addr := (rb0.sp - 0x980#64) + 0x778#64) (dq := .full)
        (bs1 := mid376) (bs2 := leBytes64 (BitVec.ofNat 64 dec.ptsNeeded))
        (by rw [hmid, leBytes64_length]; decide)
      rw [hmid, BitVec.add_assoc, ← BitVec.ofNat_add] at hp
      exact hp.symm
    have ⟨hm_done, hdone_tr⟩ := merge_u8_pad7 ((rb0.sp - 0x980#64) + 0x8f8#64)
      (if dec.isComplete then 1#8 else 0#8) pad7 hpad7
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm_done
    set wDone := word64OfBytesLE ([if dec.isComplete then 1#8 else 0#8] ++ pad7) 0
    refine Reaches.mono_pre (show _ ⊢ ptsTo ((rb0.sp - 0x980#64) + 0x778#64) .full mid384 ∗ _ by
      rw [← hm384]; sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre (show _ ⊢ ptsToU64 ((rb0.sp - 0x980#64) + 0x8f8#64) .full wDone ∗ _ by
      rw [← hm_done]; sep_frame; exact Entails.rfl) ?_
    rw [ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0x90#64) (m := 4) (n := 4) (by decide),
      ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0xa0#64) (m := 8) (n := 8) (by decide),
      ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0xb8#64) (m := 4) (n := 0x24) (by decide),
      ptsToUninit_add (addr := ((rb0.sp - 0x980#64) + 0xb8#64) + 4#64) (m := 4) (n := 0x20) (by decide),
      ptsToUninit_add (addr := (((rb0.sp - 0x980#64) + 0xb8#64) + 4#64) + 4#64) (m := 8) (n := 0x18) (by decide),
      ptsToUninit_add (addr := ((((rb0.sp - 0x980#64) + 0xb8#64) + 4#64) + 4#64) + 8#64) (m := 0x10) (n := 8) (by decide),
      ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0xec#64) (m := 4) (n := 8) (by decide),
      ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0x10f#64) (m := 313) (n := 1320) (by decide),
      ptsToUninit_add (addr := ((rb0.sp - 0x980#64) + 0x10f#64) + 313#64) (m := 8) (n := 1312) (by decide),
      ptsToUninit_add (addr := (((rb0.sp - 0x980#64) + 0x10f#64) + 313#64) + 8#64) (m := 32) (n := 1280) (by decide),
      ptsToUninit_add (addr := ((((rb0.sp - 0x980#64) + 0x10f#64) + 313#64) + 8#64) + 32#64) (m := 232) (n := 1048) (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rw [ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0x270#64) (m := 32) (n := 200) (by decide),
      ptsToUninit_add (addr := ((rb0.sp - 0x980#64) + 0x270#64) + 32#64) (m := 16) (n := 184) (by decide),
      ptsToUninit_add (addr := (((rb0.sp - 0x980#64) + 0x270#64) + 32#64) + 16#64) (m := 32) (n := 152) (by decide),
      ptsToUninit_add (addr := ((((rb0.sp - 0x980#64) + 0x270#64) + 32#64) + 16#64) + 32#64) (m := 32) (n := 120) (by decide),
      ptsToUninit_add (addr := (((((rb0.sp - 0x980#64) + 0x270#64) + 32#64) + 16#64) + 32#64) + 32#64) (m := 16) (n := 104) (by decide),
      ptsToUninit_add (addr := ((((((rb0.sp - 0x980#64) + 0x270#64) + 32#64) + 16#64) + 32#64) + 32#64) + 16#64) (m := 32) (n := 72) (by decide),
      ptsToUninit_add (addr := (((((((rb0.sp - 0x980#64) + 0x270#64) + 32#64) + 16#64) + 32#64) + 32#64) + 16#64) + 32#64) (m := 32) (n := 40) (by decide),
      ptsToUninit_add (addr := ((((((((rb0.sp - 0x980#64) + 0x270#64) + 32#64) + 16#64) + 32#64) + 32#64) + 16#64) + 32#64) + 32#64) (m := 32) (n := 8) (by decide),
      ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0x358#64) (m := 8) (n := 1040) (by decide),
      ptsToUninit_add (addr := ((rb0.sp - 0x980#64) + 0x358#64) + 8#64) (m := 23) (n := 1017) (by decide),
      ptsToUninit_add (addr := (((rb0.sp - 0x980#64) + 0x358#64) + 8#64) + 23#64) (m := 9) (n := 1008) (by decide),
      ptsToUninit_add (addr := ((((rb0.sp - 0x980#64) + 0x358#64) + 8#64) + 23#64) + 9#64) (m := 15) (n := 993) (by decide),
      ptsToUninit_add (addr := (((((rb0.sp - 0x980#64) + 0x358#64) + 8#64) + 23#64) + 9#64) + 15#64) (m := 1) (n := 0x3e0) (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine materialize_bytes_in ((rb0.sp - 0x980#64) + 0x94#64) 4 (by sep_frame; exact Entails.rfl) fun b94 hb94 => ?_
    refine materialize_bytes_in ((rb0.sp - 0x980#64) + 0x10f#64) 313 (by sep_frame; exact Entails.rfl) fun s100_hi hs100_hi => ?_
    refine materialize_bytes_in ((rb0.sp - 0x980#64) + 0x250#64) 32 (by sep_frame; exact Entails.rfl) fun s250_lo hs250_lo => ?_
    refine materialize_bytes_in ((rb0.sp - 0x980#64) + 0x360#64) 23 (by sep_frame; exact Entails.rfl) fun b360_0 hb360_0 => ?_
    refine materialize_bytes_in ((rb0.sp - 0x980#64) + 0x377#64) 9 (by sep_frame; exact Entails.rfl) fun b377 hb377 => ?_
    refine materialize_bytes_in ((rb0.sp - 0x980#64) + 0x380#64) 15 (by sep_frame; exact Entails.rfl) fun b380_0 hb380_0 => ?_
    refine materialize_bytes_in ((rb0.sp - 0x980#64) + 0x38f#64) 1 (by sep_frame; exact Entails.rfl) fun b38f hb38f => ?_
    refine Reaches.mono_pre (show _ ⊢ ctx ∗ regsOwn _ ∗ _ by sep_frame; exact Entails.rfl) ?_
    have h918_bnd : ((rb0.sp - 0x980#64) + 0x918#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
    have h920_sub : ((rb0.sp - 0x980#64) + 0x920#64) - 8#64 = (rb0.sp - 0x980#64) + 0x918#64 := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    have h770_add : ((rb0.sp - 0x980#64) + 0x770#64) + 0x178#64 = (rb0.sp - 0x980#64) + 0x8e8#64 := by
      rw [BitVec.add_assoc]; rfl
    sym_steps to 0x0008
    sym_branch hbr
    · exact False.elim (ofNat64_ne_nicheMinus1 hc0_63 ((cmn_minus1_beq_iff _).mp hbr))
    · sym_steps to 0x0034
      set ws360 := writeSlice b360_0 0 (leBytes128 (word128OfBytesLE (readSlice mid384 1 16) 0))
      have hws360 : ws360.length = 23 := by
        rw [Carbon.Pure.writeSlice_length (by simp [hb360_0]), hb360_0]
      sym_steps to 0x00d0
      set ws380 := writeSlice b380_0 7 (leBytes64 (word64OfBytesLE (readSlice f8_23 15 8) 0))
      have hws380 : ws380.length = 15 := by
        rw [Carbon.Pure.writeSlice_length (by simp [hb380_0]), hb380_0]
      sym_steps to 0x1b1c
      dsimp only [ws360, ws380]
      rw [shiftStatesAt_addr pl (id := arm9OkStageAtom.id) 0x0bb4#64 0x1b1c#64 0x26d0#64]
      refine with_cur_rb fun rbCur hrbCur => ?_
      have hrs_m : ∀ o n, o + n ≤ 376 → readSlice mid384 o n = readSlice mid376 o n := fun o n h => by
        unfold readSlice
        have hd : mid384.drop o = mid376.drop o ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) := by
          dsimp only [mid384]; rw [List.drop_append_of_le_length (by omega)]
        rw [hd, List.take_append_of_le_length (by simp [hmid]; omega)]
      refine reaches_rw_in (Entails.of_eq (arm9_merge_250 (rb0.sp - 0x980#64) s250_lo mid376
        (BitVec.ofNat 64 dec.ptsNeeded) hs250_lo hmid)) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_rw_in (Entails.of_eq (arm9_merge_360 (rb0.sp - 0x980#64) b360_0 b377 b380_0 b38f mid376
        (BitVec.ofNat 64 dec.ptsNeeded) (BitVec.ofNat 64 uc.auth.rootKey.length)
        (BitVec.ofNat 64 uc.ct1.length) uc.epoch hb360_0 hb377 hb380_0 hb38f hmid))
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_rw_in (Entails.of_eq (arm9_merge_f8 (rb0.sp - 0x980#64) s100_hi
        (BitVec.ofNat 64 uc.auth.rootKey.length) (BitVec.ofNat 64 uc.ct1.length) uc.epoch hs100_hi))
        (by sep_frame; exact Entails.rfl) ?_
      have p88 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x88#64) 8 4 12
        (bupd_uninit_u64 _ (BitVec.ofNat 64 uc.hdr.length))
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
          Carbon.bupd_intro (ptsToUninit ((rb0.sp - 0x980#64) + 0x90#64) 4))
      have p80 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x80#64) 8 12 20
        (bupd_uninit_u64 _ (BitVec.ofNat 64 capEs))
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p88)
      have p78 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x78#64) 8 20 28
        (Carbon.bupd_intro _)
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p80)
      have p70 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x70#64) 8 28 36
        (bupd_uninit_u64 _ (BitVec.ofNat 64 capMk))
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p78)
      have p68 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x68#64) 8 36 44
        (bupd_uninit_u64 _ (BitVec.ofNat 64 capRk))
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p70)
      have p60 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x60#64) 8 44 52
        (Carbon.bupd_intro _)
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p68)
      have p58 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x58#64) 8 52 60
        (bupd_uninit_u64 _ ptrEs)
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p60)
      have p50 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x50#64) 8 60 68
        (bupd_uninit_u64 _ (BitVec.ofNat 64 uc.es.length))
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p58)
      have p48 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x48#64) 8 68 76
        (bupd_uninit_u64 _ (BitVec.ofNat 64 uc.auth.macKey.length))
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p50)
      have hb0_94 := bupd_uninit_pair (rb0.sp - 0x980#64) 0x48 76 0x94 (Carbon.bupd_intro _) p48
      have hb98 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x98#64) 8 8 0x10
        (bupd_uninit_u64 _ ptrHdr)
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
          Carbon.bupd_intro (ptsToUninit ((rb0.sp - 0x980#64) + 0xa0#64) 8))
      have hbb0 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0xb0#64) 8 4 0x0c
        (bupd_uninit_u64 _ ptrMk)
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
          Carbon.bupd_intro (ptsToUninit ((rb0.sp - 0x980#64) + 0xb8#64) 4))
      have pe8 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0xe8#64) 4 4 8
        (bupd_uninit_pts _ eb4 4 heb4)
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
          Carbon.bupd_intro (ptsToUninit ((rb0.sp - 0x980#64) + 0xec#64) 4))
      have hbe0 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0xe0#64) 8 8 0x10
        (bupd_uninit_u64 _ (BitVec.ofNat 64 capHdr))
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using pe8)
      have p8f8 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x8f8#64) 8 16 24
        (bupd_uninit_u64 _ wDone)
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
          Carbon.bupd_intro (ptsToUninit ((rb0.sp - 0x980#64) + 0x900#64) 0x10))
      have p778 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x778#64) 384 24 408
        (bupd_uninit_pts _ mid384 384 hm384_len)
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p8f8)
      have hb770 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x770#64) 8 408 0x1a0
        (bupd_uninit_u64 _ (BitVec.ofNat 64 cap0))
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p778)
      refine reaches_bupd_in hb0_94 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_bupd_in hb98 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_bupd_in hbb0 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_bupd_in hbe0 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_bupd_in (bupd_uninit_u64 ((rb0.sp - 0x980#64) + 0xf8#64) _) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_bupd_in hb770 (by sep_frame; exact Entails.rfl) ?_
      rw [ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0x770#64) (m := 0x28) (n := 0x178) (by decide)]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      refine materialize_bytes_in ((rb0.sp - 0x980#64) + 0x770#64) 0x28 (by sep_frame; exact Entails.rfl) fun s770 hs770 => ?_
      have hven27e8 := hpl.ven_states_from_pb 0x27e8 (by decide)
      have hcsCur : CsStatesFrame rb0 rbCur := by subst hrbCur; exact csStatesFrame_step hcsF _
      set s360_f := readSlice mid376 1 23 ++ b377 ++
        ((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ leBytes64 uc.epoch) ++ b38f
      have hs360_len : s360_f.length = 0x30 := by
        simp [s360_f, readSlice_length (show 1 + 23 ≤ mid376.length by omega), hb377, hb38f]
      have hs360_lo : s360_f.take 23 = readSlice mid376 1 23 := by
        dsimp only [s360_f]
        rw [List.append_assoc, List.append_assoc,
          List.take_append_of_le_length (by rw [readSlice_length (by omega)]),
          List.take_of_length_le (by rw [readSlice_length (by omega)])]
      have hs360_hi : readSlice s360_f 0x20 15 =
          (leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ leBytes64 uc.epoch := by
        unfold readSlice; dsimp only [s360_f]
        have hl32 : (readSlice mid376 1 23 ++ b377).length = 0x20 := by
          simp [readSlice_length (show 1 + 23 ≤ mid376.length by omega), hb377]
        rw [List.append_assoc (readSlice mid376 1 23 ++ b377),
          List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
          hl32, Nat.sub_self, List.drop_zero,
          List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      have hs250_hi : (s250_lo ++ readSlice mid376 24 232).drop 0x20 = readSlice mid376 24 232 := by
        rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
          hs250_lo, Nat.sub_self, List.drop_zero]
      have hs100_len : (((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ leBytes64 uc.epoch) ++ s100_hi).length = 0x148 := by
        simp [hs100_hi]
      have hs250_len : (s250_lo ++ readSlice mid376 24 232).length = 0x108 := by
        simp [hs250_lo, readSlice_length (show 24 + 232 ≤ mid376.length by omega)]
      set bbc := leBytes32 (BitVec.zeroExtend 32 ((readSlice mid384 0 1).getD 0 0#8))
      set wc0 := word64OfBytesLE (readSlice mid384 304 8) 0
      set wd8 := word64OfBytesLE (readSlice mid384 352 8) 0
      set wf0 := word64OfBytesLE (readSlice mid384 272 8) 0
      set w918 := word64OfBytesLE (readSlice mid384 288 8) 0
      set R_heap : SepProp :=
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
        PolyDecCoreHeap m.Block dec cap0 mid376
      have hpackCur : (SretWritten sretPtr rbCur b94 wDone bbc wc0 wd8 wf0
          (((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ leBytes64 uc.epoch) ++ s100_hi)
          (s250_lo ++ readSlice mid376 24 232) s360_f s770 w918 ∗ R_heap) ⊢
          StatesResultOwn (F := F) m.Block sretPtr .full
            (States.from_pb spqrPolyApi (spqrAuthApi F) pb) := by
        subst hrbCur
        refine arm9_pack_ok m sretPtr ptrRk ptrMk ptrHdr ptrEs ptrCt1
          capRk capMk capHdr capEs capCt1 cap0 uc dec mid376 _
          b94 wDone bbc wc0 wd8 wf0 _ _ s360_f s770 w918 pb
          hb.hsret_bnd hmid hs100_len hs250_len hs360_len hs770
          hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
          hh_le hch63 hph_ne hph_bnd hes_le hces63 hpes_ne hpes_bnd
          hct1_le hcc63 hpct1_ne hpct1_bnd (hok_dec dec rfl)
          rfl rfl rfl ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (v3_fmov_ins_leBytes128 (BitVec.ofNat 64 capCt1) ptrCt1 rfl)
          ?_ hs360_hi rfl
          (by dsimp only [bbc, mid384]
              have htr : ∀ b : BitVec 8, (leBytes32 (BitVec.zeroExtend 32 b)).getD 0 0#8 = b := fun b => by
                change (b.zeroExtend 32).extractLsb' 0 8 = b
                apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 32 by omega]
              rw [htr]
              rcases mid376 with _ | ⟨_, _⟩
              · simp at hmid
              · rfl)
          hs360_lo hs250_hi
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hdone_tr
        · dsimp only [f8_23]; unfold readSlice
          rw [List.drop_zero, List.append_assoc, List.take_append,
            List.take_of_length_le (by simp), word64OfBytesLE_append_8 _ _ (by simp)]
          exact Carbon.Pure.word64OfBytesLE_leBytes64 _
        · exact (truncate8_word32_exact4 eb4 heb4).trans heb4_0
        all_goals
          first
          | (rw [leBytes64_word64_readSlice8 mid384 _ (by omega)]; exact hrs_m _ 8 (by decide))
          | (rw [leBytes128_word128_readSlice16 mid384 368 (by omega)]
             unfold readSlice; dsimp only [mid384]
             rw [List.drop_append, show mid376.length = 376 from hmid,
               show (368 - 376 : Nat) = 0 by decide, List.drop_zero,
               List.take_append, show (mid376.drop 368).length = 8 by simp [hmid],
               List.take_of_length_le (by simp [hmid]), List.take_of_length_le (by simp),
               List.take_of_length_le (by simp [hmid])])
      exact Reaches.mono_pre (by
        dsimp only [OkStageOwn, OkStageGaps, R_heap, ptsToU64]
        try simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        sep_perm)
        (exec_ok_26d0 deps rb0 rbCur pbPtr sretPtr pb
          b94 wDone bbc wc0 wd8 wf0
          (((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ leBytes64 uc.epoch) ++ s100_hi)
          (s250_lo ++ readSlice mid376 24 232) s360_f s770 w918
          R_heap physAvail slotsAvail (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
          (statesSubStackNeed deps) pa sa hcode_box.2
          hven27e8 hb.hsp0 hb.hsp980 hb.hsret_al hb.hsret_bnd
          hb94 rfl hs100_len hs250_len hs360_len hs770
          hcsCur (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
          (by subst hrbCur; rfl) (by subst hrbCur; rfl) hpa hsa hpackCur)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm9d
