/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm8a
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm8b
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm8e
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 8: `EkReceivedCt1Sampled` (`StatesFromPbArm8`)

Proves jump-table Arm `8` (`0x06bc`, `Some(InnerState::EkReceivedCt1Sampled(v))`, 299 arm-local
insns) in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm8

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs emp ptsTo ptsToU64 ptsToUninit regsOwn
  StackBelow Reaches emp_sepConj sepConj_assoc sepExists_sepConj_left sepExists_sepConj_right
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add)
open Carbon.Pure (readSlice writeSlice readSlice_length word64OfBytesLE_leBytes64)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (V1State States ENCAPSULATION_STATE_SIZE CIPHERTEXT1_SIZE
  ENCAPSULATION_KEY_SIZE spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (ChunkedEkReceivedCt1SampledPBOwn
  OptUnchunkedCt1SentEkReceivedPBOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbPlacement
  SpqrStatesFromPbDeps optAllocPhysCost optAllocSlotsCost inlineAuthPhysCost inlineAuthSlotsCost
  leBytes64_length add_ofNat_bound ofNat64_ne_nicheMinus1)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (reaches_bupd_in reaches_rw_in
  reaches_merge_uninit_in forget_u64 cbz_zero_of_lt cbz_ne_zero cmp_bne_ne cmp_bne_eq_of_lt
  cmn_minus1_beq_iff jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesFromPbPhysNeed statesFromPbSlotsNeed
  statesSubStackNeed CsStatesFrame StatesCalleeSavedSlots StatesPostGoal csStatesFrame_step)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (leBytes64_word64_readSlice8
  leBytes128_word128_readSlice16 readSlice_adj_append)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ArmEntryRegs ArmEntryBounds
  clonedVecBuf_empty materialize_bytes_in)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (shiftStatesAt shiftStatesAt_addr)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm8a (sub06bcAtom codeAtomLoaded_sub06bc
  sub0728Atom codeAtomLoaded_sub0728 merge_pts_off byte_getD_readSlice1 ws_u24_mid8 ws_u24_full
  readSlice_mid merge_copy_580 merge_copy_600 OptEncHeap unpack_optPolyEncPB VecProps IteBuf
  OptAuthHeap UcRaw UcRawProps ucSlots_eq_bytes open_ucPB_in Arm8Env Arm8AuthEnv Arm8Goal)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm8b (PreErrStack Err600 arm8_err_1044
  arm8_err_2908 arm8_err_080c)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm8e (AuthMidStack arm8_clone_mk_2990
  arm8_alloc_rk_07ac)

/-! ## 1. Pure Copy/Slice Helpers for `0x06bc..0x0770` -/

private theorem zext64_trunc8 (b : BitVec 8) : (BitVec.zeroExtend 64 b).truncate 8 = b := by bv_omega

private theorem extract64_word128_leBytes64 (w0 : BitVec 64) (b8 : List (BitVec 8)) (hb8 : b8.length = 8) :
    BitVec.extractLsb' 0 64 (word128OfBytesLE (leBytes64 w0 ++ b8) 0) = w0 := by
  set v := word128OfBytesLE (leBytes64 w0 ++ b8) 0
  have h128 : leBytes128 v = leBytes64 w0 ++ b8 := by
    rw [Carbon.Pure.leBytes128_word128OfBytesLE (by simp [hb8]),
      List.drop_zero, List.take_of_length_le (by simp [hb8])]
  have ht8 : (leBytes128 v).take 8 = leBytes64 (v.extractLsb' 0 64) := by
    unfold leBytes128
    rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have ht8' : (leBytes128 v).take 8 = leBytes64 w0 := by
    rw [h128, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have hle : leBytes64 (v.extractLsb' 0 64) = leBytes64 w0 := ht8.symm.trans ht8'
  calc v.extractLsb' 0 64
    _ = word64OfBytesLE (leBytes64 (v.extractLsb' 0 64)) 0 := (word64OfBytesLE_leBytes64 _).symm
    _ = word64OfBytesLE (leBytes64 w0) 0 := by rw [hle]
    _ = w0 := word64OfBytesLE_leBytes64 w0

private theorem es_len_word_eq (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw)
    (u24 : List (BitVec 8)) (hu24 : u24.length = 24) :
    word64OfBytesLE
      (readSlice
        (writeSlice
          (writeSlice u24 0 [(BitVec.zeroExtend 64 ((readSlice (r.bytes u) 8 1).getD 0 0#8)).truncate 8])
          1 (leBytes128 (word128OfBytesLE (readSlice (r.bytes u) 9 16) 0))) 8 8) 0 =
      BitVec.ofNat 64 u.es.length := by
  have h128 := r.bytes_len u
  rw [zext64_trunc8, leBytes128_word128_readSlice16 (r.bytes u) 9 (by omega),
    ws_u24_mid8 u24 _ _ hu24 (by simp) (readSlice_length (by omega))]
  have hrs : readSlice (readSlice (r.bytes u) 9 16) 7 8 = readSlice (r.bytes u) 16 8 := by
    unfold readSlice
    rw [List.drop_take, List.drop_drop, Nat.add_comm 9 7, List.take_take, Nat.min_eq_left (by decide)]
  have hm : readSlice (r.bytes u) 16 8 = leBytes64 (BitVec.ofNat 64 u.es.length) := rfl
  rw [hrs, hm, word64OfBytesLE_leBytes64]

private theorem merge_copy_390 (sp0 : BitVec 64) (h390 : (sp0 + 0x390#64).toNat + 0x80 ≤ 2 ^ 64)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw)
    (u24 : List (BitVec 8)) (hu24 : u24.length = 24) :
    let ub := r.bytes u
    let ws1 := writeSlice u24 0 [(BitVec.zeroExtend 64 ((readSlice ub 8 1).getD 0 0#8)).truncate 8]
    let ws2 := writeSlice ws1 1 (leBytes128 (word128OfBytesLE (readSlice ub 9 16) 0))
    let ws3 := writeSlice ws2 16 (leBytes64 (word64OfBytesLE (readSlice ub 0x18 8) 0))
    (ptsToU64 (sp0 + 0x390#64) .full (BitVec.ofNat 64 r.capEs) ∗
      ptsTo (sp0 + 0x398#64) .full ws3 ∗
      ptsTo (sp0 + 0x3b0#64) .full
        (leBytes128 (word128OfBytesLE (readSlice ub 0x20 16) 0) ++
          leBytes128 (word128OfBytesLE (readSlice ub 0x30 16) 0)) ∗
      ptsTo (sp0 + 0x3d0#64) .full
        (leBytes128 (word128OfBytesLE (readSlice ub 0x40 16) 0) ++
          leBytes128 (word128OfBytesLE (readSlice ub 0x50 16) 0)) ∗
      ptsTo (sp0 + 0x3f0#64) .full
        (leBytes128 (word128OfBytesLE (readSlice ub 0x60 16) 0) ++
          leBytes128 (word128OfBytesLE (readSlice ub 0x70 16) 0))) =
      r.Slots (sp0 + 0x390#64) u := by
  intro ub ws1 ws2 ws3
  have hub : ub.length = 128 := r.bytes_len u
  have hws3 : ws3 = readSlice ub 8 24 := by
    dsimp only [ws3, ws2, ws1]
    rw [zext64_trunc8, leBytes128_word128_readSlice16 ub 9 (by omega),
      leBytes64_word64_readSlice8 ub 0x18 (by omega),
      ws_u24_full u24 _ _ _ hu24 (by simp) (readSlice_length (by omega)) (readSlice_length (by omega))]
    have ht15 : (readSlice ub 9 16).take 15 = readSlice ub 9 15 := by unfold readSlice; simp [List.take_take]
    rw [byte_getD_readSlice1 ub 8 (by omega), ht15,
      readSlice_adj_append ub 8 1 15 (by omega), readSlice_adj_append ub 8 16 8 (by omega)]
  have h0 : leBytes64 (BitVec.ofNat 64 r.capEs) = readSlice ub 0 8 := rfl
  let w16 := leBytes128_word128_readSlice16 ub; let adj := readSlice_adj_append ub
  rw [hws3, w16 0x20 (by omega), w16 0x30 (by omega), w16 0x40 (by omega), w16 0x50 (by omega),
    w16 0x60 (by omega), w16 0x70 (by omega), adj 0x20 16 16 (by omega), adj 0x40 16 16 (by omega),
    adj 0x60 16 16 (by omega)]
  have hl0 : (readSlice ub 0 8).length = 8 := readSlice_length (by omega)
  have hl8 : (readSlice ub 8 24).length = 24 := readSlice_length (by omega)
  have hl20 : (readSlice ub 0x20 32).length = 32 := readSlice_length (by omega)
  have hl40 : (readSlice ub 0x40 32).length = 32 := readSlice_length (by omega)
  have hl60 : (readSlice ub 0x60 32).length = 32 := readSlice_length (by omega)
  dsimp only [ptsToU64]; rw [h0]
  change (ptsTo (sp0 + BitVec.ofNat 64 0x390) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x398) .full _ ∗
    ptsTo (sp0 + BitVec.ofNat 64 0x3b0) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x3d0) .full _ ∗
    ptsTo (sp0 + BitVec.ofNat 64 0x3f0) .full _) = _
  simp only [← sepConj_assoc]
  rw [merge_pts_off (o1 := 0x390) (o2 := 0x398) (n1 := 8) (n2 := 24) _ _ hl0 hl8,
    merge_pts_off (o1 := 0x390) (o2 := 0x3b0) (n1 := 32) (n2 := 32) _ _ (by simp [hl0, hl8]) hl20,
    merge_pts_off (o1 := 0x390) (o2 := 0x3d0) (n1 := 64) (n2 := 32) _ _ (by simp [hl0, hl8, hl20]) hl40,
    merge_pts_off (o1 := 0x390) (o2 := 0x3f0) (n1 := 96) (n2 := 32) _ _ (by simp [hl0, hl8, hl20, hl40]) hl60]
  simp only [List.append_assoc]
  rw [adj 0x40 32 32 (by omega), adj 0x20 32 64 (by omega), adj 8 24 96 (by omega), adj 0 8 120 (by omega)]
  have hall : readSlice ub 0 128 = ub := by unfold readSlice; rw [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hub)]
  rw [hall, ucSlots_eq_bytes (sp0 + 0x390#64) h390 u r]

/-! ## 2. `0x0728..0x07a8` Copy/Length/Niche Checks & Top-Level `0x06bc` Entry -/

private theorem split_sp0_0728 (sp0 : BitVec 64) :
    ptsToUninit sp0 0x580 =
      (ptsToUninit sp0 0xa8 ∗ ptsToUninit (sp0 + 0xa8#64) 8 ∗
        ptsToUninit (sp0 + 0xb0#64) 0x2e0 ∗ ptsToUninit (sp0 + 0x390#64) 8 ∗
        ptsToUninit (sp0 + 0x398#64) 24 ∗ ptsToUninit (sp0 + 0x3b0#64) 0x20 ∗
        ptsToUninit (sp0 + 0x3d0#64) 0x20 ∗ ptsToUninit (sp0 + 0x3f0#64) 0x20 ∗
        ptsToUninit (sp0 + 0x410#64) 0x170) := by
  have hadd : ∀ (a b : Nat), (sp0 + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = sp0 + BitVec.ofNat 64 (a + b) :=
    fun a b => by rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [ptsToUninit_add (addr := sp0) (m := 0xa8) (n := 0x4d8) (by decide),
    ptsToUninit_add (addr := sp0 + 0xa8#64) (m := 8) (n := 0x4d0) (by decide), hadd 0xa8 8,
    ptsToUninit_add (addr := sp0 + 176#64) (m := 0x2e0) (n := 0x1f0) (by decide), hadd 176 0x2e0,
    ptsToUninit_add (addr := sp0 + 912#64) (m := 8) (n := 0x1e8) (by decide), hadd 912 8,
    ptsToUninit_add (addr := sp0 + 920#64) (m := 24) (n := 0x1d0) (by decide), hadd 920 24,
    ptsToUninit_add (addr := sp0 + 944#64) (m := 0x20) (n := 0x1b0) (by decide), hadd 944 0x20,
    ptsToUninit_add (addr := sp0 + 976#64) (m := 0x20) (n := 0x190) (by decide), hadd 976 0x20,
    ptsToUninit_add (addr := sp0 + 1008#64) (m := 0x20) (n := 0x170) (by decide), hadd 1008 0x20]

private theorem split_sp0_auth (sp0 : BitVec 64) :
    (ptsToUninit sp0 0xa8 ∗ ptsToUninit (sp0 + 0xb0#64) 0x2e0) =
      (ptsToUninit sp0 0x78 ∗ ptsToUninit (sp0 + 0x78#64) 8 ∗ ptsToUninit (sp0 + 0x80#64) 0x28 ∗
        ptsToUninit (sp0 + 0xb0#64) 0x20 ∗ ptsToUninit (sp0 + 0xd0#64) 8 ∗
        ptsToUninit (sp0 + 0xd8#64) 8 ∗ ptsToUninit (sp0 + 0xe0#64) 0x10 ∗
        ptsToUninit (sp0 + 0xf0#64) 8 ∗ ptsToUninit (sp0 + 0xf8#64) 0x298) := by
  have hadd : ∀ (a b : Nat), (sp0 + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = sp0 + BitVec.ofNat 64 (a + b) :=
    fun a b => by rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [ptsToUninit_add (addr := sp0) (m := 0x78) (n := 0x30) (by decide),
    ptsToUninit_add (addr := sp0 + 0x78#64) (m := 8) (n := 0x28) (by decide), hadd 0x78 8,
    ptsToUninit_add (addr := sp0 + 0xb0#64) (m := 0x20) (n := 0x2c0) (by decide), hadd 0xb0 0x20,
    ptsToUninit_add (addr := sp0 + 208#64) (m := 8) (n := 0x2b8) (by decide), hadd 208 8,
    ptsToUninit_add (addr := sp0 + 216#64) (m := 8) (n := 0x2b0) (by decide), hadd 216 8,
    ptsToUninit_add (addr := sp0 + 224#64) (m := 0x10) (n := 0x2a0) (by decide), hadd 224 0x10,
    ptsToUninit_add (addr := sp0 + 240#64) (m := 8) (n := 0x298) (by decide), hadd 240 8]
  exact Entails.antisymm (by sep_perm) (by sep_perm)

private theorem split_sp0_06bc (sp0 : BitVec 64) :
    ptsToUninit sp0 0x910 =
      (ptsToUninit sp0 0x580 ∗
        ptsToUninit (sp0 + 0x580#64) 16 ∗ ptsToUninit (sp0 + 0x590#64) 16 ∗
        ptsToUninit (sp0 + 0x5a0#64) 16 ∗ ptsToUninit (sp0 + 0x5b0#64) 16 ∗
        ptsToUninit (sp0 + 0x5c0#64) 16 ∗ ptsToUninit (sp0 + 0x5d0#64) 16 ∗
        ptsToUninit (sp0 + 0x5e0#64) 16 ∗ ptsToUninit (sp0 + 0x5f0#64) 16 ∗
        ptsToUninit (sp0 + 0x600#64) 16 ∗ ptsToUninit (sp0 + 0x610#64) 16 ∗
        ptsToUninit (sp0 + 0x620#64) 16 ∗ ptsToUninit (sp0 + 0x630#64) 8 ∗
        ptsToUninit (sp0 + 0x638#64) 0x2d8) := by
  rw [ptsToUninit_add (addr := sp0) (m := 0x580) (n := 0x390) (by decide),
    ptsToUninit_add (addr := sp0 + 0x580#64) (m := 0x80) (n := 0x310) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x580#64) (m := 0x40) (n := 0x40) (by decide),
    ptsToUninit_add (addr := sp0 + 0x600#64) (m := 0x38) (n := 0x2d8) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x580#64) (m := 0x20) (n := 0x20) (by decide),
    ptsToUninit_add (addr := sp0 + 0x5c0#64) (m := 0x20) (n := 0x20) (by decide),
    ptsToUninit_add (addr := sp0 + 0x600#64) (m := 0x20) (n := 0x18) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x580#64) (m := 16) (n := 16) (by decide),
    ptsToUninit_add (addr := sp0 + 0x5a0#64) (m := 16) (n := 16) (by decide),
    ptsToUninit_add (addr := sp0 + 0x5c0#64) (m := 16) (n := 16) (by decide),
    ptsToUninit_add (addr := sp0 + 0x5e0#64) (m := 16) (n := 16) (by decide),
    ptsToUninit_add (addr := sp0 + 0x600#64) (m := 16) (n := 16) (by decide),
    ptsToUninit_add (addr := sp0 + 0x620#64) (m := 16) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, sepConj_assoc]

attribute [local irreducible] word64OfBytesLE word128OfBytesLE

private theorem arm8_goto_080c {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.EkReceivedCt1Sampled} {pa0 sa0 : Nat}
    (e : Arm8Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (hp : UcRawProps u r)
    (wEnc : BitVec 64) (src48 : List (BitVec 8)) (h48 : src48.length = 48)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx26 : rb.x26 = BitVec.ofNat 64 r.capEs) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x080c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0xa8 ∗ ptsToUninit (sp0 + 0xa8#64) 8 ∗ ptsToUninit (sp0 + 0xb0#64) 0x2e0 ∗
        r.Slots (sp0 + 0x390#64) u ∗ ptsToUninit (sp0 + 0x410#64) 0x1f0 ∗
        ptsToU64 (sp0 + 0x600#64) .full wEnc ∗ ptsTo (sp0 + 0x608#64) .full src48 ∗
        ptsToUninit (sp0 + 0x638#64) 0x2d8 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗ r.Heap m u ∗ OptEncHeap m.Block v.sendingCt1 wEnc src48 ∗
        ptsToUninit pbPtr 0x90 ∗ ptsTo (pbPtr + 0x90#64) .full src48 ∗
        ptsToUninit (pbPtr + 0xc0#64) 0x20 ∗ m.Heap pa0 sa0)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only; let sp0 := rb0.sp - 0x980#64
  have hsrc_u : ptsTo (pbPtr + 0x90#64) .full src48 ⊢ |==> ptsToUninit (pbPtr + 0x90#64) 0x30 := by
    simpa [h48] using ptsTo_uninit_of_full (pbPtr + 0x90#64) src48
  refine reaches_bupd_in hsrc_u (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0xa8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0xb0 0x2e0 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in pbPtr 0x90 0x30 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in pbPtr 0xc0 0x20 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact jump_join (arm8_err_080c e rb u r wEnc src48 pa0 sa0 hp herr h48 hcsF hsp hx19 hx26
      (by omega) (by omega)) (by dsimp only [PreErrStack, sp0]; sep_perm)

private theorem arm8_at_0728 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.EkReceivedCt1Sampled} {pa0 sa0 : Nat}
    (e : Arm8Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (hp : UcRawProps u r)
    (wEnc : BitVec 64) (src48 : List (BitVec 8)) (huc : v.uc = some u) (h48 : src48.length = 48)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx23 : rb.x23 = (rb0.sp - 0x980#64) + 0x360#64)
    (hx26 : rb.x26 = BitVec.ofNat 64 r.capEs) (hx28 : rb.x28 = pbPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0728#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x580 ∗ ptsTo (sp0 + 0x580#64) .full (r.bytes u) ∗
        ptsToU64 (sp0 + 0x600#64) .full wEnc ∗ ptsTo (sp0 + 0x608#64) .full src48 ∗
        ptsToUninit (sp0 + 0x638#64) 0x2d8 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗ r.Heap m u ∗ OptEncHeap m.Block v.sendingCt1 wEnc src48 ∗
        ptsToUninit pbPtr 8 ∗ ptsTo (pbPtr + 8#64) .full (r.bytes u) ∗
        ptsToU64 (pbPtr + 0x88#64) .full wEnc ∗ ptsTo (pbPtr + 0x90#64) .full src48 ∗
        ptsToUninit (pbPtr + 0xc0#64) 0x20 ∗ m.Heap pa0 sa0)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only; let sp0 := rb0.sp - 0x980#64
  have hsp0_16 := e.hb.sp0_align16; have hsp0_bnd := e.hb.sp0_bound; have hpb_bnd := e.hb.hpb_bnd
  have ha8_bnd : (sp0 + 0xa8#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h390_bnd : (sp0 + 0x390#64).toNat + 0x80 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h580_bnd : (sp0 + 0x580#64).toNat + 0x80 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hp8_bnd : (pbPtr + 8#64).toNat + 0x80 ≤ 2 ^ 64 := add_ofNat_bound hpb_bnd (by decide)
  have hub_len : (r.bytes u).length = 128 := r.bytes_len u
  refine reaches_rw_in (Entails.of_eq (split_sp0_0728 sp0)) (by sep_frame; exact Entails.rfl) ?_
  refine materialize_bytes_in (sp0 + 0x398#64) 24 (by sep_frame; exact Entails.rfl) fun u24 hu24 => ?_
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x23 := sp0 + 0x360#64,
        x26 := BitVec.ofNat 64 r.capEs, x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at *; rw [hsp, hx19, hx23, hx26, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  have hsub : ctx ⊢ CodeAtomLoaded sub0728Atom (shiftStatesAt pl 0x0728#64) :=
    e.hcode.trans codeAtomLoaded_sub0728
  rw [← shiftStatesAt_addr pl (id := sub0728Atom.id) 0x0728#64 0x0000#64 0x0728#64]
  dsimp only [sp0] at *
  sym_steps to 0x0024
  set ws1 := writeSlice u24 0 [(BitVec.zeroExtend 64 ((readSlice (r.bytes u) 8 1).getD 0 0#8)).truncate 8]
  have hws1 : ws1.length = 24 := by rw [Carbon.Pure.writeSlice_length (by simp [hu24]), hu24]
  sym_steps to 0x002c
  set ws2 := writeSlice ws1 1 (leBytes128 (word128OfBytesLE (readSlice (r.bytes u) 9 16) 0))
  have hws2 : ws2.length = 24 := by rw [Carbon.Pure.writeSlice_length (by simp [hws1]), hws1]
  sym_steps to 0x0048
  conv in regsOwn _ => rw [es_len_word_eq u r u24 hu24]
  refine reaches_rw_in (Entails.of_eq (merge_copy_390 (rb0.sp - 0x980#64) h390_bnd u r u24 hu24))
    (by sep_frame; exact Entails.rfl) ?_
  have hub_sp : ptsTo ((rb0.sp - 0x980#64) + 0x580#64) .full (r.bytes u) ⊢
      |==> ptsToUninit ((rb0.sp - 0x980#64) + 0x580#64) 0x80 := by
    simpa [hub_len] using ptsTo_uninit_of_full ((rb0.sp - 0x980#64) + 0x580#64) (r.bytes u)
  have hub_pb : ptsTo (pbPtr + 8#64) .full (r.bytes u) ⊢ |==> ptsToUninit (pbPtr + 8#64) 0x80 := by
    simpa [hub_len] using ptsTo_uninit_of_full (pbPtr + 8#64) (r.bytes u)
  refine reaches_bupd_in hub_sp (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in hub_pb (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (pbPtr + 0x88#64) wEnc) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x410#64) 0x170 0x80 (by decide)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in pbPtr 8 0x80 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in pbPtr 0x88 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [UcRaw.Slots]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sym_branch hcond_es
  · rw [shiftStatesAt_addr pl (id := sub0728Atom.id) 0x0728#64 0x00e4#64 0x080c#64]; clear hsub
    have hes_ne : u.es.length ≠ 2080 := cmp_bne_ne hcond_es
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      simp [States.from_pb, e.hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.from_pb,
        huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.from_pb,
        ENCAPSULATION_STATE_SIZE, hes_ne, Bind.bind, Except.bind, Functor.map, Except.map]
    exact jump_join (arm8_goto_080c e _ u r hp wEnc src48 h48 herr (csStatesFrame_step hcsF _) rfl rfl rfl)
      (by dsimp only [UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_perm)
  · have hes_len : u.es.length = 2080 :=
      cmp_bne_eq_of_lt (Nat.lt_of_le_of_lt hp.ves.hle hp.ves.hc63) (by decide) hcond_es
    sym_steps to 0x0054; sym_branch hcond_ct1
    · rw [shiftStatesAt_addr pl (id := sub0728Atom.id) 0x0728#64 0x00e4#64 0x080c#64]; clear hsub
      have hct_ne : u.ct1.length ≠ 960 := cmp_bne_ne hcond_ct1
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
        simp [States.from_pb, e.hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.from_pb,
          huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.from_pb,
          ENCAPSULATION_STATE_SIZE, CIPHERTEXT1_SIZE, hes_len, hct_ne,
          Bind.bind, Except.bind, Functor.map, Except.map]
      exact jump_join (arm8_goto_080c e _ u r hp wEnc src48 h48 herr (csStatesFrame_step hcsF _) rfl rfl rfl)
        (by dsimp only [UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_perm)
    · have hct_len : u.ct1.length = 960 :=
        cmp_bne_eq_of_lt (Nat.lt_of_le_of_lt hp.vct1.hle hp.vct1.hc63) (by decide) hcond_ct1
      sym_steps to 0x0060; sym_branch hcond_ek
      · rw [shiftStatesAt_addr pl (id := sub0728Atom.id) 0x0728#64 0x00e4#64 0x080c#64]; clear hsub
        have hek_ne : u.ek.length ≠ 1152 := cmp_bne_ne hcond_ek
        have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
          simp [States.from_pb, e.hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.from_pb,
            huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.from_pb,
            ENCAPSULATION_STATE_SIZE, CIPHERTEXT1_SIZE, ENCAPSULATION_KEY_SIZE, hes_len, hct_len, hek_ne,
            Bind.bind, Except.bind, Functor.map, Except.map]
        exact jump_join (arm8_goto_080c e _ u r hp wEnc src48 h48 herr (csStatesFrame_step hcsF _) rfl rfl rfl)
          (by dsimp only [UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_perm)
      · have hek_len : u.ek.length = 1152 :=
          cmp_bne_eq_of_lt (Nat.lt_of_le_of_lt hp.vek.hle hp.vek.hc63) (by decide) hcond_ek
        rcases hauth : u.auth with _ | a
        · dsimp only [UcRaw.Heap]; rw [hauth]; dsimp only [OptAuthHeap]
          refine Reaches.mono_pre (show _ ⊢ ⌜r.w0 = vecNoneNicheWord⌝ ∗ _ by sep_frame; exact Entails.rfl)
            (Reaches.pure_left fun hw0 => ?_)
          rw [hw0]; sym_steps to 0x21e0
          rw [shiftStatesAt_addr pl (id := sub0728Atom.id) 0x0728#64 0x21e0#64 0x2908#64]; clear hsub
          have hsrc_u : ptsTo (pbPtr + 0x90#64) .full src48 ⊢ |==> ptsToUninit (pbPtr + 0x90#64) 0x30 := by
            simpa [h48] using ptsTo_uninit_of_full (pbPtr + 0x90#64) src48
          refine reaches_bupd_in hsrc_u (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xa8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xb0 0x2e0 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in pbPtr 0x90 0x30 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in pbPtr 0xc0 0x20 (by decide) (by sep_frame; exact Entails.rfl) ?_
          have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
            simp [States.from_pb, e.hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.from_pb,
              huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.from_pb,
              ENCAPSULATION_STATE_SIZE, CIPHERTEXT1_SIZE, ENCAPSULATION_KEY_SIZE, hes_len, hct_len, hek_len,
              hauth, Bind.bind, Except.bind, Functor.map, Except.map]
          have hp0 : emp ⊢ (⌜True⌝ : SepProp) := Carbon.pure_intro trivial
          exact jump_join (arm8_err_2908 e _ u r wEnc src48 pa0 sa0 hp hauth herr h48
              (csStatesFrame_step hcsF _) rfl rfl (by omega) (by omega))
            (by dsimp only [PreErrStack, UcRaw.Slots, UcRaw.Heap]
                rw [hauth]; dsimp only [OptAuthHeap]
                simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw0]
                sep_rw [← emp_sepConj (ptsToUninit pbPtr 0xe0)]; sep_rw [hp0]; sep_perm)
        · have hmax := e.hb.hmax
          simp only [StatesFromPbBase.V1StateAuthMaxOk, e.hpb, huc, StatesFromPbBase.OptAuthMaxOk, hauth] at hmax
          rcases hmax with ⟨hrk_max, hmk_max⟩
          have ae : Arm8AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 pa0 sa0 :=
            ⟨e, huc, hes_len, hct_len, hek_len, hauth, hrk_max, hmk_max, h48⟩
          have hrk63 : a.rootKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hrk_max; omega
          have hphys := e.hb.hphys; have hslots := e.hb.hslots
          simp only [statesFromPbPhysNeed, statesFromPbSlotsNeed, e.hpb,
            StatesFromPbCommon.optInlineAuthPhys, StatesFromPbCommon.optInlineAuthSlots,
            huc, hauth, inlineAuthPhysCost, inlineAuthSlotsCost] at hphys hslots
          dsimp only [UcRaw.Heap]; rw [hauth]; dsimp only [OptAuthHeap]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
          refine Reaches.exists_left fun capRk => Reaches.exists_left fun capMk => Reaches.mono_pre
            (show _ ⊢ ⌜VecProps r.w1 a.rootKey capRk ∧ VecProps r.w4 a.macKey capMk ∧
                r.w0 = BitVec.ofNat 64 capRk ∧ r.w2 = BitVec.ofNat 64 a.rootKey.length ∧
                r.w3 = BitVec.ofNat 64 capMk ∧ r.w5 = BitVec.ofNat 64 a.macKey.length⌝ ∗ _
              by sep_frame; exact Entails.rfl)
            (Reaches.pure_left fun ⟨vrk, vmk, hw0, hw2, hw3, hw5⟩ => ?_)
          rw [hw0, hw2]; sym_steps to 0x006c; sym_branch hcond_auth
          · exfalso; exact ofNat64_ne_nicheMinus1 vrk.hc63 ((cmn_minus1_beq_iff _).mp hcond_auth)
          · refine reaches_rw_in (Entails.of_eq (split_sp0_auth (rb0.sp - 0x980#64)))
              (by sep_frame; exact Entails.rfl) ?_
            sym_steps to 0x0080; sym_branch hcond_rk
            · rw [shiftStatesAt_addr pl (id := sub0728Atom.id) 0x0728#64 0x2260#64 0x2988#64]; clear hsub
              have hcode := e.hcode
              have hrk0 : a.rootKey.length = 0 := cbz_zero_of_lt hrk63 hcond_rk
              have hf0_bnd : ((rb0.sp - 0x980#64) + 0xf0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
              sym_steps to 0x2990
              have hcl := clonedVecBuf_empty m a.rootKey hrk0
              have hpa_fin : pa0 - statesFromPbPhysNeed deps pb ≤
                  pa0 - optAllocPhysCost a.macKey.length - StatesFromPbCommon.optEncPhys deps v.sendingCt1 := by
                simp only [statesFromPbPhysNeed, e.hpb, StatesFromPbCommon.optInlineAuthPhys,
                  huc, hauth, inlineAuthPhysCost, optAllocPhysCost, hrk0, ↓reduceIte, Nat.zero_add]; omega
              have hsa_fin : sa0 - statesFromPbSlotsNeed deps pb ≤
                  sa0 - optAllocSlotsCost a.macKey.length - StatesFromPbCommon.optEncSlots deps v.sendingCt1 := by
                simp only [statesFromPbSlotsNeed, e.hpb, StatesFromPbCommon.optInlineAuthSlots,
                  huc, hauth, inlineAuthSlotsCost, optAllocSlotsCost, hrk0, ↓reduceIte, Nat.zero_add]; omega
              simp only [optAllocPhysCost, optAllocSlotsCost, hrk0, ↓reduceIte, Nat.zero_add] at hphys hslots
              exact jump_join (arm8_clone_mk_2990 ae _ r hp 1#64 wEnc capRk capMk pa0 sa0
                  vrk vmk hw3 hw5 (csStatesFrame_step hcsF _) rfl rfl (by simp [hrk0]) rfl rfl rfl rfl rfl
                  hphys hslots hpa_fin hsa_fin)
                (by dsimp only [AuthMidStack, UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw0, hw2]
                    sep_rw [← emp_sepConj (ptsToUninit pbPtr 0x90)]; sep_rw [hcl]; sep_perm)
            · rw [shiftStatesAt_addr pl (id := sub0728Atom.id) 0x0728#64 0x0084#64 0x07ac#64]; clear hsub
              have hrk_ne : a.rootKey.length ≠ 0 := cbz_ne_zero hcond_rk
              have _ := vrk.hle; have hcrk_ne : capRk ≠ 0 := by omega
              dsimp only [IteBuf]; conv in (if capRk = 0 then _ else _) => simp only [hcrk_ne, ↓reduceIte]
              exact jump_join (arm8_alloc_rk_07ac ae _ r hp wEnc capRk capMk vrk vmk hw3 hw5 hrk_ne
                  (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl hphys hslots)
                (by dsimp only [AuthMidStack, UcRaw.Slots, IteBuf]
                    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw0, hw2]; sep_perm)

set_option maxHeartbeats 1200000 in
/-- Jump-table Arm `8` (`0x06bc`, `Some(InnerState::EkReceivedCt1Sampled(v))`, 299 arm-local insns). -/
theorem exec_arm8_ekReceivedCt1Sampled {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.EkReceivedCt1Sampled)
    (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hr : ArmEntryRegs rb0 rb pbPtr sretPtr)
    (hpb : pb.innerState = some (.ekReceivedCt1Sampled v)) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x06bc#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        ptsToUninit pbPtr 8 ∗
        ChunkedEkReceivedCt1SampledPBOwn m.Block (pbPtr + 8#64) .full v ∗
        ptsToUninit (pbPtr + 0xc0#64) 32 ∗
        m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  let sp0 := rb0.sp - 0x980#64
  have env : Arm8Env deps rb0 pbPtr sretPtr pb v physAvail slotsAvail := ⟨hpl, hcode, hb, hpb⟩
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound; have hpb_bnd := hb.hpb_bnd
  have hp8_bnd : (pbPtr + 8#64).toNat + 0x80 ≤ 2 ^ 64 := add_ofNat_bound hpb_bnd (by decide)
  have hp88_bnd : (pbPtr + 0x88#64).toNat + 0x38 ≤ 2 ^ 64 := add_ofNat_bound hpb_bnd (by decide)
  have h580_bnd : (sp0 + 0x580#64).toNat + 0xb8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hrb_base : rb =
      { rb with sp := sp0, x19 := sretPtr, x23 := sp0 + 0x360#64, x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    have hsp := hr.hsp; have hx19 := hr.hx19; have hx23 := hr.hx23; have hx28 := hr.hx28; have hx29 := hr.hx29
    cases rb; dsimp only [sp0] at *; rw [hsp, hx19, hx23, hx28, hx29]
  conv in regsOwn _ => rw [hrb_base]
  dsimp only [ChunkedEkReceivedCt1SampledPBOwn, sp0] at *
  refine Reaches.mono_pre (show _ ⊢ ⌜(pbPtr + 8#64).toNat + 0xb8 ≤ 2 ^ 64⌝ ∗ _
      by sep_frame; exact Entails.rfl) (Reaches.pure_left fun _ => ?_)
  refine reaches_rw_in (unpack_optPolyEncPB m.Block ((pbPtr + 8#64) + 0x80#64) v.sendingCt1)
    (by sep_frame; exact Entails.rfl) ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun wEnc => Reaches.exists_left fun src48 => Reaches.mono_pre
    (show _ ⊢ ⌜((pbPtr + 8#64) + 0x80#64).toNat + 0x38 ≤ 2 ^ 64 ∧ src48.length = 48⌝ ∗ _
      by sep_frame; exact Entails.rfl) (Reaches.pure_left fun ⟨_, h48⟩ => ?_)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have henc56 : (ptsToU64 (pbPtr + 0x88#64) .full wEnc ∗ ptsTo (pbPtr + 0x90#64) .full src48) =
      ptsTo (pbPtr + 0x88#64) .full (leBytes64 wEnc ++ src48) := by
    rw [ptsTo_append (by simp [h48]), leBytes64_length,
      show (pbPtr + 0x88#64) + 8#64 = pbPtr + 0x90#64 by rw [BitVec.add_assoc]; rfl]; rfl
  refine reaches_rw_in (Entails.of_eq henc56) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_rw_in (Entails.of_eq (split_sp0_06bc (rb0.sp - 0x980#64)))
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn]
  rcases huc : v.uc with _ | u
  · simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun tail120 => Reaches.mono_pre
      (show _ ⊢ ⌜(pbPtr + 8#64).toNat + 0x80 ≤ 2 ^ 64 ∧ tail120.length = 120⌝ ∗ _
        by sep_frame; exact Entails.rfl) (Reaches.pure_left fun ⟨_, ht120⟩ => ?_)
    have huc128 : (ptsToU64 (pbPtr + 8#64) .full vecNoneNicheWord ∗ ptsTo ((pbPtr + 8#64) + 8#64) .full tail120) =
        ptsTo (pbPtr + 8#64) .full (leBytes64 vecNoneNicheWord ++ tail120) := by
      rw [ptsTo_append (by simp [ht120]), leBytes64_length]; rfl
    refine reaches_rw_in (Entails.of_eq huc128) (by sep_frame; exact Entails.rfl) ?_
    have _hnone128 : (leBytes64 vecNoneNicheWord ++ tail120).length = 128 := by simp [ht120]
    have hsub : ctx ⊢ CodeAtomLoaded sub06bcAtom (shiftStatesAt pl 0x06bc#64) :=
      hcode.trans codeAtomLoaded_sub06bc
    clear hcode; rw [← shiftStatesAt_addr pl (id := sub06bcAtom.id) 0x06bc#64 0x0000#64 0x06bc#64]
    sym_steps to 0x0068
    conv in regsOwn _ => rw [extract64_word128_leBytes64 vecNoneNicheWord (readSlice tail120 0 8) (readSlice_length (by omega))]
    sym_steps to 0x0988
    rw [shiftStatesAt_addr pl (id := sub06bcAtom.id) 0x06bc#64 0x0988#64 0x1044#64]; clear hsub
    refine reaches_rw_in (Entails.of_eq (merge_copy_580 (rb0.sp - 0x980#64)
        (leBytes64 vecNoneNicheWord ++ tail120) (by simp [ht120])))
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (Entails.of_eq (merge_copy_600 (rb0.sp - 0x980#64) hsp0_bnd wEnc src48 h48))
      (by sep_frame; exact Entails.rfl) ?_
    have hf_sp : ptsTo ((rb0.sp - 0x980#64) + 0x580#64) .full (leBytes64 vecNoneNicheWord ++ tail120) ⊢
        |==> ptsToUninit ((rb0.sp - 0x980#64) + 0x580#64) 0x80 := by
      simpa [ht120] using ptsTo_uninit_of_full ((rb0.sp - 0x980#64) + 0x580#64) (leBytes64 vecNoneNicheWord ++ tail120)
    have hf_pb1 : ptsTo (pbPtr + 8#64) .full (leBytes64 vecNoneNicheWord ++ tail120) ⊢
        |==> ptsToUninit (pbPtr + 8#64) 0x80 := by
      simpa [ht120] using ptsTo_uninit_of_full (pbPtr + 8#64) (leBytes64 vecNoneNicheWord ++ tail120)
    have hf_pb2 : ptsTo (pbPtr + 0x88#64) .full (leBytes64 wEnc ++ src48) ⊢
        |==> ptsToUninit (pbPtr + 0x88#64) 0x38 := by
      simpa [h48] using ptsTo_uninit_of_full (pbPtr + 0x88#64) (leBytes64 wEnc ++ src48)
    refine reaches_bupd_in hf_sp (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in hf_pb1 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in hf_pb2 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x580 0x80 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in pbPtr 8 0x80 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in pbPtr 0x88 0x38 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in pbPtr 0xc0 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.from_pb,
        huc, Bind.bind, Except.bind, Functor.map, Except.map]
    exact jump_join (arm8_err_1044 env _ wEnc src48 physAvail slotsAvail herr h48
        (csStatesFrame_step hr.csF _) rfl rfl (by omega) (by omega)) (by dsimp only [Err600]; sep_perm)
  · refine open_ucPB_in m (pbPtr + 8#64) u (by dsimp only; sep_frame; exact Entails.rfl) fun r hp => ?_
    have hsub : ctx ⊢ CodeAtomLoaded sub06bcAtom (shiftStatesAt pl 0x06bc#64) :=
      hcode.trans codeAtomLoaded_sub06bc
    clear hcode
    set rbE : MachineRegs :=
      { rb with
        sp := rb0.sp - 0x980#64, x19 := sretPtr,
        x23 := (rb0.sp - 0x980#64) + 0x360#64, x28 := pbPtr, x29 := (rb0.sp - 0x980#64) + 0x920#64 }
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn rbE ∗
          StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
          ptsToUninit (rb0.sp - 0x980#64) 0x580 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x580#64) 16 ∗ ptsToUninit ((rb0.sp - 0x980#64) + 0x590#64) 16 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x5a0#64) 16 ∗ ptsToUninit ((rb0.sp - 0x980#64) + 0x5b0#64) 16 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x5c0#64) 16 ∗ ptsToUninit ((rb0.sp - 0x980#64) + 0x5d0#64) 16 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x5e0#64) 16 ∗ ptsToUninit ((rb0.sp - 0x980#64) + 0x5f0#64) 16 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x600#64) 16 ∗ ptsToUninit ((rb0.sp - 0x980#64) + 0x610#64) 16 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x620#64) 16 ∗ ptsToUninit ((rb0.sp - 0x980#64) + 0x630#64) 8 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x638#64) 0x2d8 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
          StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗ r.Heap m u ∗
          ptsToUninit pbPtr 8 ∗ ptsTo (pbPtr + 8#64) .full (r.bytes u) ∗
          ptsTo (pbPtr + 0x88#64) .full (leBytes64 wEnc ++ src48) ∗
          OptEncHeap m.Block v.sendingCt1 wEnc src48 ∗
          ptsToUninit (pbPtr + 0xc0#64) 32 ∗ m.Heap physAvail slotsAvail by dsimp only [rbE]; sep_perm) ?_
    dsimp only [rbE]
    have hub_len : (r.bytes u).length = 128 := r.bytes_len u
    have _h48_w : (leBytes64 wEnc ++ src48).length = 56 := by simp [h48]
    rw [← shiftStatesAt_addr pl (id := sub06bcAtom.id) 0x06bc#64 0x0000#64 0x06bc#64]
    sym_steps to 0x0068
    have hrs0_16 : readSlice (r.bytes u) 0 16 = leBytes64 (BitVec.ofNat 64 r.capEs) ++ leBytes64 r.ptrEs := rfl
    have hx26_eq : BitVec.extractLsb' 0 64 (word128OfBytesLE (readSlice (r.bytes u) 0 16) 0) =
        BitVec.ofNat 64 r.capEs := by
      rw [hrs0_16]; exact extract64_word128_leBytes64 _ _ (by simp)
    conv in regsOwn _ => rw [hx26_eq]
    sym_branch hcond
    · exfalso; exact ofNat64_ne_nicheMinus1 hp.ves.hc63 ((cmn_minus1_beq_iff _).mp hcond)
    · rw [shiftStatesAt_addr pl (id := sub06bcAtom.id) 0x06bc#64 0x006c#64 0x0728#64]; clear hsub
      refine reaches_rw_in (Entails.of_eq (merge_copy_580 (rb0.sp - 0x980#64) (r.bytes u) hub_len))
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_rw_in (Entails.of_eq (merge_copy_600 (rb0.sp - 0x980#64) hsp0_bnd wEnc src48 h48))
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_rw_in (Entails.of_eq henc56.symm) (by sep_frame; exact Entails.rfl) ?_
      exact jump_join (arm8_at_0728 env _ u r hp wEnc src48 huc h48
          (csStatesFrame_step hr.csF _) rfl rfl rfl rfl rfl rfl) (by sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm8
