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
public import LibsignalBinary.Proofs.Spqr.StatesFromPbArm8a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm8c
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import LibsignalBinary.Proofs.Spqr.StatesFromPbPack
import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 8 Part D: `PolyEncoder::from_pb` & `Ok` Staging (`StatesFromPbArm8d`)

Proves `0x2a20..0x2a70` (`PolyEncoder::from_pb` copy and call) and `0x2bb0..0x2cc4 -> 0x19f0`
(`Ok` staging and `SretWritten` packer) for jump-table Arm `8` (`ekReceivedCt1Sampled`) in
`LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm8d

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved ptsTo ptsToU8
  ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches sepConj_assoc sepConj_mono_left
  sepConj_mono_right sepExists_intro sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left pure_sepConj_elim_left ptsTo_append ptsTo_uninit_of_full ptsToUninit_add)
open Carbon.Pure (readSlice writeSlice readSlice_length)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Authenticator ProtoAuthenticator PolyEncoder
  PolynomialEncoder V1State States ENCAPSULATION_STATE_SIZE CIPHERTEXT1_SIZE
  ENCAPSULATION_KEY_SIZE pbToProtoPolyEncoder spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn
  PolyEncoderOwn ProtoPolyEncoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (polyEncoderFromPb_isOk)
open LibsignalBinary.Proofs.Spqr.StatesDefs (UnchunkedCt1SentEkReceivedOwn
  ChunkedEkReceivedCt1SampledOwn StatesOwn StatesResultOwn PolyEncoderFromPbOutOwn polyErrTagByte
  polyEncoderFromPbCallSpec_frameX16 polyEncoderFromPbCallSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbDeps
  leBytes64_length leBytes128_pair64 ptsTo_leBytes64_pair add_ofNat_bound ofNat64_ne_nicheMinus1
  pack_byteVec_hdr)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (reaches_bupd_in reaches_rw_in
  reaches_merge_uninit_in forget_u64 forget_optNiche_none cmn_minus1_beq_iff jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesFromPbPhysNeed statesFromPbSlotsNeed
  statesSubStackNeed CsStatesFrame StatesCalleeSavedSlots csStatesFrame_step
  csStatesFrame_after_call)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (polyEncTag64 polyEncTag32 PolyEncCoreHeap
  ProtoPolyEncHeap unpack_polyEncoderTag64)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (SretWritten SretBelow378 SretBelow230 OkStageOwn
  leBytes64_word64_readSlice8 leBytes128_word128_readSlice16 readSlice_adj_append x28_bytes7_eq
  ws_split_at15)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (sretBytes010_190 sretBytes040_190
  sretBytes048_190 sretBytes060_190 sretBytes090_190 pack_tail_218 pack_polyEncoder_at_008)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ClonedVecBuf pack_cloned_byteVec
  materialize_bytes_in exec_ok_19f0)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (shiftStatesAt shiftStatesAt_addr
  flatMap_leBytes32_len statesCodeAtomLoaded_subslice)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm8a (sub2a20Atom codeAtomLoaded_sub2a20
  merge_pts_off polyEncTag64_ne_two polyEncTag64_trunc32 byte_getD_readSlice1
  leBytes32_zext32_getD0 src48_slices_eq OptEncHeap repack_optPolyEnc_some IteBuf
  UcRaw UcRawProps Arm8AuthEnv Arm8Goal)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm8c (PStack PostErrStack arm8_err_2b2c arm8_err_2a74)

attribute [local simp]
  polyEncoderFromPbCallSpec_frameX16 polyEncoderFromPbCallSpec_frameX30

/-! ## 1. `0x2bb0..0x2cc8` Sub-Atom & Pure Byte Reassembly Helpers -/

private def ok2bb0Words : List (BitVec 32) :=
  [0x911dc3ea#32, 0x3dc237e1#32, 0x3dc23be2#32, 0x3cc89140#32, 0x395f3fe8#32, 0xaa1603eb#32, 0xad198be1#32, 0x3dc22be1#32,
   0xaa1503ee#32, 0x3d80dbe0#32, 0x3dc227e0#32, 0x52800154#32, 0x3dc233e2#32, 0x7845d149#32, 0x52810402#32, 0xad1787e0#32,
   0x3dc22fe0#32, 0x3dc213e1#32, 0x2a084128#32, 0xb8459149#32, 0x3dc21be4#32, 0xad188be0#32, 0x3dc217e0#32, 0x3dc223e3#32,
   0xaa08813c#32, 0x52807809#32, 0xf8471148#32, 0xad1503e1#32, 0x3dc21fe0#32, 0xf943f7ea#32, 0x3dc20fe2#32, 0x3dc207e1#32,
   0xf943bff1#32, 0xad1603e4#32, 0x4e080d24#32, 0x52809009#32, 0x3dc20be0#32, 0xf901c3e8#32, 0xf94407e8#32, 0xf80272ea#32,
   0x395fe3ea#32, 0xf943c3ec#32, 0x4e081f04#32, 0xaa1603f8#32, 0xf9006fe9#32, 0xf9447be9#32, 0x3d80bbe3#32, 0xf943c7fe#32,
   0xf943cbf0#32, 0xf943cfe7#32, 0xf943d3ed#32, 0xf943d7ef#32, 0xf943dbe1#32, 0xf943dfe0#32, 0xf943e3e3#32, 0x395f23e6#32,
   0x3dc1f7e3#32, 0x395f83f5#32, 0xf943fbe4#32, 0xf9447fe5#32, 0xf94073f6#32, 0xad1383e1#32, 0x3d80a7e2#32, 0xb900bfea#32,
   0xf800f2e8#32, 0xf81f83ae#32, 0xf90063ee#32, 0xf901abe9#32, 0xaa1103e9#32, 0x17fffb4b#32]
private def ok2bb0Atom : CodeAtom :=
  { id := { unit := "_spqr_ok2bb0", idx := 0 }, align := 4, bytes := ok2bb0Words.flatMap leBytes32, relocs := [] }
set_option maxRecDepth 65536 in
private theorem codeAtomLoaded_ok2bb0 {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded ok2bb0Atom (shiftStatesAt pl 0x2bb0#64) :=
  statesCodeAtomLoaded_subslice (off := 0x2bb0) (nw := 70) (by omega) rfl rfl
    (flatMap_leBytes32_len ok2bb0Words) (by decide) (by omega) (by decide)

private theorem zext64_trunc8 (b : BitVec 8) : (BitVec.zeroExtend 64 b).truncate 8 = b := by bv_omega

private theorem ws_split_at7 (wA b7 wB : List (BitVec 8))
    (hwA : wA.length = 8) (hb7 : b7.length = 7) (hwB : wB.length = 8) :
    writeSlice wA 7 (readSlice wB 0 1) ++ writeSlice b7 0 (readSlice wB 1 7) = wA.take 7 ++ wB := by
  have hr1 : (readSlice wB 0 1).length = 1 := readSlice_length (by omega)
  have hr7 : (readSlice wB 1 7).length = 7 := readSlice_length (by omega)
  have hwa : writeSlice wA 7 (readSlice wB 0 1) = wA.take 7 ++ readSlice wB 0 1 := by
    unfold writeSlice; rw [hr1, List.drop_eq_nil_of_le (by omega), List.append_nil]
  have hwb : writeSlice b7 0 (readSlice wB 1 7) = readSlice wB 1 7 := by
    unfold writeSlice; rw [List.take_zero, List.nil_append, Nat.zero_add, hr7,
      List.drop_eq_nil_of_le (by omega), List.append_nil]
  have hread : readSlice wB 0 1 ++ readSlice wB 1 7 = wB := by
    rw [readSlice_adj_append wB 0 1 7 (by omega)]; unfold readSlice
    rw [List.drop_zero, List.take_of_length_le (by omega)]
  rw [hwa, hwb, List.append_assoc, hread]

private theorem x28_word_eq (a0 : BitVec 32) (a1 : BitVec 16) (a2 : BitVec 8) :
    BitVec.zeroExtend 64 a0 ||| BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 a1 ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 a2 <<< 16))) <<< 32 =
    a0.zeroExtend 64 ||| ((a1.zeroExtend 32 ||| (a2.zeroExtend 32 <<< 16)).zeroExtend 64 <<< 32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, hi64, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32]
  · simp [h32, show i - 32 < 32 by omega, show i - 32 < 64 by omega]

private theorem pack_u64_7_parts (w32 : BitVec 32) (w16 : BitVec 16) (b6 : BitVec 8) :
    let w := BitVec.zeroExtend 64 w32 ||| (BitVec.zeroExtend 64 (w16.zeroExtend 32 ||| (b6.zeroExtend 32 <<< 16)) <<< 32)
    w.truncate 32 = w32 ∧ (w >>> 32).truncate 16 = w16 ∧ (w >>> 48).truncate 8 = b6 := by
  have hz1 : ∀ i : Nat, w32.getLsbD (32 + i) = false := fun _ => BitVec.getLsbD_of_ge _ _ (by omega)
  have hz2 : ∀ i : Nat, w32.getLsbD (48 + i) = false := fun _ => BitVec.getLsbD_of_ge _ _ (by omega)
  have hz3 : ∀ i : Nat, w16.getLsbD (48 + i - 32) = false := fun _ => BitVec.getLsbD_of_ge _ _ (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    repeat (first
      | rw [hz1] | rw [hz2] | rw [hz3] | rw [Bool.not_true] | rw [Bool.not_false]
      | rw [Bool.true_and] | rw [Bool.false_and] | rw [Bool.and_false]
      | rw [Bool.false_or] | rw [Bool.or_false]
      | rw [decide_eq_true (by omega)] | rw [decide_eq_false (by omega)])
    try (apply congrArg; omega))

private theorem pack_x28_bytes7 (bs : List (BitVec 8)) (off : Nat) (h : off + 7 ≤ bs.length) :
    (leBytes64 (BitVec.zeroExtend 64 (word32OfBytesLE (readSlice bs off 4) 0) |||
      (BitVec.zeroExtend 64 ((word16OfBytesLE (readSlice bs (off + 4) 2) 0).zeroExtend 32 |||
        (((readSlice bs (off + 6) 1).getD 0 0#8).zeroExtend 32 <<< 16)) <<< 32))).take 7 =
      readSlice bs off 7 := by
  rw [← x28_bytes7_eq]
  obtain ⟨ht32, ht16, ht8⟩ := pack_u64_7_parts (word32OfBytesLE (readSlice bs off 4) 0)
    (word16OfBytesLE (readSlice bs (off + 4) 2) 0) ((readSlice bs (off + 6) 1).getD 0 0#8)
  have hl4 : (readSlice bs off 4).length = 4 := readSlice_length (by omega)
  have hl2 : (readSlice bs (off + 4) 2).length = 2 := readSlice_length (by omega)
  have hr4 : leBytes32 (word32OfBytesLE (readSlice bs off 4) 0) = readSlice bs off 4 := by
    rw [Carbon.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (Nat.le_of_eq hl4)]
  have hr2 : leBytes16 (word16OfBytesLE (readSlice bs (off + 4) 2) 0) = readSlice bs (off + 4) 2 := by
    rw [Carbon.Pure.leBytes16_word16OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (Nat.le_of_eq hl2)]
  rw [ht32, ht16, ht8, hr4, hr2, byte_getD_readSlice1 bs (off + 6) (by omega),
    readSlice_adj_append bs off 4 2 (by omega), readSlice_adj_append bs off 6 1 (by omega)]

private theorem s360_arm8_eq (src392 u377 u38f : List (BitVec 8))
    (h392 : src392.length = 392) (hu377 : u377.length = 9) (hu38f : u38f.length = 1) :
    let s360 := ((readSlice src392 0x81 16).take 15 ++ readSlice src392 0x90 8) ++ u377 ++
      ((readSlice src392 0x69 8).take 7 ++ readSlice src392 0x70 8) ++ u38f
    s360.length = 0x30 ∧ s360.take 23 = readSlice src392 0x81 23 ∧ readSlice s360 0x20 15 = readSlice src392 0x69 15 := by
  intro s360
  have h81 : (readSlice src392 0x81 16).take 15 ++ readSlice src392 0x90 8 = readSlice src392 0x81 23 := by
    have ht : (readSlice src392 0x81 16).take 15 = readSlice src392 0x81 15 := by unfold readSlice; simp [List.take_take]
    rw [ht, readSlice_adj_append src392 0x81 15 8 (by omega)]
  have h69 : (readSlice src392 0x69 8).take 7 ++ readSlice src392 0x70 8 = readSlice src392 0x69 15 := by
    have ht : (readSlice src392 0x69 8).take 7 = readSlice src392 0x69 7 := by unfold readSlice; simp [List.take_take]
    rw [ht, readSlice_adj_append src392 0x69 7 8 (by omega)]
  have hl23 : (readSlice src392 0x81 23).length = 23 := readSlice_length (by omega)
  have hl15 : (readSlice src392 0x69 15).length = 15 := readSlice_length (by omega)
  dsimp only [s360]; rw [h81, h69]; refine ⟨by simp [hl23, hl15, hu377, hu38f], ?_, ?_⟩
  · simp only [List.append_assoc]; rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · change (((readSlice src392 0x81 23 ++ u377) ++ readSlice src392 0x69 15 ++ u38f).drop 0x20).take 15 = readSlice src392 0x69 15
    rw [List.append_assoc (readSlice src392 0x81 23 ++ u377), List.drop_append_of_le_length (by simp [hl23, hu377]),
      List.drop_eq_nil_of_le (by simp [hl23, hu377]), List.nil_append,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem with_cur_rb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P : SepProp} {post : BitVec 64 → SepProp} {rb : MachineRegs}
    (hk : ∀ rbCur : MachineRegs, rbCur = rb → Reaches onExit pc (ctx ∗ regsOwn rbCur ∗ P) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  hk rb rfl

/-! ## 2. `Ok` Path Packer & `0x2bb0..0x2cc4 -> 0x19f0` -/

private theorem arm8_pack_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr dstRk dstMk : BitVec 64)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (hp : UcRawProps u r)
    (a : ProtoAuthenticator) (enc : PolyEncoder) (core388 pad4 : List (BitVec 8))
    (rb : MachineRegs) (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64) (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.EkReceivedCt1Sampled) (epb : PolynomialEncoder)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108)
    (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28)
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4)
    (hpb : pb.innerState = some (.ekReceivedCt1Sampled v))
    (huc : v.uc = some u) (hes_len : u.es.length = 2080)
    (hct_len : u.ct1.length = 960) (hek_len : u.ek.length = 1152)
    (hauth : u.auth = some a) (hsnd : v.sendingCt1 = some epb)
    (hencPb : PolyEncoder.fromPb (pbToProtoPolyEncoder epb) = .ok (.ok enc))
    (hx20 : rb.x20 = 10#64) (htag : rb.x18.truncate 32 = polyEncTag32 enc)
    (hbytes : sretBytes010_190 rb bbc s250 s360 ++ leBytes64 rb.x5 = core388 ++ pad4)
    (hx11 : rb.x11 = BitVec.ofNat 64 a.rootKey.length) (hwf0 : wf0 = dstRk)
    (hx24 : rb.x24 = BitVec.ofNat 64 a.rootKey.length)
    (hw918 : w918 = BitVec.ofNat 64 a.macKey.length) (hx10 : rb.x10 = dstMk)
    (hwc0 : wc0 = BitVec.ofNat 64 a.macKey.length)
    (hx26 : rb.x26 = BitVec.ofNat 64 r.capEs) (hx22 : rb.x22 = r.ptrEs) (hx2 : rb.x2 = 0x820#64)
    (hx27 : rb.x27 = BitVec.ofNat 64 r.capEk) (hx14 : rb.x14 = r.ptrEk) (hwd8 : wd8 = 0x480#64)
    (hx17 : rb.x17 = BitVec.ofNat 64 r.capCt1)
    (hv4_lo : rb.simd.v4.truncate 64 = r.ptrCt1)
    (hv4_hi : (rb.simd.v4 >>> 64).truncate 64 = 0x3c0#64) (hwa8 : wa8 = u.epoch) :
    (SretWritten sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
      (PolyEncCoreHeap m.Block enc core388 ∗ ClonedVecBuf m dstRk a.rootKey ∗
        ClonedVecBuf m dstMk a.macKey ∗ IteBuf m r.ptrEs u.es r.capEs ∗
        IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1)) ⊢
      StatesResultOwn (F := F) m.Block sretPtr .full
        (States.from_pb spqrPolyApi (spqrAuthApi F) pb) := by
  have hres : States.from_pb spqrPolyApi (spqrAuthApi F) pb =
      .ok (.ekReceivedCt1Sampled
        { uc := { epoch := u.epoch, auth := Authenticator.fromPb a, es := u.es, ek := u.ek, ct1 := u.ct1 },
          sending_ct1 := enc }) := by
    simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.from_pb,
      huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.from_pb,
      ENCAPSULATION_STATE_SIZE, CIPHERTEXT1_SIZE, ENCAPSULATION_KEY_SIZE, hes_len, hct_len, hek_len,
      hauth, CryptoVerification.LibsignalSpqrV1.encoderFromPbStateDecode, hsnd, spqrPolyApi,
      spqrAuthApi, hencPb, Except.mapError, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
      Bind.bind, Except.bind, Functor.map, Except.map]
  rw [hres]
  have hs8_210 : (sretPtr + 8#64).toNat + 0x210 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hs198_80 : (sretPtr + 0x198#64).toNat + 0x80 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hs198_48 : (sretPtr + 0x198#64).toNat + 48 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hs1b0_24 : (sretPtr + 0x1b0#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hs1c8_24 : (sretPtr + 0x1c8#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hs1e0_24 : (sretPtr + 0x1e0#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hs1f8_24 : (sretPtr + 0x1f8#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have henc := pack_polyEncoder_at_008 m.Block sretPtr rb bbc s250 s360 enc core388 pad4
    hsret hs250 hs360 hcore hpad4 htag hbytes
  have hrk := pack_cloned_byteVec m (sretPtr + 0x198#64) dstRk a.rootKey (by omega)
  have hmk := pack_cloned_byteVec m (sretPtr + 0x1b0#64) dstMk a.macKey hs1b0_24
  have hes := pack_byteVec_hdr m (sretPtr + 0x1c8#64) u.es r.capEs r.ptrEs
    hs1c8_24 hp.ves.hle hp.ves.hc63 hp.ves.hne hp.ves.hbnd
  have hek := pack_byteVec_hdr m (sretPtr + 0x1e0#64) u.ek r.capEk r.ptrEk
    hs1e0_24 hp.vek.hle hp.vek.hc63 hp.vek.hne hp.vek.hbnd
  have hct1 := pack_byteVec_hdr m (sretPtr + 0x1f8#64) u.ct1 r.capCt1 r.ptrCt1
    hs1f8_24 hp.vct1.hle hp.vct1.hc63 hp.vct1.hne hp.vct1.hbnd
  rw [hes_len] at hes; rw [hek_len] at hek; rw [hct_len] at hct1
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrk hmk hes hek hct1
  have hv4 : ptsTo (sretPtr + 0x200#64) .full (leBytes128 rb.simd.v4) =
      (ptsToU64 (sretPtr + 0x200#64) .full r.ptrCt1 ∗ ptsToU64 (sretPtr + 0x208#64) .full 960#64) := by
    have hv4_eq : rb.simd.v4 = 960#64 ++ r.ptrCt1 := by
      rw [show (960#64 : BitVec 64) = 0x3c0#64 from rfl, ← hv4_hi, ← hv4_lo]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_append, BitVec.truncate, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
      by_cases h64 : i < 64
      · simp [h64, hi]
      · simp [h64, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]
    rw [hv4_eq, leBytes128_pair64, ptsTo_leBytes64_pair,
      show (sretPtr + 0x200#64) + 8#64 = sretPtr + 0x208#64 by rw [BitVec.add_assoc]; rfl]
  have htail := pack_tail_218 sretPtr b94 s100 s250 s770 hs100 (by omega) hs770
  dsimp only [SretWritten, SretBelow378, SretBelow230, StatesResultOwn, StatesOwn,
    ChunkedEkReceivedCt1SampledOwn, UnchunkedCt1SentEkReceivedOwn, AuthenticatorOwn,
    Authenticator.fromPb, IteBuf]
  rw [hv4]
  simp only [hx20, hx11, hwf0, hx24, hw918, hx10, hwc0, hx26, hx22, hx2, hx27, hx14, hwd8,
    hx17, hwa8, hes_len, hek_len, hct_len, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sep_rw [htail]; sep_rw [henc]; sep_rw [hrk]; sep_rw [hmk]; sep_rw [hes]; sep_rw [hek]; sep_rw [hct1]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply sepExists_mono; intro tail
  refine Entails.trans (show _ ⊢ ⌜tail.length = 392⌝ ∗ (ptsToU64 sretPtr .full 10#64 ∗
      (PolyEncoderOwn m.Block (sretPtr + 8#64) .full enc ∗
        (((SpqrByteVecOwn m.Block (sretPtr + 0x198#64) .full a.rootKey ∗
            SpqrByteVecOwn m.Block (sretPtr + 0x1b0#64) .full a.macKey) ∗
          SpqrByteVecOwn m.Block (sretPtr + 0x1c8#64) .full u.es ∗ SpqrByteVecOwn m.Block (sretPtr + 0x1e0#64) .full u.ek ∗
          SpqrByteVecOwn m.Block (sretPtr + 0x1f8#64) .full u.ct1 ∗ ptsToU64 (sretPtr + 0x210#64) .full u.epoch))) ∗
      ptsTo (sretPtr + 0x218#64) .full tail) by sep_perm) ?_
  apply pure_sepConj_elim_left; intro htl; refine pure_sepConj_intro_left ⟨hsret, htl⟩ ?_
  refine sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hs8_210 ?_))
  exact sepConj_mono_right _ (pure_sepConj_intro_left hs198_80 (sepConj_mono_left _ (pure_sepConj_intro_left hs198_48 Entails.rfl)))

private theorem split_stack_2bb0 (sp0 : BitVec 64) :
    (ptsToUninit (sp0 + 0x80#64) 0x28 ∗ ptsToUninit (sp0 + 0xb0#64) 0x20 ∗ ptsToUninit (sp0 + 0xf8#64) 0x678) =
    (ptsToUninit (sp0 + 0x80#64) 0x14 ∗ ptsToUninit (sp0 + 0x94#64) 4 ∗ ptsToUninit (sp0 + 0x98#64) 0x10 ∗
      ptsToUninit (sp0 + 0xb0#64) 0x0c ∗ ptsToUninit (sp0 + 0xbc#64) 4 ∗ ptsToUninit (sp0 + 0xc0#64) 8 ∗
      ptsToUninit (sp0 + 0xc8#64) 8 ∗ ptsToUninit (sp0 + 0xf8#64) 8 ∗ ptsToUninit (sp0 + 0x100#64) 0x148 ∗
      ptsToUninit (sp0 + 0x248#64) 8 ∗ ptsToUninit (sp0 + 0x250#64) 0x20 ∗ ptsToUninit (sp0 + 0x270#64) 0xe8 ∗
      ptsToUninit (sp0 + 0x358#64) 8 ∗ ptsToUninit (sp0 + 0x360#64) 23 ∗ ptsToUninit (sp0 + 0x377#64) 9 ∗
      ptsToUninit (sp0 + 0x380#64) 15 ∗ ptsToUninit (sp0 + 0x38f#64) 1 ∗ ptsToUninit (sp0 + 0x390#64) 0x3e0) := by
  rw [ptsToUninit_add (addr := sp0 + 0x80#64) (m := 0x14) (n := 0x14) (by decide),
    ptsToUninit_add (addr := sp0 + 0xb0#64) (m := 0x0c) (n := 0x14) (by decide),
    ptsToUninit_add (addr := sp0 + 0xf8#64) (m := 8) (n := 0x670) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x94#64) (m := 4) (n := 0x10) (by decide),
    ptsToUninit_add (addr := sp0 + 0xbc#64) (m := 4) (n := 0x10) (by decide),
    ptsToUninit_add (addr := sp0 + 0x100#64) (m := 0x148) (n := 0x528) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0xc0#64) (m := 8) (n := 8) (by decide),
    ptsToUninit_add (addr := sp0 + 0x248#64) (m := 8) (n := 0x520) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x250#64) (m := 0x20) (n := 0x500) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x270#64) (m := 0xe8) (n := 0x418) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x358#64) (m := 8) (n := 0x410) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x360#64) (m := 23) (n := 0x3f9) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x377#64) (m := 9) (n := 0x3f0) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x380#64) (m := 15) (n := 0x3e1) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x38f#64) (m := 1) (n := 0x3e0) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, sepConj_assoc]

abbrev EncCommon {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs) (sretPtr dstRk dstMk : BitVec 64)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (a : ProtoAuthenticator) (subSN : Nat) : SepProp :=
  let sp0 := rb0.sp - 0x980#64
  StackBelow sp0 subSN ∗ ptsToUninit sretPtr 0x3a0 ∗
    ptsToUninit sp0 0x78 ∗ ptsToU64 (sp0 + 0x78#64) .full (BitVec.ofNat 64 r.capCt1) ∗
    ptsToUninit (sp0 + 0x80#64) 0x28 ∗ ptsToU64 (sp0 + 0xa8#64) .full u.epoch ∗
    ptsToUninit (sp0 + 0xb0#64) 0x20 ∗ ptsToU64 (sp0 + 0xd0#64) .full dstMk ∗
    ptsToUninit (sp0 + 0xd8#64) 8 ∗ ptsToU64 (sp0 + 0xe0#64) .full r.ptrEs ∗
    ptsToU64 (sp0 + 0xe8#64) .full r.ptrEk ∗ ptsToU64 (sp0 + 0xf0#64) .full dstRk ∗
    ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
    ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
    IteBuf m r.ptrEs u.es r.capEs ∗ IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1

section Arm8Enc

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop}
  {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
  {pb : V1State} {v : V1State.Chunked.EkReceivedCt1Sampled}
  {u : V1State.Unchunked.Ct1SentEkReceived} {a : ProtoAuthenticator}
  {src48 : List (BitVec 8)} {pa0 sa0 : Nat}

private structure EncRegs (rb0 rb : MachineRegs) (sretPtr : BitVec 64)
    (a : ProtoAuthenticator) (r : UcRaw) : Prop where
  (csF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
  (hx21 : rb.x21 = BitVec.ofNat 64 a.macKey.length) (hx22 : rb.x22 = BitVec.ofNat 64 a.rootKey.length)
  (hx23 : rb.x23 = (rb0.sp - 0x980#64) + 0x360#64) (hx24 : rb.x24 = r.ptrCt1)
  (hx25 : rb.x25 = (rb0.sp - 0x980#64) + 0x250#64) (hx26 : rb.x26 = BitVec.ofNat 64 r.capEs)
  (hx27 : rb.x27 = BitVec.ofNat 64 r.capEk) (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)

private theorem arm8_ok_2bb0 (ae : Arm8AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 pa0 sa0)
    (rb : MachineRegs) (r : UcRaw) (hp : UcRawProps u r)
    (dstRk dstMk : BitVec 64) (epb : PolynomialEncoder) (enc : PolyEncoder)
    (core388 pad4 : List (BitVec 8)) (pa sa : Nat) (hsnd : v.sendingCt1 = some epb)
    (hencPb : PolyEncoder.fromPb (pbToProtoPolyEncoder epb) = .ok (.ok enc))
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4)
    (er : EncRegs rb0 rb sretPtr a r) (hx18 : rb.x18 = polyEncTag64 enc)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa) (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2bb0#64)
      (ctx ∗ regsOwn rb ∗ EncCommon m rb0 sretPtr dstRk dstMk u r a (statesSubStackNeed deps) ∗
        ptsToUninit (sp0 + 0xf8#64) 0x678 ∗ ptsToU64 (sp0 + 0x770#64) .full (polyEncTag64 enc) ∗
        ptsTo (sp0 + 0x778#64) .full (core388 ++ pad4) ∗ ptsToUninit (sp0 + 0x900#64) 0x10 ∗
        PolyEncCoreHeap m.Block enc core388 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [EncCommon]; let sp0 := rb0.sp - 0x980#64
  have hsp0_16 := ae.env.hb.sp0_align16; have hsp0_bnd := ae.env.hb.sp0_bound
  set src392 := core388 ++ pad4
  have h392 : src392.length = 392 := by simp [src392, hcore, hpad4]
  have h778_bnd : (sp0 + 0x778#64).toNat + 392 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h360_bnd : (sp0 + 0x360#64).toNat + 0x30 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h380_bnd : (sp0 + 0x380#64).toNat + 15 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h250_bnd : (sp0 + 0x250#64).toNat + 0x108 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have he0_bnd : (sp0 + 0xe0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h918_bnd : (sp0 + 0x918#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h920_sub : (sp0 + 0x920#64) - 8#64 = sp0 + 0x918#64 := by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hven27e8 := ae.env.hpl.ven_states_from_pb 0x27e8 (by decide)
  refine reaches_rw_in (Entails.of_eq (split_stack_2bb0 sp0)) (by sep_frame; exact Entails.rfl) ?_
  refine materialize_bytes_in (sp0 + 0x94#64) 4 (by sep_frame; exact Entails.rfl) fun b94 hb94 => ?_
  refine materialize_bytes_in (sp0 + 0x100#64) 0x148 (by sep_frame; exact Entails.rfl) fun s100 hs100 => ?_
  refine materialize_bytes_in (sp0 + 0x250#64) 0x20 (by sep_frame; exact Entails.rfl) fun u250 hu250 => ?_
  refine materialize_bytes_in (sp0 + 0x360#64) 23 (by sep_frame; exact Entails.rfl) fun u360 hu360 => ?_
  set u360a := u360.take 16; set u360b := u360.drop 16
  have hu360a : u360a.length = 16 := by simp [u360a, List.length_take, hu360]
  have hu360b : u360b.length = 7 := by simp [u360b, List.length_drop, hu360]
  have hu360_eq : u360 = u360a ++ u360b := (List.take_append_drop 16 u360).symm
  conv in ptsTo (sp0 + 0x360#64) _ _ => rw [hu360_eq]
  refine materialize_bytes_in (sp0 + 0x377#64) 9 (by sep_frame; exact Entails.rfl) fun u377 hu377 => ?_
  refine materialize_bytes_in (sp0 + 0x380#64) 15 (by sep_frame; exact Entails.rfl) fun u380 hu380 => ?_
  set u380a := u380.take 8; set u380b := u380.drop 8
  have hu380a : u380a.length = 8 := by simp [u380a, List.length_take, hu380]
  have hu380b : u380b.length = 7 := by simp [u380b, List.length_drop, hu380]
  have hu380_eq : u380 = u380a ++ u380b := (List.take_append_drop 8 u380).symm
  conv in ptsTo (sp0 + 0x380#64) _ _ => rw [hu380_eq]
  refine materialize_bytes_in (sp0 + 0x38f#64) 1 (by sep_frame; exact Entails.rfl) fun u38f hu38f => ?_
  have hrb : rb =
      { rb with
        sp := sp0, x18 := polyEncTag64 enc, x19 := sretPtr,
        x21 := BitVec.ofNat 64 a.macKey.length, x22 := BitVec.ofNat 64 a.rootKey.length,
        x23 := sp0 + 0x360#64, x24 := r.ptrCt1, x25 := sp0 + 0x250#64,
        x26 := BitVec.ofNat 64 r.capEs, x27 := BitVec.ofNat 64 r.capEk, x29 := sp0 + 0x920#64 } := by
    rcases er with ⟨_, hsp, hx19, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx29⟩
    cases rb; dsimp only [sp0] at *; rw [hsp, hx18, hx19, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx29]
  conv in regsOwn _ => rw [hrb]
  have hsub : ctx ⊢ CodeAtomLoaded ok2bb0Atom (shiftStatesAt pl 0x2bb0#64) :=
    ae.env.hcode.trans codeAtomLoaded_ok2bb0
  have hok_cont := fun (rb2 : MachineRegs) (b94 : List (BitVec 8)) (wa8 : BitVec 64)
      (bbc : List (BitVec 8)) (wc0 wd8 wf0 : BitVec 64) (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64) =>
    exec_ok_19f0 deps rb0 rb2 pbPtr sretPtr pb (BitVec.ofNat 64 r.capCt1) dstMk r.ptrEk
      b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918
      (PolyEncCoreHeap m.Block enc core388 ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        IteBuf m r.ptrEs u.es r.capEs ∗ IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1)
      pa0 sa0 (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps) pa sa
      ae.env.hcode hven27e8 ae.env.hb.hsp0 ae.env.hb.hsp980 ae.env.hb.hsret_al ae.env.hb.hsret_bnd
  rw [← shiftStatesAt_addr pl (id := ok2bb0Atom.id) 0x2bb0#64 0x0000#64 0x2bb0#64]
  dsimp only [sp0] at *; sym_steps to 0x0114
  rw [shiftStatesAt_addr pl (id := ok2bb0Atom.id) 0x2bb0#64 0x0114#64 0x2cc4#64]; clear hsub
  have hcode := ae.env.hcode; sym_steps to 0x19f0
  refine reaches_bupd_in (forget_u64 (sp0 + 0xe0#64) r.ptrEs) (by sep_frame; exact Entails.rfl) ?_
  have h392_split : ptsTo (sp0 + 0x778#64) .full src392 =
      (ptsTo (sp0 + 0x778#64) .full (src392.take 32) ∗ ptsTo (sp0 + 0x798#64) .full (src392.drop 32)) := by
    conv_lhs => rw [← List.take_append_drop 32 src392]
    rw [ptsTo_append (by simp [h392]), show (src392.take 32).length = 32 by simp [List.length_take, h392],
      show (sp0 + 0x778#64) + BitVec.ofNat 64 32 = sp0 + 0x798#64 by rw [BitVec.add_assoc]; rfl]
  rw [h392_split]
  have hs770_eq : (ptsToU64 (sp0 + 0x770#64) .full (polyEncTag64 enc) ∗ ptsTo (sp0 + 0x778#64) .full (src392.take 32)) =
      ptsTo (sp0 + 0x770#64) .full (leBytes64 (polyEncTag64 enc) ++ src392.take 32) := by
    rw [ptsTo_append (by simp [List.length_take, h392]), leBytes64_length, show (sp0 + 0x770#64) + 8#64 = sp0 + 0x778#64 by rw [BitVec.add_assoc]; rfl]; rfl
  refine reaches_rw_in (Entails.of_eq hs770_eq) (by sep_frame; exact Entails.rfl) ?_
  have hdrop_uninit : ptsTo (sp0 + 0x798#64) .full (src392.drop 32) ⊢ |==> ptsToUninit (sp0 + 0x798#64) 0x168 := by
    simpa [List.length_drop, h392] using ptsTo_uninit_of_full (sp0 + 0x798#64) (src392.drop 32)
  refine reaches_bupd_in hdrop_uninit (by sep_frame; exact Entails.rfl)
    (reaches_merge_uninit_in (sp0 + 0x798#64) 0x168 0x10 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_)
  have hs250_merge :
      (ptsTo (sp0 + 0x250#64) .full u250 ∗
        ptsTo (sp0 + 0x270#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x98 16) 0) ++ leBytes128 (word128OfBytesLE (readSlice src392 0xa8 16) 0)) ∗
        ptsTo (sp0 + 0x290#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0xb8 16) 0)) ∗
        ptsTo (sp0 + 0x2a0#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0xc8 16) 0) ++ leBytes128 (word128OfBytesLE (readSlice src392 0xd8 16) 0)) ∗
        ptsTo (sp0 + 0x2c0#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0xe8 16) 0) ++ leBytes128 (word128OfBytesLE (readSlice src392 0xf8 16) 0)) ∗
        ptsTo (sp0 + 0x2e0#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x108 16) 0)) ∗
        ptsTo (sp0 + 0x2f0#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x118 16) 0) ++ leBytes128 (word128OfBytesLE (readSlice src392 0x128 16) 0)) ∗
        ptsTo (sp0 + 0x310#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x138 16) 0) ++ leBytes128 (word128OfBytesLE (readSlice src392 0x148 16) 0)) ∗
        ptsTo (sp0 + 0x330#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x158 16) 0) ++ leBytes128 (word128OfBytesLE (readSlice src392 0x168 16) 0)) ∗
        ptsToU64 (sp0 + 0x350#64) .full (word64OfBytesLE (readSlice src392 0x178 8) 0)) =
      ptsTo (sp0 + 0x250#64) .full (u250 ++ readSlice src392 0x98 0xe8) := by
    have h98 : (readSlice src392 0x98 32).length = 32 := readSlice_length (by omega)
    have hb8 : (readSlice src392 0xb8 16).length = 16 := readSlice_length (by omega)
    have hc8 : (readSlice src392 0xc8 32).length = 32 := readSlice_length (by omega)
    have he8 : (readSlice src392 0xe8 32).length = 32 := readSlice_length (by omega)
    have h108 : (readSlice src392 0x108 16).length = 16 := readSlice_length (by omega)
    have h118 : (readSlice src392 0x118 32).length = 32 := readSlice_length (by omega)
    have h138 : (readSlice src392 0x138 32).length = 32 := readSlice_length (by omega)
    have h158 : (readSlice src392 0x158 32).length = 32 := readSlice_length (by omega)
    have h178 : (readSlice src392 0x178 8).length = 8 := readSlice_length (by omega)
    change (ptsTo (sp0 + BitVec.ofNat 64 0x250) .full u250 ∗ ptsTo (sp0 + BitVec.ofNat 64 0x270) .full _ ∗
      ptsTo (sp0 + BitVec.ofNat 64 0x290) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x2a0) .full _ ∗
      ptsTo (sp0 + BitVec.ofNat 64 0x2c0) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x2e0) .full _ ∗
      ptsTo (sp0 + BitVec.ofNat 64 0x2f0) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x310) .full _ ∗
      ptsTo (sp0 + BitVec.ofNat 64 0x330) .full _ ∗
      ptsTo (sp0 + BitVec.ofNat 64 0x350) .full (leBytes64 (word64OfBytesLE (readSlice src392 0x178 8) 0))) = _
    let w16 := leBytes128_word128_readSlice16 src392; let adj := readSlice_adj_append src392
    rw [w16 0x98 (by omega), w16 0xa8 (by omega), w16 0xb8 (by omega), w16 0xc8 (by omega),
      w16 0xd8 (by omega), w16 0xe8 (by omega), w16 0xf8 (by omega), w16 0x108 (by omega),
      w16 0x118 (by omega), w16 0x128 (by omega), w16 0x138 (by omega), w16 0x148 (by omega),
      w16 0x158 (by omega), w16 0x168 (by omega), leBytes64_word64_readSlice8 src392 0x178 (by omega),
      adj 0x98 16 16 (by omega), adj 0xc8 16 16 (by omega), adj 0xe8 16 16 (by omega),
      adj 0x118 16 16 (by omega), adj 0x138 16 16 (by omega), adj 0x158 16 16 (by omega)]
    simp only [← sepConj_assoc]
    rw [merge_pts_off (o1 := 0x250) (o2 := 0x270) (n1 := 0x20) (n2 := 32) u250 _ hu250 h98,
      merge_pts_off (o1 := 0x250) (o2 := 0x290) (n1 := 0x40) (n2 := 16) _ _ (by simp [hu250, h98]) hb8,
      merge_pts_off (o1 := 0x250) (o2 := 0x2a0) (n1 := 0x50) (n2 := 32) _ _ (by simp [hu250, h98, hb8]) hc8,
      merge_pts_off (o1 := 0x250) (o2 := 0x2c0) (n1 := 0x70) (n2 := 32) _ _ (by simp [hu250, h98, hb8, hc8]) he8,
      merge_pts_off (o1 := 0x250) (o2 := 0x2e0) (n1 := 0x90) (n2 := 16) _ _ (by simp [hu250, h98, hb8, hc8, he8]) h108,
      merge_pts_off (o1 := 0x250) (o2 := 0x2f0) (n1 := 0xa0) (n2 := 32) _ _ (by simp [hu250, h98, hb8, hc8, he8, h108]) h118,
      merge_pts_off (o1 := 0x250) (o2 := 0x310) (n1 := 0xc0) (n2 := 32) _ _ (by simp [hu250, h98, hb8, hc8, he8, h108, h118]) h138,
      merge_pts_off (o1 := 0x250) (o2 := 0x330) (n1 := 0xe0) (n2 := 32) _ _ (by simp [hu250, h98, hb8, hc8, he8, h108, h118, h138]) h158,
      merge_pts_off (o1 := 0x250) (o2 := 0x350) (n1 := 0x100) (n2 := 8) _ _ (by simp [hu250, h98, hb8, hc8, he8, h108, h118, h138, h158]) h178]
    simp only [List.append_assoc]
    rw [adj 0x158 32 8 (by omega), adj 0x138 32 40 (by omega), adj 0x118 32 72 (by omega),
      adj 0x108 16 104 (by omega), adj 0xe8 32 120 (by omega), adj 0xc8 32 152 (by omega),
      adj 0xb8 16 184 (by omega), adj 0x98 32 200 (by omega)]
  refine reaches_rw_in (Entails.of_eq hs250_merge) (by sep_frame; exact Entails.rfl) ?_
  have hs360_merge :
      (ptsTo (sp0 + 0x360#64) .full (writeSlice (leBytes128 (word128OfBytesLE (readSlice src392 0x81 16) 0)) 15
          (readSlice (leBytes64 (word64OfBytesLE (readSlice src392 0x90 8) 0)) 0 1) ++
          writeSlice u360b 0 (readSlice (leBytes64 (word64OfBytesLE (readSlice src392 0x90 8) 0)) 1 7)) ∗
        ptsTo (sp0 + 0x377#64) .full u377 ∗
        ptsTo (sp0 + 0x380#64) .full (writeSlice (leBytes64 (word64OfBytesLE (readSlice src392 0x69 8) 0)) 7
          (readSlice (leBytes64 (word64OfBytesLE (readSlice src392 0x70 8) 0)) 0 1) ++
          writeSlice u380b 0 (readSlice (leBytes64 (word64OfBytesLE (readSlice src392 0x70 8) 0)) 1 7)) ∗
        ptsTo (sp0 + 0x38f#64) .full u38f) =
      ptsTo (sp0 + 0x360#64) .full (((readSlice src392 0x81 16).take 15 ++ readSlice src392 0x90 8) ++
        u377 ++ ((readSlice src392 0x69 8).take 7 ++ readSlice src392 0x70 8) ++ u38f) := by
    have h81 : (readSlice src392 0x81 16).length = 16 := readSlice_length (by omega)
    have h90 : (readSlice src392 0x90 8).length = 8 := readSlice_length (by omega)
    have h69 : (readSlice src392 0x69 8).length = 8 := readSlice_length (by omega)
    have h70 : (readSlice src392 0x70 8).length = 8 := readSlice_length (by omega)
    rw [leBytes128_word128_readSlice16 src392 0x81 (by omega), leBytes64_word64_readSlice8 src392 0x90 (by omega),
      leBytes64_word64_readSlice8 src392 0x69 (by omega), leBytes64_word64_readSlice8 src392 0x70 (by omega),
      ws_split_at15 _ u360b _ h81 hu360b h90, ws_split_at7 _ u380b _ h69 hu380b h70]
    change (ptsTo (sp0 + BitVec.ofNat 64 0x360) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x377) .full u377 ∗
      ptsTo (sp0 + BitVec.ofNat 64 0x380) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x38f) .full u38f) = _
    simp only [← sepConj_assoc]
    rw [merge_pts_off (o1 := 0x360) (o2 := 0x377) (n1 := 23) (n2 := 9) _ u377 (by simp [List.length_take, h81, h90]) hu377,
      merge_pts_off (o1 := 0x360) (o2 := 0x380) (n1 := 32) (n2 := 15) _ _ (by simp [List.length_take, hu377, h81, h90]) (by simp [List.length_take, h69, h70]),
      merge_pts_off (o1 := 0x360) (o2 := 0x38f) (n1 := 47) (n2 := 1) _ u38f (by simp [List.length_take, hu377, h81, h90, h69, h70]) hu38f]
  refine reaches_rw_in (Entails.of_eq hs360_merge) (by sep_frame; exact Entails.rfl) ?_
  set s250 := u250 ++ readSlice src392 0x98 0xe8
  set s360 := ((readSlice src392 0x81 16).take 15 ++ readSlice src392 0x90 8) ++ u377 ++
    ((readSlice src392 0x69 8).take 7 ++ readSlice src392 0x70 8) ++ u38f
  set s770 := leBytes64 (polyEncTag64 enc) ++ src392.take 32
  set bbc := leBytes32 (((readSlice src392 0x80 1).getD 0 0#8).zeroExtend 32)
  have hs250_len : s250.length = 0x108 := by simp [s250, hu250, readSlice_length (bs := src392) (off := 0x98) (len := 0xe8) (by omega)]
  have ⟨hs360_len, hs360_t23, hs360_r15⟩ := s360_arm8_eq src392 u377 u38f h392 hu377 hu38f
  have hs770_len : s770.length = 0x28 := by simp [s770, List.length_take, h392]
  have hbbc_len : bbc.length = 4 := by simp [bbc, leBytes32]
  have hs250_drop : s250.drop 0x20 = readSlice src392 0x98 0xe8 := by simp [s250, List.drop_append_of_le_length (Nat.le_of_eq hu250.symm), hu250]
  have hbbc_0 : [bbc.getD 0 0#8] = readSlice src392 0x80 1 := by rw [leBytes32_zext32_getD0]; exact byte_getD_readSlice1 src392 0x80 (by omega)
  refine with_cur_rb fun rbCur hrbCur => ?_
  let rbFin := { rbCur with x10 := dstMk, x14 := r.ptrEk, x17 := BitVec.ofNat 64 r.capCt1 }
  have hbytes : sretBytes010_190 rbFin bbc s250 s360 ++ leBytes64 rbFin.x5 = core388 ++ pad4 := by
    dsimp only [rbFin]; subst hrbCur
    dsimp only [sretBytes010_190, sretBytes040_190, sretBytes048_190, sretBytes060_190, sretBytes090_190]
    have hx6 : [(BitVec.zeroExtend 64 ((readSlice src392 0x50 1).getD 0 0#8)).truncate 8] = readSlice src392 0x50 1 := by
      rw [zext64_trunc8]; exact byte_getD_readSlice1 src392 0x50 (by omega)
    have hx21_b : [(BitVec.zeroExtend 64 ((readSlice src392 0x68 1).getD 0 0#8)).truncate 8] = readSlice src392 0x68 1 := by
      rw [zext64_trunc8]; exact byte_getD_readSlice1 src392 0x68 (by omega)
    let w8 := leBytes64_word64_readSlice8 src392; let adj0 := readSlice_adj_append src392 0x00
    rw [w8 0x00 (by omega), w8 0x08 (by omega), w8 0x10 (by omega), w8 0x18 (by omega),
      w8 0x20 (by omega), w8 0x28 (by omega), w8 0x30 (by omega), w8 0x38 (by omega),
      w8 0x40 (by omega), w8 0x48 (by omega), hx6, x28_word_eq, pack_x28_bytes7 src392 0x51 (by omega),
      leBytes128_word128_readSlice16 src392 0x58 (by omega), hx21_b, hs360_r15, w8 0x78 (by omega),
      hbbc_0, hs360_t23, hs250_drop, w8 0x180 (by omega)]
    simp only [← List.append_assoc]
    rw [adj0 8 8 (by omega), adj0 16 8 (by omega), adj0 24 8 (by omega), adj0 32 8 (by omega),
      adj0 40 8 (by omega), adj0 48 8 (by omega), adj0 56 8 (by omega), adj0 64 8 (by omega),
      adj0 72 8 (by omega), adj0 80 1 (by omega), adj0 81 7 (by omega), adj0 88 16 (by omega),
      adj0 104 1 (by omega), adj0 105 15 (by omega), adj0 120 8 (by omega), adj0 128 1 (by omega),
      adj0 129 23 (by omega), adj0 152 232 (by omega), adj0 384 8 (by omega)]
    unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h392), src392]
  exact jump_join (hok_cont rbCur b94 u.epoch bbc (BitVec.ofNat 64 a.macKey.length) 0x480#64 dstRk
      s100 s250 s360 s770 (BitVec.ofNat 64 a.macKey.length)
      hb94 hbbc_len hs100 hs250_len hs360_len hs770_len
      (by subst hrbCur; exact csStatesFrame_step er.csF _)
      (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
      (by subst hrbCur; rfl) (by subst hrbCur; rfl) hpa hsa
      (arm8_pack_ok m sretPtr dstRk dstMk u r hp a enc core388 pad4 rbFin
        b94 u.epoch bbc (BitVec.ofNat 64 a.macKey.length) 0x480#64 dstRk
        s100 s250 s360 s770 (BitVec.ofNat 64 a.macKey.length) pb v epb
        ae.env.hb.hsret_bnd hs100 hs250_len hs360_len hs770_len hcore hpad4
        ae.env.hpb ae.huc ae.hes_len ae.hct_len ae.hek_len ae.hauth hsnd hencPb
        (by dsimp only [rbFin]; subst hrbCur; rfl)
        (by dsimp only [rbFin]; subst hrbCur; exact polyEncTag64_trunc32 enc) hbytes
        (by dsimp only [rbFin]; subst hrbCur; rfl) rfl (by dsimp only [rbFin]; subst hrbCur; rfl)
        rfl rfl rfl (by dsimp only [rbFin]; subst hrbCur; rfl) (by dsimp only [rbFin]; subst hrbCur; rfl)
        (by dsimp only [rbFin]; subst hrbCur; rfl) (by dsimp only [rbFin]; subst hrbCur; rfl)
        rfl rfl rfl
        (by dsimp only [rbFin]; subst hrbCur; apply BitVec.eq_of_getLsbD_eq; intro i hi
            simp [BitVec.truncate, hi])
        (by dsimp only [rbFin]; subst hrbCur
            unfold mapSimdLanes
            simp only [↓reduceIte, Nat.reduceDiv, Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            interval_cases i <;> (simp [BitVec.truncate]; decide))
        rfl))
    (by dsimp only [OkStageOwn, ptsToU32, ptsToU64, sp0]; simp only [Nat.reduceAdd]; sep_perm)

/-! ## 3. `0x2a20..0x2a70` (`PolyEncoder::from_pb` Copy & Dispatch) -/

private theorem arm8_after_enc_2a68 (ae : Arm8AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 pa0 sa0)
    (rb : MachineRegs) (r : UcRaw) (hp : UcRawProps u r) (dstRk dstMk : BitVec 64)
    (epb : PolynomialEncoder)
    (encRes : Except CryptoVerification.LibsignalSpqrV1.PolynomialError PolyEncoder) (pa3 sa3 : Nat)
    (hsnd : v.sendingCt1 = some epb)
    (hencPb : PolyEncoder.fromPb (pbToProtoPolyEncoder epb) = .ok encRes)
    (er : EncRegs rb0 rb sretPtr a r)
    (hpa3 : pa0 - statesFromPbPhysNeed deps pb ≤ pa3) (hsa3 : sa0 - statesFromPbSlotsNeed deps pb ≤ sa3) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2a68#64)
      (ctx ∗ regsOwn rb ∗ EncCommon m rb0 sretPtr dstRk dstMk u r a (statesSubStackNeed deps) ∗
        ptsToUninit (sp0 + 0xf8#64) 0x678 ∗ PolyEncoderFromPbOutOwn m.Block (sp0 + 0x770#64) encRes ∗
        ptsToUninit (sp0 + 0x900#64) 0x10 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa3 sa3)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [EncCommon]; let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have h770_bnd : (sp0 + 0x770#64).toNat + 0x190 ≤ 2 ^ 64 := add_ofNat_bound ae.env.hb.sp0_bound (by decide)
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x21 := BitVec.ofNat 64 a.macKey.length,
        x22 := BitVec.ofNat 64 a.rootKey.length, x23 := sp0 + 0x360#64, x24 := r.ptrCt1,
        x25 := sp0 + 0x250#64, x26 := BitVec.ofNat 64 r.capEs,
        x27 := BitVec.ofNat 64 r.capEk, x29 := sp0 + 0x920#64 } := by
    rcases er with ⟨_, hsp, hx19, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx29⟩
    cases rb; dsimp only [sp0] at *; rw [hsp, hx19, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  rcases encRes with polyErr | enc
  · dsimp only [PolyEncoderFromPbOutOwn]
    refine Reaches.mono_pre (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x190 ≤ 2 ^ 64⌝ ∗ _
        by sep_frame; exact Entails.rfl) (Reaches.pure_left fun _ => ?_)
    sym_steps to 0x2a74
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x770#64) 2#64) (by sep_frame; exact Entails.rfl) ?_
    have hu8 : ptsToU8 (((rb0.sp - 0x980#64) + 0x770#64) + 8#64) .full (polyErrTagByte polyErr) ⊢
        |==> ptsToUninit ((rb0.sp - 0x980#64) + 0x778#64) 1 := by
      rw [show ((rb0.sp - 0x980#64) + 0x770#64) + 8#64 = (rb0.sp - 0x980#64) + 0x778#64 by rw [BitVec.add_assoc]; rfl]
      exact ptsTo_uninit_of_full _ _
    refine reaches_bupd_in hu8 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x770#64) 8 1 (by decide) (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x770#64) 9 (0x190 - 9) (by decide) (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xf8#64) 0x678 0x190 (by decide) (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xf8#64) 0x808 0x10 (by decide) (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      simp [States.from_pb, ae.env.hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.from_pb,
        ae.huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.from_pb,
        ENCAPSULATION_STATE_SIZE, CIPHERTEXT1_SIZE, ENCAPSULATION_KEY_SIZE, ae.hes_len, ae.hct_len,
        ae.hek_len, ae.hauth, CryptoVerification.LibsignalSpqrV1.encoderFromPbStateDecode, hsnd,
        spqrPolyApi, hencPb, Except.mapError, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
        Bind.bind, Except.bind, Functor.map, Except.map]
    exact jump_join (arm8_err_2a74 ae.env _ u r a dstRk dstMk pa3 sa3 hp herr
        (csStatesFrame_step er.csF _) rfl rfl rfl rfl rfl rfl rfl hpa3 hsa3)
      (by dsimp only [PStack, PostErrStack]; sep_perm)
  · dsimp only [PolyEncoderFromPbOutOwn]
    refine reaches_rw_in (unpack_polyEncoderTag64 m.Block ((rb0.sp - 0x980#64) + 0x770#64) enc)
      (by sep_frame; exact Entails.rfl) ?_
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun core388 => Reaches.exists_left fun pad4 => Reaches.mono_pre
      (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x190 ≤ 2 ^ 64 ∧ core388.length = 388 ∧ pad4.length = 4⌝ ∗ _
        by sep_frame; exact Entails.rfl) (Reaches.pure_left fun ⟨_, hcore, hpad4⟩ => ?_)
    have hm392 : (ptsTo (((rb0.sp - 0x980#64) + 0x770#64) + 8#64) .full core388 ∗
        ptsTo (((rb0.sp - 0x980#64) + 0x770#64) + 0x18c#64) .full pad4) =
        ptsTo ((rb0.sp - 0x980#64) + 0x778#64) .full (core388 ++ pad4) := by
      rw [ptsTo_append (by simp [hcore, hpad4]), hcore]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine reaches_rw_in (Entails.of_eq hm392) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x2a70; sym_branch hcond3
    · exact jump_join (arm8_ok_2bb0 ae _ r hp dstRk dstMk epb enc core388 pad4 pa3 sa3 hsnd hencPb
          hcore hpad4 ⟨csStatesFrame_step er.csF _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          rfl hpa3 hsa3) (by dsimp only [EncCommon]; sep_perm)
    · exact Bool.noConfusion ((polyEncTag64_ne_two enc).symm.trans hcond3)

theorem arm8_at_2a20 (ae : Arm8AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 pa0 sa0)
    (rb : MachineRegs) (r : UcRaw) (hp : UcRawProps u r)
    (dstRk dstMk wEnc : BitVec 64) (pa2 sa2 : Nat)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 a.macKey.length)
    (hx22 : rb.x22 = BitVec.ofNat 64 a.rootKey.length)
    (hx23 : rb.x23 = (rb0.sp - 0x980#64) + 0x360#64) (hx24 : rb.x24 = r.ptrCt1)
    (hx25 : rb.x25 = (rb0.sp - 0x980#64) + 0x250#64)
    (hx26 : rb.x26 = BitVec.ofNat 64 r.capEs) (hx27 : rb.x27 = BitVec.ofNat 64 r.capEk)
    (hx28 : rb.x28 = pbPtr) (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa2 : StatesFromPbCommon.optEncPhys deps v.sendingCt1 ≤ pa2)
    (hsa2 : StatesFromPbCommon.optEncSlots deps v.sendingCt1 ≤ sa2)
    (hpa_fin : pa0 - statesFromPbPhysNeed deps pb ≤ pa2 - StatesFromPbCommon.optEncPhys deps v.sendingCt1)
    (hsa_fin : sa0 - statesFromPbSlotsNeed deps pb ≤ sa2 - StatesFromPbCommon.optEncSlots deps v.sendingCt1) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2a20#64)
      (ctx ∗ regsOwn rb ∗ EncCommon m rb0 sretPtr dstRk dstMk u r a (statesSubStackNeed deps) ∗
        ptsToUninit (sp0 + 0xf8#64) 0x508 ∗ ptsToU64 (sp0 + 0x600#64) .full wEnc ∗
        ptsTo (sp0 + 0x608#64) .full src48 ∗ ptsToUninit (sp0 + 0x638#64) 0x2d8 ∗
        OptEncHeap m.Block v.sendingCt1 wEnc src48 ∗
        ptsToUninit pbPtr 0x90 ∗ ptsTo (pbPtr + 0x90#64) .full src48 ∗
        ptsToUninit (pbPtr + 0xc0#64) 0x20 ∗ m.Heap pa2 sa2)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [EncCommon]; let sp0 := rb0.sp - 0x980#64
  have hsp0_16 := ae.env.hb.sp0_align16; have hsp0_bnd := ae.env.hb.sp0_bound
  have hcode := ae.env.hcode; have h48 := ae.h48
  have hp90_bnd : (pbPtr + 0x90#64).toNat + 48 ≤ 2 ^ 64 := add_ofNat_bound ae.env.hb.hpb_bnd (by decide)
  have h600_bnd : (sp0 + 0x600#64).toNat + 0x38 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h100_bnd : (sp0 + 0x100#64).toNat + 0x38 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h109_bnd : (sp0 + 0x109#64).toNat + 23 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h770_bnd : (sp0 + 0x770#64).toNat + 0x190 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hsrc_u : ptsTo (pbPtr + 0x90#64) .full src48 ⊢ |==> ptsToUninit (pbPtr + 0x90#64) 0x30 := by
    simpa [h48] using ptsTo_uninit_of_full (pbPtr + 0x90#64) src48
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x21 := BitVec.ofNat 64 a.macKey.length,
        x22 := BitVec.ofNat 64 a.rootKey.length, x23 := sp0 + 0x360#64, x24 := r.ptrCt1,
        x25 := sp0 + 0x250#64, x26 := BitVec.ofNat 64 r.capEs,
        x27 := BitVec.ofNat 64 r.capEk, x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at *; rw [hsp, hx19, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  rcases hsnd : v.sendingCt1 with _ | epb
  · dsimp only [OptEncHeap]
    refine Reaches.mono_pre (show _ ⊢ ⌜wEnc = vecNoneNicheWord⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun hwEnc => ?_)
    subst hwEnc
    simp only [StatesFromPbCommon.optEncPhys, StatesFromPbCommon.optEncSlots, hsnd, Nat.sub_zero] at hpa_fin hsa_fin
    sym_steps to 0x2b2c
    refine reaches_bupd_in
      (forget_optNiche_none ((rb0.sp - 0x980#64) + 0x600#64) vecNoneNicheWord src48 0x38 (by decide) (by omega))
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in hsrc_u (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xf8#64) 0x508 0x38 (by decide) (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xf8#64) 0x540 0x2d8 (by decide) (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in pbPtr 0x90 0x30 (by decide) (by sep_frame; exact Entails.rfl)
      (reaches_merge_uninit_in pbPtr 0xc0 0x20 (by decide) (by sep_frame; exact Entails.rfl) ?_)
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      simp [States.from_pb, ae.env.hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.from_pb,
        ae.huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.from_pb,
        ENCAPSULATION_STATE_SIZE, CIPHERTEXT1_SIZE, ENCAPSULATION_KEY_SIZE, ae.hes_len, ae.hct_len,
        ae.hek_len, ae.hauth, CryptoVerification.LibsignalSpqrV1.encoderFromPbStateDecode, hsnd,
        Bind.bind, Except.bind, Functor.map, Except.map]
    exact jump_join (arm8_err_2b2c ae.env _ u r a dstRk dstMk pa2 sa2 hp herr
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl hpa_fin hsa_fin)
      (by dsimp only [PStack, PostErrStack]; sep_perm)
  · have hpack := repack_optPolyEnc_some m.Block (sp0 + 0x100#64) epb wEnc src48 h100_bnd h48
    dsimp only [OptEncHeap]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun cap0 => Reaches.mono_pre
      (show _ ⊢ ⌜cap0 < 2 ^ 63 ∧ wEnc = BitVec.ofNat 64 cap0⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨hc0, hwEnc⟩ => ?_)
    subst hwEnc
    simp only [StatesFromPbCommon.optEncPhys, StatesFromPbCommon.optEncSlots, hsnd] at hpa2 hsa2 hpa_fin hsa_fin
    rw [ptsToUninit_add (addr := sp0 + 0xf8#64) (m := 8) (n := 0x500) (by decide),
      ptsToUninit_add (addr := sp0 + 0x638#64) (m := 0x138) (n := 0x1a0) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rw [ptsToUninit_add (addr := sp0 + 0x100#64) (m := 8) (n := 0x4f8) (by decide),
      ptsToUninit_add (addr := sp0 + 0x770#64) (m := 0x190) (n := 0x10) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rw [ptsToUninit_add (addr := sp0 + 0x108#64) (m := 1) (n := 0x4f7) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rw [ptsToUninit_add (addr := sp0 + 0x109#64) (m := 23) (n := 0x4e0) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rw [ptsToUninit_add (addr := sp0 + 0x120#64) (m := 16) (n := 0x4d0) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rw [ptsToUninit_add (addr := sp0 + 0x130#64) (m := 8) (n := 0x4c8) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine materialize_bytes_in (sp0 + 0x109#64) 23 (by sep_frame; exact Entails.rfl) fun u109 hu109 => ?_
    set u109a := u109.take 16; set u109b := u109.drop 16
    have hu109a : u109a.length = 16 := by simp [u109a, List.length_take, hu109]
    have hu109b : u109b.length = 7 := by simp [u109b, List.length_drop, hu109]
    have hu109_eq : u109 = u109a ++ u109b := (List.take_append_drop 16 u109).symm
    conv in ptsTo (sp0 + 0x109#64) _ _ => rw [hu109_eq]
    have hsub : ctx ⊢ CodeAtomLoaded sub2a20Atom (shiftStatesAt pl 0x2a20#64) := hcode.trans codeAtomLoaded_sub2a20
    clear hcode
    rw [← shiftStatesAt_addr pl (id := sub2a20Atom.id) 0x2a20#64 0x0000#64 0x2a20#64]
    dsimp only [sp0]; sym_steps to 0x0008; sym_branch hcond
    · exfalso; exact ofNat64_ne_nicheMinus1 hc0 ((cmn_minus1_beq_iff _).mp hcond)
    · sym_steps to 0x0044
      rw [shiftStatesAt_addr pl (id := sub2a20Atom.id) 0x2a20#64 0x0044#64 0x2a64#64]; clear hsub
      have hcode := ae.env.hcode
      have h108_merge :
          (ptsToU8 (sp0 + 0x108#64) .full ((BitVec.zeroExtend 64 ((readSlice src48 0 1).getD 0 0#8)).truncate 8) ∗
            ptsTo (sp0 + 0x109#64) .full
              (writeSlice (leBytes128 (word128OfBytesLE (readSlice src48 1 16) 0)) 15
                (readSlice (leBytes64 (word64OfBytesLE (readSlice src48 16 8) 0)) 0 1) ++
                writeSlice u109b 0 (readSlice (leBytes64 (word64OfBytesLE (readSlice src48 16 8) 0)) 1 7)) ∗
            ptsTo (sp0 + 0x120#64) .full (leBytes128 (word128OfBytesLE (readSlice src48 24 16) 0)) ∗
            ptsToU64 (sp0 + 0x130#64) .full (word64OfBytesLE (readSlice src48 40 8) 0)) =
          ptsTo (sp0 + 0x108#64) .full src48 := by
        have h1 : (readSlice src48 1 16).length = 16 := readSlice_length (by omega)
        have h16 : (readSlice src48 16 8).length = 8 := readSlice_length (by omega)
        have h24 : (readSlice src48 24 16).length = 16 := readSlice_length (by omega)
        have h40 : (readSlice src48 40 8).length = 8 := readSlice_length (by omega)
        rw [zext64_trunc8, leBytes128_word128_readSlice16 src48 1 (by omega),
          leBytes64_word64_readSlice8 src48 16 (by omega), leBytes128_word128_readSlice16 src48 24 (by omega),
          ws_split_at15 _ u109b _ h1 hu109b h16]
        change (ptsTo (sp0 + BitVec.ofNat 64 0x108) .full [(readSlice src48 0 1).getD 0 0#8] ∗
          ptsTo (sp0 + BitVec.ofNat 64 0x109) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x120) .full _ ∗
          ptsTo (sp0 + BitVec.ofNat 64 0x130) .full (leBytes64 (word64OfBytesLE (readSlice src48 40 8) 0))) = _
        rw [leBytes64_word64_readSlice8 src48 40 (by omega)]; simp only [← sepConj_assoc]
        rw [merge_pts_off (o1 := 0x108) (o2 := 0x109) (n1 := 1) (n2 := 23) _ _ (by simp) (by simp [List.length_take, h1, h16]),
          merge_pts_off (o1 := 0x108) (o2 := 0x120) (n1 := 24) (n2 := 16) _ _ (by simp [List.length_take, h1, h16]) h24,
          merge_pts_off (o1 := 0x108) (o2 := 0x130) (n1 := 40) (n2 := 8) _ _ (by simp [List.length_take, h1, h16, h24]) h40,
          src48_slices_eq src48 h48]
      refine reaches_rw_in (Entails.of_eq h108_merge) (by sep_frame; exact Entails.rfl) ?_
      have hpack100 : (ptsToU64 (sp0 + 0x100#64) .full (BitVec.ofNat 64 cap0) ∗
          ptsTo (sp0 + 0x108#64) .full src48 ∗
          ProtoPolyEncHeap m.Block (pbToProtoPolyEncoder epb) cap0 (src48.take 44)) ⊢
          ProtoPolyEncoderOwn m.Block (sp0 + 0x100#64) .full (pbToProtoPolyEncoder epb) := by
        refine Entails.trans ?_ hpack; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        refine sepConj_mono_right _ (sepConj_mono_right _ ?_); dsimp only [OptEncHeap]
        refine Entails.trans ?_ (sepExists_intro _ cap0)
        exact pure_sepConj_intro_left ⟨hc0, rfl⟩ Entails.rfl
      refine reaches_rw_in hpack100 (by sep_frame; exact Entails.rfl) ?_
      have h608_u : ptsTo (sp0 + 0x608#64) .full src48 ⊢ |==> ptsToUninit (sp0 + 0x608#64) 0x30 := by
        simpa [h48] using ptsTo_uninit_of_full (sp0 + 0x608#64) src48
      refine reaches_bupd_in (forget_u64 (sp0 + 0x600#64) (BitVec.ofNat 64 cap0)) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_bupd_in h608_u (by sep_frame; exact Entails.rfl) (reaches_bupd_in hsrc_u (by sep_frame; exact Entails.rfl) ?_)
      refine reaches_merge_uninit_in (sp0 + 0x138#64) 0x4c8 8 (by decide) (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in (sp0 + 0x138#64) 0x4d0 0x30 (by decide) (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in (sp0 + 0x138#64) 0x500 0x138 (by decide) (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in pbPtr 0x90 0x30 (by decide) (by sep_frame; exact Entails.rfl)
        (reaches_merge_uninit_in pbPtr 0xc0 0x20 (by decide) (by sep_frame; exact Entails.rfl) ?_)
      obtain ⟨encRes, hencPb⟩ := polyEncoderFromPb_isOk (pbToProtoPolyEncoder epb)
      have hsn_enc : deps.encStackNeed ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
      have _hven_enc := ae.env.hpl.ven_states_from_pb 0x2a64 (by decide)
      sym_call (deps.poly_enc_from_pb_ok ((rb0.sp - 0x980#64) + 0x770#64)
        ((rb0.sp - 0x980#64) + 0x100#64) (pbToProtoPolyEncoder epb) encRes pa2 sa2)
      have hcs_call := ‹CalleeSavedPreserved _ _›
      have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) hcs_call
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun pa3 => Reaches.exists_left fun sa3 => Reaches.mono_pre
        (show _ ⊢ ⌜pa2 - deps.encPhysNeed (pbToProtoPolyEncoder epb) ≤ pa3 ∧
            sa2 - deps.encSlotsNeed (pbToProtoPolyEncoder epb) ≤ sa3⌝ ∗ _ by sep_frame; exact Entails.rfl)
        (Reaches.pure_left fun ⟨hpa3_ge, hsa3_ge⟩ => ?_)
      refine reaches_merge_uninit_in (sp0 + 0xf8#64) 8 0x38 (by decide)
        (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in (sp0 + 0xf8#64) 0x40 0x638 (by decide)
        (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      exact jump_join (arm8_after_enc_2a68 ae _ r hp dstRk dstMk epb encRes pa3 sa3 hsnd hencPb
          ⟨hcs1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by omega) (by omega))
        (by dsimp only [EncCommon, sp0]; sep_perm)

end Arm8Enc

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm8d
