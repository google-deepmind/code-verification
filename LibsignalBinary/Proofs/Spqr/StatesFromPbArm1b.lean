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
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbArm1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import LibsignalBinary.Proofs.Spqr.StatesFromPbPack
import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 1 Part B: `Ok` Staging & Packer (`StatesFromPbArm1b`)

Proves the `0x18f0..0x19f0 -> 0x19f0` `Ok` staging block and `SretWritten` packer (`arm1_ok_18f0`)
for jump-table Arm `1` (`keysSampled`) in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm1b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn
  StackBelow Reaches sepConj_assoc sepConj_mono_left sepConj_mono_right sepExists_mono
  sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_intro_left pure_sepConj_elim_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add)
open Carbon.Pure (readSlice writeSlice readSlice_length)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Authenticator ProtoAuthenticator PolyEncoder
  PolynomialEncoder V1State States pbToProtoPolyEncoder spqrPolyApi spqrAuthApi
  DECAPSULATION_KEY_SIZE ENCAPSULATION_KEY_SIZE)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn AuthenticatorOwn PolyEncoderOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (UnchunkedHeaderSentOwn StatesOwn StatesResultOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbDeps
  leBytes64_length add_ofNat_bound pack_byteVec_hdr)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (reaches_bupd_in reaches_rw_in
  reaches_merge_uninit_in forget_u64 jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesFromPbPhysNeed statesFromPbSlotsNeed
  statesSubStackNeed CsStatesFrame StatesCalleeSavedSlots csStatesFrame_step)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (polyEncTag64 polyEncTag32 PolyEncCoreHeap)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (SretWritten SretBelow378 SretBelow230 OkStageOwn
  leBytes64_word64_readSlice8 leBytes128_word128_readSlice16 readSlice_adj_append
  ws_split_at15 x28_bytes7_eq)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (sretBytes010_190 sretBytes040_190
  sretBytes048_190 sretBytes060_190 sretBytes090_190 pack_tail_200 pack_polyEncoder_at_008)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ClonedVecBuf pack_cloned_byteVec
  materialize_bytes_in materialize_u64_in exec_ok_19f0)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (shiftStatesAt shiftStatesAt_addr
  flatMap_leBytes32_len statesCodeAtomLoaded_subslice)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm1a (merge_pts_off polyEncTag64_trunc32
  ws_split_at7 byte_getD_readSlice1 leBytes32_zext32_getD0 IteBuf Arm1AuthEnv Arm1Goal)

/-! ## 1. Sub-Atom `0x18f0..0x19f0` & Byte Reassembly Helpers -/

private def ok18f0Words : List (BitVec 32) :=
  [0x911c43ee#32, 0x395f3fe8#32, 0x3dc237e1#32, 0x784bd1c9#32, 0x3cce91c0#32, 0xaa1603f8#32, 0x3dc23be2#32,
   0x3dc233e3#32, 0x52800074#32, 0x2a084128#32, 0xb84b91c9#32, 0x3d80dbe0#32, 0x3dc223e0#32, 0xad198be1#32,
   0x52809002#32, 0x3dc227e1#32, 0xaa08813c#32, 0xf94407e8#32, 0x3d80cbe3#32, 0x3dc217e3#32, 0x3dc21fe2#32,
   0xad1707e0#32, 0x3dc213e1#32, 0x3dc22be4#32, 0xf800f2e8#32, 0x395fe3e8#32, 0x3dc22fe0#32, 0xad150fe1#32,
   0x3dc21be1#32, 0xf84d11ca#32, 0xf943f7eb#32, 0xf943bff1#32, 0xf9447be9#32, 0xb900bfe8#32, 0xf85f83a8#32,
   0xf943c3ec#32, 0xad160be1#32, 0xf943c7fe#32, 0xf943cbf0#32, 0xad1803e4#32, 0x3dc20fe0#32, 0xf943cfe7#32,
   0xf943d3ed#32, 0xf943d7ef#32, 0xf943dbe1#32, 0xf943dfe0#32, 0xf943e3e3#32, 0xf901c3ea#32, 0xf943fbe4#32,
   0xf80272eb#32, 0xaa1603eb#32, 0x395f23e6#32, 0x3dc207e1#32, 0x3dc20be2#32, 0x3dc1f7e3#32, 0x395f83f5#32,
   0xf9447fe5#32, 0xf94073f6#32, 0xf94033fb#32, 0xf901abe9#32, 0xaa1103e9#32, 0xf90063e8#32, 0xad138be1#32,
   0x3d80a7e0#32]
private def ok18f0Atom : CodeAtom :=
  { id := { unit := "_spqr_ok18f0", idx := 0 }, align := 4,
    bytes := ok18f0Words.flatMap leBytes32, relocs := [] }
set_option maxRecDepth 65536 in
private theorem codeAtomLoaded_ok18f0 {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded ok18f0Atom (shiftStatesAt pl 0x18f0#64) :=
  statesCodeAtomLoaded_subslice (off := 0x18f0) (nw := 64) (by omega) rfl rfl
    (flatMap_leBytes32_len ok18f0Words) (by decide) (by omega) (by decide)

private theorem x28_word_eq (a0 : BitVec 32) (a1 : BitVec 16) (a2 : BitVec 8) :
    BitVec.zeroExtend 64 a0 |||
      BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 a1 ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 a2 <<< 16))) <<< 32 =
    a0.zeroExtend 64 ||| ((a1.zeroExtend 32 ||| (a2.zeroExtend 32 <<< 16)).zeroExtend 64 <<< 32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, hi64, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32]
  · have hsub32 : i - 32 < 32 := by omega
    have hsub64 : i - 32 < 64 := by omega
    simp [h32, hsub32, hsub64]

private theorem pack_u64_7_parts (w32 : BitVec 32) (w16 : BitVec 16) (b6 : BitVec 8) :
    let w := BitVec.zeroExtend 64 w32 |||
      (BitVec.zeroExtend 64 (w16.zeroExtend 32 ||| (b6.zeroExtend 32 <<< 16)) <<< 32)
    w.truncate 32 = w32 ∧ (w >>> 32).truncate 16 = w16 ∧ (w >>> 48).truncate 8 = b6 := by
  have hz1 : ∀ i : Nat, w32.getLsbD (32 + i) = false := fun _ => BitVec.getLsbD_of_ge _ _ (by omega)
  have hz2 : ∀ i : Nat, w32.getLsbD (48 + i) = false := fun _ => BitVec.getLsbD_of_ge _ _ (by omega)
  have hz3 : ∀ i : Nat, w16.getLsbD (48 + i - 32) = false := fun _ => BitVec.getLsbD_of_ge _ _ (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    repeat (first
      | rw [hz1] | rw [hz2] | rw [hz3]
      | rw [Bool.not_true] | rw [Bool.not_false]
      | rw [Bool.true_and] | rw [Bool.false_and] | rw [Bool.and_true] | rw [Bool.and_false]
      | rw [Bool.true_or] | rw [Bool.false_or] | rw [Bool.or_true] | rw [Bool.or_false]
      | rw [decide_eq_true (by omega)] | rw [decide_eq_false (by omega)])
    try (apply congrArg; omega))

private theorem pack_x28_bytes7 (bs : List (BitVec 8)) (off : Nat) (h : off + 7 ≤ bs.length) :
    (leBytes64
      (BitVec.zeroExtend 64 (word32OfBytesLE (readSlice bs off 4) 0) |||
        (BitVec.zeroExtend 64
          ((word16OfBytesLE (readSlice bs (off + 4) 2) 0).zeroExtend 32 |||
            (((readSlice bs (off + 6) 1).getD 0 0#8).zeroExtend 32 <<< 16)) <<< 32))).take 7 =
      readSlice bs off 7 := by
  rw [← x28_bytes7_eq]
  obtain ⟨ht32, ht16, ht8⟩ := pack_u64_7_parts
    (word32OfBytesLE (readSlice bs off 4) 0)
    (word16OfBytesLE (readSlice bs (off + 4) 2) 0)
    ((readSlice bs (off + 6) 1).getD 0 0#8)
  have hr4 : leBytes32 (word32OfBytesLE (readSlice bs off 4) 0) = readSlice bs off 4 := by
    have hl : (readSlice bs off 4).length = 4 := readSlice_length (by omega)
    rw [Carbon.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (Nat.le_of_eq hl)]
  have hr2 : leBytes16 (word16OfBytesLE (readSlice bs (off + 4) 2) 0) = readSlice bs (off + 4) 2 := by
    have hl : (readSlice bs (off + 4) 2).length = 2 := readSlice_length (by omega)
    rw [Carbon.Pure.leBytes16_word16OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (Nat.le_of_eq hl)]
  rw [ht32, ht16, ht8, hr4, hr2, byte_getD_readSlice1 bs (off + 6) (by omega),
    readSlice_adj_append bs off 4 2 (by omega), readSlice_adj_append bs off 6 1 (by omega)]

private theorem s360_arm1_eq (src392 u377 u38f : List (BitVec 8))
    (h392 : src392.length = 392) (hu377 : u377.length = 9) (hu38f : u38f.length = 1) :
    let s360 := ((readSlice src392 0x81 16).take 15 ++ readSlice src392 0x90 8) ++ u377 ++
      ((readSlice src392 0x69 8).take 7 ++ readSlice src392 0x70 8) ++ u38f
    s360.length = 0x30 ∧ s360.take 23 = readSlice src392 0x81 23 ∧
      readSlice s360 0x20 15 = readSlice src392 0x69 15 := by
  intro s360
  have h81 : (readSlice src392 0x81 16).take 15 ++ readSlice src392 0x90 8 = readSlice src392 0x81 23 := by
    have ht : (readSlice src392 0x81 16).take 15 = readSlice src392 0x81 15 := by
      unfold readSlice; simp [List.take_take]
    rw [ht, readSlice_adj_append src392 0x81 15 8 (by omega)]
  have h69 : (readSlice src392 0x69 8).take 7 ++ readSlice src392 0x70 8 = readSlice src392 0x69 15 := by
    have ht : (readSlice src392 0x69 8).take 7 = readSlice src392 0x69 7 := by
      unfold readSlice; simp [List.take_take]
    rw [ht, readSlice_adj_append src392 0x69 7 8 (by omega)]
  have hl23 : (readSlice src392 0x81 23).length = 23 := readSlice_length (by omega)
  have hl15 : (readSlice src392 0x69 15).length = 15 := readSlice_length (by omega)
  dsimp only [s360]; rw [h81, h69]
  refine ⟨by simp [hl23, hl15, hu377, hu38f], ?_, ?_⟩
  · simp only [List.append_assoc]; rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · change (((readSlice src392 0x81 23 ++ u377) ++ readSlice src392 0x69 15 ++ u38f).drop 0x20).take 15 =
      readSlice src392 0x69 15
    rw [List.append_assoc (readSlice src392 0x81 23 ++ u377),
      List.drop_append_of_le_length (by simp [hl23, hu377]),
      List.drop_eq_nil_of_le (by simp [hl23, hu377]), List.nil_append,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem with_cur_rb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P : SepProp} {post : BitVec 64 → SepProp} {rb : MachineRegs}
    (hk : ∀ rbCur : MachineRegs, rbCur = rb → Reaches onExit pc (ctx ∗ regsOwn rbCur ∗ P) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  hk rb rfl


/-! ## 2. `SretWritten` Packer & `arm1_ok_18f0` (`0x18f0..0x19f0 -> 0x19f0`) -/

private theorem arm1_pack_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.KeysSampled} {u : V1State.Unchunked.HeaderSent}
    {a : ProtoAuthenticator} {ptrEk ptrDk : BitVec 64} {capEk capDk : Nat}
    {src48 : List (BitVec 8)} {pa0 sa0 : Nat}
    (ae : Arm1AuthEnv deps rb0 pbPtr sretPtr pb v u a ptrEk ptrDk capEk capDk src48 pa0 sa0)
    (dstRk dstMk : BitVec 64) (epb : PolynomialEncoder) (enc : PolyEncoder)
    (core388 pad4 : List (BitVec 8)) (rb : MachineRegs)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8)) (wc0 wd8 wf0 : BitVec 64)
    (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108)
    (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28)
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4)
    (hsnd : v.sendingHdr = some epb)
    (hencPb : PolyEncoder.fromPb (pbToProtoPolyEncoder epb) = .ok (.ok enc))
    (hx20 : rb.x20 = 3#64) (htag : rb.x18.truncate 32 = polyEncTag32 enc)
    (hbytes : sretBytes010_190 rb bbc s250 s360 ++ leBytes64 rb.x5 = core388 ++ pad4)
    (hx11 : rb.x11 = BitVec.ofNat 64 a.rootKey.length) (hwf0 : wf0 = dstRk)
    (hx24 : rb.x24 = BitVec.ofNat 64 a.rootKey.length)
    (hw918 : w918 = BitVec.ofNat 64 a.macKey.length) (hx10 : rb.x10 = dstMk)
    (hwc0 : wc0 = BitVec.ofNat 64 a.macKey.length)
    (hx26 : rb.x26 = BitVec.ofNat 64 capEk) (hx22 : rb.x22 = ptrEk)
    (hx2 : rb.x2 = BitVec.ofNat 64 u.ek.length)
    (hx27 : rb.x27 = BitVec.ofNat 64 capDk) (hx14 : rb.x14 = ptrDk)
    (hwd8 : wd8 = BitVec.ofNat 64 u.dk.length) (hx17 : rb.x17 = u.epoch) :
    (SretWritten sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
      (PolyEncCoreHeap m.Block enc core388 ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        IteBuf m ptrEk u.ek capEk ∗ IteBuf m ptrDk u.dk capDk)) ⊢
      StatesResultOwn (F := F) m.Block sretPtr .full
        (States.from_pb spqrPolyApi (spqrAuthApi F) pb) := by
  have hsret := ae.env.hb.hsret_bnd
  have hres : States.from_pb spqrPolyApi (spqrAuthApi F) pb =
      .ok (.keysSampled { uc := { epoch := u.epoch, auth := Authenticator.fromPb a,
                                  ek := u.ek, dk := u.dk },
                          sending_hdr := enc }) := by
    simp [States.from_pb, ae.env.hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.from_pb,
      ae.huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.from_pb,
      ae.hdk_len, ae.hek_len, DECAPSULATION_KEY_SIZE, ENCAPSULATION_KEY_SIZE, ae.hauth,
      CryptoVerification.LibsignalSpqrV1.encoderFromPbStateDecode, hsnd, spqrPolyApi, spqrAuthApi,
      hencPb, Except.mapError, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
      Bind.bind, Except.bind, Functor.map, Except.map]
  rw [hres]
  have hs198_68 : (sretPtr + 0x198#64).toNat + 0x68 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hs198_48 : (sretPtr + 0x198#64).toNat + 48 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hs1b0_24 : (sretPtr + 0x1b0#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hs1c8_24 : (sretPtr + 0x1c8#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hs1e0_24 : (sretPtr + 0x1e0#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have henc := pack_polyEncoder_at_008 m.Block sretPtr rb bbc s250 s360 enc core388 pad4
    hsret hs250 hs360 hcore hpad4 htag hbytes
  have hrk := pack_cloned_byteVec m (sretPtr + 0x198#64) dstRk a.rootKey (by omega)
  have hmk := pack_cloned_byteVec m (sretPtr + 0x1b0#64) dstMk a.macKey hs1b0_24
  have hek := pack_byteVec_hdr m (sretPtr + 0x1c8#64) u.ek capEk ptrEk
    hs1c8_24 ae.vek.hle ae.vek.hc63 ae.vek.hne ae.vek.hbnd
  have hdk := pack_byteVec_hdr m (sretPtr + 0x1e0#64) u.dk capDk ptrDk
    hs1e0_24 ae.vdk.hle ae.vdk.hc63 ae.vdk.hne ae.vdk.hbnd
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrk hmk hek hdk
  have htail := pack_tail_200 sretPtr rb.simd.v4 wa8 b94 s100 s250 s770 hs100 (by omega) hs770
  dsimp only [SretWritten, SretBelow378, SretBelow230, IteBuf, StatesResultOwn, StatesOwn,
    UnchunkedHeaderSentOwn, AuthenticatorOwn, Authenticator.fromPb]
  simp only [hx20, hx11, hwf0, hx24, hw918, hx10, hwc0, hx26, hx22, hx2, hx27, hx14, hwd8, hx17,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sep_rw [htail]; sep_rw [henc]; sep_rw [hrk]; sep_rw [hmk]; sep_rw [hek]; sep_rw [hdk]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply sepExists_mono; intro tail
  refine Entails.trans (show _ ⊢ ⌜tail.length = 416⌝ ∗
      (ptsToU64 sretPtr .full 3#64 ∗
        PolyEncoderOwn m.Block (sretPtr + 8#64) .full enc ∗
        ((SpqrByteVecOwn m.Block (sretPtr + 0x198#64) .full a.rootKey ∗
          SpqrByteVecOwn m.Block (sretPtr + 0x1b0#64) .full a.macKey) ∗
          SpqrByteVecOwn m.Block (sretPtr + 0x1c8#64) .full u.ek ∗
          SpqrByteVecOwn m.Block (sretPtr + 0x1e0#64) .full u.dk ∗
          ptsToU64 (sretPtr + 0x1f8#64) .full u.epoch) ∗
        ptsTo (sretPtr + 0x200#64) .full tail) by sep_perm) ?_
  apply pure_sepConj_elim_left; intro htl; refine pure_sepConj_intro_left ⟨hsret, htl⟩ ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
  refine sepConj_mono_left _ (pure_sepConj_intro_left hs198_68 ?_)
  exact sepConj_mono_left _ (pure_sepConj_intro_left hs198_48 Entails.rfl)

private theorem split_stack_18f0 (sp0 : BitVec 64) :
    (ptsToUninit (sp0 + 0x80#64) 0x50 ∗ ptsToUninit (sp0 + 0xf8#64) 0x678) =
    (ptsToUninit (sp0 + 0x80#64) 0x14 ∗ ptsToUninit (sp0 + 0x94#64) 4 ∗
      ptsToUninit (sp0 + 0x98#64) 0x10 ∗ ptsToUninit (sp0 + 0xa8#64) 8 ∗
      ptsToUninit (sp0 + 0xb0#64) 0x0c ∗ ptsToUninit (sp0 + 0xbc#64) 4 ∗
      ptsToUninit (sp0 + 0xc0#64) 8 ∗ ptsToUninit (sp0 + 0xc8#64) 8 ∗
      ptsToUninit (sp0 + 0xf8#64) 8 ∗ ptsToUninit (sp0 + 0x100#64) 0x148 ∗
      ptsToUninit (sp0 + 0x248#64) 8 ∗ ptsToUninit (sp0 + 0x250#64) 0x20 ∗
      ptsToUninit (sp0 + 0x270#64) 0xe8 ∗ ptsToUninit (sp0 + 0x358#64) 8 ∗
      ptsToUninit (sp0 + 0x360#64) 23 ∗ ptsToUninit (sp0 + 0x377#64) 9 ∗
      ptsToUninit (sp0 + 0x380#64) 15 ∗ ptsToUninit (sp0 + 0x38f#64) 1 ∗
      ptsToUninit (sp0 + 0x390#64) 0x3e0) := by
  rw [ptsToUninit_add (addr := sp0 + 0x80#64) (m := 0x14) (n := 0x3c) (by decide),
    ptsToUninit_add (addr := sp0 + 0xf8#64) (m := 8) (n := 0x670) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x94#64) (m := 4) (n := 0x38) (by decide),
    ptsToUninit_add (addr := sp0 + 0x100#64) (m := 0x148) (n := 0x528) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x98#64) (m := 0x10) (n := 0x28) (by decide),
    ptsToUninit_add (addr := sp0 + 0x248#64) (m := 8) (n := 0x520) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0xa8#64) (m := 8) (n := 0x20) (by decide),
    ptsToUninit_add (addr := sp0 + 0x250#64) (m := 0x20) (n := 0x500) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0xb0#64) (m := 0x0c) (n := 0x14) (by decide),
    ptsToUninit_add (addr := sp0 + 0x270#64) (m := 0xe8) (n := 0x418) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0xbc#64) (m := 4) (n := 0x10) (by decide),
    ptsToUninit_add (addr := sp0 + 0x358#64) (m := 8) (n := 0x410) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0xc0#64) (m := 8) (n := 8) (by decide),
    ptsToUninit_add (addr := sp0 + 0x360#64) (m := 23) (n := 0x3f9) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x377#64) (m := 9) (n := 0x3f0) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x380#64) (m := 15) (n := 0x3e1) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x38f#64) (m := 1) (n := 0x3e0) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, sepConj_assoc]

/-- `Ok` staging block `0x18f0..0x19f0 -> 0x19f0` for Arm `1` (`keysSampled`). -/
theorem arm1_ok_18f0 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.KeysSampled} {u : V1State.Unchunked.HeaderSent}
    {a : ProtoAuthenticator} {ptrEk ptrDk : BitVec 64} {capEk capDk : Nat}
    {src48 : List (BitVec 8)} {pa0 sa0 : Nat}
    (ae : Arm1AuthEnv deps rb0 pbPtr sretPtr pb v u a ptrEk ptrDk capEk capDk src48 pa0 sa0)
    (rb : MachineRegs) (dstRk dstMk : BitVec 64) (epb : PolynomialEncoder) (enc : PolyEncoder)
    (core388 pad4 : List (BitVec 8)) (pa sa : Nat) (hsnd : v.sendingHdr = some epb)
    (hencPb : PolyEncoder.fromPb (pbToProtoPolyEncoder epb) = .ok (.ok enc))
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx18 : rb.x18 = polyEncTag64 enc)
    (hx19 : rb.x19 = sretPtr) (hx22 : rb.x22 = BitVec.ofNat 64 a.rootKey.length)
    (hx23 : rb.x23 = (rb0.sp - 0x980#64) + 0x360#64)
    (hx25 : rb.x25 = (rb0.sp - 0x980#64) + 0x250#64)
    (hx26 : rb.x26 = BitVec.ofNat 64 capEk)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x18f0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x60 ∗ ptsToU64 (sp0 + 0x60#64) .full (BitVec.ofNat 64 capDk) ∗
        ptsToUninit (sp0 + 0x68#64) 0x10 ∗ ptsToU64 (sp0 + 0x78#64) .full u.epoch ∗
        ptsToUninit (sp0 + 0x80#64) 0x50 ∗ ptsToU64 (sp0 + 0xd0#64) .full dstMk ∗
        ptsToU64 (sp0 + 0xd8#64) .full (BitVec.ofNat 64 u.dk.length) ∗
        ptsToU64 (sp0 + 0xe0#64) .full ptrEk ∗ ptsToU64 (sp0 + 0xe8#64) .full ptrDk ∗
        ptsToU64 (sp0 + 0xf0#64) .full dstRk ∗ ptsToUninit (sp0 + 0xf8#64) 0x678 ∗
        ptsToU64 (sp0 + 0x770#64) .full (polyEncTag64 enc) ∗
        ptsTo (sp0 + 0x778#64) .full (core388 ++ pad4) ∗ ptsToUninit (sp0 + 0x900#64) 0x10 ∗
        ptsToU64 (sp0 + 0x918#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
        StatesCalleeSavedSlots rb0 sp0 ∗ PolyEncCoreHeap m.Block enc core388 ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        IteBuf m ptrEk u.ek capEk ∗ IteBuf m ptrDk u.dk capDk ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (Arm1Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only
  let sp0 := rb0.sp - 0x980#64
  have hsp0_16 := ae.env.hb.sp0_align16; have hsp0_bnd := ae.env.hb.sp0_bound
  set src392 := core388 ++ pad4
  have h392 : src392.length = 392 := by simp [src392, hcore, hpad4]
  have h60_bnd : (sp0 + 0x60#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have he0_bnd : (sp0 + 0xe0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h778_bnd : (sp0 + 0x778#64).toNat + 392 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h360_bnd : (sp0 + 0x360#64).toNat + 0x30 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h380_bnd : (sp0 + 0x380#64).toNat + 15 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h250_bnd : (sp0 + 0x250#64).toNat + 0x108 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h918_bnd : (sp0 + 0x918#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h920_sub : (sp0 + 0x920#64) - 8#64 = sp0 + 0x918#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hven27e8 := ae.env.hpl.ven_states_from_pb 0x27e8 (by decide)
  refine reaches_rw_in (Entails.of_eq (split_stack_18f0 sp0)) (by sep_frame; exact Entails.rfl) ?_
  refine materialize_bytes_in (sp0 + 0x94#64) 4 (by sep_frame; exact Entails.rfl) fun b94 hb94 => ?_
  refine materialize_u64_in (sp0 + 0xa8#64) (by sep_frame; exact Entails.rfl) fun wa8 => ?_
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
        x22 := BitVec.ofNat 64 a.rootKey.length, x23 := sp0 + 0x360#64,
        x25 := sp0 + 0x250#64, x26 := BitVec.ofNat 64 capEk, x29 := sp0 + 0x920#64 } := by
    cases rb
    dsimp only [sp0] at hsp hx18 hx19 hx22 hx23 hx25 hx26 hx29 ⊢
    rw [hsp, hx18, hx19, hx22, hx23, hx25, hx26, hx29]
  conv in regsOwn _ => rw [hrb]
  have hsub : ctx ⊢ CodeAtomLoaded ok18f0Atom (shiftStatesAt pl 0x18f0#64) :=
    ae.env.hcode.trans codeAtomLoaded_ok18f0
  have hok_cont := fun (rb2 : MachineRegs) (b94 : List (BitVec 8)) (wa8 : BitVec 64)
      (bbc : List (BitVec 8)) (wc0 wd8 wf0 : BitVec 64) (s100 s250 s360 s770 : List (BitVec 8))
      (w918 : BitVec 64) =>
    exec_ok_19f0 deps rb0 rb2 pbPtr sretPtr pb u.epoch dstMk ptrDk
      b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918
      (PolyEncCoreHeap m.Block enc core388 ∗ ClonedVecBuf m dstRk a.rootKey ∗
        ClonedVecBuf m dstMk a.macKey ∗ IteBuf m ptrEk u.ek capEk ∗ IteBuf m ptrDk u.dk capDk)
      pa0 sa0 (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
      (statesSubStackNeed deps) pa sa ae.env.hcode hven27e8
      ae.env.hb.hsp0 ae.env.hb.hsp980 ae.env.hb.hsret_al ae.env.hb.hsret_bnd
  rw [← shiftStatesAt_addr pl (id := ok18f0Atom.id) 0x18f0#64 0x0000#64 0x18f0#64]
  dsimp only [sp0] at *
  sym_steps to 0x0100
  rw [shiftStatesAt_addr pl (id := ok18f0Atom.id) 0x18f0#64 0x0100#64 0x19f0#64]; clear hsub
  refine reaches_bupd_in (forget_u64 (sp0 + 0x60#64) (BitVec.ofNat 64 capDk)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0xe0#64) ptrEk) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0x60 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0x68 0x10 (by decide) (by sep_frame; exact Entails.rfl) ?_
  have h392_split : ptsTo (sp0 + 0x778#64) .full src392 =
      (ptsTo (sp0 + 0x778#64) .full (src392.take 32) ∗ ptsTo (sp0 + 0x798#64) .full (src392.drop 32)) := by
    conv_lhs => rw [← List.take_append_drop 32 src392]
    rw [ptsTo_append (by simp [h392]), show (src392.take 32).length = 32 by simp [List.length_take, h392],
      show (sp0 + 0x778#64) + BitVec.ofNat 64 32 = sp0 + 0x798#64 by rw [BitVec.add_assoc]; rfl]
  rw [h392_split]
  have hs770_eq : (ptsToU64 (sp0 + 0x770#64) .full (polyEncTag64 enc) ∗
      ptsTo (sp0 + 0x778#64) .full (src392.take 32)) =
      ptsTo (sp0 + 0x770#64) .full (leBytes64 (polyEncTag64 enc) ++ src392.take 32) := by
    rw [ptsTo_append (by simp [List.length_take, h392]), leBytes64_length,
      show (sp0 + 0x770#64) + 8#64 = sp0 + 0x778#64 by rw [BitVec.add_assoc]; rfl]; rfl
  refine reaches_rw_in (Entails.of_eq hs770_eq) (by sep_frame; exact Entails.rfl) ?_
  have hdrop_uninit : ptsTo (sp0 + 0x798#64) .full (src392.drop 32) ⊢
      |==> ptsToUninit (sp0 + 0x798#64) 0x168 := by
    have hl : (src392.drop 32).length = 0x168 := by simp [List.length_drop, h392]
    simpa [hl] using ptsTo_uninit_of_full (sp0 + 0x798#64) (src392.drop 32)
  refine reaches_bupd_in hdrop_uninit (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (sp0 + 0x798#64) 0x168 0x10 (by decide)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hs250_merge :
      (ptsTo (sp0 + 0x250#64) .full u250 ∗
        ptsTo (sp0 + 0x270#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x98 16) 0) ++
          leBytes128 (word128OfBytesLE (readSlice src392 0xa8 16) 0)) ∗
        ptsTo (sp0 + 0x290#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0xb8 16) 0)) ∗
        ptsTo (sp0 + 0x2a0#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0xc8 16) 0) ++
          leBytes128 (word128OfBytesLE (readSlice src392 0xd8 16) 0)) ∗
        ptsTo (sp0 + 0x2c0#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0xe8 16) 0) ++
          leBytes128 (word128OfBytesLE (readSlice src392 0xf8 16) 0)) ∗
        ptsTo (sp0 + 0x2e0#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x108 16) 0) ++
          leBytes128 (word128OfBytesLE (readSlice src392 0x118 16) 0)) ∗
        ptsTo (sp0 + 0x300#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x128 16) 0) ++
          leBytes128 (word128OfBytesLE (readSlice src392 0x138 16) 0)) ∗
        ptsTo (sp0 + 0x320#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x148 16) 0)) ∗
        ptsTo (sp0 + 0x330#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x158 16) 0) ++
          leBytes128 (word128OfBytesLE (readSlice src392 0x168 16) 0)) ∗
        ptsToU64 (sp0 + 0x350#64) .full (word64OfBytesLE (readSlice src392 0x178 8) 0)) =
      ptsTo (sp0 + 0x250#64) .full (u250 ++ readSlice src392 0x98 0xe8) := by
    have h98 : (readSlice src392 0x98 32).length = 32 := readSlice_length (by omega)
    have hb8 : (readSlice src392 0xb8 16).length = 16 := readSlice_length (by omega)
    have hc8 : (readSlice src392 0xc8 32).length = 32 := readSlice_length (by omega)
    have he8 : (readSlice src392 0xe8 32).length = 32 := readSlice_length (by omega)
    have h108 : (readSlice src392 0x108 32).length = 32 := readSlice_length (by omega)
    have h128 : (readSlice src392 0x128 32).length = 32 := readSlice_length (by omega)
    have h148 : (readSlice src392 0x148 16).length = 16 := readSlice_length (by omega)
    have h158 : (readSlice src392 0x158 32).length = 32 := readSlice_length (by omega)
    have h178 : (readSlice src392 0x178 8).length = 8 := readSlice_length (by omega)
    change (ptsTo (sp0 + BitVec.ofNat 64 0x250) .full u250 ∗
      ptsTo (sp0 + BitVec.ofNat 64 0x270) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x290) .full _ ∗
      ptsTo (sp0 + BitVec.ofNat 64 0x2a0) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x2c0) .full _ ∗
      ptsTo (sp0 + BitVec.ofNat 64 0x2e0) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x300) .full _ ∗
      ptsTo (sp0 + BitVec.ofNat 64 0x320) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x330) .full _ ∗
      ptsTo (sp0 + BitVec.ofNat 64 0x350) .full
        (leBytes64 (word64OfBytesLE (readSlice src392 0x178 8) 0))) = _
    rw [leBytes128_word128_readSlice16 src392 0x98 (by omega), leBytes128_word128_readSlice16 src392 0xa8 (by omega),
      leBytes128_word128_readSlice16 src392 0xb8 (by omega),
      leBytes128_word128_readSlice16 src392 0xc8 (by omega), leBytes128_word128_readSlice16 src392 0xd8 (by omega),
      leBytes128_word128_readSlice16 src392 0xe8 (by omega), leBytes128_word128_readSlice16 src392 0xf8 (by omega),
      leBytes128_word128_readSlice16 src392 0x108 (by omega), leBytes128_word128_readSlice16 src392 0x118 (by omega),
      leBytes128_word128_readSlice16 src392 0x128 (by omega), leBytes128_word128_readSlice16 src392 0x138 (by omega),
      leBytes128_word128_readSlice16 src392 0x148 (by omega),
      leBytes128_word128_readSlice16 src392 0x158 (by omega), leBytes128_word128_readSlice16 src392 0x168 (by omega),
      leBytes64_word64_readSlice8 src392 0x178 (by omega),
      readSlice_adj_append src392 0x98 16 16 (by omega), readSlice_adj_append src392 0xc8 16 16 (by omega),
      readSlice_adj_append src392 0xe8 16 16 (by omega), readSlice_adj_append src392 0x108 16 16 (by omega),
      readSlice_adj_append src392 0x128 16 16 (by omega), readSlice_adj_append src392 0x158 16 16 (by omega)]
    simp only [← sepConj_assoc]
    rw [merge_pts_off (o1 := 0x250) (o2 := 0x270) (n1 := 0x20) (n2 := 32) u250 _ hu250 h98,
      merge_pts_off (o1 := 0x250) (o2 := 0x290) (n1 := 0x40) (n2 := 16) _ _ (by simp [hu250, h98]) hb8,
      merge_pts_off (o1 := 0x250) (o2 := 0x2a0) (n1 := 0x50) (n2 := 32) _ _ (by simp [hu250, h98, hb8]) hc8,
      merge_pts_off (o1 := 0x250) (o2 := 0x2c0) (n1 := 0x70) (n2 := 32) _ _ (by simp [hu250, h98, hb8, hc8]) he8,
      merge_pts_off (o1 := 0x250) (o2 := 0x2e0) (n1 := 0x90) (n2 := 32) _ _ (by simp [hu250, h98, hb8, hc8, he8]) h108,
      merge_pts_off (o1 := 0x250) (o2 := 0x300) (n1 := 0xb0) (n2 := 32) _ _ (by simp [hu250, h98, hb8, hc8, he8, h108]) h128,
      merge_pts_off (o1 := 0x250) (o2 := 0x320) (n1 := 0xd0) (n2 := 16) _ _ (by simp [hu250, h98, hb8, hc8, he8, h108, h128]) h148,
      merge_pts_off (o1 := 0x250) (o2 := 0x330) (n1 := 0xe0) (n2 := 32) _ _ (by simp [hu250, h98, hb8, hc8, he8, h108, h128, h148]) h158,
      merge_pts_off (o1 := 0x250) (o2 := 0x350) (n1 := 0x100) (n2 := 8) _ _ (by simp [hu250, h98, hb8, hc8, he8, h108, h128, h148, h158]) h178]
    simp only [List.append_assoc]
    rw [readSlice_adj_append src392 0x158 32 8 (by omega), readSlice_adj_append src392 0x148 16 40 (by omega),
      readSlice_adj_append src392 0x128 32 56 (by omega), readSlice_adj_append src392 0x108 32 88 (by omega),
      readSlice_adj_append src392 0xe8 32 120 (by omega), readSlice_adj_append src392 0xc8 32 152 (by omega),
      readSlice_adj_append src392 0xb8 16 184 (by omega), readSlice_adj_append src392 0x98 32 200 (by omega)]
  refine reaches_rw_in (Entails.of_eq hs250_merge) (by sep_frame; exact Entails.rfl) ?_
  have hs360_merge :
      (ptsTo (sp0 + 0x360#64) .full
          (writeSlice (leBytes128 (word128OfBytesLE (readSlice src392 0x81 16) 0)) 15
            (readSlice (leBytes64 (word64OfBytesLE (readSlice src392 0x90 8) 0)) 0 1) ++
            writeSlice u360b 0
              (readSlice (leBytes64 (word64OfBytesLE (readSlice src392 0x90 8) 0)) 1 7)) ∗
        ptsTo (sp0 + 0x377#64) .full u377 ∗
        ptsTo (sp0 + 0x380#64) .full
          (writeSlice (leBytes64 (word64OfBytesLE (readSlice src392 0x69 8) 0)) 7
            (readSlice (leBytes64 (word64OfBytesLE (readSlice src392 0x70 8) 0)) 0 1) ++
            writeSlice u380b 0
              (readSlice (leBytes64 (word64OfBytesLE (readSlice src392 0x70 8) 0)) 1 7)) ∗
        ptsTo (sp0 + 0x38f#64) .full u38f) =
      ptsTo (sp0 + 0x360#64) .full (((readSlice src392 0x81 16).take 15 ++ readSlice src392 0x90 8) ++
        u377 ++ ((readSlice src392 0x69 8).take 7 ++ readSlice src392 0x70 8) ++ u38f) := by
    have h81 : (readSlice src392 0x81 16).length = 16 := readSlice_length (by omega)
    have h90 : (readSlice src392 0x90 8).length = 8 := readSlice_length (by omega)
    have h69 : (readSlice src392 0x69 8).length = 8 := readSlice_length (by omega)
    have h70 : (readSlice src392 0x70 8).length = 8 := readSlice_length (by omega)
    rw [leBytes128_word128_readSlice16 src392 0x81 (by omega), leBytes64_word64_readSlice8 src392 0x90 (by omega),
      leBytes64_word64_readSlice8 src392 0x69 (by omega), leBytes64_word64_readSlice8 src392 0x70 (by omega),
      ws_split_at15 _ u360b _ h81 hu360b h90,
      ws_split_at7 _ u380b _ h69 hu380b h70]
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
  have hs250_len : s250.length = 0x108 := by
    simp [s250, hu250, readSlice_length (bs := src392) (off := 0x98) (len := 0xe8) (by omega)]
  have ⟨hs360_len, hs360_t23, hs360_r15⟩ := s360_arm1_eq src392 u377 u38f h392 hu377 hu38f
  have hs770_len : s770.length = 0x28 := by simp [s770, List.length_take, h392]
  have hbbc_len : bbc.length = 4 := by simp [bbc, leBytes32]
  have hs250_drop : s250.drop 0x20 = readSlice src392 0x98 0xe8 := by
    simp [s250, List.drop_append_of_le_length (Nat.le_of_eq hu250.symm), hu250]
  have hbbc_0 : [bbc.getD 0 0#8] = readSlice src392 0x80 1 := by
    rw [leBytes32_zext32_getD0]; exact byte_getD_readSlice1 src392 0x80 (by omega)
  refine with_cur_rb fun rbCur hrbCur => ?_
  have hbytes : sretBytes010_190 { rbCur with x10 := dstMk, x14 := ptrDk, x17 := u.epoch }
      bbc s250 s360 ++ leBytes64 rbCur.x5 = core388 ++ pad4 := by
    subst hrbCur
    dsimp only [sretBytes010_190, sretBytes040_190, sretBytes048_190, sretBytes060_190, sretBytes090_190]
    have hx6 : [(BitVec.zeroExtend 64 ((readSlice src392 0x50 1).getD 0 0#8)).truncate 8] = readSlice src392 0x50 1 := by
      have ht : ∀ b : BitVec 8, (BitVec.zeroExtend 64 b).truncate 8 = b := fun b => by bv_omega
      rw [ht]; exact byte_getD_readSlice1 src392 0x50 (by omega)
    have hx21 : [(BitVec.zeroExtend 64 ((readSlice src392 0x68 1).getD 0 0#8)).truncate 8] = readSlice src392 0x68 1 := by
      have ht : ∀ b : BitVec 8, (BitVec.zeroExtend 64 b).truncate 8 = b := fun b => by bv_omega
      rw [ht]; exact byte_getD_readSlice1 src392 0x68 (by omega)
    rw [leBytes64_word64_readSlice8 src392 0x00 (by omega), leBytes64_word64_readSlice8 src392 0x08 (by omega),
      leBytes64_word64_readSlice8 src392 0x10 (by omega), leBytes64_word64_readSlice8 src392 0x18 (by omega),
      leBytes64_word64_readSlice8 src392 0x20 (by omega), leBytes64_word64_readSlice8 src392 0x28 (by omega),
      leBytes64_word64_readSlice8 src392 0x30 (by omega), leBytes64_word64_readSlice8 src392 0x38 (by omega),
      leBytes64_word64_readSlice8 src392 0x40 (by omega), leBytes64_word64_readSlice8 src392 0x48 (by omega),
      hx6, x28_word_eq, pack_x28_bytes7 src392 0x51 (by omega), leBytes128_word128_readSlice16 src392 0x58 (by omega),
      hx21, hs360_r15, leBytes64_word64_readSlice8 src392 0x78 (by omega),
      hbbc_0, hs360_t23, hs250_drop, leBytes64_word64_readSlice8 src392 0x180 (by omega)]
    simp only [← List.append_assoc]
    rw [readSlice_adj_append src392 0x00 8 8 (by omega), readSlice_adj_append src392 0x00 16 8 (by omega),
      readSlice_adj_append src392 0x00 24 8 (by omega), readSlice_adj_append src392 0x00 32 8 (by omega),
      readSlice_adj_append src392 0x00 40 8 (by omega), readSlice_adj_append src392 0x00 48 8 (by omega),
      readSlice_adj_append src392 0x00 56 8 (by omega), readSlice_adj_append src392 0x00 64 8 (by omega),
      readSlice_adj_append src392 0x00 72 8 (by omega), readSlice_adj_append src392 0x00 80 1 (by omega),
      readSlice_adj_append src392 0x00 81 7 (by omega), readSlice_adj_append src392 0x00 88 16 (by omega),
      readSlice_adj_append src392 0x00 104 1 (by omega), readSlice_adj_append src392 0x00 105 15 (by omega),
      readSlice_adj_append src392 0x00 120 8 (by omega), readSlice_adj_append src392 0x00 128 1 (by omega),
      readSlice_adj_append src392 0x00 129 23 (by omega), readSlice_adj_append src392 0x00 152 232 (by omega),
      readSlice_adj_append src392 0x00 384 8 (by omega)]
    unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h392), src392]
  have hx2_eq : (0x480#64 : BitVec 64) = BitVec.ofNat 64 u.ek.length := by rw [ae.hek_len]
  exact jump_join (hok_cont rbCur b94 wa8 bbc (BitVec.ofNat 64 a.macKey.length)
      (BitVec.ofNat 64 u.dk.length) dstRk s100 s250 s360 s770 (BitVec.ofNat 64 a.macKey.length)
      hb94 hbbc_len hs100 hs250_len hs360_len hs770_len
      (by subst hrbCur; exact csStatesFrame_step hcsF _)
      (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
      (by subst hrbCur; rfl) (by subst hrbCur; rfl) hpa hsa
      (arm1_pack_ok ae dstRk dstMk epb enc core388 pad4
        { rbCur with x10 := dstMk, x14 := ptrDk, x17 := u.epoch }
        b94 wa8 bbc (BitVec.ofNat 64 a.macKey.length) (BitVec.ofNat 64 u.dk.length) dstRk
        s100 s250 s360 s770 (BitVec.ofNat 64 a.macKey.length)
        hs100 hs250_len hs360_len hs770_len hcore hpad4 hsnd hencPb
        (by subst hrbCur; rfl) (by subst hrbCur; exact polyEncTag64_trunc32 enc) hbytes
        (by subst hrbCur; rfl) rfl (by subst hrbCur; rfl) rfl rfl rfl
        (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; exact hx2_eq)
        (by subst hrbCur; rfl) rfl rfl rfl))
    (by dsimp only [OkStageOwn, ptsToU32, ptsToU64, sp0]; simp only [Nat.reduceAdd]; sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm1b
