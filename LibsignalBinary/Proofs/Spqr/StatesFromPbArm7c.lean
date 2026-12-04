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
public import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbPack -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbOk -- proof-setup: allow-public-import
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 7 `SretWritten` Packer (`StatesFromPbArm7c`)

Packs `SretWritten` (`928` B at `sretPtr`, ZERO tail padding) + heap resources into
`StatesResultOwn` for `.ok (.ct1Sampled { uc, sending_ct1, receiving_ek })` in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm7c

open Arm64 (leBytes128 leBytes64 leBytes32 leBytes16 word32OfBytesLE word16OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Entails MachineRegs
  emp ptsTo ptsToU64 ptsToUninit
  sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left ptsTo_append
)
open Carbon.Pure (readSlice writeSlice readSlice_length)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  V1State States PolyEncoder PolyDecoder spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn AuthenticatorOwn PolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  PolyEncoderTag64Own UnchunkedCt1SentOwn StatesOwn StatesResultOwn
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  leBytes64_length ptsTo_leBytes64_pair add_ofNat_bound pack_byteVec_hdr
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (
  polyEncTag64 PolyEncCoreHeap PolyDecCoreHeap
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (
  sretBytes090_190 sretBytes060_190 sretBytes048_190 sretBytes040_190 sretBytes010_190
  pack_polyEncoderTag64_at_000 pack_polyDecoder_u64Done
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (
  SretWritten SretBelow378 SretBelow230 readSlice_adj_append x28_bytes7_eq
)

/-! ## 1. Pure BitVec & `writeSlice` Reduction Lemmas -/

theorem writeSlice_0_then_15_of_23 (b23 s16 s8 : List (BitVec 8))
    (hb : b23.length = 23) (h16 : s16.length = 16) (h8 : s8.length = 8) :
    writeSlice (writeSlice b23 0 s16) 15 s8 = s16.take 15 ++ s8 := by
  unfold writeSlice
  simp only [List.take_zero, List.nil_append, Nat.zero_add, h16, h8]
  rw [List.take_append_of_le_length (by omega),
    List.drop_of_length_le (by simp [h16, hb]), List.append_nil]

theorem writeSlice_7_then_0_of_15 (b15 s8_hi s8_lo : List (BitVec 8))
    (hb : b15.length = 15) (hhi : s8_hi.length = 8) (hlo : s8_lo.length = 8) :
    writeSlice (writeSlice b15 7 s8_hi) 0 s8_lo = s8_lo ++ s8_hi.drop 1 := by
  unfold writeSlice
  simp only [List.take_zero, List.nil_append, Nat.zero_add, hhi, hlo, Nat.reduceAdd]
  rw [show List.drop 15 b15 = [] from List.drop_of_length_le (by omega), List.append_nil]
  rcases b15 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hb)
  rfl

private theorem orr_x28_parts (u32 : BitVec 32) (u16 : BitVec 16) (b6 : BitVec 8) :
    let x28 := BitVec.zeroExtend 64 u32 |||
      (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 u16 ||| (BitVec.zeroExtend 32 b6 <<< 16)) <<< 32)
    x28.truncate 32 = u32 ∧
      (x28 >>> 32).truncate 16 = u16 ∧
      (x28 >>> 48).truncate 8 = b6 := by
  intro x28
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [x28]; apply BitVec.eq_of_getLsbD_eq; intro i hi; interval_cases i <;> simp
  · dsimp only [x28]; apply BitVec.eq_of_getLsbD_eq; intro i hi; interval_cases i <;> simp
  · dsimp only [x28]; apply BitVec.eq_of_getLsbD_eq; intro i hi; interval_cases i <;> simp

theorem orr_x28_take7_eq (bs : List (BitVec 8)) (hbs : bs.length = 392) :
    let w9_32 := word32OfBytesLE (readSlice bs 89 4) 0
    let w9_16 := BitVec.zeroExtend 32 (word16OfBytesLE (readSlice bs 93 2) 0)
    let w8_8  := BitVec.zeroExtend 32 ((readSlice bs 95 1).getD 0 0#8)
    let w8_hi := w9_16 ||| (w8_8 <<< 16)
    let x28   := BitVec.zeroExtend 64 w9_32 ||| (BitVec.zeroExtend 64 w8_hi <<< 32)
    (leBytes64 x28).take 7 = readSlice bs 89 7 := by
  intro w9_32 w9_16 w8_8 w8_hi x28
  rw [← x28_bytes7_eq x28]
  obtain ⟨ht32, ht16, ht8⟩ := orr_x28_parts (word32OfBytesLE (readSlice bs 89 4) 0)
    (word16OfBytesLE (readSlice bs 93 2) 0) ((readSlice bs 95 1).getD 0 0#8)
  have hr4 : leBytes32 w9_32 = readSlice bs 89 4 := by
    dsimp only [w9_32]
    rw [Carbon.Pure.leBytes32_word32OfBytesLE (by rw [readSlice_length (by omega)]),
      List.drop_zero, List.take_of_length_le (by rw [readSlice_length (by omega)])]
  have hr2 : leBytes16 (word16OfBytesLE (readSlice bs 93 2) 0) = readSlice bs 93 2 := by
    rw [Carbon.Pure.leBytes16_word16OfBytesLE (by rw [readSlice_length (by omega)]),
      List.drop_zero, List.take_of_length_le (by rw [readSlice_length (by omega)])]
  have hr1 : [(readSlice bs 95 1).getD 0 0#8] = readSlice bs 95 1 := by
    have h1 : (readSlice bs 95 1).length = 1 := readSlice_length (by omega)
    rcases hr : readSlice bs 95 1 with _ | ⟨b6, _ | _⟩ <;> simp_all
  change leBytes32 (x28.truncate 32) ++ leBytes16 ((x28 >>> 32).truncate 16) ++
      [(x28 >>> 48).truncate 8] = readSlice bs 89 7
  rw [ht32, ht16, ht8, hr4, hr2, hr1,
    List.append_assoc, readSlice_adj_append bs 93 2 1 (by omega),
    readSlice_adj_append bs 89 4 3 (by omega)]

theorem arm7_sret_enc_bytes_eq (rb : MachineRegs) (bbc s250 s360 enc392 : List (BitVec 8))
    (henc : enc392.length = 392)
    (hx18 : leBytes64 rb.x18 = readSlice enc392 0 8)
    (hx9  : leBytes64 rb.x9  = readSlice enc392 8 8)
    (hx12 : leBytes64 rb.x12 = readSlice enc392 16 8)
    (hx30 : leBytes64 rb.x30 = readSlice enc392 24 8)
    (hx16 : leBytes64 rb.x16 = readSlice enc392 32 8)
    (hx7  : leBytes64 rb.x7  = readSlice enc392 40 8)
    (hx13 : leBytes64 rb.x13 = readSlice enc392 48 8)
    (hx15 : leBytes64 rb.x15 = readSlice enc392 56 8)
    (hx1  : leBytes64 rb.x1  = readSlice enc392 64 8)
    (hx0  : leBytes64 rb.x0  = readSlice enc392 72 8)
    (hx3  : leBytes64 rb.x3  = readSlice enc392 80 8)
    (hx6  : [rb.x6.truncate 8] = readSlice enc392 88 1)
    (hx28 : (leBytes64 rb.x28).take 7 = readSlice enc392 89 7)
    (hv3  : leBytes128 rb.simd.v3 = readSlice enc392 96 16)
    (hx21 : [rb.x21.truncate 8] = readSlice enc392 112 1)
    (hs360_hi : readSlice s360 0x20 15 = readSlice enc392 113 15)
    (hx4  : leBytes64 rb.x4  = readSlice enc392 128 8)
    (hbbc0 : [bbc.getD 0 0#8] = readSlice enc392 136 1)
    (hs360_lo : s360.take 23 = readSlice enc392 137 23)
    (hs250_hi : s250.drop 0x20 = readSlice enc392 160 232) :
    leBytes64 rb.x18 ++ sretBytes010_190 rb bbc s250 s360 = enc392 := by
  unfold sretBytes010_190 sretBytes040_190 sretBytes048_190 sretBytes060_190 sretBytes090_190
  rw [hx18, hx9, hx12, hx30, hx16, hx7, hx13, hx15, hx1, hx0, hx3,
    hx6, hx28, hv3, hx21, hs360_hi, hx4, hbbc0, hs360_lo, hs250_hi,
    readSlice_adj_append enc392 88 1 7 (by omega),
    readSlice_adj_append enc392 112 1 15 (by omega),
    readSlice_adj_append enc392 136 1 23 (by omega),
    readSlice_adj_append enc392 136 24 232 (by omega),
    readSlice_adj_append enc392 128 8 256 (by omega),
    readSlice_adj_append enc392 112 16 264 (by omega),
    readSlice_adj_append enc392 96 16 280 (by omega),
    readSlice_adj_append enc392 88 8 296 (by omega),
    readSlice_adj_append enc392 80 8 304 (by omega),
    readSlice_adj_append enc392 72 8 312 (by omega),
    readSlice_adj_append enc392 64 8 320 (by omega),
    readSlice_adj_append enc392 56 8 328 (by omega),
    readSlice_adj_append enc392 48 8 336 (by omega),
    readSlice_adj_append enc392 40 8 344 (by omega),
    readSlice_adj_append enc392 32 8 352 (by omega),
    readSlice_adj_append enc392 24 8 360 (by omega),
    readSlice_adj_append enc392 16 8 368 (by omega),
    readSlice_adj_append enc392 8 8 376 (by omega),
    readSlice_adj_append enc392 0 8 384 (by omega)]
  unfold readSlice
  simp [List.take_of_length_le (Nat.le_of_eq henc)]

/-! ## 2. `SretWritten` Packer for Arm 7 (`States.ct1Sampled`) -/

theorem arm7_pack_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (sretPtr ptrRk ptrMk ptrHdr ptrEs ptrCt1 : BitVec 64)
    (capRk capMk capHdr capEs capCt1 capDec0 : Nat)
    (uc : Ct1Sent (spqrAuthApi F)) (enc : PolyEncoder) (dec : PolyDecoder)
    (core388 encPad4 decMid376 : List (BitVec 8)) (wDecDone : BitVec 64)
    (rb : MachineRegs)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64) (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (pb : V1State)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hcore : core388.length = 388) (hencPad4 : encPad4.length = 4) (hdecMid : decMid376.length = 376)
    (hs250 : s250.length = 0x108) (hs360 : s360.length = 0x30)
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
    (hres : States.from_pb spqrPolyApi (spqrAuthApi F) pb =
      .ok (.ct1Sampled { uc := uc, sending_ct1 := enc, receiving_ek := dec }))
    (hx20 : rb.x20 = polyEncTag64 enc)
    (henc_bytes : leBytes64 rb.x18 ++ sretBytes010_190 rb bbc s250 s360 = core388 ++ encPad4)
    (hx5  : rb.x5  = BitVec.ofNat 64 capRk) (hx11 : rb.x11 = ptrRk)
    (hwf0 : wf0    = BitVec.ofNat 64 uc.auth.rootKey.length)
    (hx24 : rb.x24 = BitVec.ofNat 64 capMk) (hw918 : w918 = ptrMk)
    (hx10 : rb.x10 = BitVec.ofNat 64 uc.auth.macKey.length)
    (hwc0 : wc0    = BitVec.ofNat 64 capHdr) (hx26 : rb.x26 = ptrHdr)
    (hx22 : rb.x22 = BitVec.ofNat 64 uc.hdr.length)
    (hx2  : rb.x2  = BitVec.ofNat 64 capEs) (hx27 : rb.x27 = ptrEs)
    (hx14 : rb.x14 = BitVec.ofNat 64 uc.es.length)
    (hwd8 : wd8    = BitVec.ofNat 64 capCt1) (hx17 : rb.x17 = ptrCt1)
    (hv4  : leBytes128 rb.simd.v4 = leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch)
    (hwa8 : wa8    = BitVec.ofNat 64 capDec0)
    (hb94_0 : [b94.getD 0 0#8] = readSlice decMid376 0 1)
    (hs250_lo : s250.take 23 = readSlice decMid376 1 23)
    (hs100_eq : s100 = readSlice decMid376 24 328)
    (hs770_eq : s770 = readSlice decMid376 352 24 ++
      (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDecDone))
    (hwDone : wDecDone.truncate 8 = if dec.isComplete then 1#8 else 0#8) :
    (SretWritten sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
      (PolyEncCoreHeap m.Block enc core388 ∗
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
        PolyDecCoreHeap m.Block dec capDec0 decMid376)) ⊢
      StatesResultOwn (F := F) m.Block sretPtr .full
        (States.from_pb spqrPolyApi (spqrAuthApi F) pb) := by
  rw [hres]
  dsimp only [StatesResultOwn, StatesOwn, UnchunkedCt1SentOwn, AuthenticatorOwn,
    SretWritten, SretBelow378, SretBelow230, spqrAuthApi] at *
  have hp_enc := pack_polyEncoderTag64_at_000 m.Block sretPtr rb bbc s250 s360 enc core388 encPad4
    hsret hs250 hs360 hcore hencPad4 hx20 henc_bytes
  have hm200 : ptsTo (sretPtr + 0x200#64) .full (leBytes128 rb.simd.v4) =
      (ptsToU64 (sretPtr + 0x200#64) .full (BitVec.ofNat 64 uc.ct1.length) ∗
        ptsToU64 (sretPtr + 0x208#64) .full uc.epoch) := by
    rw [hv4, ptsTo_leBytes64_pair, BitVec.add_assoc]; rfl
  have hm218 : ptsTo (sretPtr + 0x218#64) .full ([b94.getD 0 0#8] ++ s250.take 23) =
      ptsTo (sretPtr + 0x218#64) .full (readSlice decMid376 0 24) := by
    rw [hb94_0, hs250_lo, readSlice_adj_append decMid376 0 1 23 (by omega)]
  have hm378 : ptsTo (sretPtr + 0x378#64) .full s770 =
      (ptsTo (sretPtr + 0x378#64) .full (readSlice decMid376 352 24) ∗
        ptsToU64 (sretPtr + 0x390#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
        ptsToU64 (sretPtr + 0x398#64) .full wDecDone) := by
    have hl24 : (readSlice decMid376 352 24).length = 24 := readSlice_length (by omega)
    rw [hs770_eq, ptsTo_append (by rw [hl24]; simp), hl24, ptsTo_leBytes64_pair]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hm_dec_mid :
      (ptsTo (sretPtr + 0x218#64) .full (readSlice decMid376 0 24) ∗
        ptsTo (sretPtr + 0x230#64) .full s100 ∗
        ptsTo (sretPtr + 0x378#64) .full (readSlice decMid376 352 24)) =
      ptsTo ((sretPtr + 0x210#64) + 8#64) .full decMid376 := by
    have hl24a : (readSlice decMid376 0 24).length = 24 := readSlice_length (by omega)
    have hl328 : (readSlice decMid376 24 328).length = 328 := readSlice_length (by omega)
    have hl24b : (readSlice decMid376 352 24).length = 24 := readSlice_length (by omega)
    rw [hs100_eq]
    have hp230 := ptsTo_append (addr := sretPtr + 0x230#64) (dq := .full)
      (bs1 := readSlice decMid376 24 328) (bs2 := readSlice decMid376 352 24)
      (by rw [hl328, hl24b]; decide)
    rw [hl328, readSlice_adj_append decMid376 24 328 24 (by omega)] at hp230
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hp230
    have hp218 := ptsTo_append (addr := sretPtr + 0x218#64) (dq := .full)
      (bs1 := readSlice decMid376 0 24) (bs2 := readSlice decMid376 24 352)
      (by rw [hl24a, readSlice_length (show 24 + 352 ≤ decMid376.length by omega)]; decide)
    rw [hl24a, readSlice_adj_append decMid376 0 24 352 (by omega)] at hp218
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hp218 ⊢
    rw [← hp230, ← hp218]
    have hfull : readSlice decMid376 0 376 = decMid376 := by
      unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hdecMid)]
    rw [hfull]
  have hp_rk := pack_byteVec_hdr m (sretPtr + 0x190#64) uc.auth.rootKey capRk ptrRk
    (add_ofNat_bound hsret (by decide)) hrk_le hcrk63 hprk_ne hprk_bnd
  have hp_mk := pack_byteVec_hdr m (sretPtr + 0x1a8#64) uc.auth.macKey capMk ptrMk
    (add_ofNat_bound hsret (by decide)) hmk_le hcmk63 hpmk_ne hpmk_bnd
  have hp_hdr := pack_byteVec_hdr m (sretPtr + 0x1c0#64) uc.hdr capHdr ptrHdr
    (add_ofNat_bound hsret (by decide)) hh_le hch63 hph_ne hph_bnd
  have hp_es := pack_byteVec_hdr m (sretPtr + 0x1d8#64) uc.es capEs ptrEs
    (add_ofNat_bound hsret (by decide)) hes_le hces63 hpes_ne hpes_bnd
  have hp_ct1 := pack_byteVec_hdr m (sretPtr + 0x1f0#64) uc.ct1 capCt1 ptrCt1
    (add_ofNat_bound hsret (by decide)) hct1_le hcc63 hpct1_ne hpct1_bnd
  have hp_dec := pack_polyDecoder_u64Done m.Block (sretPtr + 0x210#64) dec capDec0 decMid376
    wa8 (BitVec.ofNat 64 dec.ptsNeeded) wDecDone
    (add_ofNat_bound hsret (by decide)) hdecMid hwa8 rfl hwDone
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hp_rk hp_mk hp_hdr hp_es hp_ct1 hp_dec hm_dec_mid
  sep_rw [Entails.of_eq hm200]; sep_rw [Entails.of_eq hm218]; sep_rw [Entails.of_eq hm378]
  sep_rw [hp_enc]; sep_rw [Entails.of_eq hm_dec_mid]
  rw [hx5, hx11, hwf0, hx24, hw918, hx10, hwc0, hx26, hx22, hx2, hx27, hx14, hwd8, hx17]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sep_rw [hp_rk]; sep_rw [hp_mk]; sep_rw [hp_hdr]; sep_rw [hp_es]; sep_rw [hp_ct1]
  sep_rw [hp_dec]
  have hperm_ok :
      (PolyEncoderTag64Own m.Block sretPtr .full enc ∗
        SpqrByteVecOwn m.Block (sretPtr + 400#64) .full uc.auth.rootKey ∗
        SpqrByteVecOwn m.Block (sretPtr + 424#64) .full uc.auth.macKey ∗
        SpqrByteVecOwn m.Block (sretPtr + 448#64) .full uc.hdr ∗
        SpqrByteVecOwn m.Block (sretPtr + 472#64) .full uc.es ∗
        SpqrByteVecOwn m.Block (sretPtr + 496#64) .full uc.ct1 ∗
        ptsToU64 (sretPtr + 520#64) .full uc.epoch ∗
        PolyDecoderOwn m.Block (sretPtr + 528#64) .full dec) ⊢
      (PolyEncoderTag64Own m.Block sretPtr .full enc ∗
        ((SpqrByteVecOwn m.Block (sretPtr + 400#64) .full uc.auth.rootKey ∗
          SpqrByteVecOwn m.Block (sretPtr + 424#64) .full uc.auth.macKey) ∗
          SpqrByteVecOwn m.Block (sretPtr + 448#64) .full uc.hdr ∗
          SpqrByteVecOwn m.Block (sretPtr + 472#64) .full uc.es ∗
          SpqrByteVecOwn m.Block (sretPtr + 496#64) .full uc.ct1 ∗
          ptsToU64 (sretPtr + 520#64) .full uc.epoch) ∗
        PolyDecoderOwn m.Block (sretPtr + 528#64) .full dec) := by sep_perm
  refine Entails.trans (by sep_perm) (Entails.trans hperm_ok ?_)
  refine pure_sepConj_intro_left hsret (sepConj_mono_right _ (sepConj_mono_left _ ?_))
  refine pure_sepConj_intro_left (add_ofNat_bound hsret (by decide)) ?_
  exact sepConj_mono_left _ (pure_sepConj_intro_left (add_ofNat_bound hsret (by decide)) Entails.rfl)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm7c
