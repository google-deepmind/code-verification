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
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbOk -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbBase
import LibsignalBinary.Proofs.Spqr.StatesFromPbPack

/-!
# SPQR v1.6.0 `States::from_pb` Arm 9 `SretWritten` Packer (`StatesFromPbArm9c`)

Pure byte-slice helpers and `arm9_pack_ok` (`States.ct1Acknowledged`) for jump-table Arm `9` in
`LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm9c

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Entails MachineRegs
  emp ptsTo ptsToU64 ptsToUninit
  sepConj_assoc emp_sepConj sepConj_mono_left sepConj_mono_right
  sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append
)
open Carbon.Pure (readSlice writeSlice readSlice_length)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  PolyDecoder V1State States spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn AuthenticatorOwn PolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedCt1SentOwn StatesOwn StatesResultOwn
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  add_ofNat_bound leBytes64_length ptsTo_leBytes64_pair pack_byteVec_hdr
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (PolyDecCoreHeap)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (
  SretWritten SretBelow378 SretBelow230 readSlice_adj_append
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (
  sretBytes090_190 merge_sret_090_190 pack_tail_218 pack_polyDecoder_u64Done
)

/-! ## 1. Pure BitVec & `writeSlice` Reduction Lemmas -/

theorem truncate8_eq_extractLsb0 (w : BitVec 64) : w.truncate 8 = w.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

theorem lsr8_reconstruct_u64 (w : BitVec 64) :
    [w.truncate 8] ++ (leBytes64 (w >>> 8)).take 7 = leBytes64 w := by
  have hk : ∀ k : Nat, (w >>> 8).extractLsb' k 8 = w.extractLsb' (8 + k) 8 := fun k => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]; congr 1; omega
  unfold leBytes64
  simp only [List.take, truncate8_eq_extractLsb0, hk, Nat.reduceAdd, List.singleton_append]

theorem byte0_append_drop1_u64 (w : BitVec 64) :
    [w.truncate 8] ++ (leBytes64 w).drop 1 = leBytes64 w := by
  unfold leBytes64
  simp only [List.drop, truncate8_eq_extractLsb0, List.singleton_append]

theorem v3_fmov_ins_leBytes128 (lo hi : BitVec 64) {v : BitVec 128}
    (hv : v = ((lo.zeroExtend 128) &&& ~~~(((1#128 <<< 64) - 1#128) <<< 64)) |||
      ((((hi.zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)) <<< 64))) :
    leBytes128 v = leBytes64 lo ++ leBytes64 hi := by
  subst hv
  have hall : ∀ k : Fin 64, (18446744073709551615#128 : BitVec 128)[k.val]'(by omega) = true := by decide
  have hlo : (((lo.zeroExtend 128) &&& ~~~(((1#128 <<< 64) - 1#128) <<< 64)) |||
      ((((hi.zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)) <<< 64))).extractLsb' 0 64 = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
    have hi1 : (18446744073709551615#128 : BitVec 128)[i]'(by omega) = true := hall ⟨i, hi_lt⟩
    simp [hi_lt, hi1, show i < 128 by omega]
  have hhi : (((lo.zeroExtend 128) &&& ~~~(((1#128 <<< 64) - 1#128) <<< 64)) |||
      ((((hi.zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)) <<< 64))).extractLsb' 64 64 = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
    have hi1 : (18446744073709551615#128 : BitVec 128)[i]'(by omega) = true := hall ⟨i, hi_lt⟩
    simp [hi_lt, hi1, show 64 ≤ 64 + i by omega, show 64 + i < 128 by omega,
      show ¬(64 + i < 64) by omega]
  unfold leBytes128; rw [hlo, hhi]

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

theorem bbc_byte0_eq (mid376 : List (BitVec 8)) (b : BitVec 8) (b_pts : BitVec 64)
    (hmid : mid376.length = 376)
    (hb : b = (readSlice (mid376 ++ leBytes64 b_pts) 0 1).getD 0 0#8) :
    (leBytes32 ((b.zeroExtend 64).truncate 32)).getD 0 0#8 = mid376.getD 0 0#8 := by
  have h0 : (leBytes32 ((b.zeroExtend 64).truncate 32)).getD 0 0#8 = b := by
    change ((b.zeroExtend 64).truncate 32).extractLsb' 0 8 = b
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show i < 32 by omega]
  rw [h0, hb]
  rcases mid376 with _ | ⟨m0, ms⟩
  · simp at hmid
  · rfl

/-! ## 2. `SretWritten` Packer for Arm 9 (`States.ct1Acknowledged`) -/

theorem arm9_pack_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (sretPtr ptrRk ptrMk ptrHdr ptrEs ptrCt1 : BitVec 64)
    (capRk capMk capHdr capEs capCt1 cap0 : Nat)
    (uc : Ct1Sent (spqrAuthApi F)) (dec : PolyDecoder) (mid376 : List (BitVec 8)) (rb : MachineRegs)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64) (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64) (pb : V1State)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hmid : mid376.length = 376)
    (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108)
    (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28)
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
      .ok (.ct1Acknowledged { uc := uc, receiving_ek := dec }))
    (hx20 : rb.x20 = 11#64) (hx18 : rb.x18 = BitVec.ofNat 64 capRk) (hx9 : rb.x9 = ptrRk)
    (hx12 : rb.x12 = BitVec.ofNat 64 uc.auth.rootKey.length)
    (hx30 : rb.x30 = BitVec.ofNat 64 capMk) (hx16 : rb.x16 = ptrMk)
    (hx7 : rb.x7 = BitVec.ofNat 64 uc.auth.macKey.length)
    (hx13 : rb.x13 = BitVec.ofNat 64 capHdr) (hx15 : rb.x15 = ptrHdr)
    (hx1 : rb.x1 = BitVec.ofNat 64 uc.hdr.length) (hx0 : rb.x0 = BitVec.ofNat 64 capEs)
    (hx3 : rb.x3 = ptrEs) (hx6 : rb.x6 = BitVec.ofNat 64 uc.es.length) (hx28 : rb.x28 = rb.x6 >>> 8)
    (hv3 : leBytes128 rb.simd.v3 = leBytes64 (BitVec.ofNat 64 capCt1) ++ leBytes64 ptrCt1)
    (hx21 : rb.x21.truncate 8 = (BitVec.ofNat 64 uc.ct1.length).truncate 8)
    (hs360_hi : readSlice s360 0x20 15 = (leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ leBytes64 uc.epoch)
    (hx4 : rb.x4 = BitVec.ofNat 64 cap0) (hbbc0 : bbc.getD 0 0#8 = mid376.getD 0 0#8)
    (hs360_lo : s360.take 23 = readSlice mid376 1 23) (hs250_hi : s250.drop 0x20 = readSlice mid376 24 232)
    (hx5 : leBytes64 rb.x5 = readSlice mid376 256 8) (hx11 : leBytes64 rb.x11 = readSlice mid376 264 8)
    (hwf0 : leBytes64 wf0 = readSlice mid376 272 8) (hx24 : leBytes64 rb.x24 = readSlice mid376 280 8)
    (hw918 : leBytes64 w918 = readSlice mid376 288 8) (hx10 : leBytes64 rb.x10 = readSlice mid376 296 8)
    (hwc0 : leBytes64 wc0 = readSlice mid376 304 8) (hx26 : leBytes64 rb.x26 = readSlice mid376 312 8)
    (hx22 : leBytes64 rb.x22 = readSlice mid376 320 8) (hx2 : leBytes64 rb.x2 = readSlice mid376 328 8)
    (hx27 : leBytes64 rb.x27 = readSlice mid376 336 8) (hx14 : leBytes64 rb.x14 = readSlice mid376 344 8)
    (hwd8 : leBytes64 wd8 = readSlice mid376 352 8) (hx17 : leBytes64 rb.x17 = readSlice mid376 360 8)
    (hv4 : leBytes128 rb.simd.v4 = readSlice mid376 368 8 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded))
    (hwa8 : wa8.truncate 8 = if dec.isComplete then 1#8 else 0#8) :
    (SretWritten sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
      ((if capRk = 0 then emp else ptsTo ptrRk .full uc.auth.rootKey ∗
          ptsToUninit (ptrRk + BitVec.ofNat 64 uc.auth.rootKey.length) (capRk - uc.auth.rootKey.length) ∗ m.Block ptrRk capRk) ∗
        (if capMk = 0 then emp else ptsTo ptrMk .full uc.auth.macKey ∗
          ptsToUninit (ptrMk + BitVec.ofNat 64 uc.auth.macKey.length) (capMk - uc.auth.macKey.length) ∗ m.Block ptrMk capMk) ∗
        (if capHdr = 0 then emp else ptsTo ptrHdr .full uc.hdr ∗
          ptsToUninit (ptrHdr + BitVec.ofNat 64 uc.hdr.length) (capHdr - uc.hdr.length) ∗ m.Block ptrHdr capHdr) ∗
        (if capEs = 0 then emp else ptsTo ptrEs .full uc.es ∗
          ptsToUninit (ptrEs + BitVec.ofNat 64 uc.es.length) (capEs - uc.es.length) ∗ m.Block ptrEs capEs) ∗
        (if capCt1 = 0 then emp else ptsTo ptrCt1 .full uc.ct1 ∗
          ptsToUninit (ptrCt1 + BitVec.ofNat 64 uc.ct1.length) (capCt1 - uc.ct1.length) ∗ m.Block ptrCt1 capCt1) ∗
        PolyDecCoreHeap m.Block dec cap0 mid376)) ⊢
      StatesResultOwn (F := F) m.Block sretPtr .full
        (States.from_pb spqrPolyApi (spqrAuthApi F) pb) := by
  rw [hres]
  dsimp only [StatesResultOwn, StatesOwn, UnchunkedCt1SentOwn, AuthenticatorOwn, spqrAuthApi] at *
  have htail := pack_tail_218 sretPtr b94 s100 s250 s770 hs100 (by omega) hs770
  have hes_len : [rb.x6.truncate 8] ++ (leBytes64 rb.x28).take 7 =
      leBytes64 (BitVec.ofNat 64 uc.es.length) := by rw [hx28, hx6, lsr8_reconstruct_u64]
  have hct1_ep : [rb.x21.truncate 8] ++ readSlice s360 0x20 15 =
      leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch := by
    rw [hx21, hs360_hi, ← List.append_assoc, byte0_append_drop1_u64]
  have hmid0 : [bbc.getD 0 0#8] = readSlice mid376 0 1 := by
    rw [hbbc0]
    rcases mid376 with _ | ⟨x0, xs⟩
    · simp at hmid
    · rfl
  have hs090_eq : sretBytes090_190 bbc s250 s360 = readSlice mid376 0 256 := by
    unfold sretBytes090_190
    rw [hmid0, hs360_lo, hs250_hi, readSlice_adj_append mid376 0 1 23 (by omega),
      readSlice_adj_append mid376 0 24 232 (by omega)]
  have hm090 := merge_sret_090_190 sretPtr bbc s250 s360 hs250 hs360
  rw [hs090_eq] at hm090
  dsimp only [SretWritten, SretBelow378, SretBelow230]
  sep_rw [htail]; sep_rw [Entails.of_eq hm090]
  have hm60 : ptsTo (sretPtr + 0x60#64) .full ([rb.x6.truncate 8] ++ (leBytes64 rb.x28).take 7) =
      ptsToU64 (sretPtr + 0x60#64) .full (BitVec.ofNat 64 uc.es.length) := by rw [hes_len]; rfl
  have hm68 : ptsTo (sretPtr + 0x68#64) .full (leBytes128 rb.simd.v3) =
      (ptsToU64 (sretPtr + 0x68#64) .full (BitVec.ofNat 64 capCt1) ∗
        ptsToU64 (sretPtr + 0x70#64) .full ptrCt1) := by
    rw [hv3, ptsTo_leBytes64_pair, BitVec.add_assoc]; rfl
  have hm78 : ptsTo (sretPtr + 0x78#64) .full ([rb.x21.truncate 8] ++ readSlice s360 0x20 15) =
      (ptsToU64 (sretPtr + 0x78#64) .full (BitVec.ofNat 64 uc.ct1.length) ∗
        ptsToU64 (sretPtr + 0x80#64) .full uc.epoch) := by
    rw [hct1_ep, ptsTo_leBytes64_pair, BitVec.add_assoc]; rfl
  have hm200 : ptsTo (sretPtr + 0x200#64) .full (leBytes128 rb.simd.v4) =
      (ptsTo (sretPtr + 0x200#64) .full (readSlice mid376 368 8) ∗
        ptsToU64 (sretPtr + 0x208#64) .full (BitVec.ofNat 64 dec.ptsNeeded)) := by
    dsimp only [ptsToU64]
    rw [hv4, ptsTo_append (addr := sretPtr + 0x200#64)
        (bs1 := readSlice mid376 368 8) (bs2 := leBytes64 (BitVec.ofNat 64 dec.ptsNeeded))
        (by rw [readSlice_length (show 368 + 8 ≤ mid376.length by omega), leBytes64_length]; decide),
      readSlice_length (show 368 + 8 ≤ mid376.length by omega), BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq hm60]; sep_rw [Entails.of_eq hm68]
  sep_rw [Entails.of_eq hm78]; sep_rw [Entails.of_eq hm200]
  have hm_mid :
      (ptsTo (sretPtr + 0x90#64) .full (readSlice mid376 0 256) ∗
        ptsToU64 (sretPtr + 0x190#64) .full rb.x5 ∗ ptsToU64 (sretPtr + 0x198#64) .full rb.x11 ∗
        ptsToU64 (sretPtr + 0x1a0#64) .full wf0 ∗ ptsToU64 (sretPtr + 0x1a8#64) .full rb.x24 ∗
        ptsToU64 (sretPtr + 0x1b0#64) .full w918 ∗ ptsToU64 (sretPtr + 0x1b8#64) .full rb.x10 ∗
        ptsToU64 (sretPtr + 0x1c0#64) .full wc0 ∗ ptsToU64 (sretPtr + 0x1c8#64) .full rb.x26 ∗
        ptsToU64 (sretPtr + 0x1d0#64) .full rb.x22 ∗ ptsToU64 (sretPtr + 0x1d8#64) .full rb.x2 ∗
        ptsToU64 (sretPtr + 0x1e0#64) .full rb.x27 ∗ ptsToU64 (sretPtr + 0x1e8#64) .full rb.x14 ∗
        ptsToU64 (sretPtr + 0x1f0#64) .full wd8 ∗ ptsToU64 (sretPtr + 0x1f8#64) .full rb.x17 ∗
        ptsTo (sretPtr + 0x200#64) .full (readSlice mid376 368 8)) =
        ptsTo (sretPtr + 0x90#64) .full mid376 := by
    dsimp only [ptsToU64]
    rw [hx5, hx11, hwf0, hx24, hw918, hx10, hwc0, hx26, hx22, hx2, hx27, hx14, hwd8, hx17]
    have hlen : ∀ o n, o + n ≤ 376 → (readSlice mid376 o n).length = n := fun o n h => readSlice_length (by omega)
    have mstep : ∀ (o1 o2 a1 a2 n1 n2 : Nat) (_ : o1 + n1 = o2) (_ : a1 + n1 = a2) (_ : a2 + n2 ≤ 376),
        (ptsTo (sretPtr + BitVec.ofNat 64 o1) .full (readSlice mid376 a1 n1) ∗
          ptsTo (sretPtr + BitVec.ofNat 64 o2) .full (readSlice mid376 a2 n2)) =
          ptsTo (sretPtr + BitVec.ofNat 64 o1) .full (readSlice mid376 a1 (n1 + n2)) := by
      intro o1 o2 a1 a2 n2' n2 ho ha hb
      subst ha
      have hp := ptsTo_append (addr := sretPtr + BitVec.ofNat 64 o1) (dq := .full)
        (bs1 := readSlice mid376 a1 n2') (bs2 := readSlice mid376 (a1 + n2') n2)
        (by rw [hlen a1 n2' (by omega), hlen (a1 + n2') n2 (by omega)]; omega)
      rw [hlen a1 n2' (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, ho,
        readSlice_adj_append mid376 a1 n2' n2 (by omega)] at hp
      exact hp.symm
    rw [mstep 0x1f8 0x200 360 368 8 8 rfl rfl (by decide),
      mstep 0x1f0 0x1f8 352 360 8 16 rfl rfl (by decide),
      mstep 0x1e8 0x1f0 344 352 8 24 rfl rfl (by decide),
      mstep 0x1e0 0x1e8 336 344 8 32 rfl rfl (by decide),
      mstep 0x1d8 0x1e0 328 336 8 40 rfl rfl (by decide),
      mstep 0x1d0 0x1d8 320 328 8 48 rfl rfl (by decide),
      mstep 0x1c8 0x1d0 312 320 8 56 rfl rfl (by decide),
      mstep 0x1c0 0x1c8 304 312 8 64 rfl rfl (by decide),
      mstep 0x1b8 0x1c0 296 304 8 72 rfl rfl (by decide),
      mstep 0x1b0 0x1b8 288 296 8 80 rfl rfl (by decide),
      mstep 0x1a8 0x1b0 280 288 8 88 rfl rfl (by decide),
      mstep 0x1a0 0x1a8 272 280 8 96 rfl rfl (by decide),
      mstep 0x198 0x1a0 264 272 8 104 rfl rfl (by decide),
      mstep 0x190 0x198 256 264 8 112 rfl rfl (by decide),
      mstep 0x90 0x190 0 256 256 120 rfl rfl (by decide)]
    have hfull : readSlice mid376 0 376 = mid376 := by
      unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hmid)]
    rw [hfull]
  have hp_rk := pack_byteVec_hdr m (sretPtr + 8#64) uc.auth.rootKey capRk ptrRk
    (add_ofNat_bound hsret (by decide)) hrk_le hcrk63 hprk_ne hprk_bnd
  have hp_mk := pack_byteVec_hdr m (sretPtr + 0x20#64) uc.auth.macKey capMk ptrMk
    (add_ofNat_bound hsret (by decide)) hmk_le hcmk63 hpmk_ne hpmk_bnd
  have hp_hdr := pack_byteVec_hdr m (sretPtr + 0x38#64) uc.hdr capHdr ptrHdr
    (add_ofNat_bound hsret (by decide)) hh_le hch63 hph_ne hph_bnd
  have hp_es := pack_byteVec_hdr m (sretPtr + 0x50#64) uc.es capEs ptrEs
    (add_ofNat_bound hsret (by decide)) hes_le hces63 hpes_ne hpes_bnd
  have hp_ct1 := pack_byteVec_hdr m (sretPtr + 0x68#64) uc.ct1 capCt1 ptrCt1
    (add_ofNat_bound hsret (by decide)) hct1_le hcc63 hpct1_ne hpct1_bnd
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hp_rk hp_mk hp_hdr hp_es hp_ct1
  have hp_dec := pack_polyDecoder_u64Done m.Block (sretPtr + 0x88#64) dec cap0 mid376
    rb.x4 (BitVec.ofNat 64 dec.ptsNeeded) wa8
    (add_ofNat_bound hsret (by decide)) hmid hx4 rfl hwa8
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hp_dec
  simp only [hx20, hx18, hx9, hx12, hx30, hx16, hx7, hx13, hx15, hx1, hx0, hx3,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd,
    sepExists_sepConj_left, sepExists_sepConj_right]
  apply sepExists_mono; intro tail
  sep_rw [Entails.of_eq hm_mid]
  sep_rw [hp_rk]; sep_rw [hp_mk]; sep_rw [hp_hdr]; sep_rw [hp_es]; sep_rw [hp_ct1]
  sep_rw [hp_dec]
  refine Entails.trans (show _ ⊢ ⌜tail.length = 392⌝ ∗
    (ptsToU64 sretPtr .full 11#64 ∗
      ((SpqrByteVecOwn m.Block (sretPtr + 8#64) .full uc.auth.rootKey ∗
        SpqrByteVecOwn m.Block (sretPtr + 32#64) .full uc.auth.macKey) ∗
        SpqrByteVecOwn m.Block (sretPtr + 56#64) .full uc.hdr ∗
        SpqrByteVecOwn m.Block (sretPtr + 80#64) .full uc.es ∗
        SpqrByteVecOwn m.Block (sretPtr + 104#64) .full uc.ct1 ∗
        ptsToU64 (sretPtr + 128#64) .full uc.epoch) ∗
      PolyDecoderOwn m.Block (sretPtr + 136#64) .full dec ∗
      ptsTo (sretPtr + 536#64) .full tail) by sep_perm) ?_
  apply pure_sepConj_elim_left; intro htl
  refine pure_sepConj_intro_left ⟨hsret, htl⟩ (sepConj_mono_right _ (sepConj_mono_left _ ?_))
  refine pure_sepConj_intro_left (add_ofNat_bound hsret (by decide)) ?_
  exact sepConj_mono_left _ (pure_sepConj_intro_left (add_ofNat_bound hsret (by decide)) Entails.rfl)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm9c
