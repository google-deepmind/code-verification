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
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm7a
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm7c
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm7e
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm7f
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 7 Post-`PolyDecoder` Continuation (`StatesFromPbArm7d`)

Proves `arm7_ok_1cd8` (`0x1cd8..0x1e6c -> 0x1e70` on `Ok` and `0x1cd8 -> 0x2b14` on `Err`) for
jump-table Arm `7` (`ct1Sampled`) in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm7d

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_intro_left
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
)
open Carbon.Pure (readSlice writeSlice readSlice_length)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  PolyEncoder PolyDecoder PolynomialError V1State States spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn PolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedCt1SentOwn PolyDecoderFromPbOutOwn polyErrTagByte
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  statesFromPbAtom SpqrStatesFromPbPlacement SpqrStatesFromPbDeps
  add_ofNat_bound ofNat64_ne_nicheMinus1 ptsTo_leBytes64_pair leBytes128_pair64 pack_byteVec_hdr
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (
  reaches_bupd_in reaches_rw_in jump_join forget_u64 cmn_minus1_beq_iff
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (
  polyEncTag64 PolyEncCoreHeap
  repack_polyEncoderTag64 unpack_polyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (
  shiftStatesAt shiftStatesAt_addr flatMap_leBytes32_len statesCodeAtomLoaded_subslice
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (
  ArmEntryBounds materialize_bytes_in
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  statesFromPbPhysNeed statesFromPbSlotsNeed statesSubStackNeed
  CsStatesFrame StatesCalleeSavedSlots StatesPostGoal
  csStatesFrame_step csStatesFrame_call
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm7a (
  bupd_uninit_pts bupd_uninit_pair
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm7c (orr_x28_take7_eq)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm7e (arm7_err_2b14)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm7f (
  with_cur_rb getD0_singleton_of_len1 arm7_merge_250 arm7_merge_360 arm7_ok_tail_1e70
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

attribute [local irreducible] word64OfBytesLE word128OfBytesLE

theorem reaches_pure_in {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {P R : SepProp} (φ : Prop) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ⌜φ⌝ ∗ R)
    (hk : φ → Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  Reaches.mono_pre
    (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb) hperm)) (by sep_perm))
    (Reaches.pure_left hk)

private def arm7PreStageWords : List (BitVec 32) :=
  [0xf943bbe8#32, 0xb100051f#32, 0x540071a0#32, 0xf90057e8#32, 0x911dc3e8#32,
   0x395de3e9#32, 0x3cc09100#32, 0xf943c7e8#32, 0x910943f9#32, 0x910e43e0#32,
   0x910082c1#32, 0x52802e02#32, 0xb90097e9#32, 0x3d8097e0#32, 0xf800f328#32]

private def arm7PreStageAtom : CodeAtom :=
  { id := { unit := "_spqr_arm7Pre", idx := 0 }, align := 4,
    bytes := arm7PreStageWords.flatMap leBytes32, relocs := [] }

set_option maxRecDepth 65536 in
private theorem codeAtomLoaded_arm7PreStage {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded arm7PreStageAtom (shiftStatesAt pl 0x1cd8#64) :=
  statesCodeAtomLoaded_subslice (off := 0x1cd8) (nw := 15) (by omega) rfl rfl
    (flatMap_leBytes32_len arm7PreStageWords) (by decide) (by omega) (by decide)

private def arm7MidStageWords : List (BitVec 32) :=
  [0xf94293e8#32, 0xf94297e9#32, 0x910d83f7#32, 0x3dc15fe0#32, 0xf942abeb#32, 0x910403e0#32, 0xf81f83a8#32,
   0xf9429be8#32, 0x910e43e1#32, 0x3d8007e0#32, 0x3cc912a0#32, 0x52802902#32, 0xf90063e8#32, 0xf942a7e8#32,
   0xf942c7ea#32, 0x3d80dbe0#32, 0xf942a3f6#32, 0xf942cbfb#32, 0xf90053e8#32, 0xf942afe8#32, 0xa9062beb#32,
   0xf942cfea#32, 0xf942e7eb#32, 0xf90077e8#32, 0xf942b3e8#32, 0xf9007fea#32, 0xf942d3ea#32, 0xa90d23e9#32,
   0xf942b7e8#32, 0xf94303e9#32, 0xa90723ea#32, 0xf94387ea#32, 0xf84792a8#32, 0xf901abea#32, 0xf942ebea#32,
   0xf901c3e8#32, 0xf94307e8#32, 0xf80272e9#32, 0xf94313e9#32, 0xf90007e8#32, 0x911603e8#32, 0x9102a108#32,
   0xf800f2e9#32, 0xf942d7e9#32, 0x3dc01903#32, 0xa9082fea#32, 0xf942efeb#32, 0xf9005be9#32, 0xf942dbe9#32,
   0x395783ea#32, 0xf9007bfa#32, 0xf9429ffa#32, 0xf90027e9#32, 0xf942dfe9#32, 0xa9052fea#32, 0xad458500#32,
   0xf90073e9#32, 0xf942e3e9#32, 0x3d80b7e3#32, 0xad1907e0#32, 0x3dc03500#32, 0xf9004fe9#32, 0x784652a9#32,
   0x3d80d3e0#32, 0xad438500#32, 0xad1707e0#32, 0x3ccf82a1#32, 0xad448900#32, 0x39579fe8#32, 0x2a084128#32,
   0xb84612a9#32, 0xad180be0#32, 0x3cce82a0#32, 0x3ccd82a2#32, 0xaa08813c#32, 0x395843e8#32, 0xad1587e0#32,
   0x3cca82a0#32, 0x3ccb82a1#32, 0xb900bfe8#32, 0xad1387e0#32, 0x3cc682a0#32, 0x3d800fe0#32, 0x3ccc82a0#32,
   0x3957e3f5#32, 0xad148be0#32]

private def arm7MidStageAtom : CodeAtom :=
  { id := { unit := "_spqr_arm7Mid", idx := 0 }, align := 4,
    bytes := arm7MidStageWords.flatMap leBytes32, relocs := [] }

set_option maxRecDepth 65536 in
private theorem codeAtomLoaded_arm7MidStage {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded arm7MidStageAtom (shiftStatesAt pl 0x1d18#64) :=
  statesCodeAtomLoaded_subslice (off := 0x1d18) (nw := 86) (by omega) rfl rfl
    (flatMap_leBytes32_len arm7MidStageWords) (by decide) (by omega) (by decide)

private theorem merge_u8_pad7 (addr : BitVec 64) (b : BitVec 8) (pad7 : List (BitVec 8))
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
    rw [hle]
    exact (ptsTo_append (addr := addr) (dq := .full) (bs1 := [b]) (bs2 := pad7) (by simp [hp7])).symm
  · have h0 : (leBytes64 (word64OfBytesLE ([b] ++ pad7) 0))[0]? = some b := by rw [hle]; rfl
    have hex : (leBytes64 (word64OfBytesLE ([b] ++ pad7) 0))[0]? =
        some ((word64OfBytesLE ([b] ++ pad7) 0).extractLsb' 0 8) := rfl
    have htr : (word64OfBytesLE ([b] ++ pad7) 0).truncate 8 =
        (word64OfBytesLE ([b] ++ pad7) 0).extractLsb' 0 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    exact htr.trans (Option.some.inj (hex.symm.trans h0))

private theorem arm7_repack_uc_500 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (sp0 ptrRk ptrMk ptrHdr ptrEs ptrCt1 : BitVec 64)
    (capRk capMk capHdr capEs capCt1 : Nat) (uc : Ct1Sent (spqrAuthApi F))
    (hsp0_bnd : sp0.toNat + 0x980 ≤ 2 ^ 64)
    (hrk_le : uc.auth.rootKey.length ≤ capRk) (hcrk63 : capRk < 2 ^ 63)
    (hprk_ne : ptrRk ≠ 0#64) (hprk_bnd : ptrRk.toNat + capRk ≤ 2 ^ 64)
    (hmk_le : uc.auth.macKey.length ≤ capMk) (hcmk63 : capMk < 2 ^ 63)
    (hpmk_ne : ptrMk ≠ 0#64) (hpmk_bnd : ptrMk.toNat + capMk ≤ 2 ^ 64)
    (hh_le : uc.hdr.length ≤ capHdr) (hch63 : capHdr < 2 ^ 63)
    (hph_ne : ptrHdr ≠ 0#64) (hph_bnd : ptrHdr.toNat + capHdr ≤ 2 ^ 64)
    (hes_le : uc.es.length ≤ capEs) (hces63 : capEs < 2 ^ 63)
    (hpes_ne : ptrEs ≠ 0#64) (hpes_bnd : ptrEs.toNat + capEs ≤ 2 ^ 64)
    (hct1_le : uc.ct1.length ≤ capCt1) (hcc63 : capCt1 < 2 ^ 63)
    (hpct1_ne : ptrCt1 ≠ 0#64) (hpct1_bnd : ptrCt1.toNat + capCt1 ≤ 2 ^ 64) :
    (ptsToU64 (sp0 + 0x500#64) .full (BitVec.ofNat 64 capRk) ∗
      ptsToU64 (sp0 + 0x508#64) .full ptrRk ∗
      ptsToU64 (sp0 + 0x510#64) .full (BitVec.ofNat 64 uc.auth.rootKey.length) ∗
      ptsToU64 (sp0 + 0x518#64) .full (BitVec.ofNat 64 capMk) ∗
      ptsToU64 (sp0 + 0x520#64) .full ptrMk ∗
      ptsToU64 (sp0 + 0x528#64) .full (BitVec.ofNat 64 uc.auth.macKey.length) ∗
      ptsToU64 (sp0 + 0x530#64) .full (BitVec.ofNat 64 capHdr) ∗
      ptsToU64 (sp0 + 0x538#64) .full ptrHdr ∗
      ptsToU64 (sp0 + 0x540#64) .full (BitVec.ofNat 64 uc.hdr.length) ∗
      ptsToU64 (sp0 + 0x548#64) .full (BitVec.ofNat 64 capEs) ∗
      ptsToU64 (sp0 + 0x550#64) .full ptrEs ∗
      ptsToU64 (sp0 + 0x558#64) .full (BitVec.ofNat 64 uc.es.length) ∗
      ptsToU64 (sp0 + 0x560#64) .full (BitVec.ofNat 64 capCt1) ∗
      ptsToU64 (sp0 + 0x568#64) .full ptrCt1 ∗
      ptsToU64 (sp0 + 0x570#64) .full (BitVec.ofNat 64 uc.ct1.length) ∗
      ptsToU64 (sp0 + 0x578#64) .full uc.epoch ∗
      (if capRk = 0 then emp else ptsTo ptrRk .full uc.auth.rootKey ∗
        ptsToUninit (ptrRk + BitVec.ofNat 64 uc.auth.rootKey.length) (capRk - uc.auth.rootKey.length) ∗ m.Block ptrRk capRk) ∗
      (if capMk = 0 then emp else ptsTo ptrMk .full uc.auth.macKey ∗
        ptsToUninit (ptrMk + BitVec.ofNat 64 uc.auth.macKey.length) (capMk - uc.auth.macKey.length) ∗ m.Block ptrMk capMk) ∗
      (if capHdr = 0 then emp else ptsTo ptrHdr .full uc.hdr ∗
        ptsToUninit (ptrHdr + BitVec.ofNat 64 uc.hdr.length) (capHdr - uc.hdr.length) ∗ m.Block ptrHdr capHdr) ∗
      (if capEs = 0 then emp else ptsTo ptrEs .full uc.es ∗
        ptsToUninit (ptrEs + BitVec.ofNat 64 uc.es.length) (capEs - uc.es.length) ∗ m.Block ptrEs capEs) ∗
      (if capCt1 = 0 then emp else ptsTo ptrCt1 .full uc.ct1 ∗
        ptsToUninit (ptrCt1 + BitVec.ofNat 64 uc.ct1.length) (capCt1 - uc.ct1.length) ∗ m.Block ptrCt1 capCt1)) ⊢
      UnchunkedCt1SentOwn m.Block (sp0 + 0x500#64) .full uc := by
  unfold UnchunkedCt1SentOwn AuthenticatorOwn
  have hp_rk := pack_byteVec_hdr m (sp0 + 0x500#64) uc.auth.rootKey capRk ptrRk
    (add_ofNat_bound hsp0_bnd (by decide)) hrk_le hcrk63 hprk_ne hprk_bnd
  have hp_mk := pack_byteVec_hdr m (sp0 + 0x518#64) uc.auth.macKey capMk ptrMk
    (add_ofNat_bound hsp0_bnd (by decide)) hmk_le hcmk63 hpmk_ne hpmk_bnd
  have hp_hdr := pack_byteVec_hdr m (sp0 + 0x530#64) uc.hdr capHdr ptrHdr
    (add_ofNat_bound hsp0_bnd (by decide)) hh_le hch63 hph_ne hph_bnd
  have hp_es := pack_byteVec_hdr m (sp0 + 0x548#64) uc.es capEs ptrEs
    (add_ofNat_bound hsp0_bnd (by decide)) hes_le hces63 hpes_ne hpes_bnd
  have hp_ct1 := pack_byteVec_hdr m (sp0 + 0x560#64) uc.ct1 capCt1 ptrCt1
    (add_ofNat_bound hsp0_bnd (by decide)) hct1_le hcc63 hpct1_ne hpct1_bnd
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hp_rk hp_mk hp_hdr hp_es hp_ct1 ⊢
  sep_rw [hp_rk]; sep_rw [hp_mk]; sep_rw [hp_hdr]; sep_rw [hp_es]; sep_rw [hp_ct1]
  refine pure_sepConj_intro_left (add_ofNat_bound hsp0_bnd (by decide)) ?_
  have hperm :
      (SpqrByteVecOwn m.Block (sp0 + 1280#64) .full uc.auth.rootKey ∗
        SpqrByteVecOwn m.Block (sp0 + 1304#64) .full uc.auth.macKey ∗
        SpqrByteVecOwn m.Block (sp0 + 1328#64) .full uc.hdr ∗
        SpqrByteVecOwn m.Block (sp0 + 1352#64) .full uc.es ∗
        SpqrByteVecOwn m.Block (sp0 + 1376#64) .full uc.ct1 ∗
        ptsToU64 (sp0 + 1400#64) .full uc.epoch) ⊢
      ((SpqrByteVecOwn m.Block (sp0 + 1280#64) .full uc.auth.rootKey ∗
        SpqrByteVecOwn m.Block (sp0 + 1304#64) .full uc.auth.macKey) ∗
        SpqrByteVecOwn m.Block (sp0 + 1328#64) .full uc.hdr ∗
        SpqrByteVecOwn m.Block (sp0 + 1352#64) .full uc.es ∗
        SpqrByteVecOwn m.Block (sp0 + 1376#64) .full uc.ct1 ∗
        ptsToU64 (sp0 + 1400#64) .full uc.epoch) := by sep_perm
  refine Entails.trans (by sep_perm) (Entails.trans hperm ?_)
  exact sepConj_mono_left _ (pure_sepConj_intro_left (add_ofNat_bound hsp0_bnd (by decide)) Entails.rfl)

private theorem arm7_reclaim_500_770 (sp0 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w580 : BitVec 64)
    (s570 enc392 : List (BitVec 8)) (hs570 : s570.length = 16) (henc : enc392.length = 392) :
    (ptsToU64 (sp0 + 0x500#64) .full w0 ∗ ptsToU64 (sp0 + 0x508#64) .full w1 ∗
      ptsToU64 (sp0 + 0x510#64) .full w2 ∗ ptsToU64 (sp0 + 0x518#64) .full w3 ∗
      ptsToU64 (sp0 + 0x520#64) .full w4 ∗ ptsToU64 (sp0 + 0x528#64) .full w5 ∗
      ptsToU64 (sp0 + 0x530#64) .full w6 ∗ ptsToU64 (sp0 + 0x538#64) .full w7 ∗
      ptsToU64 (sp0 + 0x540#64) .full w8 ∗ ptsToU64 (sp0 + 0x548#64) .full w9 ∗
      ptsToU64 (sp0 + 0x550#64) .full w10 ∗ ptsToU64 (sp0 + 0x558#64) .full w11 ∗
      ptsToU64 (sp0 + 0x560#64) .full w12 ∗ ptsToU64 (sp0 + 0x568#64) .full w13 ∗
      ptsTo (sp0 + 0x570#64) .full s570 ∗ ptsToU64 (sp0 + 0x580#64) .full w580 ∗
      ptsTo (sp0 + 0x588#64) .full enc392 ∗ ptsToUninit (sp0 + 0x710#64) 0x60) ⊢
      |==> ptsToUninit (sp0 + 0x500#64) 0x270 := by
  have q588 := bupd_uninit_pair (sp0 + 0x588#64) 392 0x60 488 (bupd_uninit_pts _ enc392 392 henc)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
      Carbon.bupd_intro (ptsToUninit (sp0 + 0x710#64) 0x60))
  have q580 := bupd_uninit_pair (sp0 + 0x580#64) 8 488 496 (forget_u64 _ w580)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using q588)
  have q570 := bupd_uninit_pair (sp0 + 0x570#64) 16 496 512 (bupd_uninit_pts _ s570 16 hs570)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using q580)
  have q568 := bupd_uninit_pair (sp0 + 0x568#64) 8 512 520 (forget_u64 _ w13)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using q570)
  have q560 := bupd_uninit_pair (sp0 + 0x560#64) 8 520 528 (forget_u64 _ w12)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using q568)
  have q558 := bupd_uninit_pair (sp0 + 0x558#64) 8 528 536 (forget_u64 _ w11)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using q560)
  have q550 := bupd_uninit_pair (sp0 + 0x550#64) 8 536 544 (forget_u64 _ w10)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using q558)
  have q548 := bupd_uninit_pair (sp0 + 0x548#64) 8 544 552 (forget_u64 _ w9)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using q550)
  have q540 := bupd_uninit_pair (sp0 + 0x540#64) 8 552 560 (forget_u64 _ w8)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using q548)
  have q538 := bupd_uninit_pair (sp0 + 0x538#64) 8 560 568 (forget_u64 _ w7)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using q540)
  have q530 := bupd_uninit_pair (sp0 + 0x530#64) 8 568 576 (forget_u64 _ w6)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using q538)
  have q528 := bupd_uninit_pair (sp0 + 0x528#64) 8 576 584 (forget_u64 _ w5)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using q530)
  have q520 := bupd_uninit_pair (sp0 + 0x520#64) 8 584 592 (forget_u64 _ w4)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using q528)
  have q518 := bupd_uninit_pair (sp0 + 0x518#64) 8 592 600 (forget_u64 _ w3)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using q520)
  have q510 := bupd_uninit_pair (sp0 + 0x510#64) 8 600 608 (forget_u64 _ w2)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using q518)
  have q508 := bupd_uninit_pair (sp0 + 0x508#64) 8 608 616 (forget_u64 _ w1)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using q510)
  exact bupd_uninit_pair (sp0 + 0x500#64) 8 616 0x270 (forget_u64 _ w0)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using q508)

private theorem u_split (sp0 : BitVec 64) (o m n tot : Nat)
    (hm : m + n = tot := by decide) (h64 : tot ≤ 2 ^ 64 := by decide) :
    ptsToUninit (sp0 + BitVec.ofNat 64 o) tot =
      (ptsToUninit (sp0 + BitVec.ofNat 64 o) m ∗
        ptsToUninit (sp0 + BitVec.ofNat 64 (o + m)) n) := by
  subst hm
  rw [ptsToUninit_add h64, BitVec.add_assoc, BitVec.ofNat_add]

private theorem arm7_repair_48_78 (sp0 w48 w50 w58 w60 w68 w70 w78 : BitVec 64) :
    (ptsToU64 (sp0 + 0x48#64) .full w48 ∗
      ptsTo (sp0 + 0x50#64) .full (leBytes64 w50 ++ leBytes64 w58) ∗
      ptsTo (sp0 + 0x60#64) .full (leBytes64 w60 ++ leBytes64 w68) ∗
      ptsTo (sp0 + 0x70#64) .full (leBytes64 w70 ++ leBytes64 w78)) =
    (ptsTo (sp0 + 0x48#64) .full (leBytes64 w48 ++ leBytes64 w50) ∗
      ptsTo (sp0 + 0x58#64) .full (leBytes64 w58 ++ leBytes64 w60) ∗
      ptsTo (sp0 + 0x68#64) .full (leBytes64 w68 ++ leBytes64 w70) ∗
      ptsToU64 (sp0 + 0x78#64) .full w78) := by
  simp only [ptsTo_leBytes64_pair, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  exact Entails.antisymm (by sep_perm) (by sep_perm)

private theorem arm7_repair_c8_d8 (sp0 wc8 wd0 wd8 : BitVec 64) :
    (ptsToU64 (sp0 + 0xc8#64) .full wc8 ∗
      ptsTo (sp0 + 0xd0#64) .full (leBytes64 wd0 ++ leBytes64 wd8)) =
    (ptsTo (sp0 + 0xc8#64) .full (leBytes64 wc8 ++ leBytes64 wd0) ∗
      ptsToU64 (sp0 + 0xd8#64) .full wd8) := by
  simp only [ptsTo_leBytes64_pair, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  exact Entails.antisymm (by sep_perm) (by sep_perm)

private theorem leBytes32_trunc_zext8_getD0 (b : BitVec 8) (w : BitVec 32)
    (hw : w.truncate 8 = b) :
    (leBytes32 w).getD 0 0#8 = b := by
  have hex : (leBytes32 w).getD 0 0#8 = w.extractLsb' 0 8 := rfl
  have htr : w.extractLsb' 0 8 = w.truncate 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  exact hex.trans (htr.trans hw)

set_option maxHeartbeats 2800000 in
/-- `0x1cd8..0x1ecc`: checks `PolyDecoderFromPbOutOwn` (`Err` -> `arm7_err_2b14`;
`Ok` -> `0x1ce4..0x1e6c -> arm7_ok_tail_1e70 -> exec_ok_26d0`). -/
theorem arm7_ok_1cd8 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrRk ptrMk ptrHdr ptrEs ptrCt1 : BitVec 64)
    (capRk capMk capHdr capEs capCt1 : Nat)
    (uc : Ct1Sent (spqrAuthApi F)) (enc : PolyEncoder)
    (core388 encPad4 : List (BitVec 8))
    (decRes : Except PolynomialError PolyDecoder) (pb : V1State) (physAvail slotsAvail pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hcore : core388.length = 388) (hencPad4 : encPad4.length = 4)
    (herr_dec : ∀ e, decRes = .error e →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hok_dec : ∀ dec, decRes = .ok dec →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb =
        .ok (.ct1Sampled { uc := uc, sending_ct1 := enc, receiving_ek := dec }))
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
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = polyEncTag64 enc)
    (hx21 : rb.x21 = (rb0.sp - 0x980#64) + 0x580#64)
    (hx22 : rb.x22 = (rb0.sp - 0x980#64) + 0x770#64)
    (hx23 : rb.x23 = (rb0.sp - 0x980#64) + 0x360#64)
    (hx24 : rb.x24 = BitVec.ofNat 64 capMk)
    (hx26 : rb.x26 = BitVec.ofNat 64 uc.auth.rootKey.length)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1cd8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x28 ∗
        ptsToU64 (sp0 + 0x28#64) .full (BitVec.ofNat 64 capRk) ∗
        ptsToUninit (sp0 + 0x30#64) 0x98 ∗
        ptsToU64 (sp0 + 0xc8#64) .full ptrRk ∗
        ptsToUninit (sp0 + 0xd0#64) 0x430 ∗
        ptsToU64 (sp0 + 0x500#64) .full (BitVec.ofNat 64 capRk) ∗
        ptsToU64 (sp0 + 0x508#64) .full ptrRk ∗
        ptsToU64 (sp0 + 0x510#64) .full (BitVec.ofNat 64 uc.auth.rootKey.length) ∗
        ptsToU64 (sp0 + 0x518#64) .full (BitVec.ofNat 64 capMk) ∗
        ptsToU64 (sp0 + 0x520#64) .full ptrMk ∗
        ptsToU64 (sp0 + 0x528#64) .full (BitVec.ofNat 64 uc.auth.macKey.length) ∗
        ptsToU64 (sp0 + 0x530#64) .full (BitVec.ofNat 64 capHdr) ∗
        ptsToU64 (sp0 + 0x538#64) .full ptrHdr ∗
        ptsToU64 (sp0 + 0x540#64) .full (BitVec.ofNat 64 uc.hdr.length) ∗
        ptsToU64 (sp0 + 0x548#64) .full (BitVec.ofNat 64 capEs) ∗
        ptsToU64 (sp0 + 0x550#64) .full ptrEs ∗
        ptsToU64 (sp0 + 0x558#64) .full (BitVec.ofNat 64 uc.es.length) ∗
        ptsToU64 (sp0 + 0x560#64) .full (BitVec.ofNat 64 capCt1) ∗
        ptsToU64 (sp0 + 0x568#64) .full ptrCt1 ∗
        ptsToU64 (sp0 + 0x570#64) .full (BitVec.ofNat 64 uc.ct1.length) ∗
        ptsToU64 (sp0 + 0x578#64) .full uc.epoch ∗
        ptsToU64 (sp0 + 0x580#64) .full (polyEncTag64 enc) ∗
        ptsTo (sp0 + 0x588#64) .full core388 ∗
        ptsTo (sp0 + 0x70c#64) .full encPad4 ∗
        ptsToUninit (sp0 + 0x710#64) 0x60 ∗
        PolyDecoderFromPbOutOwn m.Block (sp0 + 0x770#64) decRes ∗
        ptsToUninit (sp0 + 0x900#64) 0x10 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗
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
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only []
  have _hsp0_16 := hb.sp0_align16
  have hsp0_bnd := hb.sp0_bound
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x19 := sretPtr, x20 := polyEncTag64 enc,
        x21 := (rb0.sp - 0x980#64) + 0x580#64, x22 := (rb0.sp - 0x980#64) + 0x770#64,
        x23 := (rb0.sp - 0x980#64) + 0x360#64, x24 := BitVec.ofNat 64 capMk,
        x26 := BitVec.ofNat 64 uc.auth.rootKey.length,
        x29 := (rb0.sp - 0x980#64) + 0x920#64 } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx22 hx23 hx24 hx26 hx29 ⊢
    subst hsp hx19 hx20 hx24 hx26; rw [hx21, hx22, hx23, hx29]
  conv in regsOwn _ => rw [hrb]
  rcases decRes with polyErr | dec
  · dsimp only [PolyDecoderFromPbOutOwn]
    refine Reaches.mono_pre
      (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x190 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun _ => ?_)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    have hpre : ctx ⊢ CodeAtomLoaded arm7PreStageAtom (shiftStatesAt pl 0x1cd8#64) :=
      hcode.trans codeAtomLoaded_arm7PreStage
    have hcode_ebox : True ∧ (ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) := ⟨trivial, hcode⟩
    clear hcode
    rw [← shiftStatesAt_addr pl (id := arm7PreStageAtom.id) 0x1cd8#64 0x0000#64 0x1cd8#64]
    sym_steps to 0x0008
    sym_branch _hbr
    clear hpre
    have hcode := hcode_ebox.2
    rw [shiftStatesAt_addr pl (id := arm7PreStageAtom.id) 0x1cd8#64 0x0e3c#64 0x2b14#64]
    have hst500 : (ptsToUninit (rb0.sp - 0x980#64) 0x28 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0x28#64) .full (BitVec.ofNat 64 capRk) ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x30#64) 0x98 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0xc8#64) .full ptrRk ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0xd0#64) 0x430) ⊢
        |==> ptsToUninit (rb0.sp - 0x980#64) 0x500 := by
      have pc8 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0xc8#64) 8 0x430 0x438 (forget_u64 _ ptrRk)
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
          Carbon.bupd_intro (ptsToUninit ((rb0.sp - 0x980#64) + 0xd0#64) 0x430))
      have p30 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x30#64) 0x98 0x438 0x4d0 (Carbon.bupd_intro _)
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using pc8)
      have p28 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x28#64) 8 0x4d0 0x4d8
        (forget_u64 _ (BitVec.ofNat 64 capRk))
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p30)
      exact bupd_uninit_pair (rb0.sp - 0x980#64) 0x28 0x4d8 0x500 (Carbon.bupd_intro _) p28
    have hst710 : (ptsToUninit ((rb0.sp - 0x980#64) + 0x710#64) 0x60 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 1904#64) .full vecNoneNicheWord ∗
        ptsToU8 ((rb0.sp - 0x980#64) + 1912#64) .full (polyErrTagByte polyErr) ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 1913#64) 391 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 2304#64) 16) ⊢
        |==> ptsToUninit ((rb0.sp - 0x980#64) + 0x710#64) 0x200 := by
      dsimp only [ptsToU8]
      have q779 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 1913#64) 391 16 407 (Carbon.bupd_intro _)
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
          Carbon.bupd_intro (ptsToUninit ((rb0.sp - 0x980#64) + 2304#64) 16))
      have q778 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 1912#64) 1 407 408
        (ptsTo_uninit_of_full _ [polyErrTagByte polyErr])
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using q779)
      have q770 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 1904#64) 8 408 416
        (forget_u64 _ vecNoneNicheWord)
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using q778)
      exact bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x710#64) 0x60 416 0x200 (Carbon.bupd_intro _)
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using q770)
    have hrep_uc := arm7_repack_uc_500 m (rb0.sp - 0x980#64) ptrRk ptrMk ptrHdr ptrEs ptrCt1
      capRk capMk capHdr capEs capCt1 uc hsp0_bnd
      hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
      hh_le hch63 hph_ne hph_bnd hes_le hces63 hpes_ne hpes_bnd
      hct1_le hcc63 hpct1_ne hpct1_bnd
    have hrep_enc := repack_polyEncoderTag64 m.Block ((rb0.sp - 0x980#64) + 0x580#64) enc core388 encPad4
      (add_ofNat_bound hsp0_bnd (by decide)) hcore hencPad4
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrep_uc hrep_enc hst500 hst710
    refine reaches_bupd_in hst500 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in hst710 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in hrep_uc (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in hrep_enc (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    have hsn_pe : deps.dropPolyEncSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
    have hsn_ct : deps.dropCt1SentSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
    exact jump_join
      (arm7_err_2b14 deps rb0 _ pbPtr sretPtr uc enc pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps) pa sa
        hpl hcode hb.hsp0 hb.hsp980 hb.hsret_bnd hsn_pe hsn_ct (herr_dec polyErr rfl)
        (csStatesFrame_step hcsF _) rfl rfl hpa hsa)
      (by sep_perm)
  · dsimp only [PolyDecoderFromPbOutOwn]
    refine reaches_rw_in
      (unpack_polyDecoderOwn m.Block ((rb0.sp - 0x980#64) + 0x770#64) dec)
      (by sep_frame; exact Entails.rfl) ?_
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun capDec0 =>
      Reaches.exists_left fun decMid376 =>
      Reaches.exists_left fun decPad7 => ?_
    refine reaches_pure_in
      (((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x190 ≤ 2 ^ 64 ∧
        capDec0 < 2 ^ 63 ∧ decMid376.length = 376 ∧ decPad7.length = 7)
      (by sep_frame; exact Entails.rfl)
      fun ⟨_, hcDec0_63, hdecMid, hdecPad7⟩ => ?_
    have ⟨hm_done, hdone_tr⟩ := merge_u8_pad7 ((rb0.sp - 0x980#64) + 0x8f8#64)
      (if dec.isComplete then 1#8 else 0#8) decPad7 hdecPad7
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm_done ⊢
    set wDecDone := word64OfBytesLE ([if dec.isComplete then 1#8 else 0#8] ++ decPad7) 0
    obtain ⟨enc392, henc392_def⟩ : ∃ l, l = core388 ++ encPad4 := ⟨_, rfl⟩
    have henc392 : enc392.length = 392 := by rw [henc392_def]; simp [hcore, hencPad4]
    obtain ⟨dec392, hdec392_def⟩ :
        ∃ l, l = decMid376 ++ (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDecDone) := ⟨_, rfl⟩
    have hdec392 : dec392.length = 392 := by rw [hdec392_def]; simp [hdecMid]
    have hm_enc : (ptsTo ((rb0.sp - 0x980#64) + 1416#64) .full core388 ∗
        ptsTo ((rb0.sp - 0x980#64) + 1804#64) .full encPad4) =
        ptsTo ((rb0.sp - 0x980#64) + 1416#64) .full enc392 := by
      rw [henc392_def]
      have hp := ptsTo_append (addr := (rb0.sp - 0x980#64) + 1416#64) (dq := .full)
        (bs1 := core388) (bs2 := encPad4) (by rw [hcore, hencPad4]; decide)
      rw [hcore] at hp; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hp
      exact hp.symm
    have hm_dec : (ptsTo ((rb0.sp - 0x980#64) + 1912#64) .full decMid376 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 2288#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 2296#64) .full wDecDone) =
        ptsTo ((rb0.sp - 0x980#64) + 1912#64) .full dec392 := by
      rw [hdec392_def]
      have hp1 := (ptsTo_leBytes64_pair ((rb0.sp - 0x980#64) + 2288#64) .full
        (BitVec.ofNat 64 dec.ptsNeeded) wDecDone).symm
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hp1
      have hp0 := ptsTo_append (addr := (rb0.sp - 0x980#64) + 1912#64) (dq := .full)
        (bs1 := decMid376) (bs2 := leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDecDone)
        (by rw [hdecMid]; simp)
      rw [hdecMid] at hp0; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hp0
      rw [hp1, ← hp0]
    have hm_570 : (ptsToU64 ((rb0.sp - 0x980#64) + 1392#64) .full (BitVec.ofNat 64 uc.ct1.length) ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 1400#64) .full uc.epoch) =
        ptsTo ((rb0.sp - 0x980#64) + 1392#64) .full
          (leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch) := by
      have hp := (ptsTo_leBytes64_pair ((rb0.sp - 0x980#64) + 1392#64) .full
        (BitVec.ofNat 64 uc.ct1.length) uc.epoch).symm
      simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using hp
    refine reaches_rw_in (Entails.of_eq hm_done) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (Entails.of_eq hm_enc) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (Entails.of_eq hm_dec) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (Entails.of_eq hm_570) (by sep_frame; exact Entails.rfl) ?_
    obtain ⟨tailFrame, htailFrame⟩ : ∃ P : SepProp, P =
        (StatesCalleeSavedSlots rb0 (rb0.sp - 2432#64) ∗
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
          ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa) := ⟨_, rfl⟩
    refine reaches_rw_in (Entails.of_eq htailFrame.symm) (by sep_frame; exact Entails.rfl) ?_
    let sp0 := rb0.sp - 2432#64
    rw [ptsToUninit_add (addr := sp0) (m := 8) (n := 32) (by decide),
      u_split sp0 8 8 24 32, u_split sp0 16 16 8 24,
      u_split sp0 48 16 136 152, u_split sp0 64 8 128 136, u_split sp0 72 8 120 128,
      u_split sp0 80 16 104 120, u_split sp0 96 16 88 104, u_split sp0 112 16 72 88,
      u_split sp0 128 16 56 72, u_split sp0 144 4 52 56, u_split sp0 148 4 48 52,
      u_split sp0 152 8 40 48, u_split sp0 160 8 32 40, u_split sp0 168 8 24 32,
      u_split sp0 176 8 16 24, u_split sp0 184 4 12 16, u_split sp0 188 4 8 12,
      u_split sp0 208 16 1056 1072, u_split sp0 224 8 1048 1056, u_split sp0 232 8 1040 1048,
      u_split sp0 240 8 1032 1040, u_split sp0 248 8 1024 1032, u_split sp0 256 328 696 1024,
      u_split sp0 584 8 688 696, u_split sp0 592 23 665 688, u_split sp0 615 9 656 665,
      u_split sp0 624 32 624 656, u_split sp0 656 32 592 624, u_split sp0 688 32 560 592,
      u_split sp0 720 16 544 560, u_split sp0 736 32 512 544, u_split sp0 768 32 480 512,
      u_split sp0 800 32 448 480, u_split sp0 832 16 432 448, u_split sp0 848 8 424 432,
      u_split sp0 856 8 416 424, u_split sp0 864 23 393 416, u_split sp0 887 9 384 393,
      u_split sp0 896 15 369 384, u_split sp0 911 1 368 369]
    dsimp only [sp0]
    simp only [Nat.reduceAdd]
    refine materialize_bytes_in ((rb0.sp - 2432#64) + 592#64) 23 (by sep_frame; exact Entails.rfl) fun b250_0 hb250_0 => ?_
    refine materialize_bytes_in ((rb0.sp - 2432#64) + 615#64) 9 (by sep_frame; exact Entails.rfl) fun b267 hb267 => ?_
    refine materialize_bytes_in ((rb0.sp - 2432#64) + 864#64) 23 (by sep_frame; exact Entails.rfl) fun b360_0 hb360_0 => ?_
    refine materialize_bytes_in ((rb0.sp - 2432#64) + 887#64) 9 (by sep_frame; exact Entails.rfl) fun b377 hb377 => ?_
    refine materialize_bytes_in ((rb0.sp - 2432#64) + 896#64) 15 (by sep_frame; exact Entails.rfl) fun b380_0 hb380_0 => ?_
    refine materialize_bytes_in ((rb0.sp - 2432#64) + 911#64) 1 (by sep_frame; exact Entails.rfl) fun b38f hb38f => ?_
    have hpre : ctx ⊢ CodeAtomLoaded arm7PreStageAtom (shiftStatesAt pl 0x1cd8#64) :=
      hcode.trans codeAtomLoaded_arm7PreStage
    have hcode_pbox : True ∧ (ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) := ⟨trivial, hcode⟩
    clear hcode
    rw [← shiftStatesAt_addr pl (id := arm7PreStageAtom.id) 0x1cd8#64 0x0000#64 0x1cd8#64]
    sym_steps to 0x0008
    sym_branch hbr_ok
    · exact False.elim (ofNat64_ne_nicheMinus1 hcDec0_63 ((cmn_minus1_beq_iff _).mp hbr_ok))
    · sym_steps to 0x0038
      set ws250 := writeSlice b250_0 0 (leBytes128 (word128OfBytesLE (readSlice dec392 1 16) 0))
      have _hws250 : ws250.length = 23 := by
        rw [Carbon.Pure.writeSlice_length (by simp [hb250_0]), hb250_0]
      sym_steps to 0x003c
      clear hpre
      have hcode := hcode_pbox.2
      rw [shiftStatesAt_addr pl (id := arm7PreStageAtom.id) 0x1cd8#64 0x003c#64 0x1d14#64]
      dsimp only [ws250]
      set dec24 := dec392.take 24
      set dec368 := dec392.drop 24
      have hdec24 : dec24.length = 24 := by simp [dec24, List.length_take, hdec392]
      have hdec368 : dec368.length = 0x170 := by simp [dec368, List.length_drop, hdec392]
      have hsplit_dec : ptsTo ((rb0.sp - 2432#64) + 1912#64) .full dec392 =
          (ptsTo ((rb0.sp - 2432#64) + 1912#64) .full dec24 ∗
            ptsTo ((rb0.sp - 2432#64) + 1936#64) .full dec368) := by
        conv_lhs => rw [show dec392 = dec24 ++ dec368 from (List.take_append_drop 24 dec392).symm]
        rw [ptsTo_append (by rw [hdec24, hdec368]; decide), hdec24]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      refine reaches_rw_in (Entails.of_eq hsplit_dec) (by sep_frame; exact Entails.rfl) ?_
      have _hven1d14 := hpl.ven_states_from_pb 0x1d14 (by decide)
      have _h390_bnd : ((rb0.sp - 2432#64) + 912#64).toNat + dec368.length ≤ 2 ^ 64 := by
        rw [hdec368]; exact add_ofNat_bound hsp0_bnd (by decide)
      have _h790_bnd : ((rb0.sp - 2432#64) + 1936#64).toNat + dec368.length ≤ 2 ^ 64 := by
        rw [hdec368]; exact add_ofNat_bound hsp0_bnd (by decide)
      sym_call (deps.memcpy_ok .full dec368)
      have hcs1 := csStatesFrame_call hcsF ‹CalleeSavedPreserved _ _›
      set s100 := dec368.take 328
      set dec40 := dec368.drop 328
      have hs100 : s100.length = 0x148 := by simp [s100, List.length_take, hdec368]
      have hd40 : dec40.length = 40 := by simp [dec40, List.length_drop, hdec368]
      have hsplit_390 : ptsTo ((rb0.sp - 2432#64) + 912#64) .full dec368 =
          (ptsTo ((rb0.sp - 2432#64) + 912#64) .full s100 ∗
            ptsTo ((rb0.sp - 2432#64) + 1240#64) .full dec40) := by
        conv_lhs => rw [show dec368 = s100 ++ dec40 from (List.take_append_drop 328 dec368).symm]
        rw [ptsTo_append (by rw [hs100, hd40]; decide), hs100]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      have hr770 : (ptsToU64 ((rb0.sp - 2432#64) + 1904#64) .full (BitVec.ofNat 64 capDec0) ∗
          ptsTo ((rb0.sp - 2432#64) + 1912#64) .full dec24 ∗
          ptsTo ((rb0.sp - 2432#64) + 1936#64) .full dec368 ∗
          ptsToUninit ((rb0.sp - 2432#64) + 2304#64) 16) ⊢
          |==> ptsToUninit ((rb0.sp - 2432#64) + 1904#64) 0x1a0 := by
        have p790 := bupd_uninit_pair ((rb0.sp - 2432#64) + 1936#64) 0x170 16 384
          (bupd_uninit_pts _ dec368 0x170 hdec368)
          (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
            Carbon.bupd_intro (ptsToUninit ((rb0.sp - 2432#64) + 2304#64) 16))
        have p778 := bupd_uninit_pair ((rb0.sp - 2432#64) + 1912#64) 24 384 408
          (bupd_uninit_pts _ dec24 24 hdec24)
          (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p790)
        exact bupd_uninit_pair ((rb0.sp - 2432#64) + 1904#64) 8 408 0x1a0
          (forget_u64 _ (BitVec.ofNat 64 capDec0))
          (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p778)
      refine reaches_rw_in (Entails.of_eq hsplit_390) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_bupd_in hr770 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      rw [u_split (rb0.sp - 2432#64) 1904 16 400 0x1a0,
        u_split (rb0.sp - 2432#64) 1920 16 384 400,
        u_split (rb0.sp - 2432#64) 1936 8 0x178 384]
      simp only [Nat.reduceAdd]
      have hsub : ctx ⊢ CodeAtomLoaded arm7MidStageAtom (shiftStatesAt pl 0x1d18#64) :=
        hcode.trans codeAtomLoaded_arm7MidStage
      have hcode_box : True ∧ (ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) := ⟨trivial, hcode⟩
      clear hcode
      rw [← shiftStatesAt_addr pl (id := arm7MidStageAtom.id) 0x1d18#64 0x0000#64 0x1d18#64]
      have h920_sub : ((rb0.sp - 2432#64) + 2336#64) - 8#64 = (rb0.sp - 2432#64) + 2328#64 := by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
      sym_steps to 0x0040
      set ws360 := writeSlice b360_0 0 (leBytes128 (word128OfBytesLE (readSlice enc392 137 16) 0))
      have _hws360 : ws360.length = 23 := by
        rw [Carbon.Pure.writeSlice_length (by simp [hb360_0]), hb360_0]
      sym_steps to 0x0090
      set ws380 := writeSlice b380_0 0 (leBytes64 (word64OfBytesLE (readSlice enc392 113 8) 0))
      have _hws380 : ws380.length = 15 := by
        rw [Carbon.Pure.writeSlice_length (by simp [hb380_0]), hb380_0]
      sym_steps to 0x0158
      dsimp only [ws360, ws380]
      rw [shiftStatesAt_addr pl (id := arm7MidStageAtom.id) 0x1d18#64 0x0158#64 0x1e70#64]
      refine with_cur_rb fun rbCur hrbCur => ?_
      refine reaches_rw_in (Entails.of_eq (arm7_merge_250 (rb0.sp - 2432#64) b250_0 b267 dec392 enc392
        hb250_0 hb267 hdec392 henc392)) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_rw_in (Entails.of_eq (arm7_merge_360 (rb0.sp - 2432#64) b360_0 b377 b380_0 b38f enc392
        hb360_0 hb377 hb380_0 hb38f henc392)) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_rw_in (Entails.of_eq (arm7_repair_48_78 (rb0.sp - 2432#64) _ _ _ _ _ _ _))
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_rw_in (Entails.of_eq (arm7_repair_c8_d8 (rb0.sp - 2432#64) _ _ _))
        (by sep_frame; exact Entails.rfl) ?_
      have hm_98 : (ptsToU64 ((rb0.sp - 2432#64) + 152#64) .full (word64OfBytesLE (readSlice enc392 56 8) 0) ∗
          ptsToU64 ((rb0.sp - 2432#64) + 160#64) .full (BitVec.ofNat 64 capEs)) =
          ptsTo ((rb0.sp - 2432#64) + 152#64) .full
            (leBytes64 (word64OfBytesLE (readSlice enc392 56 8) 0) ++ leBytes64 (BitVec.ofNat 64 capEs)) := by
        have hp := (ptsTo_leBytes64_pair ((rb0.sp - 2432#64) + 152#64) .full
          (word64OfBytesLE (readSlice enc392 56 8) 0) (BitVec.ofNat 64 capEs)).symm
        simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using hp
      have hm_e0 : (ptsToU64 ((rb0.sp - 2432#64) + 224#64) .full (word64OfBytesLE (readSlice enc392 48 8) 0) ∗
          ptsToU64 ((rb0.sp - 2432#64) + 232#64) .full (BitVec.ofNat 64 uc.es.length)) =
          ptsTo ((rb0.sp - 2432#64) + 224#64) .full
            (leBytes64 (word64OfBytesLE (readSlice enc392 48 8) 0) ++ leBytes64 (BitVec.ofNat 64 uc.es.length)) := by
        have hp := (ptsTo_leBytes64_pair ((rb0.sp - 2432#64) + 224#64) .full
          (word64OfBytesLE (readSlice enc392 48 8) 0) (BitVec.ofNat 64 uc.es.length)).symm
        simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using hp
      refine reaches_rw_in (Entails.of_eq hm_98) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_rw_in (Entails.of_eq hm_e0) (by sep_frame; exact Entails.rfl) ?_
      have hr500 := arm7_reclaim_500_770 (rb0.sp - 2432#64)
        (BitVec.ofNat 64 capRk) ptrRk (BitVec.ofNat 64 uc.auth.rootKey.length)
        (BitVec.ofNat 64 capMk) ptrMk (BitVec.ofNat 64 uc.auth.macKey.length)
        (BitVec.ofNat 64 capHdr) ptrHdr (BitVec.ofNat 64 uc.hdr.length)
        (BitVec.ofNat 64 capEs) ptrEs (BitVec.ofNat 64 uc.es.length)
        (BitVec.ofNat 64 capCt1) ptrCt1 (polyEncTag64 enc)
        (leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch) enc392
        (by simp) henc392
      refine reaches_bupd_in hr500 (by sep_frame; exact Entails.rfl) ?_
      have hrs_dec : ∀ o n, o + n ≤ 376 → readSlice dec392 o n = readSlice decMid376 o n := fun o n _ => by
        unfold readSlice
        have hd : dec392.drop o = decMid376.drop o ++ (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDecDone) := by
          rw [hdec392_def, List.drop_append_of_le_length (by omega)]
        rw [hd, List.take_append_of_le_length (by simp [hdecMid]; omega)]
      set s250_f := (readSlice dec392 1 23 ++ b267) ++ readSlice enc392 160 232
      set s360_f := readSlice enc392 137 23 ++ b377 ++ readSlice enc392 113 15 ++ b38f
      have hs250_len : s250_f.length = 0x108 := by
        simp [s250_f, readSlice_length (show 1 + 23 ≤ dec392.length by omega), hb267,
          readSlice_length (show 160 + 232 ≤ enc392.length by omega)]
      have hs360_len : s360_f.length = 0x30 := by
        simp [s360_f, readSlice_length (show 137 + 23 ≤ enc392.length by omega), hb377,
          readSlice_length (show 113 + 15 ≤ enc392.length by omega), hb38f]
      have hs100_eq : s100 = readSlice decMid376 24 328 := by
        dsimp only [s100, dec368]
        rw [hdec392_def, List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by simp [hdecMid])]
        rfl
      have hd40_eq : dec40 = readSlice decMid376 352 24 ++
          (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDecDone) := by
        dsimp only [dec40, dec368]
        rw [hdec392_def, List.drop_drop, Nat.add_comm 24 328, List.drop_append_of_le_length (by omega)]
        unfold readSlice
        rw [List.take_of_length_le (by simp [hdecMid])]
      have hs250_lo : s250_f.take 23 = readSlice decMid376 1 23 := by
        dsimp only [s250_f]
        rw [List.append_assoc, List.take_append_of_le_length (by rw [readSlice_length (by omega)]),
          List.take_of_length_le (by rw [readSlice_length (by omega)]), hrs_dec 1 23 (by decide)]
      have hs250_hi : s250_f.drop 0x20 = readSlice enc392 160 232 := by
        dsimp only [s250_f]
        have hl32 : (readSlice dec392 1 23 ++ b267).length = 0x20 := by
          simp [readSlice_length (show 1 + 23 ≤ dec392.length by omega), hb267]
        rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
          hl32, Nat.sub_self, List.drop_zero]
      have hs360_lo : s360_f.take 23 = readSlice enc392 137 23 := by
        dsimp only [s360_f]
        rw [List.append_assoc, List.append_assoc,
          List.take_append_of_le_length (by rw [readSlice_length (by omega)]),
          List.take_of_length_le (by rw [readSlice_length (by omega)])]
      have hs360_hi : readSlice s360_f 0x20 15 = readSlice enc392 113 15 := by
        unfold readSlice; dsimp only [s360_f]
        have hl32 : (readSlice enc392 137 23 ++ b377).length = 0x20 := by
          simp [readSlice_length (show 137 + 23 ≤ enc392.length by omega), hb377]
        rw [List.append_assoc (readSlice enc392 137 23 ++ b377),
          List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
          hl32, Nat.sub_self, List.drop_zero,
          List.take_append_of_le_length (by rw [readSlice_length (by omega)]),
          List.take_of_length_le (by rw [readSlice_length (by omega)])]; rfl
      have hcsCur : CsStatesFrame rb0 rbCur := by subst hrbCur; exact csStatesFrame_step hcs1 _
      have hx21_b : [rbCur.x21.truncate 8] = readSlice enc392 112 1 := by
        subst hrbCur
        have htr2 : ∀ b : BitVec 8, (BitVec.zeroExtend 64 b).truncate 8 = b := fun b => by
          apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
        rw [htr2]
        exact getD0_singleton_of_len1 _ (readSlice_length (by omega))
      have hx28_7 : (leBytes64 rbCur.x28).take 7 = readSlice enc392 89 7 := by
        have hx28_eq : rbCur.x28 =
            BitVec.zeroExtend 64 (word32OfBytesLE (readSlice enc392 89 4) 0) |||
              (BitVec.zeroExtend 64
                (BitVec.zeroExtend 32 (word16OfBytesLE (readSlice enc392 93 2) 0) |||
                  (BitVec.zeroExtend 32 ((readSlice enc392 95 1).getD 0 0#8) <<< 16)) <<< 32) := by
          subst hrbCur
          generalize word32OfBytesLE (readSlice enc392 89 4) 0 = u32
          generalize word16OfBytesLE (readSlice enc392 93 2) 0 = u16
          generalize (readSlice enc392 95 1).getD 0 0#8 = b6
          apply BitVec.eq_of_getLsbD_eq; intro i hi; interval_cases i <;> simp
        rw [hx28_eq]
        exact orr_x28_take7_eq enc392 henc392
      set b94_f := leBytes32 (BitVec.zeroExtend 32 ((readSlice dec392 0 1).getD 0 0#8))
      set bbc_f := leBytes32 (BitVec.zeroExtend 32 ((readSlice enc392 136 1).getD 0 0#8))
      have hb94_0 : [b94_f.getD 0 0#8] = readSlice decMid376 0 1 := by
        dsimp only [b94_f]
        rw [leBytes32_trunc_zext8_getD0 ((readSlice dec392 0 1).getD 0 0#8) _
            (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]),
          hrs_dec 0 1 (by decide)]
        exact getD0_singleton_of_len1 _ (readSlice_length (by omega))
      have hbbc_0 : [bbc_f.getD 0 0#8] = readSlice enc392 136 1 := by
        dsimp only [bbc_f]
        rw [leBytes32_trunc_zext8_getD0 ((readSlice enc392 136 1).getD 0 0#8) _
            (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi])]
        exact getD0_singleton_of_len1 _ (readSlice_length (by omega))
      rw [htailFrame]
      dsimp only [b94_f, bbc_f] at hb94_0 hbbc_0
      subst henc392_def hdec392_def
      exact jump_join
        (arm7_ok_tail_1e70 deps rb0 rbCur pbPtr sretPtr ptrRk ptrMk ptrHdr ptrEs ptrCt1
          capRk capMk capHdr capEs capCt1 capDec0 uc enc dec
          core388 encPad4 decMid376
          (leBytes32 (BitVec.zeroExtend 32
            ((readSlice (decMid376 ++ (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDecDone)) 0 1).getD 0 0#8)))
          (leBytes32 (BitVec.zeroExtend 32 ((readSlice (core388 ++ encPad4) 136 1).getD 0 0#8)))
          s100 s250_f s360_f dec40 wDecDone
          pb physAvail slotsAvail pa sa hpl hcode_box.2 hb
          (hok_dec dec rfl) hcore hencPad4 hdecMid
          rfl rfl hs100 hs250_len hs360_len hd40
          hb94_0 hbbc_0 hs100_eq hs250_lo hs250_hi hs360_lo hs360_hi hd40_eq hdone_tr
          hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
          hh_le hch63 hph_ne hph_bnd hes_le hces63 hpes_ne hpes_bnd
          hct1_le hcc63 hpct1_ne hpct1_bnd
          hcsCur (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
          (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
          hx21_b (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
          (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
          hx28_7 (by subst hrbCur; rfl) hpa hsa)
        (by rw [leBytes128_pair64 uc.epoch (BitVec.ofNat 64 uc.ct1.length)]; dsimp only [b94_f, bbc_f, ptsToU64, Carbon.ptsToU32]; sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm7d
