/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbArm7a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc
import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm7b
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm7g

/-!
# SPQR v1.6.0 `States::from_pb` Arm 7 Post-`Ct1Sent` Stage (`StatesFromPbArm7h`)

Part of the [SPQR](.)
verification of `States::from_pb` Jump-Table Arm `7` (`ct1Sampled`, entry `0x0404`):
`arm7_after_ct1_0dc4` (`0x0dc4..0x0e64 -> arm7_after_enc_0e68` / `arm7_err_148c` /
`arm7_drop_uc_1b50`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm7h

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepExists_sepConj_left sepExists_sepConj_right
  ptsTo_append ptsToUninit_add
)
open Carbon.Pure (readSlice writeSlice readSlice_length)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  PolynomialEncoder PolynomialDecoder V1State States StatesResult
  spqrPolyApi spqrAuthApi pbToProtoPolyEncoder pbToProtoPolyDecoder
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  PolynomialEncoderPBOwn OptPolyEncoderPBOwn polyEncoderFromPb_isOk
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedCt1SentOwn Ct1SentResultOwn
  polyEncoderFromPbCallSpec_frameX16 polyEncoderFromPbCallSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  statesFromPbAtom SpqrStatesFromPbPlacement SpqrStatesFromPbDeps
  add_ofNat_bound ofNat64_ne_nicheMinus1 ptsTo_leBytes64_pair leBytes128_pair64
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (
  reaches_bupd_in reaches_rw_in reaches_merge_uninit_in jump_join forget_u64
  cmn_minus1_beq_iff open_byteVec_in open_auth_in
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  CsStatesFrame StatesCalleeSavedSlots StatesPostGoal
  optEncPhys optEncSlots optDecPhys optDecSlots
  statesFromPbPhysNeed statesFromPbSlotsNeed statesSubStackNeed
  csStatesFrame_step csStatesFrame_call open_spqrErr_3u64_in
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (
  unpack_protoPolyEncoderOwn repack_protoPolyEncoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (
  shiftStatesAt shiftStatesAt_addr flatMap_leBytes32_len statesCodeAtomLoaded_subslice
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (readSlice_adj_append)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ArmEntryBounds materialize_bytes_in)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm7a (Arm7DecOpenOwn bupd_uninit_pts bupd_uninit_pair)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm7b (
  Arm7UcDropBuf Arm7StackUcSlots arm7_err_148c arm7_drop_uc_1b50
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm7g (
  copy24_from_src u_split Arm7UcWords500 Arm7UcHeaps arm7_reclaim_ucHeaps arm7_after_enc_0e68
)

attribute [local simp]
  polyEncoderFromPbCallSpec_frameX16 polyEncoderFromPbCallSpec_frameX30

private def arm7AfterCt1Words : List (BitVec 32) :=
  [0xf943bbe1#32, 0xf943bffb#32, 0xf943c3fa#32, 0xf943c7f8#32, 0xb100043f#32, 0x540035a0#32,
   0x3dc1efe0#32, 0x3dc1f3e1#32, 0xf9404388#32, 0x3dc1fbe2#32, 0xf9028bfa#32, 0x3d8153e0#32,
   0xb100051f#32, 0x3dc1f7e0#32, 0x3d8157e1#32, 0x3dc1e7e1#32, 0x3d815be0#32, 0x3dc1ebe0#32,
   0x3d815fe2#32, 0x3d814be1#32, 0x3d814fe0#32, 0xf9028ff8#32, 0xf90287fb#32, 0xf90283e1#32,
   0x54006960#32, 0x3dc02b80#32, 0xf9038be8#32, 0x911c43f9#32, 0x39422388#32, 0xf9405b89#32,
   0x911dc3e0#32, 0x3d81cfe0#32, 0x3cc89380#32, 0x391c63e8#32, 0xf9404f88#32, 0xf90017e1#32,
   0x911c43e1#32, 0xf903a3e9#32, 0x3c809320#32, 0xf90397e8#32]

private def arm7AfterCt1Atom : CodeAtom :=
  { id := { unit := "_spqr_arm7AfterCt1", idx := 0 }, align := 4,
    bytes := arm7AfterCt1Words.flatMap leBytes32, relocs := [] }

set_option maxRecDepth 65536 in
private theorem codeAtomLoaded_arm7AfterCt1 {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded arm7AfterCt1Atom (shiftStatesAt pl 0x0dc4#64) :=
  statesCodeAtomLoaded_subslice (off := 0x0dc4) (nw := 40) (by omega) rfl rfl
    (flatMap_leBytes32_len arm7AfterCt1Words) (by decide) (by omega) (by decide)

theorem leBytes128_rs16 (bs : List (BitVec 8)) (off : Nat) (h : off + 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (readSlice bs off 16) 0) = readSlice bs off 16 := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by rw [readSlice_length h]),
    List.drop_zero, List.take_of_length_le (by rw [readSlice_length h])]

theorem leBytes64_rs8 (bs : List (BitVec 8)) (off : Nat) (h : off + 8 ≤ bs.length) :
    leBytes64 (word64OfBytesLE (readSlice bs off 8) 0) = readSlice bs off 8 := by
  rw [Carbon.Pure.leBytes64_word64OfBytesLE (by rw [readSlice_length h]),
    List.drop_zero, List.take_of_length_le (by rw [readSlice_length h])]

private theorem reaches_false_6th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D E R : SepProp} {post : BitVec 64 → SepProp} :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ ⌜False⌝ ∗ R) post :=
  Reaches.mono_pre
    (by sep_perm : (A ∗ B ∗ C ∗ D ∗ E ∗ ⌜False⌝ ∗ R) ⊢ ⌜False⌝ ∗ (A ∗ B ∗ C ∗ D ∗ E ∗ R))
    (Reaches.pure_left False.elim)

private theorem bupd_uninit_pair64 (addr a b : BitVec 64) :
    ptsTo addr .full (leBytes64 a ++ leBytes64 b) ⊢ |==> ptsToUninit addr 16 :=
  bupd_uninit_pts addr (leBytes64 a ++ leBytes64 b) 16 rfl

attribute [local irreducible] word64OfBytesLE word128OfBytesLE

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 16384 in
/-- `0x0dc4..0x0e64 -> arm7_after_enc_0e68`: checks `Ct1SentResultOwn`, relocates `uc` to
`sp0 + 0x500`, checks `enc?`, calls `PolyEncoder::from_pb`, and joins `arm7_after_enc_0e68`. -/
theorem arm7_after_ct1_0dc4 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr w22 : BitVec 64)
    (ct1Res : StatesResult (Ct1Sent (spqrAuthApi F)))
    (enc? : Option PolynomialEncoder) (dec? : Option PolynomialDecoder)
    (pb : V1State) (physAvail slotsAvail pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr_ct1 : ∀ err, ct1Res = .error (.err err) →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hnone_enc : ∀ uc, ct1Res = .ok uc → enc? = none →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (herr_enc : ∀ uc epb e, ct1Res = .ok uc → enc? = some epb →
      CryptoVerification.LibsignalSpqrV1.PolyEncoder.fromPb (pbToProtoPolyEncoder epb) = .ok (.error e) →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hnone_dec : ∀ uc epb enc, ct1Res = .ok uc → enc? = some epb →
      CryptoVerification.LibsignalSpqrV1.PolyEncoder.fromPb (pbToProtoPolyEncoder epb) = .ok (.ok enc) →
      dec? = none → States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (herr_dec : ∀ uc epb enc decPb e, ct1Res = .ok uc → enc? = some epb →
      CryptoVerification.LibsignalSpqrV1.PolyEncoder.fromPb (pbToProtoPolyEncoder epb) = .ok (.ok enc) →
      dec? = some decPb →
      CryptoVerification.LibsignalSpqrV1.PolyDecoder.fromPb (pbToProtoPolyDecoder decPb) = .ok (.error e) →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hok_dec : ∀ uc epb enc decPb dec, ct1Res = .ok uc → enc? = some epb →
      CryptoVerification.LibsignalSpqrV1.PolyEncoder.fromPb (pbToProtoPolyEncoder epb) = .ok (.ok enc) →
      dec? = some decPb →
      CryptoVerification.LibsignalSpqrV1.PolyDecoder.fromPb (pbToProtoPolyDecoder decPb) = .ok (.ok dec) →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb =
        .ok (.ct1Sampled { uc := uc, sending_ct1 := enc, receiving_ek := dec }))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx21 : rb.x21 = (rb0.sp - 0x980#64) + 0x580#64)
    (hx22 : rb.x22 = w22) (hx23 : rb.x23 = (rb0.sp - 0x980#64) + 0x360#64)
    (hx28 : rb.x28 = pbPtr) (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa_ed : optEncPhys deps enc? + optDecPhys deps dec? ≤ pa)
    (hsa_ed : optEncSlots deps enc? + optDecSlots deps dec? ≤ sa)
    (hpa_fin : physAvail - statesFromPbPhysNeed deps pb ≤ pa - optEncPhys deps enc? - optDecPhys deps dec?)
    (hsa_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa - optEncSlots deps enc? - optDecSlots deps dec?) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0dc4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x770 ∗
        Ct1SentResultOwn (F := F) m.Block (sp0 + 0x770#64) .full ct1Res ∗
        ptsToUninit (sp0 + 0x7f0#64) 0x120 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        ptsToUninit pbPtr 0x80 ∗
        OptPolyEncoderPBOwn m.Block (pbPtr + 0x80#64) .full enc? ∗
        Arm7DecOpenOwn m.Block pbPtr dec? w22 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only []
  let sp0 := rb0.sp - 0x980#64
  have _hsp0_16 := hb.sp0_align16
  have hsp0_bnd := hb.sp0_bound
  have hsub_d : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hsub_pe : deps.dropProtoEncSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hct_code : ctx ⊢ CodeAtomLoaded arm7AfterCt1Atom (shiftStatesAt pl 0x0dc4#64) :=
    hcode.trans codeAtomLoaded_arm7AfterCt1
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x21 := sp0 + 0x580#64, x22 := w22,
        x23 := sp0 + 0x360#64, x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx21 hx22 hx23 hx28 hx29 ⊢
    rw [hsp, hx19, hx21, hx22, hx23, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  rcases ct1Res with ⟨err | p⟩ | uc
  · have herr := herr_ct1 err rfl
    dsimp only [Ct1SentResultOwn]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun tail96 => Reaches.mono_pre
      (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x80 ≤ 2 ^ 64 ∧ tail96.length = 96⌝ ∗ _
        by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨_, htail96⟩ => ?_)
    refine open_spqrErr_3u64_in (((rb0.sp - 0x980#64) + 0x770#64) + 8#64) err
      (by sep_frame; exact Entails.rfl) fun ew0 ew1 ew2 => ?_
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rw [← shiftStatesAt_addr pl (id := arm7AfterCt1Atom.id) 0x0dc4#64 0x0000#64 0x0dc4#64]
    sym_steps to 0x0014; sym_branch _hbr
    rw [shiftStatesAt_addr pl (id := arm7AfterCt1Atom.id) 0x0dc4#64 0x06c8#64 0x148c#64]
    clear hct_code
    have hr_sp :
        (ptsToUninit (rb0.sp - 0x980#64) 0x770 ∗
          ptsToU64 ((rb0.sp - 0x980#64) + 0x770#64) .full vecNoneNicheWord ∗
          ptsToU64 ((rb0.sp - 0x980#64) + 1912#64) .full ew0 ∗
          ptsToU64 ((rb0.sp - 0x980#64) + 1920#64) .full ew1 ∗
          ptsToU64 ((rb0.sp - 0x980#64) + 1928#64) .full ew2 ∗
          ptsTo ((rb0.sp - 0x980#64) + 0x790#64) .full tail96 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x7f0#64) 0x120) ⊢
        |==> ptsToUninit (rb0.sp - 0x980#64) 0x910 := by
      have p790 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x790#64) 96 0x120 384
        (bupd_uninit_pts _ tail96 96 htail96)
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
          Carbon.bupd_intro (ptsToUninit ((rb0.sp - 0x980#64) + 0x7f0#64) 0x120))
      have p788 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 1928#64) 8 384 392 (forget_u64 _ ew2)
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p790)
      have p780 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 1920#64) 8 392 400 (forget_u64 _ ew1)
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p788)
      have p778 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 1912#64) 8 400 408 (forget_u64 _ ew0)
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p780)
      have p770 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x770#64) 8 408 0x1a0 (forget_u64 _ vecNoneNicheWord)
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p778)
      exact bupd_uninit_pair (rb0.sp - 0x980#64) 0x770 0x1a0 0x910 (Carbon.bupd_intro _) p770
    refine reaches_bupd_in hr_sp (by sep_frame; exact Entails.rfl) ?_
    exact jump_join
      (arm7_err_148c deps rb0 _ pbPtr sretPtr ew0 ew1 ew2 enc? dec? pb err
        physAvail slotsAvail (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
        (statesSubStackNeed deps) pa sa hpl hcode hb.hsp0 hb.hsp980 hb.hsret_bnd
        hsub_d hsub_pe herr (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl (by omega) (by omega))
      (by sep_perm)
  · dsimp only [Ct1SentResultOwn]
    exact reaches_false_6th
  · dsimp only [Ct1SentResultOwn, UnchunkedCt1SentOwn]
    refine Reaches.mono_pre
      (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x80 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun _ => ?_)
    refine open_auth_in m.Block ((rb0.sp - 0x980#64) + 0x770#64) uc.auth
      (by sep_frame; exact Entails.rfl) fun _ => ?_
    refine open_byteVec_in m ((rb0.sp - 0x980#64) + 0x770#64) uc.auth.rootKey
      (by sep_frame; exact Entails.rfl) fun capRk ptrRk _ hrk_le hcrk63 hprk_ne hprk_bnd => ?_
    refine open_byteVec_in m (((rb0.sp - 0x980#64) + 0x770#64) + 24#64) uc.auth.macKey
      (by sep_frame; exact Entails.rfl) fun capMk ptrMk _ hmk_le hcmk63 hpmk_ne hpmk_bnd => ?_
    refine open_byteVec_in m (((rb0.sp - 0x980#64) + 0x770#64) + 0x30#64) uc.hdr
      (by sep_frame; exact Entails.rfl) fun capHdr ptrHdr _ hh_le hch63 hph_ne hph_bnd => ?_
    refine open_byteVec_in m (((rb0.sp - 0x980#64) + 0x770#64) + 0x48#64) uc.es
      (by sep_frame; exact Entails.rfl) fun capEs ptrEs _ hes_le hces63 hpes_ne hpes_bnd => ?_
    refine open_byteVec_in m (((rb0.sp - 0x980#64) + 0x770#64) + 0x60#64) uc.ct1
      (by sep_frame; exact Entails.rfl) fun capCt1 ptrCt1 _ hct1_le hcc63 hpct1_ne hpct1_bnd => ?_
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    have hcrk_ne : (BitVec.ofNat 64 capRk == vecNoneNicheWord) = false :=
      beq_false_of_ne (ofNat64_ne_nicheMinus1 hcrk63)
    have hm_pairs :
        (ptsToU64 ((rb0.sp - 0x980#64) + 1936#64) .full ptrMk ∗
          ptsToU64 ((rb0.sp - 0x980#64) + 1944#64) .full (BitVec.ofNat 64 uc.auth.macKey.length) ∗
          ptsToU64 ((rb0.sp - 0x980#64) + 1952#64) .full (BitVec.ofNat 64 capHdr) ∗
          ptsToU64 ((rb0.sp - 0x980#64) + 1960#64) .full ptrHdr ∗
          ptsToU64 ((rb0.sp - 0x980#64) + 1968#64) .full (BitVec.ofNat 64 uc.hdr.length) ∗
          ptsToU64 ((rb0.sp - 0x980#64) + 1976#64) .full (BitVec.ofNat 64 capEs) ∗
          ptsToU64 ((rb0.sp - 0x980#64) + 1984#64) .full ptrEs ∗
          ptsToU64 ((rb0.sp - 0x980#64) + 1992#64) .full (BitVec.ofNat 64 uc.es.length) ∗
          ptsToU64 ((rb0.sp - 0x980#64) + 2000#64) .full (BitVec.ofNat 64 capCt1) ∗
          ptsToU64 ((rb0.sp - 0x980#64) + 2008#64) .full ptrCt1 ∗
          ptsToU64 ((rb0.sp - 0x980#64) + 2016#64) .full (BitVec.ofNat 64 uc.ct1.length) ∗
          ptsToU64 ((rb0.sp - 0x980#64) + 2024#64) .full uc.epoch) =
        (ptsTo ((rb0.sp - 0x980#64) + 0x790#64) .full
            (leBytes64 ptrMk ++ leBytes64 (BitVec.ofNat 64 uc.auth.macKey.length)) ∗
          ptsTo ((rb0.sp - 0x980#64) + 0x7a0#64) .full
            (leBytes64 (BitVec.ofNat 64 capHdr) ++ leBytes64 ptrHdr) ∗
          ptsTo ((rb0.sp - 0x980#64) + 0x7b0#64) .full
            (leBytes64 (BitVec.ofNat 64 uc.hdr.length) ++ leBytes64 (BitVec.ofNat 64 capEs)) ∗
          ptsTo ((rb0.sp - 0x980#64) + 0x7c0#64) .full
            (leBytes64 ptrEs ++ leBytes64 (BitVec.ofNat 64 uc.es.length)) ∗
          ptsTo ((rb0.sp - 0x980#64) + 0x7d0#64) .full
            (leBytes64 (BitVec.ofNat 64 capCt1) ++ leBytes64 ptrCt1) ∗
          ptsTo ((rb0.sp - 0x980#64) + 0x7e0#64) .full
            (leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch)) := by
      symm
      rw [ptsTo_leBytes64_pair, ptsTo_leBytes64_pair, ptsTo_leBytes64_pair,
        ptsTo_leBytes64_pair, ptsTo_leBytes64_pair, ptsTo_leBytes64_pair]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, sepConj_assoc]
    refine reaches_rw_in (Entails.of_eq hm_pairs) (by sep_frame; exact Entails.rfl) ?_
    rw [ptsToUninit_add (addr := rb0.sp - 0x980#64) (m := 0x28) (n := 0x748) (by decide),
      u_split (rb0.sp - 0x980#64) 0x28 8 0x740 0x748,
      u_split (rb0.sp - 0x980#64) 0x30 0x4d0 0x270 0x740,
      u_split (rb0.sp - 0x980#64) 0x500 8 0x268 0x270,
      u_split (rb0.sp - 0x980#64) 0x508 8 0x260 0x268,
      u_split (rb0.sp - 0x980#64) 0x510 8 0x258 0x260,
      u_split (rb0.sp - 0x980#64) 0x518 8 0x250 0x258,
      u_split (rb0.sp - 0x980#64) 0x520 0x10 0x240 0x250,
      u_split (rb0.sp - 0x980#64) 0x530 0x10 0x230 0x240,
      u_split (rb0.sp - 0x980#64) 0x540 0x10 0x220 0x230,
      u_split (rb0.sp - 0x980#64) 0x550 0x10 0x210 0x220,
      u_split (rb0.sp - 0x980#64) 0x560 0x10 0x200 0x210,
      u_split (rb0.sp - 0x980#64) 0x570 0x10 0x1f0 0x200,
      u_split (rb0.sp - 0x980#64) 0x580 0x190 0x60 0x1f0]
    rw [← shiftStatesAt_addr pl (id := arm7AfterCt1Atom.id) 0x0dc4#64 0x0000#64 0x0dc4#64]
    sym_steps to 0x0014; sym_branch hbr_ct1
    · exfalso; rw [cmn_minus1_beq_iff] at hbr_ct1; rw [hbr_ct1] at hcrk_ne; simp at hcrk_ne
    · rcases enc? with _ | epb
      · have herr := hnone_enc uc rfl rfl
        dsimp only [OptPolyEncoderPBOwn]
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        refine Reaches.exists_left fun encTail48 => Reaches.mono_pre
          (show _ ⊢ ⌜(pbPtr + 0x80#64).toNat + 0x38 ≤ 2 ^ 64 ∧ encTail48.length = 48⌝ ∗ _
            by sep_frame; exact Entails.rfl)
          (Reaches.pure_left fun ⟨_, htl48⟩ => ?_)
        sym_steps to 0x0060; sym_branch _hbr_enc
        rw [shiftStatesAt_addr pl (id := arm7AfterCt1Atom.id) 0x0dc4#64 0x0d8c#64 0x1b50#64]
        clear hct_code
        have hr_770 :
            (ptsToU64 ((rb0.sp - 0x980#64) + 1904#64) .full (BitVec.ofNat 64 capRk) ∗
              ptsToU64 ((rb0.sp - 0x980#64) + 1912#64) .full ptrRk ∗
              ptsToU64 ((rb0.sp - 0x980#64) + 1920#64) .full (BitVec.ofNat 64 uc.auth.rootKey.length) ∗
              ptsToU64 ((rb0.sp - 0x980#64) + 1928#64) .full (BitVec.ofNat 64 capMk) ∗
              ptsTo ((rb0.sp - 0x980#64) + 0x790#64) .full
                (leBytes64 ptrMk ++ leBytes64 (BitVec.ofNat 64 uc.auth.macKey.length)) ∗
              ptsTo ((rb0.sp - 0x980#64) + 0x7a0#64) .full
                (leBytes64 (BitVec.ofNat 64 capHdr) ++ leBytes64 ptrHdr) ∗
              ptsTo ((rb0.sp - 0x980#64) + 0x7b0#64) .full
                (leBytes64 (BitVec.ofNat 64 uc.hdr.length) ++ leBytes64 (BitVec.ofNat 64 capEs)) ∗
              ptsTo ((rb0.sp - 0x980#64) + 0x7c0#64) .full
                (leBytes64 ptrEs ++ leBytes64 (BitVec.ofNat 64 uc.es.length)) ∗
              ptsTo ((rb0.sp - 0x980#64) + 0x7d0#64) .full
                (leBytes64 (BitVec.ofNat 64 capCt1) ++ leBytes64 ptrCt1) ∗
              ptsTo ((rb0.sp - 0x980#64) + 0x7e0#64) .full
                (leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch) ∗
              ptsToUninit ((rb0.sp - 0x980#64) + 0x7f0#64) 0x120) ⊢
            |==> ptsToUninit ((rb0.sp - 0x980#64) + 0x770#64) 0x1a0 := by
          have p7e0 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x7e0#64) 16 0x120 304
            (bupd_uninit_pair64 ((rb0.sp - 0x980#64) + 0x7e0#64) (BitVec.ofNat 64 uc.ct1.length) uc.epoch)
            (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
              Carbon.bupd_intro (ptsToUninit ((rb0.sp - 0x980#64) + 0x7f0#64) 0x120))
          have p7d0 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x7d0#64) 16 304 320
            (bupd_uninit_pair64 ((rb0.sp - 0x980#64) + 0x7d0#64) (BitVec.ofNat 64 capCt1) ptrCt1)
            (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p7e0)
          have p7c0 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x7c0#64) 16 320 336
            (bupd_uninit_pair64 ((rb0.sp - 0x980#64) + 0x7c0#64) ptrEs (BitVec.ofNat 64 uc.es.length))
            (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p7d0)
          have p7b0 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x7b0#64) 16 336 352
            (bupd_uninit_pair64 ((rb0.sp - 0x980#64) + 0x7b0#64) (BitVec.ofNat 64 uc.hdr.length) (BitVec.ofNat 64 capEs))
            (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p7c0)
          have p7a0 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x7a0#64) 16 352 368
            (bupd_uninit_pair64 ((rb0.sp - 0x980#64) + 0x7a0#64) (BitVec.ofNat 64 capHdr) ptrHdr)
            (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p7b0)
          have p790 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x790#64) 16 368 384
            (bupd_uninit_pair64 ((rb0.sp - 0x980#64) + 0x790#64) ptrMk (BitVec.ofNat 64 uc.auth.macKey.length))
            (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p7a0)
          have p788 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 1928#64) 8 384 392
            (forget_u64 ((rb0.sp - 0x980#64) + 1928#64) (BitVec.ofNat 64 capMk))
            (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p790)
          have p780 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 1920#64) 8 392 400
            (forget_u64 ((rb0.sp - 0x980#64) + 1920#64) (BitVec.ofNat 64 uc.auth.rootKey.length))
            (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p788)
          have p778 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 1912#64) 8 400 408
            (forget_u64 ((rb0.sp - 0x980#64) + 1912#64) ptrRk)
            (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p780)
          exact bupd_uninit_pair ((rb0.sp - 0x980#64) + 1904#64) 8 408 0x1a0
            (forget_u64 ((rb0.sp - 0x980#64) + 1904#64) (BitVec.ofNat 64 capRk))
            (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p778)
        refine reaches_bupd_in hr_770 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
        rw [leBytes128_pair64 (BitVec.ofNat 64 uc.auth.macKey.length) ptrMk, ptsTo_leBytes64_pair,
          leBytes128_pair64 ptrHdr (BitVec.ofNat 64 capHdr), ptsTo_leBytes64_pair,
          leBytes128_pair64 (BitVec.ofNat 64 capEs) (BitVec.ofNat 64 uc.hdr.length), ptsTo_leBytes64_pair,
          leBytes128_pair64 (BitVec.ofNat 64 uc.es.length) ptrEs, ptsTo_leBytes64_pair,
          leBytes128_pair64 ptrCt1 (BitVec.ofNat 64 capCt1), ptsTo_leBytes64_pair,
          leBytes128_pair64 uc.epoch (BitVec.ofNat 64 uc.ct1.length), ptsTo_leBytes64_pair]
        have hr_low :
            (ptsToUninit (rb0.sp - 0x980#64) 0x28 ∗
              ptsToUninit ((rb0.sp - 0x980#64) + 40#64) 8 ∗
              ptsToUninit ((rb0.sp - 0x980#64) + 48#64) 0x4d0 ∗
              ptsToU64 ((rb0.sp - 0x980#64) + 1280#64) .full (BitVec.ofNat 64 capRk) ∗
              ptsToU64 ((rb0.sp - 0x980#64) + 1288#64) .full ptrRk ∗
              ptsToU64 ((rb0.sp - 0x980#64) + 1296#64) .full (BitVec.ofNat 64 uc.auth.rootKey.length) ∗
              ptsToU64 ((rb0.sp - 0x980#64) + 1304#64) .full (BitVec.ofNat 64 capMk)) ⊢
            |==> ptsToUninit (rb0.sp - 0x980#64) 0x520 := by
          have p510 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 1296#64) 8 8 16
            (forget_u64 ((rb0.sp - 0x980#64) + 1296#64) (BitVec.ofNat 64 uc.auth.rootKey.length))
            (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
              forget_u64 ((rb0.sp - 0x980#64) + 1304#64) (BitVec.ofNat 64 capMk))
          have p508 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 1288#64) 8 16 24
            (forget_u64 ((rb0.sp - 0x980#64) + 1288#64) ptrRk)
            (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p510)
          have p500 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 1280#64) 8 24 32
            (forget_u64 ((rb0.sp - 0x980#64) + 1280#64) (BitVec.ofNat 64 capRk))
            (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p508)
          have p30 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 48#64) 0x4d0 32 0x4f0
            (Carbon.bupd_intro (ptsToUninit ((rb0.sp - 0x980#64) + 48#64) 0x4d0))
            (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p500)
          have p28 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 40#64) 8 0x4f0 0x4f8
            (Carbon.bupd_intro (ptsToUninit ((rb0.sp - 0x980#64) + 40#64) 8))
            (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p30)
          exact bupd_uninit_pair (rb0.sp - 0x980#64) 0x28 0x4f8 0x520
            (Carbon.bupd_intro (ptsToUninit (rb0.sp - 0x980#64) 0x28)) p28
        have hr_570 :
            (ptsToU64 ((rb0.sp - 0x980#64) + 1392#64) .full (BitVec.ofNat 64 uc.ct1.length) ∗
              ptsToU64 (((rb0.sp - 0x980#64) + 1392#64) + 8#64) .full uc.epoch ∗
              ptsToUninit ((rb0.sp - 0x980#64) + 1408#64) 0x190 ∗
              ptsToUninit ((rb0.sp - 0x980#64) + 1808#64) 0x60 ∗
              ptsToUninit ((rb0.sp - 0x980#64) + 0x770#64) 0x1a0) ⊢
            |==> ptsToUninit ((rb0.sp - 0x980#64) + 0x570#64) 0x3a0 := by
          have q710 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 1808#64) 0x60 0x1a0 512
            (Carbon.bupd_intro (ptsToUninit ((rb0.sp - 0x980#64) + 1808#64) 0x60))
            (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
              Carbon.bupd_intro (ptsToUninit ((rb0.sp - 0x980#64) + 0x770#64) 0x1a0))
          have q580 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 1408#64) 0x190 512 912
            (Carbon.bupd_intro (ptsToUninit ((rb0.sp - 0x980#64) + 1408#64) 0x190))
            (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using q710)
          have q578 := bupd_uninit_pair (((rb0.sp - 0x980#64) + 1392#64) + 8#64) 8 912 920
            (forget_u64 (((rb0.sp - 0x980#64) + 1392#64) + 8#64) uc.epoch)
            (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using q580)
          exact bupd_uninit_pair ((rb0.sp - 0x980#64) + 1392#64) 8 920 0x3a0
            (forget_u64 ((rb0.sp - 0x980#64) + 1392#64) (BitVec.ofNat 64 uc.ct1.length)) q578
        have hr_pb :
            (ptsToUninit pbPtr 0x80 ∗
              ptsToU64 (pbPtr + 0x80#64) .full vecNoneNicheWord ∗
              ptsTo ((pbPtr + 0x80#64) + 8#64) .full encTail48) ⊢
            |==> ptsToUninit pbPtr 0xb8 := by
          have p80 := bupd_uninit_pair (pbPtr + 0x80#64) 8 48 0x38
            (forget_u64 (pbPtr + 0x80#64) vecNoneNicheWord)
            (bupd_uninit_pts ((pbPtr + 0x80#64) + 8#64) encTail48 48 htl48)
          exact bupd_uninit_pair pbPtr 0x80 0x38 0xb8 (Carbon.bupd_intro (ptsToUninit pbPtr 0x80)) p80
        have hrec_heaps :
            Arm7UcHeaps m uc capRk ptrRk capMk ptrMk capHdr ptrHdr capEs ptrEs capCt1 ptrCt1 ⊢
              |==> (Arm7UcDropBuf m ptrRk capRk ∗ Arm7UcDropBuf m ptrMk capMk ∗
                Arm7UcDropBuf m ptrHdr capHdr ∗ Arm7UcDropBuf m ptrEs capEs ∗ Arm7UcDropBuf m ptrCt1 capCt1) :=
          arm7_reclaim_ucHeaps m uc capRk ptrRk capMk ptrMk capHdr ptrHdr capEs ptrEs capCt1 ptrCt1
            hrk_le hcrk63 hmk_le hcmk63 hh_le hch63 hes_le hces63 hct1_le hcc63
        refine reaches_bupd_in hr_low (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in hr_570 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in (forget_u64 (((rb0.sp - 0x980#64) + 1312#64) + 8#64) (BitVec.ofNat 64 uc.auth.macKey.length))
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 1344#64) (BitVec.ofNat 64 uc.hdr.length))
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in (forget_u64 (((rb0.sp - 0x980#64) + 1360#64) + 8#64) (BitVec.ofNat 64 uc.es.length))
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in hr_pb (by sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in hrec_heaps (by dsimp only [Arm7UcHeaps]; sep_frame; exact Entails.rfl) ?_
        exact jump_join
          (arm7_drop_uc_1b50 deps rb0 _ pbPtr sretPtr ptrRk ptrMk ptrHdr ptrEs ptrCt1
            capRk capMk capHdr capEs capCt1 dec? pb physAvail slotsAvail
            (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)
            pa sa hpl hcode hb.hsp0 hb.hsp980 hb.hsret_bnd hsub_d herr
            hcrk63 hprk_ne hcmk63 hpmk_ne hch63 hph_ne hces63 hpes_ne hcc63 hpct1_ne
            (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl (by omega) (by omega))
          (by dsimp only [Arm7StackUcSlots, ptsToU64]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_perm)
      · dsimp only [OptPolyEncoderPBOwn, PolynomialEncoderPBOwn]
        refine reaches_rw_in (unpack_protoPolyEncoderOwn m.Block (pbPtr + 0x80#64) (pbToProtoPolyEncoder epb))
          (by sep_frame; exact Entails.rfl) ?_
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        refine Reaches.exists_left fun capEnc0 => Reaches.exists_left fun mid44 =>
          Reaches.exists_left fun pad4 => Reaches.mono_pre
            (show _ ⊢ ⌜(pbPtr + 0x80#64).toNat + 0x38 ≤ 2 ^ 64 ∧ capEnc0 < 2 ^ 63 ∧
              mid44.length = 44 ∧ pad4.length = 4⌝ ∗ _ by sep_frame; exact Entails.rfl)
            (Reaches.pure_left fun ⟨hb80, hcEnc63, hmid44, hpad4⟩ => ?_)
        have hcEnc_ne : (BitVec.ofNat 64 capEnc0 == vecNoneNicheWord) = false :=
          beq_false_of_ne (ofNat64_ne_nicheMinus1 hcEnc63)
        sym_steps to 0x0060; sym_branch hbr_enc
        · exfalso; rw [cmn_minus1_beq_iff] at hbr_enc; rw [hbr_enc] at hcEnc_ne; simp at hcEnc_ne
        · set encSrc48 := mid44 ++ pad4
          have hencSrc48 : encSrc48.length = 48 := by simp [encSrc48, hmid44, hpad4]
          have hm_pb_88 :
              (ptsTo ((pbPtr + 0x80#64) + 8#64) .full mid44 ∗
                ptsTo ((pbPtr + 0x80#64) + 0x34#64) .full pad4) =
              ptsTo (pbPtr + 0x88#64) .full encSrc48 := by
            symm; dsimp only [encSrc48]
            rw [ptsTo_append (by rw [hmid44, hpad4]; decide), hmid44]
            simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
          refine reaches_rw_in (Entails.of_eq hm_pb_88) (by sep_frame; exact Entails.rfl) ?_
          rw [u_split (rb0.sp - 0x980#64) 0x710 8 0x58 0x60,
            u_split (rb0.sp - 0x980#64) 0x718 24 0x40 0x58,
            u_split (rb0.sp - 0x980#64) 0x730 0x10 0x30 0x40,
            u_split (rb0.sp - 0x980#64) 0x740 8 0x28 0x30]
          refine materialize_bytes_in ((rb0.sp - 0x980#64) + 1816#64) 24 (by sep_frame; exact Entails.rfl)
            fun b718_0 hb718_0 => ?_
          have _hpb_88_bnd : (pbPtr + 0x88#64).toNat + 48 ≤ 2 ^ 64 := add_ofNat_bound hb.hpb_bnd (by decide)
          sym_steps to 0x0088
          set ws718_1 := writeSlice b718_0 0
            [(BitVec.zeroExtend 64 ((readSlice encSrc48 0 1).getD 0 0#8)).truncate 8]
          have _hws718_1 : ws718_1.length = 24 := by
            rw [Carbon.Pure.writeSlice_length (by simp [hb718_0]), hb718_0]
          sym_steps to 0x009c
          set ws718_2 := writeSlice ws718_1 1 (leBytes128 (word128OfBytesLE (readSlice encSrc48 1 16) 0))
          have _hws718_2 : ws718_2.length = 24 := by
            rw [Carbon.Pure.writeSlice_length (by simp [_hws718_1]), _hws718_1]
          sym_steps to 0x00a0
          rw [shiftStatesAt_addr pl (id := arm7AfterCt1Atom.id) 0x0dc4#64 0x00a0#64 0x0e64#64]
          clear hct_code
          have h718_eq :
              (ptsTo ((rb0.sp - 0x980#64) + 1816#64) .full
                  (writeSlice ws718_2 16 (leBytes64 (word64OfBytesLE (readSlice encSrc48 16 8) 0))) ∗
                ptsTo ((rb0.sp - 0x980#64) + 1840#64) .full
                  (leBytes128 (word128OfBytesLE (readSlice encSrc48 24 16) 0)) ∗
                ptsToU64 ((rb0.sp - 0x980#64) + 1856#64) .full
                  (word64OfBytesLE (readSlice encSrc48 40 8) 0)) =
              (ptsTo (((rb0.sp - 0x980#64) + 0x710#64) + 8#64) .full mid44 ∗
                ptsTo (((rb0.sp - 0x980#64) + 0x710#64) + 0x34#64) .full pad4) := by
            dsimp only [ws718_2, ws718_1, ptsToU64]
            rw [copy24_from_src b718_0 encSrc48 hb718_0 (by omega),
              leBytes128_rs16 encSrc48 24 (by omega),
              leBytes64_rs8 encSrc48 40 (by omega)]
            have hm1 : (ptsTo ((rb0.sp - 0x980#64) + 1840#64) .full (readSlice encSrc48 24 16) ∗
                ptsTo ((rb0.sp - 0x980#64) + 1856#64) .full (readSlice encSrc48 40 8)) =
                ptsTo ((rb0.sp - 0x980#64) + 1840#64) .full (encSrc48.drop 24) := by
              have hdrop : readSlice encSrc48 24 16 ++ readSlice encSrc48 40 8 = encSrc48.drop 24 := by
                rw [readSlice_adj_append encSrc48 24 16 8 (by omega)]
                unfold readSlice; rw [List.take_of_length_le (by rw [List.length_drop, hencSrc48])]
              have h16 : (readSlice encSrc48 24 16).length = 16 := readSlice_length (by omega)
              have h8 : (readSlice encSrc48 40 8).length = 8 := readSlice_length (by omega)
              symm; rw [← hdrop, ptsTo_append (by omega), h16]
              simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
            have hm2 : (ptsTo ((rb0.sp - 0x980#64) + 1816#64) .full (encSrc48.take 24) ∗
                ptsTo ((rb0.sp - 0x980#64) + 1840#64) .full (encSrc48.drop 24)) =
                ptsTo ((rb0.sp - 0x980#64) + 1816#64) .full encSrc48 := by
              symm
              conv_lhs => rw [show encSrc48 = encSrc48.take 24 ++ encSrc48.drop 24 from (List.take_append_drop 24 encSrc48).symm]
              rw [ptsTo_append (by simp [List.length_take, List.length_drop, hencSrc48]),
                show (encSrc48.take 24).length = 24 by simp [List.length_take, hencSrc48]]
              simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
            have hm3 : ptsTo ((rb0.sp - 0x980#64) + 1816#64) .full encSrc48 =
                (ptsTo (((rb0.sp - 0x980#64) + 0x710#64) + 8#64) .full mid44 ∗
                  ptsTo (((rb0.sp - 0x980#64) + 0x710#64) + 0x34#64) .full pad4) := by
              dsimp only [encSrc48]
              rw [ptsTo_append (by rw [hmid44, hpad4]; decide), hmid44]
              simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
            rw [hm1]; exact hm2.trans hm3
          refine reaches_rw_in (Entails.of_eq h718_eq) (by sep_frame; exact Entails.rfl) ?_
          have h710_bnd : ((rb0.sp - 0x980#64) + 0x710#64).toNat + 0x38 ≤ 2 ^ 64 :=
            add_ofNat_bound hsp0_bnd (by decide)
          have _h770_bnd : ((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x190 ≤ 2 ^ 64 :=
            add_ofNat_bound hsp0_bnd (by decide)
          have hrep_enc := repack_protoPolyEncoderOwn m.Block ((rb0.sp - 0x980#64) + 0x710#64)
            (pbToProtoPolyEncoder epb) capEnc0 mid44 pad4 h710_bnd hpad4
          refine reaches_rw_in hrep_enc
            (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          have hr_770 :
              (ptsToU64 ((rb0.sp - 0x980#64) + 1904#64) .full (BitVec.ofNat 64 capRk) ∗
                ptsToU64 ((rb0.sp - 0x980#64) + 1912#64) .full ptrRk ∗
                ptsToU64 ((rb0.sp - 0x980#64) + 1920#64) .full (BitVec.ofNat 64 uc.auth.rootKey.length) ∗
                ptsToU64 ((rb0.sp - 0x980#64) + 1928#64) .full (BitVec.ofNat 64 capMk) ∗
                ptsTo ((rb0.sp - 0x980#64) + 0x790#64) .full
                  (leBytes64 ptrMk ++ leBytes64 (BitVec.ofNat 64 uc.auth.macKey.length)) ∗
                ptsTo ((rb0.sp - 0x980#64) + 0x7a0#64) .full
                  (leBytes64 (BitVec.ofNat 64 capHdr) ++ leBytes64 ptrHdr) ∗
                ptsTo ((rb0.sp - 0x980#64) + 0x7b0#64) .full
                  (leBytes64 (BitVec.ofNat 64 uc.hdr.length) ++ leBytes64 (BitVec.ofNat 64 capEs)) ∗
                ptsTo ((rb0.sp - 0x980#64) + 0x7c0#64) .full
                  (leBytes64 ptrEs ++ leBytes64 (BitVec.ofNat 64 uc.es.length)) ∗
                ptsTo ((rb0.sp - 0x980#64) + 0x7d0#64) .full
                  (leBytes64 (BitVec.ofNat 64 capCt1) ++ leBytes64 ptrCt1) ∗
                ptsTo ((rb0.sp - 0x980#64) + 0x7e0#64) .full
                  (leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch) ∗
                ptsToUninit ((rb0.sp - 0x980#64) + 0x7f0#64) 0x110) ⊢
              |==> ptsToUninit ((rb0.sp - 0x980#64) + 0x770#64) 0x190 := by
            have p7e0 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x7e0#64) 16 0x110 288
              (bupd_uninit_pair64 ((rb0.sp - 0x980#64) + 0x7e0#64) (BitVec.ofNat 64 uc.ct1.length) uc.epoch)
              (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
                Carbon.bupd_intro (ptsToUninit ((rb0.sp - 0x980#64) + 0x7f0#64) 0x110))
            have p7d0 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x7d0#64) 16 288 304
              (bupd_uninit_pair64 ((rb0.sp - 0x980#64) + 0x7d0#64) (BitVec.ofNat 64 capCt1) ptrCt1)
              (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p7e0)
            have p7c0 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x7c0#64) 16 304 320
              (bupd_uninit_pair64 ((rb0.sp - 0x980#64) + 0x7c0#64) ptrEs (BitVec.ofNat 64 uc.es.length))
              (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p7d0)
            have p7b0 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x7b0#64) 16 320 336
              (bupd_uninit_pair64 ((rb0.sp - 0x980#64) + 0x7b0#64) (BitVec.ofNat 64 uc.hdr.length) (BitVec.ofNat 64 capEs))
              (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p7c0)
            have p7a0 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x7a0#64) 16 336 352
              (bupd_uninit_pair64 ((rb0.sp - 0x980#64) + 0x7a0#64) (BitVec.ofNat 64 capHdr) ptrHdr)
              (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p7b0)
            have p790 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x790#64) 16 352 368
              (bupd_uninit_pair64 ((rb0.sp - 0x980#64) + 0x790#64) ptrMk (BitVec.ofNat 64 uc.auth.macKey.length))
              (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p7a0)
            have p788 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 1928#64) 8 368 376
              (forget_u64 ((rb0.sp - 0x980#64) + 1928#64) (BitVec.ofNat 64 capMk))
              (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p790)
            have p780 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 1920#64) 8 376 384
              (forget_u64 ((rb0.sp - 0x980#64) + 1920#64) (BitVec.ofNat 64 uc.auth.rootKey.length))
              (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p788)
            have p778 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 1912#64) 8 384 392
              (forget_u64 ((rb0.sp - 0x980#64) + 1912#64) ptrRk)
              (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p780)
            exact bupd_uninit_pair ((rb0.sp - 0x980#64) + 1904#64) 8 392 0x190
              (forget_u64 ((rb0.sp - 0x980#64) + 1904#64) (BitVec.ofNat 64 capRk))
              (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p778)
          rw [u_split (rb0.sp - 0x980#64) 0x7f0 0x110 0x10 0x120]
          refine reaches_bupd_in hr_770 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
          have hr_pb :
              (ptsToUninit pbPtr 0x80 ∗
                ptsToU64 (pbPtr + 0x80#64) .full (BitVec.ofNat 64 capEnc0) ∗
                ptsTo (pbPtr + 0x88#64) .full encSrc48) ⊢
              |==> ptsToUninit pbPtr 0xb8 := by
            have p80 := bupd_uninit_pair (pbPtr + 0x80#64) 8 48 0x38
              (forget_u64 (pbPtr + 0x80#64) (BitVec.ofNat 64 capEnc0))
              (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
                bupd_uninit_pts (pbPtr + 0x88#64) encSrc48 48 hencSrc48)
            exact bupd_uninit_pair pbPtr 0x80 0x38 0xb8 (Carbon.bupd_intro (ptsToUninit pbPtr 0x80)) p80
          refine reaches_bupd_in hr_pb (by sep_frame; exact Entails.rfl) ?_
          rw [leBytes128_pair64 (BitVec.ofNat 64 uc.auth.macKey.length) ptrMk, ptsTo_leBytes64_pair,
            leBytes128_pair64 ptrHdr (BitVec.ofNat 64 capHdr), ptsTo_leBytes64_pair,
            leBytes128_pair64 (BitVec.ofNat 64 capEs) (BitVec.ofNat 64 uc.hdr.length), ptsTo_leBytes64_pair,
            leBytes128_pair64 (BitVec.ofNat 64 uc.es.length) ptrEs, ptsTo_leBytes64_pair,
            leBytes128_pair64 ptrCt1 (BitVec.ofNat 64 capCt1), ptsTo_leBytes64_pair,
            leBytes128_pair64 uc.epoch (BitVec.ofNat 64 uc.ct1.length), ptsTo_leBytes64_pair]
          obtain ⟨encRes, hencPb⟩ := polyEncoderFromPb_isOk (pbToProtoPolyEncoder epb)
          simp only [optEncPhys, optEncSlots] at hpa_ed hsa_ed hpa_fin hsa_fin
          have _hpa_enc : deps.encPhysNeed (pbToProtoPolyEncoder epb) ≤ pa := by omega
          have _hsa_enc : deps.encSlotsNeed (pbToProtoPolyEncoder epb) ≤ sa := by omega
          have _hsn_enc : deps.encStackNeed ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
          have _hven0e64 := hpl.ven_states_from_pb 0x0e64 (by decide)
          sym_call (deps.poly_enc_from_pb_ok ((rb0.sp - 0x980#64) + 0x770#64)
            ((rb0.sp - 0x980#64) + 0x710#64) (pbToProtoPolyEncoder epb) encRes pa sa)
          have hcs1 := csStatesFrame_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
          simp only [sepExists_sepConj_left, sepExists_sepConj_right]
          refine Reaches.exists_left fun pa1 => Reaches.exists_left fun sa1 =>
            Reaches.mono_pre
              (show _ ⊢ ⌜pa - deps.encPhysNeed (pbToProtoPolyEncoder epb) ≤ pa1 ∧
                sa - deps.encSlotsNeed (pbToProtoPolyEncoder epb) ≤ sa1⌝ ∗ _
                by sep_frame; exact Entails.rfl)
              (Reaches.pure_left fun ⟨hpa1, hsa1⟩ => ?_)
          refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x710#64) 0x38 0x28 (by decide)
            (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          exact jump_join
            (arm7_after_enc_0e68 deps rb0 _ pbPtr sretPtr w22 ptrRk ptrMk ptrHdr ptrEs ptrCt1
              capRk capMk capHdr capEs capCt1 uc encRes dec? pb physAvail slotsAvail pa1 sa1
              hpl hcode hb
              (fun e he => herr_enc uc epb e rfl rfl (by rw [hencPb, he]))
              (fun enc he hd => hnone_dec uc epb enc rfl rfl (by rw [hencPb, he]) hd)
              (fun enc decPb e he hd hdPb => herr_dec uc epb enc decPb e rfl rfl (by rw [hencPb, he]) hd hdPb)
              (fun enc decPb dec he hd hdPb => hok_dec uc epb enc decPb dec rfl rfl (by rw [hencPb, he]) hd hdPb)
              hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
              hh_le hch63 hph_ne hph_bnd hes_le hces63 hpes_ne hpes_bnd
              hct1_le hcc63 hpct1_ne hpct1_bnd
              hcs1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
              (by omega) (by omega) (by omega) (by omega))
            (by dsimp only [Arm7UcWords500, Arm7UcHeaps, ptsToU64]; simp only [Nat.reduceAdd]; sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm7h
