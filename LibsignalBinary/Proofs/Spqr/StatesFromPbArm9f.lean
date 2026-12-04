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
import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm9d
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm9e
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 9 `some decPb` Continuation (`StatesFromPbArm9f`)

Proves `arm9_after_ct1_0afc_some` (`0x0afc..0x0bb0`) for jump-table Arm `9` in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm9f

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_mono_left sepExists_intro sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left
  ptsTo_append ptsToUninit_add
)
open Carbon.Pure (readSlice writeSlice)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error V1State States PolyDecoder PolynomialDecoder ProtoPolynomialDecoder
  pbToProtoPolyDecoder spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecSliceOwn SpqrNestedByteVecOwn ProtoPolyDecoderOwn AuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (polyDecoderFromPb_isOk)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  Ct1SentResultOwn UnchunkedCt1SentOwn polyDecoderFromPbCallSpec
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  statesFromPbAtom polyDecoderFromPbAtom SpqrStatesFromPbPlacement SpqrStatesFromPbDeps
  add_ofNat_bound ofNat64_ne_nicheMinus1 leBytes64_length ptsTo_leBytes64_pair
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (
  cmn_minus1_beq_iff reaches_bupd_in reaches_rw_in open_byteVec_in
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (
  shiftStatesAt shiftStatesAt_addr flatMap_leBytes32_len statesCodeAtomLoaded_subslice
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  open_spqrErr_3u64_in statesFromPbPhysNeed statesFromPbSlotsNeed statesSubStackNeed
  CsStatesFrame StatesCalleeSavedSlots StatesPostGoal csStatesFrame_step csStatesFrame_call
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ArmEntryBounds materialize_bytes_in)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm9d (merge_u8_pad7 arm9_ok_0bb4)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm9e (
  writeSlice_b0_q1_x16_of_24 writeSlice_0_then_7_of_15 eb4_getD0_eq
  bupd_uninit_pair bupd_uninit_pts bupd_uninit_u64 arm9_bupd_err_910 arm9_err_1438_some
)

private def arm9PreDec2Words : List (BitVec 32) :=
  [0xb900ebe8#32, 0x3cc91380#32, 0xf9405388#32, 0xf90037e1#32, 0x910e43e1#32, 0xf9004fe0#32, 0x911dc3e0#32,
   0x390e63f4#32, 0x910d83f4#32, 0xa904bff0#32, 0xf9002fee#32, 0xa90837ec#32, 0xf9005beb#32, 0xf90073ea#32,
   0xf9007ff8#32, 0xf901cbf5#32, 0x3c839280#32, 0xf901d7e8#32, 0xf901dbf7#32, 0x911dc3f7#32]

private def arm9PreDec2Atom : CodeAtom :=
  { id := { unit := "_spqr_arm9PreDec2", idx := 0 }, align := 4,
    bytes := arm9PreDec2Words.flatMap leBytes32, relocs := [] }

set_option maxRecDepth 65536 in
private theorem codeAtomLoaded_arm9PreDec2 {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded arm9PreDec2Atom (shiftStatesAt pl 0x0b60#64) :=
  statesCodeAtomLoaded_subslice (off := 0x0b60) (nw := 20) (by omega) rfl rfl
    (flatMap_leBytes32_len arm9PreDec2Words) (by decide) (by omega) (by decide)

private theorem with_cur_rb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : (rbCur : MachineRegs) → rbCur = rb → Reaches onExit pc (ctx ∗ regsOwn rbCur ∗ P) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  hk rb rfl

/-! ## 4. `0x0afc..0x0bb0`: Post-`Ct1Sent::from_pb` When `v.receivingEk = some decPb` -/

private theorem pack_protoPolyDec_at (m_block : BitVec 64 → Nat → SepProp)
    (dst bufDec : BitVec 64) (capDec : Nat) (dpb : ProtoPolynomialDecoder)
    (pad7 : List (BitVec 8)) (w23 : BitVec 64)
    (hdst : dst.toNat + 0x28 ≤ 2 ^ 64) (hpad7 : pad7.length = 7)
    (hle : dpb.pts.length ≤ capDec) (hc24 : capDec * 24 < 2 ^ 63)
    (hne : bufDec ≠ 0#64) (hal : bufDec.toNat % 8 = 0) (hbnd : bufDec.toNat + capDec * 24 ≤ 2 ^ 64)
    (hm_w23 : (ptsToU8 (dst + 0x20#64) .full (if dpb.isComplete then 1#8 else 0#8) ∗
      ptsTo (dst + 0x21#64) .full pad7) = ptsToU64 (dst + 0x20#64) .full w23) :
    (ptsToU64 dst .full (BitVec.ofNat 64 capDec) ∗
      ptsTo (dst + 8#64) .full
        (leBytes64 bufDec ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length) ++
          leBytes32 dpb.ptsNeeded ++ leBytes32 dpb.polys) ∗
      ptsToU64 (dst + 0x20#64) .full w23 ∗
      (if capDec = 0 then emp
       else SpqrByteVecSliceOwn m_block bufDec .full dpb.pts ∗
         ptsToUninit (bufDec + BitVec.ofNat 64 (dpb.pts.length * 24)) ((capDec - dpb.pts.length) * 24) ∗
         m_block bufDec (capDec * 24))) ⊢
      ProtoPolyDecoderOwn m_block dst .full dpb := by
  have hm24 : ptsTo (dst + 8#64) .full
      (leBytes64 bufDec ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length) ++
        leBytes32 dpb.ptsNeeded ++ leBytes32 dpb.polys) =
      (ptsToU64 (dst + 8#64) .full bufDec ∗
        ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 dpb.pts.length) ∗
        ptsToU32 (dst + 0x18#64) .full dpb.ptsNeeded ∗
        ptsToU32 (dst + 0x1c#64) .full dpb.polys) := by
    simp only [List.append_assoc]
    rw [ptsTo_append (by simp), leBytes64_length,
      ptsTo_append (by simp), leBytes64_length,
      ptsTo_append (by simp), show (leBytes32 dpb.ptsNeeded).length = 4 from rfl]
    simp only [BitVec.add_assoc]; rfl
  rw [hm24, ← hm_w23]
  unfold ProtoPolyDecoderOwn SpqrNestedByteVecOwn
  simp only [↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine pure_sepConj_intro_left ⟨hdst, hpad7⟩ ?_
  have hd24 : dst.toNat + 24 ≤ 2 ^ 64 := by omega
  refine Entails.trans (show _ ⊢
    (ptsToU64 dst .full (BitVec.ofNat 64 capDec) ∗
      ptsToU64 (dst + 8#64) .full bufDec ∗
      ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 dpb.pts.length) ∗
      (if capDec = 0 then emp
       else SpqrByteVecSliceOwn m_block bufDec .full dpb.pts ∗
         ptsToUninit (bufDec + BitVec.ofNat 64 (dpb.pts.length * 24)) ((capDec - dpb.pts.length) * 24) ∗
         m_block bufDec (capDec * 24))) ∗
    (ptsToU32 (dst + 0x18#64) .full dpb.ptsNeeded ∗
      ptsToU32 (dst + 0x1c#64) .full dpb.polys ∗
      ptsToU8 (dst + 0x20#64) .full (if dpb.isComplete then 1#8 else 0#8) ∗
      ptsTo (dst + 0x21#64) .full pad7) by sep_perm) ?_
  refine sepConj_mono_left _ ?_
  refine Entails.trans ?_ (sepExists_intro _ capDec)
  refine Entails.trans ?_ (sepExists_intro _ bufDec)
  exact pure_sepConj_intro_left ⟨hd24, hle, hc24, hne, hal, hbnd⟩ Entails.rfl

theorem arm9_bupd_pb_some (pbPtr bufDec w23 : BitVec 64) (capDec : Nat)
    (dpb : ProtoPolynomialDecoder) :
    (ptsToUninit pbPtr 0x88 ∗
      ptsToU64 (pbPtr + 0x88#64) .full (BitVec.ofNat 64 capDec) ∗
      ptsTo (pbPtr + 0x90#64) .full
        (leBytes64 bufDec ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length) ++
          leBytes32 dpb.ptsNeeded ++ leBytes32 dpb.polys) ∗
      ptsToU64 (pbPtr + 0xa8#64) .full w23 ∗
      ptsToUninit (pbPtr + 0xb0#64) 0x30) ⊢ |==> ptsToUninit pbPtr 0xe0 := by
  have pa8 := bupd_uninit_pair (pbPtr + 0xa8#64) 8 0x30 0x38
    (bupd_uninit_u64 _ w23)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
      Carbon.bupd_intro (ptsToUninit (pbPtr + 0xb0#64) 0x30))
  have p90 := bupd_uninit_pair (pbPtr + 0x90#64) 24 0x38 0x50
    (bupd_uninit_pts _
      (leBytes64 bufDec ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length) ++
        leBytes32 dpb.ptsNeeded ++ leBytes32 dpb.polys)
      24 (by simp))
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using pa8)
  have p88 := bupd_uninit_pair (pbPtr + 0x88#64) 8 0x50 0x58
    (bupd_uninit_u64 _ (BitVec.ofNat 64 capDec))
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p90)
  exact bupd_uninit_pair pbPtr 0x88 0x58 0xe0 (Carbon.bupd_intro _) p88

theorem arm9_bupd_ok_some_770 (sp0 ptrRk ptrMk ptrHdr ptrEs ptrCt1 : BitVec 64)
    (capRk capMk capHdr capEs capCt1 lenRk lenMk lenHdr lenEs lenCt1 : Nat) (epoch : BitVec 64) :
    (ptsTo (sp0 + 0x770#64) .full (leBytes64 (BitVec.ofNat 64 capRk)) ∗
      ptsTo (sp0 + 0x778#64) .full (leBytes64 ptrRk) ∗
      ptsTo (sp0 + 0x780#64) .full (leBytes64 (BitVec.ofNat 64 lenRk)) ∗
      ptsTo (sp0 + 0x788#64) .full (leBytes64 (BitVec.ofNat 64 capMk)) ∗
      ptsTo (sp0 + 0x790#64) .full (leBytes64 ptrMk) ∗
      ptsTo (sp0 + 0x798#64) .full (leBytes64 (BitVec.ofNat 64 lenMk)) ∗
      ptsTo (sp0 + 0x7a0#64) .full (leBytes64 (BitVec.ofNat 64 capHdr)) ∗
      ptsTo (sp0 + 0x7a8#64) .full (leBytes64 ptrHdr) ∗
      ptsTo (sp0 + 0x7b0#64) .full (leBytes64 (BitVec.ofNat 64 lenHdr)) ∗
      ptsTo (sp0 + 0x7b8#64) .full (leBytes64 (BitVec.ofNat 64 capEs)) ∗
      ptsTo (sp0 + 0x7c0#64) .full (leBytes64 ptrEs) ∗
      ptsTo (sp0 + 0x7c8#64) .full (leBytes64 (BitVec.ofNat 64 lenEs)) ∗
      ptsTo (sp0 + 0x7d0#64) .full (leBytes64 (BitVec.ofNat 64 capCt1)) ∗
      ptsTo (sp0 + 0x7d8#64) .full (leBytes64 ptrCt1) ∗
      ptsTo (sp0 + 0x7e0#64) .full (leBytes64 (BitVec.ofNat 64 lenCt1) ++ leBytes64 epoch) ∗
      ptsToUninit (sp0 + 0x7f0#64) 0x110) ⊢ |==> ptsToUninit (sp0 + 0x770#64) 0x190 := by
  have p7e0 := bupd_uninit_pair (sp0 + 0x7e0#64) 16 0x110 0x120
    (bupd_uninit_pts _ (leBytes64 (BitVec.ofNat 64 lenCt1) ++ leBytes64 epoch) 16 (by simp))
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
      Carbon.bupd_intro (ptsToUninit (sp0 + 0x7f0#64) 0x110))
  have p7d8 := bupd_uninit_pair (sp0 + 0x7d8#64) 8 0x120 0x128
    (bupd_uninit_u64 _ ptrCt1) (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p7e0)
  have p7d0 := bupd_uninit_pair (sp0 + 0x7d0#64) 8 0x128 0x130
    (bupd_uninit_u64 _ (BitVec.ofNat 64 capCt1))
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p7d8)
  have p7c8 := bupd_uninit_pair (sp0 + 0x7c8#64) 8 0x130 0x138
    (bupd_uninit_u64 _ (BitVec.ofNat 64 lenEs))
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p7d0)
  have p7c0 := bupd_uninit_pair (sp0 + 0x7c0#64) 8 0x138 0x140
    (bupd_uninit_u64 _ ptrEs) (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p7c8)
  have p7b8 := bupd_uninit_pair (sp0 + 0x7b8#64) 8 0x140 0x148
    (bupd_uninit_u64 _ (BitVec.ofNat 64 capEs))
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p7c0)
  have p7b0 := bupd_uninit_pair (sp0 + 0x7b0#64) 8 0x148 0x150
    (bupd_uninit_u64 _ (BitVec.ofNat 64 lenHdr))
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p7b8)
  have p7a8 := bupd_uninit_pair (sp0 + 0x7a8#64) 8 0x150 0x158
    (bupd_uninit_u64 _ ptrHdr) (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p7b0)
  have p7a0 := bupd_uninit_pair (sp0 + 0x7a0#64) 8 0x158 0x160
    (bupd_uninit_u64 _ (BitVec.ofNat 64 capHdr))
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p7a8)
  have p798 := bupd_uninit_pair (sp0 + 0x798#64) 8 0x160 0x168
    (bupd_uninit_u64 _ (BitVec.ofNat 64 lenMk))
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p7a0)
  have p790 := bupd_uninit_pair (sp0 + 0x790#64) 8 0x168 0x170
    (bupd_uninit_u64 _ ptrMk) (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p798)
  have p788 := bupd_uninit_pair (sp0 + 0x788#64) 8 0x170 0x178
    (bupd_uninit_u64 _ (BitVec.ofNat 64 capMk))
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p790)
  have p780 := bupd_uninit_pair (sp0 + 0x780#64) 8 0x178 0x180
    (bupd_uninit_u64 _ (BitVec.ofNat 64 lenRk))
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p788)
  have p778 := bupd_uninit_pair (sp0 + 0x778#64) 8 0x180 0x188
    (bupd_uninit_u64 _ ptrRk) (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p780)
  dsimp only [ptsToU64] at p778 ⊢
  exact bupd_uninit_pair (sp0 + 0x770#64) 8 0x188 0x190
    (bupd_uninit_pts _ (leBytes64 (BitVec.ofNat 64 capRk)) 8 rfl)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p778)

private theorem arm9_call_dec_0bb0 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrRk ptrMk ptrHdr ptrEs ptrCt1 : BitVec 64)
    (capRk capMk capHdr capEs capCt1 : Nat)
    (decPb : PolynomialDecoder) (pb : V1State) (uc : Ct1Sent (spqrAuthApi F))
    (physAvail slotsAvail pa1 sa1 : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr_dec : ∀ e, PolyDecoder.fromPb (pbToProtoPolyDecoder decPb) = .ok (.error e) →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hok_dec : ∀ dec, PolyDecoder.fromPb (pbToProtoPolyDecoder decPb) = .ok (.ok dec) →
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
    (hx0 : rb.x0 = (rb0.sp - 0x980#64) + 0x770#64)
    (hx1 : rb.x1 = (rb0.sp - 0x980#64) + 0x390#64)
    (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 0x980#64) + 0x360#64)
    (hx22 : rb.x22 = BitVec.ofNat 64 capCt1)
    (hx23 : rb.x23 = (rb0.sp - 0x980#64) + 0x770#64)
    (hx25 : rb.x25 = (rb0.sp - 0x980#64) + 0x250#64)
    (hx26 : rb.x26 = ptrRk) (hx27 : rb.x27 = ptrCt1)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa_dec : deps.decPhysNeed (pbToProtoPolyDecoder decPb) ≤ pa1)
    (hsa_dec : deps.decSlotsNeed (pbToProtoPolyDecoder decPb) ≤ sa1)
    (hpa_fin : physAvail - statesFromPbPhysNeed deps pb ≤ pa1 - deps.decPhysNeed (pbToProtoPolyDecoder decPb))
    (hsa_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa1 - deps.decSlotsNeed (pbToProtoPolyDecoder decPb)) :
    let sp0 := rb0.sp - 0x980#64
    let eb4 := leBytes32 (BitVec.zeroExtend 32 ((readSlice (leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch) 0 1).getD 0 0#8))
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0bb0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x48 ∗
        ptsTo (sp0 + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.macKey.length) ++ leBytes64 (BitVec.ofNat 64 uc.es.length)) ∗
        ptsTo (sp0 + 0x58#64) .full (leBytes64 ptrEs) ∗
        ptsToUninit (sp0 + 0x60#64) 8 ∗
        ptsTo (sp0 + 0x68#64) .full (leBytes64 (BitVec.ofNat 64 capRk)) ∗
        ptsTo (sp0 + 0x70#64) .full (leBytes64 (BitVec.ofNat 64 capMk)) ∗
        ptsToUninit (sp0 + 0x78#64) 8 ∗
        ptsTo (sp0 + 0x80#64) .full (leBytes64 (BitVec.ofNat 64 capEs) ++ leBytes64 (BitVec.ofNat 64 uc.hdr.length)) ∗
        ptsToUninit (sp0 + 0x90#64) 8 ∗
        ptsTo (sp0 + 0x98#64) .full (leBytes64 ptrHdr) ∗
        ptsToUninit (sp0 + 0xa0#64) 0x10 ∗
        ptsTo (sp0 + 0xb0#64) .full (leBytes64 ptrMk) ∗
        ptsToUninit (sp0 + 0xb8#64) 0x28 ∗
        ptsTo (sp0 + 0xe0#64) .full (leBytes64 (BitVec.ofNat 64 capHdr)) ∗
        ptsTo (sp0 + 0xe8#64) .full eb4 ∗
        ptsToUninit (sp0 + 0xec#64) 12 ∗
        ptsTo (sp0 + 0xf8#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length)) ∗
        ptsTo (sp0 + 0x100#64) .full ((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ leBytes64 uc.epoch) ∗
        ptsToUninit (sp0 + 0x10f#64) 0x281 ∗
        ProtoPolyDecoderOwn m.Block (sp0 + 0x390#64) .full (pbToProtoPolyDecoder decPb) ∗
        ptsToUninit (sp0 + 0x3b8#64) 0x3b8 ∗
        ptsToUninit (sp0 + 0x770#64) 0x190 ∗
        ptsToUninit (sp0 + 0x900#64) 0x10 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗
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
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa1 sa1)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only []
  have hsp0_bnd := hb.sp0_bound
  have h390_bnd : ((rb0.sp - 0x980#64) + 0x390#64).toNat + 0x28 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h770_bnd : ((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x190 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hsn_dec : deps.decStackNeed ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have ⟨decRes, hdecRes⟩ := polyDecoderFromPb_isOk (pbToProtoPolyDecoder decPb)
  have _hven_bb0 := hpl.ven_states_from_pb 0x0bb0 (by decide)
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x0 := (rb0.sp - 0x980#64) + 0x770#64,
        x1 := (rb0.sp - 0x980#64) + 0x390#64, x19 := sretPtr,
        x20 := (rb0.sp - 0x980#64) + 0x360#64, x22 := BitVec.ofNat 64 capCt1,
        x23 := (rb0.sp - 0x980#64) + 0x770#64, x25 := (rb0.sp - 0x980#64) + 0x250#64,
        x26 := ptrRk, x27 := ptrCt1, x29 := (rb0.sp - 0x980#64) + 0x920#64 } := by
    cases rb; dsimp only at hsp hx0 hx1 hx19 hx20 hx22 hx23 hx25 hx26 hx27 hx29 ⊢
    subst hsp hx19 hx22 hx26 hx27; rw [hx0, hx1, hx20, hx23, hx25, hx29]
  conv in regsOwn _ => rw [hrb]
  sym_call (deps.poly_dec_from_pb_ok ((rb0.sp - 0x980#64) + 0x770#64)
    ((rb0.sp - 0x980#64) + 0x390#64) (pbToProtoPolyDecoder decPb) decRes pa1 sa1)
  have hcs1 := csStatesFrame_call hcsF ‹CalleeSavedPreserved _ _›
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun pa2 => Reaches.exists_left fun sa2 => ?_
  refine Reaches.mono_pre
    (show _ ⊢ ⌜pa1 - deps.decPhysNeed (pbToProtoPolyDecoder decPb) ≤ pa2 ∧
        sa1 - deps.decSlotsNeed (pbToProtoPolyDecoder decPb) ≤ sa2⌝ ∗ _ by
      sep_frame; try exact Entails.rfl)
    (Reaches.pure_left fun ⟨hpa2, hsa2⟩ => ?_)
  have hcs_raw : CalleeSavedPreserved _ _ := ‹CalleeSavedPreserved _ _›
  refine Reaches.mono_pre (show _ ⊢ ctx ∗ regsOwn _ ∗ _ by sep_frame; exact Entails.rfl) ?_
  refine with_cur_rb fun rbRet hrbRet => ?_
  have hm_f8 : (ptsTo ((rb0.sp - 0x980#64) + 0xf8#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length)) ∗
      ptsTo ((rb0.sp - 0x980#64) + 0x100#64) .full
        ((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ leBytes64 uc.epoch)) =
      ptsTo ((rb0.sp - 0x980#64) + 0xf8#64) .full
        (leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length) ++
          (leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ leBytes64 uc.epoch) := by
    rw [List.append_assoc,
      ptsTo_append (addr := (rb0.sp - 0x980#64) + 0xf8#64)
        (bs1 := leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length))
        (bs2 := (leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ leBytes64 uc.epoch) (by simp),
      leBytes64_length]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hm_10f : (ptsToUninit ((rb0.sp - 0x980#64) + 0x10f#64) 0x281 ∗
      ptsToUninit ((rb0.sp - 0x980#64) + 0x390#64) 0x28 ∗
      ptsToUninit ((rb0.sp - 0x980#64) + 0x3b8#64) 0x3b8) =
      ptsToUninit ((rb0.sp - 0x980#64) + 0x10f#64) 0x661 := by
    have h1 := (ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0x390#64) (m := 0x28) (n := 0x3b8) (by decide)).symm
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h1
    have h2 := (ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0x10f#64) (m := 0x281) (n := 0x3e0) (by decide)).symm
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h2
    rw [h1, h2]
  have hm_48 : ptsTo ((rb0.sp - 0x980#64) + 0x48#64) .full
      (leBytes64 (BitVec.ofNat 64 uc.auth.macKey.length) ++ leBytes64 (BitVec.ofNat 64 uc.es.length)) =
      (ptsTo ((rb0.sp - 0x980#64) + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.macKey.length)) ∗
        ptsTo ((rb0.sp - 0x980#64) + 0x50#64) .full (leBytes64 (BitVec.ofNat 64 uc.es.length))) := by
    rw [ptsTo_leBytes64_pair, BitVec.add_assoc]; rfl
  have hm_80 : ptsTo ((rb0.sp - 0x980#64) + 0x80#64) .full
      (leBytes64 (BitVec.ofNat 64 capEs) ++ leBytes64 (BitVec.ofNat 64 uc.hdr.length)) =
      (ptsTo ((rb0.sp - 0x980#64) + 0x80#64) .full (leBytes64 (BitVec.ofNat 64 capEs)) ∗
        ptsTo ((rb0.sp - 0x980#64) + 0x88#64) .full (leBytes64 (BitVec.ofNat 64 uc.hdr.length))) := by
    rw [ptsTo_leBytes64_pair, BitVec.add_assoc]; rfl
  refine reaches_rw_in (Entails.of_eq hm_f8) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_rw_in (Entails.of_eq hm_10f) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_rw_in (Entails.of_eq hm_48) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_rw_in (Entails.of_eq hm_80) (by sep_frame; exact Entails.rfl) ?_
  have hpa_ok : physAvail - statesFromPbPhysNeed deps pb ≤ pa2 := by omega
  have hsa_ok : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa2 := by omega
  have hcsRet : CsStatesFrame rb0 rbRet := by subst hrbRet; exact hcs1
  exact Reaches.mono_pre (by dsimp only [ptsToU64]; sep_perm)
    (arm9_ok_0bb4 deps rb0 rbRet pbPtr sretPtr ptrRk ptrMk ptrHdr ptrEs ptrCt1
      capRk capMk capHdr capEs capCt1 uc
      (leBytes32 (BitVec.zeroExtend 32 ((readSlice (leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch) 0 1).getD 0 0#8)))
      decRes pb physAvail slotsAvail pa2 sa2 hpl hcode hb rfl
      (eb4_getD0_eq (BitVec.ofNat 64 uc.ct1.length) uc.epoch)
      (fun e he => herr_dec e (by rw [hdecRes, he]))
      (fun dec hd => hok_dec dec (by rw [hdecRes, hd]))
      hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
      hh_le hch63 hph_ne hph_bnd hes_le hces63 hpes_ne hpes_bnd
      hct1_le hcc63 hpct1_ne hpct1_bnd hcsRet
      (by subst hrbRet; rfl)
      (by subst hrbRet; rfl)
      (by subst hrbRet; rfl)
      (by subst hrbRet; rfl)
      (by subst hrbRet; rfl)
      (by subst hrbRet; rfl)
      (by subst hrbRet; rfl)
      (by subst hrbRet; rfl)
      (by subst hrbRet; rfl)
      hpa_ok hsa_ok)

private theorem arm9_split_sp_0b60 (sp0 : BitVec 64) :
    (ptsToUninit sp0 0x70 ∗ ptsToUninit (sp0 + 0x78#64) 0x88 ∗ ptsToUninit (sp0 + 0x10f#64) 0x661) =
      (ptsToUninit sp0 0x48 ∗
        ptsToUninit (sp0 + 0x48#64) 0x10 ∗
        ptsToUninit (sp0 + 0x58#64) 8 ∗
        ptsToUninit (sp0 + 0x60#64) 8 ∗
        ptsToUninit (sp0 + 0x68#64) 8 ∗
        ptsToUninit (sp0 + 0x78#64) 8 ∗
        ptsToUninit (sp0 + 0x80#64) 0x10 ∗
        ptsToUninit (sp0 + 0x90#64) 8 ∗
        ptsToUninit (sp0 + 0x98#64) 8 ∗
        ptsToUninit (sp0 + 0xa0#64) 0x10 ∗
        ptsToUninit (sp0 + 0xb0#64) 8 ∗
        ptsToUninit (sp0 + 0xb8#64) 0x28 ∗
        ptsToUninit (sp0 + 0xe0#64) 8 ∗
        ptsToUninit (sp0 + 0xe8#64) 4 ∗
        ptsToUninit (sp0 + 0xec#64) 12 ∗
        ptsToUninit (sp0 + 0xf8#64) 8 ∗
        ptsToUninit (sp0 + 0x10f#64) 0x281 ∗
        ptsToUninit (sp0 + 0x390#64) 8 ∗
        ptsToUninit (sp0 + 0x398#64) 24 ∗
        ptsToUninit (sp0 + 0x3b0#64) 8 ∗
        ptsToUninit (sp0 + 0x3b8#64) 0x3b8) := by
  rw [ptsToUninit_add (addr := sp0) (m := 0x48) (n := 0x28) (by decide),
    ptsToUninit_add (addr := sp0 + 0x48#64) (m := 0x10) (n := 0x18) (by decide),
    ptsToUninit_add (addr := (sp0 + 0x48#64) + 0x10#64) (m := 8) (n := 0x10) (by decide),
    ptsToUninit_add (addr := ((sp0 + 0x48#64) + 0x10#64) + 8#64) (m := 8) (n := 8) (by decide),
    ptsToUninit_add (addr := sp0 + 0x78#64) (m := 8) (n := 0x80) (by decide),
    ptsToUninit_add (addr := (sp0 + 0x78#64) + 8#64) (m := 0x10) (n := 0x70) (by decide),
    ptsToUninit_add (addr := ((sp0 + 0x78#64) + 8#64) + 0x10#64) (m := 8) (n := 0x68) (by decide),
    ptsToUninit_add (addr := (((sp0 + 0x78#64) + 8#64) + 0x10#64) + 8#64) (m := 8) (n := 0x60) (by decide),
    ptsToUninit_add (addr := ((((sp0 + 0x78#64) + 8#64) + 0x10#64) + 8#64) + 8#64) (m := 0x10) (n := 0x50) (by decide),
    ptsToUninit_add (addr := (((((sp0 + 0x78#64) + 8#64) + 0x10#64) + 8#64) + 8#64) + 0x10#64) (m := 8) (n := 0x48) (by decide),
    ptsToUninit_add (addr := ((((((sp0 + 0x78#64) + 8#64) + 0x10#64) + 8#64) + 8#64) + 0x10#64) + 8#64) (m := 0x28) (n := 0x20) (by decide),
    ptsToUninit_add (addr := (((((((sp0 + 0x78#64) + 8#64) + 0x10#64) + 8#64) + 8#64) + 0x10#64) + 8#64) + 0x28#64) (m := 8) (n := 0x18) (by decide),
    ptsToUninit_add (addr := ((((((((sp0 + 0x78#64) + 8#64) + 0x10#64) + 8#64) + 8#64) + 0x10#64) + 8#64) + 0x28#64) + 8#64) (m := 4) (n := 0x14) (by decide),
    ptsToUninit_add (addr := (((((((((sp0 + 0x78#64) + 8#64) + 0x10#64) + 8#64) + 8#64) + 0x10#64) + 8#64) + 0x28#64) + 8#64) + 4#64) (m := 12) (n := 8) (by decide),
    ptsToUninit_add (addr := sp0 + 0x10f#64) (m := 0x281) (n := 0x3e0) (by decide),
    ptsToUninit_add (addr := (sp0 + 0x10f#64) + 0x281#64) (m := 8) (n := 0x3d8) (by decide),
    ptsToUninit_add (addr := ((sp0 + 0x10f#64) + 0x281#64) + 8#64) (m := 24) (n := 0x3c0) (by decide),
    ptsToUninit_add (addr := (((sp0 + 0x10f#64) + 0x281#64) + 8#64) + 24#64) (m := 8) (n := 0x3b8) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, Carbon.sepConj_assoc]

theorem arm9_step_0b60_to_0bb0 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr bufDec ptrRk ptrMk ptrHdr ptrEs ptrCt1 : BitVec 64)
    (capDec capRk capMk capHdr capEs capCt1 : Nat)
    (decPb : PolynomialDecoder) (mid24 pad7 : List (BitVec 8)) (w23 : BitVec 64)
    (pb : V1State) (uc : Ct1Sent (spqrAuthApi F))
    (physAvail slotsAvail pa1 sa1 : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hmid24 : mid24.length = 24)
    (hmid24_eq : mid24 = leBytes64 bufDec ++ leBytes64 (BitVec.ofNat 64 (pbToProtoPolyDecoder decPb).pts.length) ++
      leBytes32 (pbToProtoPolyDecoder decPb).ptsNeeded ++ leBytes32 (pbToProtoPolyDecoder decPb).polys)
    (hpad7 : pad7.length = 7)
    (hdec_le : (pbToProtoPolyDecoder decPb).pts.length ≤ capDec)
    (hdec_c24 : capDec * 24 < 2 ^ 63)
    (hdec_ne : bufDec ≠ 0#64) (hdec_al : bufDec.toNat % 8 = 0)
    (hdec_bnd : bufDec.toNat + capDec * 24 ≤ 2 ^ 64)
    (hw23 : w23 = word64OfBytesLE ([if (pbToProtoPolyDecoder decPb).isComplete then 1#8 else 0#8] ++ pad7) 0)
    (herr_dec : ∀ e, PolyDecoder.fromPb (pbToProtoPolyDecoder decPb) = .ok (.error e) →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hok_dec : ∀ dec, PolyDecoder.fromPb (pbToProtoPolyDecoder decPb) = .ok (.ok dec) →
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
    (hx0 : rb.x0 = ptrHdr) (hx1 : rb.x1 = BitVec.ofNat 64 capRk)
    (hx8 : rb.x8.truncate 32 = BitVec.zeroExtend 32 ((readSlice (leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch) 0 1).getD 0 0#8))
    (hx10 : rb.x10 = BitVec.ofNat 64 capHdr) (hx11 : rb.x11 = ptrMk)
    (hx12 : rb.x12 = BitVec.ofNat 64 capEs) (hx13 : rb.x13 = BitVec.ofNat 64 uc.hdr.length)
    (hx14 : rb.x14 = ptrEs) (hx15 : rb.x15 = BitVec.ofNat 64 uc.es.length)
    (hx16 : rb.x16 = BitVec.ofNat 64 uc.auth.macKey.length)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = bufDec)
    (hx21 : rb.x21 = BitVec.ofNat 64 capDec) (hx22 : rb.x22 = BitVec.ofNat 64 capCt1)
    (hx23 : rb.x23 = w23) (hx24 : rb.x24 = BitVec.ofNat 64 uc.auth.rootKey.length)
    (hx25 : rb.x25 = (rb0.sp - 0x980#64) + 0x250#64)
    (hx26 : rb.x26 = ptrRk) (hx27 : rb.x27 = ptrCt1) (hx28 : rb.x28 = pbPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa_dec : deps.decPhysNeed (pbToProtoPolyDecoder decPb) ≤ pa1)
    (hsa_dec : deps.decSlotsNeed (pbToProtoPolyDecoder decPb) ≤ sa1)
    (hpa_fin : physAvail - statesFromPbPhysNeed deps pb ≤ pa1 - deps.decPhysNeed (pbToProtoPolyDecoder decPb))
    (hsa_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa1 - deps.decSlotsNeed (pbToProtoPolyDecoder decPb)) :
    let sp0 := rb0.sp - 0x980#64
    let dpb := pbToProtoPolyDecoder decPb
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0b60#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x70 ∗
        ptsTo (sp0 + 0x70#64) .full (leBytes64 (BitVec.ofNat 64 capMk)) ∗
        ptsToUninit (sp0 + 0x78#64) 0x88 ∗
        ptsTo (sp0 + 0x100#64) .full ((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ leBytes64 uc.epoch) ∗
        ptsToUninit (sp0 + 0x10f#64) 0x661 ∗
        ptsToUninit (sp0 + 0x770#64) 0x190 ∗
        ptsToUninit (sp0 + 0x900#64) 0x10 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        ptsToUninit pbPtr 0x88 ∗
        ptsToU64 (pbPtr + 0x88#64) .full (BitVec.ofNat 64 capDec) ∗
        ptsTo (pbPtr + 0x90#64) .full mid24 ∗
        ptsToU64 (pbPtr + 0xa8#64) .full w23 ∗
        ptsToUninit (pbPtr + 0xb0#64) 0x30 ∗
        (if capDec = 0 then emp
         else SpqrByteVecSliceOwn m.Block bufDec .full dpb.pts ∗
           ptsToUninit (bufDec + BitVec.ofNat 64 (dpb.pts.length * 24)) ((capDec - dpb.pts.length) * 24) ∗
           m.Block bufDec (capDec * 24)) ∗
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
        m.Heap pa1 sa1)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only []
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound; have hpb_bnd := hb.hpb_bnd
  have _hpb90_bnd : (pbPtr + 0x90#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound hpb_bnd (by decide)
  have _h398_bnd : ((rb0.sp - 0x980#64) + 0x398#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hbuf0 : bufDec.truncate 8 = mid24.getD 0 0#8 := by subst hmid24_eq; rfl
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x0 := ptrHdr, x1 := BitVec.ofNat 64 capRk,
        x10 := BitVec.ofNat 64 capHdr, x11 := ptrMk, x12 := BitVec.ofNat 64 capEs,
        x13 := BitVec.ofNat 64 uc.hdr.length, x14 := ptrEs, x15 := BitVec.ofNat 64 uc.es.length,
        x16 := BitVec.ofNat 64 uc.auth.macKey.length, x19 := sretPtr, x20 := bufDec,
        x21 := BitVec.ofNat 64 capDec, x22 := BitVec.ofNat 64 capCt1, x23 := w23,
        x24 := BitVec.ofNat 64 uc.auth.rootKey.length, x25 := (rb0.sp - 0x980#64) + 0x250#64,
        x26 := ptrRk, x27 := ptrCt1, x28 := pbPtr, x29 := (rb0.sp - 0x980#64) + 0x920#64 } := by
    cases rb; dsimp only at hsp hx0 hx1 hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 ⊢
    subst hsp hx0 hx1 hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx19 hx20 hx21 hx22 hx23 hx24 hx26 hx27 hx28; rw [hx25, hx29]
  conv in regsOwn _ => rw [hrb]
  refine reaches_rw_in (Entails.of_eq (arm9_split_sp_0b60 (rb0.sp - 0x980#64))) (by sep_frame; exact Entails.rfl) ?_
  refine materialize_bytes_in ((rb0.sp - 0x980#64) + 0x398#64) 24 (by sep_frame; exact Entails.rfl)
    fun b398_24 hb398_24 => ?_
  refine Reaches.mono_pre (show _ ⊢ ctx ∗ regsOwn _ ∗ _ by sep_frame; exact Entails.rfl) ?_
  have h360_39 : ((rb0.sp - 0x980#64) + 0x360#64) + 0x39#64 = (rb0.sp - 0x980#64) + 0x399#64 := by
    rw [BitVec.add_assoc]; rfl
  have hcode_box : True ∧ (ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) := ⟨trivial, hcode⟩
  have hsub : ctx ⊢ CodeAtomLoaded arm9PreDec2Atom (shiftStatesAt pl 0x0b60#64) :=
    hcode.trans codeAtomLoaded_arm9PreDec2
  clear hcode
  rw [← shiftStatesAt_addr pl (id := arm9PreDec2Atom.id) 0x0b60#64 0x0000#64 0x0b60#64]
  sym_steps to 0x0020
  have hbuf0' : (bufDec.truncate 32).truncate 8 = mid24.getD 0 0#8 := by
    rw [show (bufDec.truncate 32).truncate 8 = bufDec.truncate 8 by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]]
    exact hbuf0
  try rw [hbuf0']
  try rw [hbuf0]
  set ws398_1 := writeSlice b398_24 0 [mid24.getD 0 0#8]
  have hws398_1 : ws398_1.length = 24 := by
    rw [Carbon.Pure.writeSlice_length (by simp [hb398_24]), hb398_24]
  sym_steps to 0x0044
  set ws398_2 := writeSlice ws398_1 1 (leBytes128 (word128OfBytesLE (readSlice mid24 1 16) 0))
  have hws398_2 : ws398_2.length = 24 := by
    rw [Carbon.Pure.writeSlice_length (by simp [hws398_1]), hws398_1]
  sym_steps to 0x0050
  rw [shiftStatesAt_addr pl (id := arm9PreDec2Atom.id) 0x0b60#64 0x0050#64 0x0bb0#64]
  clear hsub
  have hcode := hcode_box.2
  dsimp only [ws398_2, ws398_1]
  rw [writeSlice_b0_q1_x16_of_24 b398_24 mid24 hb398_24 (by omega),
    List.take_of_length_le (Nat.le_of_eq hmid24), hx8]
  subst hmid24_eq
  have h390_bnd : ((rb0.sp - 0x980#64) + 0x390#64).toNat + 0x28 ≤ 2 ^ 64 :=
    add_ofNat_bound hsp0_bnd (by decide)
  have ⟨hm_w23_sp, _⟩ := merge_u8_pad7 (((rb0.sp - 0x980#64) + 0x390#64) + 0x20#64)
    (if (pbToProtoPolyDecoder decPb).isComplete then 1#8 else 0#8) pad7 hpad7
  rw [← hw23] at hm_w23_sp
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm_w23_sp
  have hpack_dec := pack_protoPolyDec_at m.Block ((rb0.sp - 0x980#64) + 0x390#64) bufDec capDec
    (pbToProtoPolyDecoder decPb) pad7 w23 h390_bnd hpad7 hdec_le hdec_c24 hdec_ne hdec_al hdec_bnd
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using hm_w23_sp)
  dsimp only [ptsToU64] at hpack_dec ⊢
  refine reaches_rw_in hpack_dec (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in
    (by dsimp only [ptsToU64] at *; exact arm9_bupd_pb_some pbPtr bufDec w23 capDec (pbToProtoPolyDecoder decPb))
    (by sep_frame; exact Entails.rfl) ?_
  refine with_cur_rb fun rbCur hrbCur => ?_
  have hcsCur : CsStatesFrame rb0 rbCur := by subst hrbCur; exact csStatesFrame_step hcsF _
  exact Reaches.mono_pre (by sep_perm)
    (arm9_call_dec_0bb0 deps rb0 rbCur pbPtr sretPtr ptrRk ptrMk ptrHdr ptrEs ptrCt1
      capRk capMk capHdr capEs capCt1 decPb pb uc physAvail slotsAvail pa1 sa1
      hpl hcode hb herr_dec hok_dec
      hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
      hh_le hch63 hph_ne hph_bnd hes_le hces63 hpes_ne hpes_bnd
      hct1_le hcc63 hpct1_ne hpct1_bnd hcsCur
      (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
      (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
      (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
      (by subst hrbCur; rfl) (by subst hrbCur; rfl)
      hpa_dec hsa_dec hpa_fin hsa_fin)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm9f
