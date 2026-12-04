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
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm9e
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm9f
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 9 `0x0afc` Entry (`StatesFromPbArm9g`)

Proves `arm9_after_ct1_0afc_some` (`0x0afc..0x0b60` -> `arm9_step_0b60_to_0bb0`) for jump-table Arm `9`
in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm9g

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepExists_sepConj_left sepExists_sepConj_right
  ptsToUninit_add
)
open Carbon.Pure (readSlice writeSlice)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error V1State States PolyDecoder PolynomialDecoder
  pbToProtoPolyDecoder spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecSliceOwn AuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (Ct1SentResultOwn UnchunkedCt1SentOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  statesFromPbAtom SpqrStatesFromPbPlacement SpqrStatesFromPbDeps
  add_ofNat_bound ofNat64_ne_nicheMinus1 ptsTo_leBytes64_pair
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (
  cmn_minus1_beq_iff reaches_bupd_in reaches_rw_in open_byteVec_in
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (
  shiftStatesAt shiftStatesAt_addr flatMap_leBytes32_len statesCodeAtomLoaded_subslice
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  open_spqrErr_3u64_in statesFromPbPhysNeed statesFromPbSlotsNeed statesSubStackNeed
  CsStatesFrame StatesCalleeSavedSlots StatesPostGoal csStatesFrame_step
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ArmEntryBounds materialize_bytes_in)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm9e (
  writeSlice_0_then_7_of_15 arm9_bupd_err_910 arm9_err_1438_some
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm9f (
  arm9_bupd_pb_some arm9_bupd_ok_some_770 arm9_step_0b60_to_0bb0
)

private def arm9PreDec1Words : List (BitVec 32) :=
  [0xf943bbe1#32, 0xf943bffa#32, 0xf943c3f8#32, 0xf943c7e8#32, 0xb100043f#32, 0xf9003be8#32, 0x54004900#32,
   0xf84d1368#32, 0xf943cbeb#32, 0xb10006bf#32, 0xf943cff0#32, 0xf943d3ea#32, 0x910023f1#32, 0xf943d7e0#32,
   0xf943dbed#32, 0xf943dfec#32, 0xf943e3ee#32, 0xf943e7ef#32, 0xf943f7e9#32, 0xf943ebf6#32, 0xf943effb#32,
   0xf90083e8#32, 0x395f83e8#32, 0xf80ff229#32, 0x54007aa0#32]

private def arm9PreDec1Atom : CodeAtom :=
  { id := { unit := "_spqr_arm9PreDec1", idx := 0 }, align := 4,
    bytes := arm9PreDec1Words.flatMap leBytes32, relocs := [] }

set_option maxRecDepth 65536 in
private theorem codeAtomLoaded_arm9PreDec1 {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded arm9PreDec1Atom (shiftStatesAt pl 0x0afc#64) :=
  statesCodeAtomLoaded_subslice (off := 0x0afc) (nw := 25) (by omega) rfl rfl
    (flatMap_leBytes32_len arm9PreDec1Words) (by decide) (by omega) (by decide)

private theorem with_cur_rb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : (rbCur : MachineRegs) → rbCur = rb → Reaches onExit pc (ctx ∗ regsOwn rbCur ∗ P) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  hk rb rfl

private theorem arm9_after_ct1_0afc_some_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr bufDec : BitVec 64)
    (capDec : Nat) (decPb : PolynomialDecoder) (mid24 pad7 : List (BitVec 8)) (w23 : BitVec 64)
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
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = bufDec)
    (hx21 : rb.x21 = BitVec.ofNat 64 capDec)
    (hx22 : rb.x22 = BitVec.ofNat 64 (pbToProtoPolyDecoder decPb).pts.length)
    (hx23 : rb.x23 = w23) (hx25 : rb.x25 = (rb0.sp - 0x980#64) + 0x250#64)
    (hx27 : rb.x27 = (rb0.sp - 0x980#64) + 0x710#64) (hx28 : rb.x28 = pbPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa_dec : deps.decPhysNeed (pbToProtoPolyDecoder decPb) ≤ pa1)
    (hsa_dec : deps.decSlotsNeed (pbToProtoPolyDecoder decPb) ≤ sa1)
    (hpa_fin : physAvail - statesFromPbPhysNeed deps pb ≤ pa1 - deps.decPhysNeed (pbToProtoPolyDecoder decPb))
    (hsa_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa1 - deps.decSlotsNeed (pbToProtoPolyDecoder decPb)) :
    let sp0 := rb0.sp - 0x980#64
    let dpb := pbToProtoPolyDecoder decPb
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0afc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x770 ∗
        UnchunkedCt1SentOwn m.Block (sp0 + 0x770#64) .full uc ∗
        ptsToUninit (sp0 + 0x7f0#64) 0x120 ∗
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
        m.Heap pa1 sa1)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only []
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound
  have _h7e0_bnd : ((rb0.sp - 0x980#64) + 0x7e0#64).toNat + 16 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have _h100_bnd : ((rb0.sp - 0x980#64) + 0x100#64).toNat + 15 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hcapDec63 : capDec < 2 ^ 63 := by omega
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x19 := sretPtr, x20 := bufDec,
        x21 := BitVec.ofNat 64 capDec, x22 := BitVec.ofNat 64 (pbToProtoPolyDecoder decPb).pts.length,
        x23 := w23, x25 := (rb0.sp - 0x980#64) + 0x250#64,
        x27 := (rb0.sp - 0x980#64) + 0x710#64, x28 := pbPtr,
        x29 := (rb0.sp - 0x980#64) + 0x920#64 } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx22 hx23 hx25 hx27 hx28 hx29 ⊢
    subst hsp hx19 hx20 hx21 hx22 hx23 hx28; rw [hx25, hx27, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [UnchunkedCt1SentOwn, AuthenticatorOwn]
  refine Reaches.mono_pre
    (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x80 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; try exact Entails.rfl)
    (Reaches.pure_left fun _ => ?_)
  refine Reaches.mono_pre
    (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x30 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; try exact Entails.rfl)
    (Reaches.pure_left fun _ => ?_)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine open_byteVec_in m ((rb0.sp - 0x980#64) + 0x770#64) uc.auth.rootKey (by sep_frame; exact Entails.rfl)
    fun capRk ptrRk _ hrk_le hcrk63 hprk_ne hprk_bnd => ?_
  refine open_byteVec_in m ((rb0.sp - 0x980#64) + 0x788#64) uc.auth.macKey (by sep_frame; exact Entails.rfl)
    fun capMk ptrMk _ hmk_le hcmk63 hpmk_ne hpmk_bnd => ?_
  refine open_byteVec_in m ((rb0.sp - 0x980#64) + 0x7a0#64) uc.hdr (by sep_frame; exact Entails.rfl)
    fun capHdr ptrHdr _ hh_le hch63 hph_ne hph_bnd => ?_
  refine open_byteVec_in m ((rb0.sp - 0x980#64) + 0x7b8#64) uc.es (by sep_frame; exact Entails.rfl)
    fun capEs ptrEs _ hes_le hces63 hpes_ne hpes_bnd => ?_
  refine open_byteVec_in m ((rb0.sp - 0x980#64) + 0x7d0#64) uc.ct1 (by sep_frame; exact Entails.rfl)
    fun capCt1 ptrCt1 _ hct1_le hcc63 hpct1_ne hpct1_bnd => ?_
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hm_7e0 : (ptsToU64 ((rb0.sp - 0x980#64) + 0x7e0#64) .full (BitVec.ofNat 64 uc.ct1.length) ∗
      ptsToU64 ((rb0.sp - 0x980#64) + 0x7e8#64) .full uc.epoch) =
      ptsTo ((rb0.sp - 0x980#64) + 0x7e0#64) .full
        (leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch) := by
    rw [ptsTo_leBytes64_pair, BitVec.add_assoc]; rfl
  refine reaches_rw_in (Entails.of_eq hm_7e0) (by sep_frame; exact Entails.rfl) ?_
  generalize hct1Ep16_eq : (leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch) = ct1Ep16
  have hct1Ep16 : ct1Ep16.length = 16 := by subst hct1Ep16_eq; simp
  have hm_7f0 : ptsToUninit ((rb0.sp - 0x980#64) + 0x7f0#64) 0x120 =
      (ptsToUninit ((rb0.sp - 0x980#64) + 0x7f0#64) 0x110 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x900#64) 0x10) := by
    rw [ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0x7f0#64) (m := 0x110) (n := 0x10) (by decide),
      BitVec.add_assoc]; rfl
  have hm_sp770 : ptsToUninit (rb0.sp - 0x980#64) 0x770 =
      (ptsToUninit (rb0.sp - 0x980#64) 0x70 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x70#64) 8 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x78#64) 0x88 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x100#64) 15 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x10f#64) 0x661) := by
    rw [ptsToUninit_add (addr := rb0.sp - 0x980#64) (m := 0x70) (n := 0x700) (by decide),
      ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0x70#64) (m := 8) (n := 0x6f8) (by decide),
      ptsToUninit_add (addr := ((rb0.sp - 0x980#64) + 0x70#64) + 8#64) (m := 0x88) (n := 0x670) (by decide),
      ptsToUninit_add (addr := (((rb0.sp - 0x980#64) + 0x70#64) + 8#64) + 0x88#64) (m := 15) (n := 0x661) (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_rw_in (Entails.of_eq hm_sp770) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_rw_in (Entails.of_eq hm_7f0) (by sep_frame; exact Entails.rfl) ?_
  refine materialize_bytes_in ((rb0.sp - 0x980#64) + 0x100#64) 15 (by sep_frame; exact Entails.rfl)
    fun b100_15 hb100_15 => ?_
  refine Reaches.mono_pre (show _ ⊢ ctx ∗ regsOwn _ ∗ _ by sep_frame; exact Entails.rfl) ?_
  have h710_d1 : ((rb0.sp - 0x980#64) + 0x710#64) + 0xd1#64 = (rb0.sp - 0x980#64) + 0x7e1#64 := by
    rw [BitVec.add_assoc]; rfl
  have hcode_box : True ∧ (ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) := ⟨trivial, hcode⟩
  have hsub : ctx ⊢ CodeAtomLoaded arm9PreDec1Atom (shiftStatesAt pl 0x0afc#64) :=
    hcode.trans codeAtomLoaded_arm9PreDec1
  clear hcode
  rw [← shiftStatesAt_addr pl (id := arm9PreDec1Atom.id) 0x0afc#64 0x0000#64 0x0afc#64]
  sym_steps to 0x0018
  sym_branch hbr_err
  · exact False.elim (ofNat64_ne_nicheMinus1 hcrk63 ((cmn_minus1_beq_iff _).mp hbr_err))
  · sym_steps to 0x0058
    set ws100 := writeSlice b100_15 0 (leBytes64 (word64OfBytesLE (readSlice ct1Ep16 1 8) 0))
    have hws100 : ws100.length = 15 := by
      rw [Carbon.Pure.writeSlice_length (by simp [hb100_15]), hb100_15]
    sym_steps to 0x0060
    sym_branch hbr_none
    · exact False.elim (ofNat64_ne_nicheMinus1 hcapDec63 ((cmn_minus1_beq_iff _).mp hbr_none))
    · rw [shiftStatesAt_addr pl (id := arm9PreDec1Atom.id) 0x0afc#64 0x0064#64 0x0b60#64]
      clear hsub
      have hcode := hcode_box.2
      dsimp only [ws100]
      subst hct1Ep16_eq
      rw [writeSlice_0_then_7_of_15 b100_15 (BitVec.ofNat 64 uc.ct1.length) uc.epoch hb100_15]
      refine reaches_bupd_in
        (by dsimp only [ptsToU64] at *
            exact arm9_bupd_ok_some_770 (rb0.sp - 0x980#64) ptrRk ptrMk ptrHdr ptrEs ptrCt1
              capRk capMk capHdr capEs capCt1 uc.auth.rootKey.length uc.auth.macKey.length
              uc.hdr.length uc.es.length uc.ct1.length uc.epoch)
        (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      refine with_cur_rb fun rbMid hrbMid => ?_
      have hcsMid : CsStatesFrame rb0 rbMid := by subst hrbMid; exact csStatesFrame_step hcsF _
      exact Reaches.mono_pre (by dsimp only [ptsToU64]; sep_perm)
        (arm9_step_0b60_to_0bb0 deps rb0 rbMid pbPtr sretPtr bufDec ptrRk ptrMk ptrHdr ptrEs ptrCt1
          capDec capRk capMk capHdr capEs capCt1 decPb mid24 pad7 w23 pb uc physAvail slotsAvail pa1 sa1
          hpl hcode hb hmid24 hmid24_eq hpad7 hdec_le hdec_c24 hdec_ne hdec_al hdec_bnd hw23
          herr_dec hok_dec hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
          hh_le hch63 hph_ne hph_bnd hes_le hces63 hpes_ne hpes_bnd
          hct1_le hcc63 hpct1_ne hpct1_bnd hcsMid
          (by subst hrbMid; rfl) (by subst hrbMid; rfl) (by subst hrbMid; rfl)
          (by subst hrbMid
              apply BitVec.eq_of_getLsbD_eq; intro i hi
              simp [hi])
          (by subst hrbMid; rfl) (by subst hrbMid; rfl) (by subst hrbMid; rfl)
          (by subst hrbMid; rfl) (by subst hrbMid; rfl) (by subst hrbMid; rfl)
          (by subst hrbMid; rfl) (by subst hrbMid; rfl) (by subst hrbMid; rfl)
          (by subst hrbMid; rfl) (by subst hrbMid; rfl) (by subst hrbMid; rfl)
          (by subst hrbMid; rfl) (by subst hrbMid; rfl) (by subst hrbMid; rfl)
          (by subst hrbMid; rfl) (by subst hrbMid; rfl) (by subst hrbMid; rfl)
          hpa_dec hsa_dec hpa_fin hsa_fin)

theorem arm9_after_ct1_0afc_some {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr bufDec : BitVec 64)
    (capDec : Nat) (decPb : PolynomialDecoder) (pad7 : List (BitVec 8)) (w23 : BitVec 64)
    (pb : V1State) (u : V1State.Unchunked.Ct1Sent)
    (physAvail slotsAvail pa1 sa1 : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hpad7 : pad7.length = 7)
    (hdec_le : (pbToProtoPolyDecoder decPb).pts.length ≤ capDec)
    (hdec_c24 : capDec * 24 < 2 ^ 63)
    (hdec_ne : bufDec ≠ 0#64) (hdec_al : bufDec.toNat % 8 = 0)
    (hdec_bnd : bufDec.toNat + capDec * 24 ≤ 2 ^ 64)
    (hw23 : w23 = word64OfBytesLE ([if (pbToProtoPolyDecoder decPb).isComplete then 1#8 else 0#8] ++ pad7) 0)
    (herr_ct1 : ∀ err, Ct1Sent.from_pb (spqrAuthApi F) u = .error (.err err) →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (herr_dec : ∀ uc e, Ct1Sent.from_pb (spqrAuthApi F) u = .ok uc →
      PolyDecoder.fromPb (pbToProtoPolyDecoder decPb) = .ok (.error e) →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hok_dec : ∀ uc dec, Ct1Sent.from_pb (spqrAuthApi F) u = .ok uc →
      PolyDecoder.fromPb (pbToProtoPolyDecoder decPb) = .ok (.ok dec) →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb =
        .ok (.ct1Acknowledged { uc := uc, receiving_ek := dec }))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = bufDec)
    (hx21 : rb.x21 = BitVec.ofNat 64 capDec)
    (hx22 : rb.x22 = BitVec.ofNat 64 (pbToProtoPolyDecoder decPb).pts.length)
    (hx23 : rb.x23 = w23) (hx25 : rb.x25 = (rb0.sp - 0x980#64) + 0x250#64)
    (hx27 : rb.x27 = (rb0.sp - 0x980#64) + 0x710#64) (hx28 : rb.x28 = pbPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa_dec : deps.decPhysNeed (pbToProtoPolyDecoder decPb) ≤ pa1)
    (hsa_dec : deps.decSlotsNeed (pbToProtoPolyDecoder decPb) ≤ sa1)
    (hpa_fin : physAvail - statesFromPbPhysNeed deps pb ≤ pa1 - deps.decPhysNeed (pbToProtoPolyDecoder decPb))
    (hsa_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa1 - deps.decSlotsNeed (pbToProtoPolyDecoder decPb)) :
    let sp0 := rb0.sp - 0x980#64
    let dpb := pbToProtoPolyDecoder decPb
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0afc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x770 ∗
        Ct1SentResultOwn (F := F) m.Block (sp0 + 0x770#64) .full (Ct1Sent.from_pb (spqrAuthApi F) u) ∗
        ptsToUninit (sp0 + 0x7f0#64) 0x120 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        ptsToUninit pbPtr 0x88 ∗
        ptsToU64 (pbPtr + 0x88#64) .full (BitVec.ofNat 64 capDec) ∗
        ptsTo (pbPtr + 0x90#64) .full
          (leBytes64 bufDec ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length) ++
            leBytes32 dpb.ptsNeeded ++ leBytes32 dpb.polys) ∗
        ptsToU64 (pbPtr + 0xa8#64) .full w23 ∗
        ptsToUninit (pbPtr + 0xb0#64) 0x30 ∗
        (if capDec = 0 then emp
         else SpqrByteVecSliceOwn m.Block bufDec .full dpb.pts ∗
           ptsToUninit (bufDec + BitVec.ofNat 64 (dpb.pts.length * 24)) ((capDec - dpb.pts.length) * 24) ∗
           m.Block bufDec (capDec * 24)) ∗
        m.Heap pa1 sa1)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only []
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound; have hpb_bnd := hb.hpb_bnd
  have hcapDec63 : capDec < 2 ^ 63 := by omega
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x19 := sretPtr, x20 := bufDec,
        x21 := BitVec.ofNat 64 capDec, x22 := BitVec.ofNat 64 (pbToProtoPolyDecoder decPb).pts.length,
        x23 := w23, x25 := (rb0.sp - 0x980#64) + 0x250#64,
        x27 := (rb0.sp - 0x980#64) + 0x710#64, x28 := pbPtr,
        x29 := (rb0.sp - 0x980#64) + 0x920#64 } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx22 hx23 hx25 hx27 hx28 hx29 ⊢
    subst hsp hx19 hx20 hx21 hx22 hx23 hx28; rw [hx25, hx27, hx29]
  conv in regsOwn _ => rw [hrb]
  rcases hres : Ct1Sent.from_pb (spqrAuthApi F) u with ⟨err | p⟩ | uc
  · dsimp only [Ct1SentResultOwn]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun tail96 => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x80 ≤ 2 ^ 64 ∧ tail96.length = 96⌝ ∗ _ by
        sep_frame; try exact Entails.rfl)
      (Reaches.pure_left fun ⟨_, htail96⟩ => ?_)
    refine Reaches.mono_pre (show _ ⊢ ctx ∗ regsOwn _ ∗ _ by sep_frame; exact Entails.rfl) ?_
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine open_spqrErr_3u64_in ((rb0.sp - 0x980#64) + 0x778#64) err (by sep_frame; exact Entails.rfl)
      fun w0 w1 w2 => ?_
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rw [ptsToUninit_add (addr := rb0.sp - 0x980#64) (m := 0x70) (n := 0x700) (by decide),
      ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0x70#64) (m := 8) (n := 0x6f8) (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sym_steps to 0x0b14
    sym_branch hbr
    sym_steps to 0x1438
    refine with_cur_rb fun rbCur hrbCur => ?_
    refine reaches_bupd_in (arm9_bupd_err_910 (rb0.sp - 0x980#64) w0 w1 w2 tail96 htail96)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (arm9_bupd_pb_some pbPtr bufDec w23 capDec (pbToProtoPolyDecoder decPb))
      (by sep_frame; exact Entails.rfl) ?_
    have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
    have hpa_e : physAvail - statesFromPbPhysNeed deps pb ≤ pa1 := by omega
    have hsa_e : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa1 := by omega
    have hcsCur : CsStatesFrame rb0 rbCur := by subst hrbCur; exact csStatesFrame_step hcsF _
    exact Reaches.mono_pre (by subst hrbCur; dsimp only []; sep_perm)
      (arm9_err_1438_some deps rb0 rbCur pbPtr sretPtr bufDec capDec
        (pbToProtoPolyDecoder decPb).pts pb err physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps) pa1 sa1
        hpl hcode hb.hsp0 hb.hsp980 hb.hsret_bnd hsn (herr_ct1 err hres)
        hdec_le hdec_c24 hdec_ne hdec_al hdec_bnd hcsCur
        (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
        (by subst hrbCur; rfl) (by subst hrbCur; rfl) hpa_e hsa_e)
  · dsimp only [Ct1SentResultOwn]
    exact Reaches.mono_pre (P' := ⌜False⌝ ∗ emp) (by sep_frame)
      (Reaches.pure_left False.elim)
  · dsimp only [Ct1SentResultOwn]
    exact arm9_after_ct1_0afc_some_ok deps rb0 _ pbPtr sretPtr bufDec capDec decPb
      (leBytes64 bufDec ++ leBytes64 (BitVec.ofNat 64 (pbToProtoPolyDecoder decPb).pts.length) ++
        leBytes32 (pbToProtoPolyDecoder decPb).ptsNeeded ++ leBytes32 (pbToProtoPolyDecoder decPb).polys)
      pad7 w23 pb uc physAvail slotsAvail pa1 sa1 hpl hcode hb (by simp) rfl hpad7
      hdec_le hdec_c24 hdec_ne hdec_al hdec_bnd hw23
      (fun e => herr_dec uc e hres) (fun dec => hok_dec uc dec hres)
      (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hpa_dec hsa_dec hpa_fin hsa_fin

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm9g
