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
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm6a
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm6b
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm6c
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm6d
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 6: `HeaderReceived` (`StatesFromPbArm6`)

Proves jump-table Arm `6` (`0x0594`, `Some(InnerState::HeaderReceived(v))`, 273 arm-local insns)
in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm6

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs emp ptsTo ptsToU64 ptsToUninit regsOwn
  StackBelow Reaches emp_sepConj sepExists_intro sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator PolynomialDecoder V1State States
  spqrPolyApi spqrAuthApi pbToProtoPolyDecoder HEADER_SIZE ENCAPSULATION_KEY_SIZE
  decoderFromPbStateDecode)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  ProtoAuthenticatorOwn ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn OptPolyDecoderPBOwn
  PolynomialDecoderPBOwn UnchunkedHeaderReceivedPBOwn OptUnchunkedHeaderReceivedPBOwn
  ChunkedHeaderReceivedPBOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbPlacement
  SpqrStatesFromPbDeps inlineAuthPhysCost inlineAuthSlotsCost OptAuthMaxOk V1StateAuthMaxOk
  add_ofNat_bound ofNat64_ne_nicheMinus1)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (reaches_bupd_in reaches_rw_in
  reaches_merge_uninit_in open_byteVec_in forget_u64 cmp_bne_ne cmp_bne_eq_of_lt
  cmn_minus1_beq_iff jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (optInlineAuthPhys optInlineAuthSlots
  optDecPhys optDecSlots statesFromPbPhysNeed statesFromPbSlotsNeed statesSubStackNeed
  CsStatesFrame StatesCalleeSavedSlots StatesPostGoal csStatesFrame_step)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ArmEntryRegs ArmEntryBounds)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm6a (u64_pair32_eq u64_u8_pad7_eq)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm6b (open_4u64_in open_5u64_in open_9u64_in
  forget_pb15 RecvEkDropOwn arm6_err_11f0 arm6_err_12a4 arm6_err_1244_auth arm6_err_1078
  arm6_free_hdr_0624 arm6_err_05cc_auth)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm6c (Arm6PostCloneErrStack arm6_err_2894
  arm6_call_dec_258c)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm6d (bfi_lsr8_reconstruct Arm6AuthStack
  Arm6AuthCont arm6_auth_0eac)

private theorem ptsNeeded_240_eq {w : BitVec 32}
    (h : (w == BitVec.truncate 32 0x240#64) = true) : w = 0x240#32 :=
  beq_iff_eq.mp h

private theorem ptsNeeded_240_ne {w : BitVec 32}
    (h : (w == BitVec.truncate 32 0x240#64) = false) : w ≠ 0x240#32 := by
  rintro rfl; exact absurd h (by decide)

section Arm6
variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}

/-! ## 1. Entry Dispatch Helpers (`0x0594`, `0x0e90`) -/

private theorem pack_recvEkDrop_some (m : MallocngIface onExit pl) (d : PolynomialDecoder)
    (capPts : Nat) (bufPts : BitVec 64)
    (hle : (pbToProtoPolyDecoder d).pts.length ≤ capPts) (hcap24 : capPts * 24 < 2 ^ 63)
    (hbuf_ne : bufPts ≠ 0#64) (hbuf_al : bufPts.toNat % 8 = 0) (hbuf_bnd : bufPts.toNat + capPts * 24 ≤ 2 ^ 64) :
    (if capPts = 0 then emp else SpqrByteVecSliceOwn m.Block bufPts .full (pbToProtoPolyDecoder d).pts ∗
      ptsToUninit (bufPts + BitVec.ofNat 64 ((pbToProtoPolyDecoder d).pts.length * 24))
        ((capPts - (pbToProtoPolyDecoder d).pts.length) * 24) ∗
      m.Block bufPts (capPts * 24)) ⊢
      RecvEkDropOwn m (some d) (BitVec.ofNat 64 capPts) bufPts
        (BitVec.ofNat 64 (pbToProtoPolyDecoder d).pts.length) := by
  dsimp only [RecvEkDropOwn]
  refine Entails.trans ?_ (sepExists_intro _ capPts)
  exact pure_sepConj_intro_left ⟨rfl, rfl, hle, hcap24, hbuf_ne, hbuf_al, hbuf_bnd⟩ Entails.rfl

private theorem arm6_uc_none_0594 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr w10 w18 w20 w28 w30 w38 w40 w48 w50 : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.HeaderReceived) (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hr : ArmEntryRegs rb0 rb pbPtr sretPtr)
    (herr_sd : (∀ d, v.receivingEk = some d → d.ptsNeeded = 0x240#32) →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (herr_md : ∀ d, v.receivingEk = some d → d.ptsNeeded ≠ 0x240#32 →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode)) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0594#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x910 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        ptsToUninit pbPtr 8 ∗ ptsToU64 (pbPtr + 8#64) .full vecNoneNicheWord ∗
        ptsToU64 (pbPtr + 0x10#64) .full w10 ∗ ptsToU64 (pbPtr + 0x18#64) .full w18 ∗
        ptsToU64 (pbPtr + 0x20#64) .full w20 ∗ ptsToU64 (pbPtr + 0x28#64) .full w28 ∗
        ptsToU64 (pbPtr + 0x30#64) .full w30 ∗ ptsToU64 (pbPtr + 0x38#64) .full w38 ∗
        ptsToU64 (pbPtr + 0x40#64) .full w40 ∗ ptsToU64 (pbPtr + 0x48#64) .full w48 ∗
        ptsToU64 (pbPtr + 0x50#64) .full w50 ∗
        OptPolyDecoderPBOwn m.Block (pbPtr + 0x58#64) .full v.receivingEk ∗
        ptsToUninit (pbPtr + 0x80#64) 96 ∗ m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have hpb_al := hb.hpb_al; have hpb_bnd := hb.hpb_bnd
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    have hsp := hr.hsp; have hx19 := hr.hx19; have hx28 := hr.hx28; have hx29 := hr.hx29
    cases rb; dsimp only [sp0] at hsp hx19 hx28 hx29 ⊢; subst hsp hx19 hx28; rw [hx29]
  conv in regsOwn _ => rw [hrb]
  rcases hrek : v.receivingEk with _ | d
  · dsimp only [OptPolyDecoderPBOwn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun tail32 => Reaches.mono_pre
      (show _ ⊢ ⌜(pbPtr + 0x58#64).toNat + 0x28 ≤ 2 ^ 64 ∧ tail32.length = 32⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨_, ht32⟩ => ?_)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine open_4u64_in (pbPtr + 0x60#64) tail32 ht32 (by sep_frame; exact Entails.rfl) fun w60 w68 w70 w78 => ?_
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sym_steps to 0x05bc; sym_branch hbr_none
    sym_steps to 0x0e94; sym_branch hbr_uc
    refine forget_pb15 pbPtr vecNoneNicheWord w10 w18 w20 w28 w30 w38 w40 w48 w50
      vecNoneNicheWord w60 w68 w70 w78 (by sep_frame; exact Entails.rfl) ?_
    have hnone_drop : emp ⊢ RecvEkDropOwn m none vecNoneNicheWord w60 w68 := Carbon.pure_intro rfl
    exact jump_join (arm6_err_11f0 deps rb0 _ pbPtr sretPtr vecNoneNicheWord w60 w68 none pb
      physAvail slotsAvail hpl hcode hb (herr_sd fun _ h => by simp [hrek] at h)
      (csStatesFrame_step hr.csF _) rfl rfl rfl rfl rfl)
      (by sep_rw [← emp_sepConj (ptsToUninit pbPtr 0xe0)]; sep_rw [hnone_drop]; dsimp only [sp0]; sep_perm)
  · dsimp only [OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, ProtoPolyDecoderOwn, SpqrNestedByteVecOwn]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right, ↓reduceIte]
    refine Reaches.exists_left fun pad7 => Reaches.exists_left fun capPts => Reaches.exists_left fun bufPts => ?_
    set dpb := pbToProtoPolyDecoder d
    refine Reaches.mono_pre (show _ ⊢ ⌜((pbPtr + 0x58#64).toNat + 0x28 ≤ 2 ^ 64 ∧ pad7.length = 7) ∧
      (pbPtr + 0x58#64).toNat + 24 ≤ 2 ^ 64 ∧ dpb.pts.length ≤ capPts ∧ capPts * 24 < 2 ^ 63 ∧
      bufPts ≠ 0#64 ∧ bufPts.toNat % 8 = 0 ∧ bufPts.toNat + capPts * 24 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨⟨_, hpad7⟩, _, hle, hcap24, hbuf_ne, hbuf_al, hbuf_bnd⟩ => ?_)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    obtain ⟨hu8_eq, _⟩ := u64_u8_pad7_eq (pbPtr + 0x78#64) (if dpb.isComplete then 1#8 else 0#8) pad7 hpad7
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hu8_eq
    refine reaches_rw_in (Entails.of_eq (u64_pair32_eq (pbPtr + 0x70#64) dpb.ptsNeeded dpb.polys))
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (Entails.of_eq hu8_eq) (by sep_frame; exact Entails.rfl) ?_
    set w70 := word64OfBytesLE (leBytes32 dpb.ptsNeeded ++ leBytes32 dpb.polys) 0
    set w78 := word64OfBytesLE ((if dpb.isComplete then 1#8 else 0#8) :: pad7) 0
    sym_steps to 0x05bc; sym_branch hbr_none
    · exact False.elim (ofNat64_ne_nicheMinus1 (by omega) ((cmn_minus1_beq_iff _).mp hbr_none))
    · refine reaches_rw_in (Entails.of_eq (u64_pair32_eq (pbPtr + 0x70#64) dpb.ptsNeeded dpb.polys).symm)
        (by sep_frame; exact Entails.rfl) ?_
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sym_steps to 0x05c8
      refine reaches_rw_in (Entails.of_eq (u64_pair32_eq (pbPtr + 0x70#64) dpb.ptsNeeded dpb.polys))
        (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine forget_pb15 pbPtr vecNoneNicheWord w10 w18 w20 w28 w30 w38 w40 w48 w50
        (BitVec.ofNat 64 capPts) bufPts (BitVec.ofNat 64 dpb.pts.length) w70 w78 (by sep_frame; exact Entails.rfl) ?_
      sym_branch hbr_pts
      · have hptsN : d.ptsNeeded = 0x240#32 := ptsNeeded_240_eq hbr_pts
        sym_steps to 0x0e94; sym_branch hbr_uc
        have hsome_drop := pack_recvEkDrop_some m d capPts bufPts hle hcap24 hbuf_ne hbuf_al hbuf_bnd
        exact jump_join (arm6_err_11f0 deps rb0 _ pbPtr sretPtr (BitVec.ofNat 64 capPts) bufPts
          (BitVec.ofNat 64 dpb.pts.length) (some d) pb physAvail slotsAvail hpl hcode hb
          (herr_sd fun _ h => Option.some.inj (hrek.symm.trans h) ▸ hptsN)
          (csStatesFrame_step hr.csF _) rfl rfl rfl rfl rfl)
          (by sep_rw [hsome_drop]; dsimp only [sp0]; sep_perm)
      · have hptsNe : d.ptsNeeded ≠ 0x240#32 := ptsNeeded_240_ne hbr_pts
        sym_steps to 0x05d0; sym_branch hbr_uc
        exact jump_join (arm6_err_1078 deps rb0 _ pbPtr sretPtr bufPts capPts dpb.pts pb physAvail slotsAvail
          hpl hcode hb (herr_md d hrek hptsNe) hle hcap24 hbuf_ne hbuf_al hbuf_bnd
          (csStatesFrame_step hr.csF _) rfl rfl rfl rfl rfl) (by dsimp only [sp0]; sep_perm)

private theorem arm6_at_0e90_auth_none (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrHdr w58 w60 w68 : BitVec 64)
    (hdr : List (BitVec 8)) (capHdr : Nat) (opt : Option PolynomialDecoder)
    (pb : V1State) (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hhdr_le : hdr.length ≤ capHdr) (hchdr63 : capHdr < 2 ^ 63)
    (hphdr_ne : ptrHdr ≠ 0#64) (hphdr_bnd : ptrHdr.toNat + capHdr ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx0 : rb.x0 = ptrHdr) (hx1 : rb.x1 = BitVec.ofNat 64 capHdr)
    (hx11 : rb.x11 = BitVec.ofNat 64 hdr.length) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = w60) (hx23 : rb.x23 = w68) (hx24 : rb.x24 = vecNoneNicheWord) (hx27 : rb.x27 = w58) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0e90#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x910 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        (if capHdr = 0 then emp else ptsTo ptrHdr .full hdr ∗
          ptsToUninit (ptrHdr + BitVec.ofNat 64 hdr.length) (capHdr - hdr.length) ∗ m.Block ptrHdr capHdr) ∗
        RecvEkDropOwn m opt w58 w60 w68 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound
  have h88_bnd : (sp0 + 0x88#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hrb : rb =
      { rb with
        sp := sp0, x0 := ptrHdr, x1 := BitVec.ofNat 64 capHdr, x11 := BitVec.ofNat 64 hdr.length,
        x19 := sretPtr, x20 := w60, x23 := w68, x24 := vecNoneNicheWord, x27 := w58 } := by
    cases rb; dsimp only [sp0] at hsp hx0 hx1 hx11 hx19 hx20 hx23 hx24 hx27 ⊢
    subst hsp hx0 hx1 hx11 hx19 hx20 hx23 hx24 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x0e94; sym_branch hbr_uc
  · exact False.elim (ofNat64_ne_nicheMinus1 hchdr63 ((cmn_minus1_beq_iff _).mp hbr_uc))
  · rw [ptsToUninit_add (addr := sp0) (m := 0x88) (n := 0x888) (by decide),
      ptsToUninit_add (addr := sp0 + 0x88#64) (m := 8) (n := 0x880) (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sym_steps to 0x0ea0
    refine reaches_bupd_in (forget_u64 (sp0 + 0x88#64) (BitVec.ofNat 64 hdr.length)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in sp0 0x88 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in sp0 0x90 0x880 (by decide) (by simp only [Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_branch hbr_hdr64
    · sym_steps to 0x1248; sym_branch hbr_au
      exact jump_join (arm6_err_12a4 deps rb0 _ pbPtr sretPtr ptrHdr w58 w60 w68 hdr capHdr opt pb
        physAvail slotsAvail hpl hcode hb herr hhdr_le hchdr63 hphdr_ne hphdr_bnd
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl) (by simp only [Nat.reduceAdd, sp0]; sep_perm)
    · sym_steps to 0x0ea8; sym_branch hbr_au
      exact jump_join (arm6_err_12a4 deps rb0 _ pbPtr sretPtr ptrHdr w58 w60 w68 hdr capHdr opt pb
        physAvail slotsAvail hpl hcode hb herr hhdr_le hchdr63 hphdr_ne hphdr_bnd
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl) (by simp only [Nat.reduceAdd, sp0]; sep_perm)

private theorem arm6_auth_none_0594 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrHdr w28 w30 w38 w40 w48 : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.HeaderReceived) (u : V1State.Unchunked.HeaderReceived)
    (capHdr : Nat) (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hr : ArmEntryRegs rb0 rb pbPtr sretPtr)
    (hhdr_le : u.hdr.length ≤ capHdr) (hchdr63 : capHdr < 2 ^ 63)
    (hphdr_ne : ptrHdr ≠ 0#64) (hphdr_bnd : ptrHdr.toNat + capHdr ≤ 2 ^ 64)
    (herr_sd : (∀ d, v.receivingEk = some d → d.ptsNeeded = 0x240#32) →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (herr_md : ∀ d, v.receivingEk = some d → d.ptsNeeded ≠ 0x240#32 →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode)) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0594#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x910 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        ptsToUninit pbPtr 8 ∗ ptsToU64 (pbPtr + 8#64) .full (BitVec.ofNat 64 capHdr) ∗
        ptsToU64 (pbPtr + 0x10#64) .full ptrHdr ∗
        ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 u.hdr.length) ∗
        ptsToU64 (pbPtr + 0x20#64) .full vecNoneNicheWord ∗
        ptsToU64 (pbPtr + 0x28#64) .full w28 ∗ ptsToU64 (pbPtr + 0x30#64) .full w30 ∗
        ptsToU64 (pbPtr + 0x38#64) .full w38 ∗ ptsToU64 (pbPtr + 0x40#64) .full w40 ∗
        ptsToU64 (pbPtr + 0x48#64) .full w48 ∗ ptsToU64 (pbPtr + 0x50#64) .full u.epoch ∗
        OptPolyDecoderPBOwn m.Block (pbPtr + 0x58#64) .full v.receivingEk ∗
        ptsToUninit (pbPtr + 0x80#64) 96 ∗
        (if capHdr = 0 then emp else ptsTo ptrHdr .full u.hdr ∗
          ptsToUninit (ptrHdr + BitVec.ofNat 64 u.hdr.length) (capHdr - u.hdr.length) ∗ m.Block ptrHdr capHdr) ∗
        m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have hpb_al := hb.hpb_al; have hpb_bnd := hb.hpb_bnd
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    have hsp := hr.hsp; have hx19 := hr.hx19; have hx28 := hr.hx28; have hx29 := hr.hx29
    cases rb; dsimp only [sp0] at hsp hx19 hx28 hx29 ⊢; subst hsp hx19 hx28; rw [hx29]
  conv in regsOwn _ => rw [hrb]
  rcases hrek : v.receivingEk with _ | d
  · dsimp only [OptPolyDecoderPBOwn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun tail32 => Reaches.mono_pre
      (show _ ⊢ ⌜(pbPtr + 0x58#64).toNat + 0x28 ≤ 2 ^ 64 ∧ tail32.length = 32⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨_, ht32⟩ => ?_)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine open_4u64_in (pbPtr + 0x60#64) tail32 ht32 (by sep_frame; exact Entails.rfl) fun w60 w68 w70 w78 => ?_
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sym_steps to 0x05bc; sym_branch hbr_none
    refine forget_pb15 pbPtr (BitVec.ofNat 64 capHdr) ptrHdr (BitVec.ofNat 64 u.hdr.length)
      vecNoneNicheWord w28 w30 w38 w40 w48 u.epoch vecNoneNicheWord w60 w68 w70 w78
      (by sep_frame; exact Entails.rfl) ?_
    have hnone_drop : emp ⊢ RecvEkDropOwn m none vecNoneNicheWord w60 w68 := Carbon.pure_intro rfl
    exact jump_join (arm6_at_0e90_auth_none deps rb0 _ pbPtr sretPtr ptrHdr vecNoneNicheWord w60 w68
      u.hdr capHdr none pb physAvail slotsAvail hpl hcode hb (herr_sd fun _ h => by simp [hrek] at h)
      hhdr_le hchdr63 hphdr_ne hphdr_bnd (csStatesFrame_step hr.csF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      (by sep_rw [← emp_sepConj (ptsToUninit pbPtr 0xe0)]; sep_rw [hnone_drop]; dsimp only [sp0]; sep_perm)
  · dsimp only [OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, ProtoPolyDecoderOwn, SpqrNestedByteVecOwn]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right, ↓reduceIte]
    refine Reaches.exists_left fun pad7 => Reaches.exists_left fun capPts => Reaches.exists_left fun bufPts => ?_
    set dpb := pbToProtoPolyDecoder d
    refine Reaches.mono_pre (show _ ⊢ ⌜((pbPtr + 0x58#64).toNat + 0x28 ≤ 2 ^ 64 ∧ pad7.length = 7) ∧
      (pbPtr + 0x58#64).toNat + 24 ≤ 2 ^ 64 ∧ dpb.pts.length ≤ capPts ∧ capPts * 24 < 2 ^ 63 ∧
      bufPts ≠ 0#64 ∧ bufPts.toNat % 8 = 0 ∧ bufPts.toNat + capPts * 24 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨⟨_, hpad7⟩, _, hle, hcap24, hbuf_ne, hbuf_al, hbuf_bnd⟩ => ?_)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    obtain ⟨hu8_eq, _⟩ := u64_u8_pad7_eq (pbPtr + 0x78#64) (if dpb.isComplete then 1#8 else 0#8) pad7 hpad7
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hu8_eq
    refine reaches_rw_in (Entails.of_eq (u64_pair32_eq (pbPtr + 0x70#64) dpb.ptsNeeded dpb.polys))
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (Entails.of_eq hu8_eq) (by sep_frame; exact Entails.rfl) ?_
    set w70 := word64OfBytesLE (leBytes32 dpb.ptsNeeded ++ leBytes32 dpb.polys) 0
    set w78 := word64OfBytesLE ((if dpb.isComplete then 1#8 else 0#8) :: pad7) 0
    sym_steps to 0x05bc; sym_branch hbr_none
    · exact False.elim (ofNat64_ne_nicheMinus1 (by omega) ((cmn_minus1_beq_iff _).mp hbr_none))
    · refine reaches_rw_in (Entails.of_eq (u64_pair32_eq (pbPtr + 0x70#64) dpb.ptsNeeded dpb.polys).symm)
        (by sep_frame; exact Entails.rfl) ?_
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sym_steps to 0x05c8
      refine reaches_rw_in (Entails.of_eq (u64_pair32_eq (pbPtr + 0x70#64) dpb.ptsNeeded dpb.polys))
        (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine forget_pb15 pbPtr (BitVec.ofNat 64 capHdr) ptrHdr (BitVec.ofNat 64 u.hdr.length)
        vecNoneNicheWord w28 w30 w38 w40 w48 u.epoch
        (BitVec.ofNat 64 capPts) bufPts (BitVec.ofNat 64 dpb.pts.length) w70 w78 (by sep_frame; exact Entails.rfl) ?_
      sym_branch hbr_pts
      · have hptsN : d.ptsNeeded = 0x240#32 := ptsNeeded_240_eq hbr_pts
        have hsome_drop := pack_recvEkDrop_some m d capPts bufPts hle hcap24 hbuf_ne hbuf_al hbuf_bnd
        exact jump_join (arm6_at_0e90_auth_none deps rb0 _ pbPtr sretPtr ptrHdr
          (BitVec.ofNat 64 capPts) bufPts (BitVec.ofNat 64 dpb.pts.length)
          u.hdr capHdr (some d) pb physAvail slotsAvail hpl hcode hb
          (herr_sd fun _ h => Option.some.inj (hrek.symm.trans h) ▸ hptsN)
          hhdr_le hchdr63 hphdr_ne hphdr_bnd (csStatesFrame_step hr.csF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl)
          (by sep_rw [hsome_drop]; dsimp only [sp0]; sep_perm)
      · have hptsNe : d.ptsNeeded ≠ 0x240#32 := ptsNeeded_240_ne hbr_pts
        sym_steps to 0x05d0; sym_branch hbr_uc
        · exact False.elim (ofNat64_ne_nicheMinus1 hchdr63 ((cmn_minus1_beq_iff _).mp hbr_uc))
        · sym_steps to 0x05d8; sym_branch hbr_au
          exact jump_join (arm6_free_hdr_0624 deps rb0 _ pbPtr sretPtr ptrHdr bufPts u.hdr capHdr capPts dpb.pts pb
            physAvail slotsAvail hpl hcode hb (herr_md d hrek hptsNe) hhdr_le hchdr63 hphdr_ne hphdr_bnd
            hle hcap24 hbuf_ne hbuf_al hbuf_bnd (csStatesFrame_step hr.csF _) rfl rfl rfl rfl rfl rfl rfl)
            (by dsimp only [sp0]; sep_perm)

private theorem arm6_at_0e90_auth_some (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrHdr ptrRk ptrMk w58 w60 w68 w78 d8Val : BitVec 64)
    (pb : V1State) (u : V1State.Unchunked.HeaderReceived) (a : ProtoAuthenticator)
    (opt : Option PolynomialDecoder) (capHdr capRk capMk physAvail slotsAvail : Nat) (R_ek : SepProp)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hrk_max : a.rootKey.length ≤ MAX_MALLOC_REQ) (hmk_max : a.macKey.length ≤ MAX_MALLOC_REQ)
    (hhdr_le : u.hdr.length ≤ capHdr) (hchdr63 : capHdr < 2 ^ 63)
    (hphdr_ne : ptrHdr ≠ 0#64) (hphdr_bnd : ptrHdr.toNat + capHdr ≤ 2 ^ 64)
    (hrk_le : a.rootKey.length ≤ capRk) (hcrk63 : capRk < 2 ^ 63)
    (hprk_ne : ptrRk ≠ 0#64) (hprk_bnd : ptrRk.toNat + capRk ≤ 2 ^ 64)
    (hmk_le : a.macKey.length ≤ capMk) (hcmk63 : capMk < 2 ^ 63)
    (hpmk_ne : ptrMk ≠ 0#64) (hpmk_bnd : ptrMk.toNat + capMk ≤ 2 ^ 64)
    (herr_bad_hdr : u.hdr.length ≠ 64 →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hdrop : R_ek ⊢ RecvEkDropOwn m opt w58 w60 w68)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx0 : rb.x0 = ptrHdr) (hx1 : rb.x1 = BitVec.ofNat 64 capHdr)
    (hx9 : rb.x9 = BitVec.ofNat 64 a.rootKey.length) (hx10 : rb.x10 = u.epoch)
    (hx11 : rb.x11 = BitVec.ofNat 64 u.hdr.length) (hx12 : rb.x12 = w78)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = w60)
    (hx21 : rb.x21 = BitVec.ofNat 64 capMk) (hx22 : rb.x22 = ptrMk) (hx23 : rb.x23 = w68)
    (hx24 : rb.x24 = BitVec.ofNat 64 capRk) (hx25 : rb.x25 = BitVec.ofNat 64 a.macKey.length)
    (hx26 : rb.x26 = ptrRk) (hx27 : rb.x27 = w58)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64) (hd8 : rb.simd.v8.truncate 64 = d8Val)
    (hphys_a : inlineAuthPhysCost a ≤ physAvail) (hslots_a : inlineAuthSlotsCost a ≤ slotsAvail)
    (hk : u.hdr.length = 64 → ∀ dstRk dstMk,
      Arm6AuthCont deps rb0 pbPtr sretPtr ptrHdr w58 w60 w68 w78 d8Val u a capHdr
        (physAvail - inlineAuthPhysCost a) (slotsAvail - inlineAuthSlotsCost a)
        ((if capHdr = 0 then emp else ptsTo ptrHdr .full u.hdr ∗
            ptsToUninit (ptrHdr + BitVec.ofNat 64 u.hdr.length) (capHdr - u.hdr.length) ∗ m.Block ptrHdr capHdr) ∗ R_ek)
        (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
          (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps))
        dstRk dstMk) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0e90#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x910 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        (if capHdr = 0 then emp else ptsTo ptrHdr .full u.hdr ∗
          ptsToUninit (ptrHdr + BitVec.ofNat 64 u.hdr.length) (capHdr - u.hdr.length) ∗ m.Block ptrHdr capHdr) ∗
        (if capRk = 0 then emp else ptsTo ptrRk .full a.rootKey ∗
          ptsToUninit (ptrRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block ptrRk capRk) ∗
        (if capMk = 0 then emp else ptsTo ptrMk .full a.macKey ∗
          ptsToUninit (ptrMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block ptrMk capMk) ∗
        R_ek ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound
  have h88_bnd : (sp0 + 0x88#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hrb : rb =
      { rb with
        sp := sp0, x0 := ptrHdr, x1 := BitVec.ofNat 64 capHdr, x9 := BitVec.ofNat 64 a.rootKey.length,
        x10 := u.epoch, x11 := BitVec.ofNat 64 u.hdr.length, x12 := w78, x19 := sretPtr,
        x20 := w60, x21 := BitVec.ofNat 64 capMk, x22 := ptrMk, x23 := w68,
        x24 := BitVec.ofNat 64 capRk, x25 := BitVec.ofNat 64 a.macKey.length,
        x26 := ptrRk, x27 := w58, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx0 hx1 hx9 hx10 hx11 hx12 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx29 ⊢
    subst hsp hx0 hx1 hx9 hx10 hx11 hx12 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27; rw [hx29]
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x0e94; sym_branch hbr_uc
  · exact False.elim (ofNat64_ne_nicheMinus1 hchdr63 ((cmn_minus1_beq_iff _).mp hbr_uc))
  · rw [ptsToUninit_add (addr := sp0) (m := 0x88) (n := 0x888) (by decide),
      ptsToUninit_add (addr := sp0 + 0x88#64) (m := 8) (n := 0x880) (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sym_steps to 0x0ea0; sym_branch hbr_hdr64
    · have hhdr_ne : u.hdr.length ≠ 64 := cmp_bne_ne hbr_hdr64
      refine reaches_bupd_in (forget_u64 (sp0 + 0x88#64) (BitVec.ofNat 64 u.hdr.length)) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in sp0 0x88 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in sp0 0x90 0x880 (by decide) (by simp only [Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      exact jump_join (arm6_err_1244_auth deps rb0 _ pbPtr sretPtr ptrHdr ptrRk ptrMk w58 w60 w68
        u.hdr a capHdr capRk capMk opt pb physAvail slotsAvail hpl hcode hb (herr_bad_hdr hhdr_ne)
        hhdr_le hchdr63 hphdr_ne hphdr_bnd hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
        (by sep_rw [hdrop]; simp only [Nat.reduceAdd, sp0]; sep_perm)
    · have hhdr64 : u.hdr.length = 64 := cmp_bne_eq_of_lt (by omega) (by decide) hbr_hdr64
      sym_steps to 0x0ea8; sym_branch hbr_au
      · exact False.elim (ofNat64_ne_nicheMinus1 hcrk63 ((cmn_minus1_beq_iff _).mp hbr_au))
      · exact jump_join (arm6_auth_0eac deps rb0 _ pbPtr sretPtr ptrHdr ptrRk ptrMk w58 w60 w68 w78 d8Val
          u a capHdr capRk capMk physAvail slotsAvail
          ((if capHdr = 0 then emp else ptsTo ptrHdr .full u.hdr ∗
              ptsToUninit (ptrHdr + BitVec.ofNat 64 u.hdr.length) (capHdr - u.hdr.length) ∗ m.Block ptrHdr capHdr) ∗ R_ek)
          hpl hcode hsp0_16 hsp0_bnd hrk_max hmk_max hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
          (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hd8
          hphys_a hslots_a (hk hhdr64)) (by dsimp only [ptsToU64, sp0]; sep_perm)

private theorem arm6_post_2580_some (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 : MachineRegs) (pbPtr sretPtr ptrHdr bufPts w78 d8Val : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.HeaderReceived) (u : V1State.Unchunked.HeaderReceived)
    (a : ProtoAuthenticator) (d : PolynomialDecoder) (capHdr capPts : Nat) (pad7 : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hhdr_le : u.hdr.length ≤ capHdr) (hchdr63 : capHdr < 2 ^ 63)
    (hphdr_ne : ptrHdr ≠ 0#64) (hphdr_bnd : ptrHdr.toNat + capHdr ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.headerReceived v)) (huc : v.uc = some u)
    (hhdr64 : u.hdr.length = 64) (hauth : u.auth = some a)
    (hrek : v.receivingEk = some d) (hptsN : d.ptsNeeded = 0x240#32) (hpad7 : pad7.length = 7)
    (hw78 : w78 = word64OfBytesLE ((if (pbToProtoPolyDecoder d).isComplete then 1#8 else 0#8) :: pad7) 0)
    (hd8_eq : d8Val = word64OfBytesLE
      (leBytes32 (pbToProtoPolyDecoder d).ptsNeeded ++ leBytes32 (pbToProtoPolyDecoder d).polys) 0)
    (hle : (pbToProtoPolyDecoder d).pts.length ≤ capPts) (hcap24 : capPts * 24 < 2 ^ 63)
    (hbuf_ne : bufPts ≠ 0#64) (hbuf_al : bufPts.toNat % 8 = 0) (hbuf_bnd : bufPts.toNat + capPts * 24 ≤ 2 ^ 64)
    (hpa2 : deps.decPhysNeed (pbToProtoPolyDecoder d) ≤ physAvail - inlineAuthPhysCost a)
    (hsa2 : deps.decSlotsNeed (pbToProtoPolyDecoder d) ≤ slotsAvail - inlineAuthSlotsCost a)
    (dstRk dstMk : BitVec 64) :
    Arm6AuthCont deps rb0 pbPtr sretPtr ptrHdr (BitVec.ofNat 64 capPts) bufPts
      (BitVec.ofNat 64 (pbToProtoPolyDecoder d).pts.length) w78 d8Val u a capHdr
      (physAvail - inlineAuthPhysCost a) (slotsAvail - inlineAuthSlotsCost a)
      ((if capHdr = 0 then emp else ptsTo ptrHdr .full u.hdr ∗
          ptsToUninit (ptrHdr + BitVec.ofNat 64 u.hdr.length) (capHdr - u.hdr.length) ∗ m.Block ptrHdr capHdr) ∗
        (if capPts = 0 then emp else SpqrByteVecSliceOwn m.Block bufPts .full (pbToProtoPolyDecoder d).pts ∗
          ptsToUninit (bufPts + BitVec.ofNat 64 ((pbToProtoPolyDecoder d).pts.length * 24))
            ((capPts - (pbToProtoPolyDecoder d).pts.length) * 24) ∗
          m.Block bufPts (capPts * 24)))
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps))
      dstRk dstMk := by
  dsimp only [Arm6AuthCont]
  intro rbE hcsE hspE _ hx12E hx19E hx20E hx22E hx23E hx24E hx27E hx28E hx29E hd8E
  set sp0 := rb0.sp - 0x980#64; set dpb := pbToProtoPolyDecoder d
  have hrbE : rbE =
      { rbE with
        sp := sp0, x12 := w78, x19 := sretPtr, x20 := bufPts,
        x22 := BitVec.zeroExtend 64 (dstRk.truncate 32),
        x23 := BitVec.ofNat 64 dpb.pts.length, x24 := dstRk >>> 8,
        x27 := BitVec.ofNat 64 capPts, x28 := BitVec.ofNat 64 a.macKey.length,
        x29 := sp0 + 0x920#64 } := by
    cases rbE; dsimp only [sp0, dpb] at hspE hx12E hx19E hx20E hx22E hx23E hx24E hx27E hx28E hx29E ⊢
    subst hspE hx12E hx19E hx20E hx22E hx23E hx24E hx27E hx28E; rw [hx29E]
  conv in regsOwn _ => rw [hrbE]
  sym_steps to 0x2588; sym_branch hbr_2894
  · exact False.elim (ofNat64_ne_nicheMinus1 (by omega) ((cmn_minus1_beq_iff _).mp hbr_2894))
  · have hpa_fin : physAvail - statesFromPbPhysNeed deps pb ≤
        physAvail - inlineAuthPhysCost a - deps.decPhysNeed dpb := by
      simp only [statesFromPbPhysNeed, hpb, optInlineAuthPhys, huc, hauth, optDecPhys, hrek, Nat.sub_sub]
      exact Nat.le_refl _
    have hsa_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤
        slotsAvail - inlineAuthSlotsCost a - deps.decSlotsNeed dpb := by
      simp only [statesFromPbSlotsNeed, hpb, optInlineAuthSlots, huc, hauth, optDecSlots, hrek, Nat.sub_sub]
      exact Nat.le_refl _
    exact jump_join (arm6_call_dec_258c deps rb0 _ pbPtr sretPtr ptrHdr dstRk dstMk bufPts w78 dstRk
      pb v u a d capHdr capPts pad7 physAvail slotsAvail
      (physAvail - inlineAuthPhysCost a) (slotsAvail - inlineAuthSlotsCost a)
      hpl hcode hb hhdr_le hchdr63 hphdr_ne hphdr_bnd hpb huc hhdr64 hauth hrek hptsN hpad7 hw78
      hle hcap24 hbuf_ne hbuf_al hbuf_bnd (csStatesFrame_step hcsE _)
      rfl rfl rfl rfl (bfi_lsr8_reconstruct dstRk) rfl rfl rfl rfl (hd8E.trans hd8_eq)
      hpa2 hsa2 hpa_fin hsa_fin)
      (by dsimp only [Arm6AuthStack, sp0]; sep_perm)

private theorem arm6_auth_some_some_0594 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrHdr ptrRk ptrMk : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.HeaderReceived) (u : V1State.Unchunked.HeaderReceived)
    (a : ProtoAuthenticator) (d : PolynomialDecoder) (capHdr capRk capMk physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hr : ArmEntryRegs rb0 rb pbPtr sretPtr)
    (hrk_max : a.rootKey.length ≤ MAX_MALLOC_REQ) (hmk_max : a.macKey.length ≤ MAX_MALLOC_REQ)
    (hhdr_le : u.hdr.length ≤ capHdr) (hchdr63 : capHdr < 2 ^ 63)
    (hphdr_ne : ptrHdr ≠ 0#64) (hphdr_bnd : ptrHdr.toNat + capHdr ≤ 2 ^ 64)
    (hrk_le : a.rootKey.length ≤ capRk) (hcrk63 : capRk < 2 ^ 63)
    (hprk_ne : ptrRk ≠ 0#64) (hprk_bnd : ptrRk.toNat + capRk ≤ 2 ^ 64)
    (hmk_le : a.macKey.length ≤ capMk) (hcmk63 : capMk < 2 ^ 63)
    (hpmk_ne : ptrMk ≠ 0#64) (hpmk_bnd : ptrMk.toNat + capMk ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.headerReceived v)) (huc : v.uc = some u)
    (hauth : u.auth = some a) (hrek : v.receivingEk = some d)
    (hphys : inlineAuthPhysCost a + optDecPhys deps v.receivingEk ≤ physAvail)
    (hslots : inlineAuthSlotsCost a + optDecSlots deps v.receivingEk ≤ slotsAvail)
    (herr_md_all : ∀ d, v.receivingEk = some d → d.ptsNeeded ≠ 0x240#32 →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode)) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0594#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x910 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        ptsToUninit pbPtr 8 ∗ ptsToU64 (pbPtr + 8#64) .full (BitVec.ofNat 64 capHdr) ∗
        ptsToU64 (pbPtr + 0x10#64) .full ptrHdr ∗
        ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 u.hdr.length) ∗
        ptsToU64 (pbPtr + 0x20#64) .full (BitVec.ofNat 64 capRk) ∗
        ptsToU64 (pbPtr + 0x28#64) .full ptrRk ∗
        ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
        ptsToU64 (pbPtr + 0x38#64) .full (BitVec.ofNat 64 capMk) ∗
        ptsToU64 (pbPtr + 0x40#64) .full ptrMk ∗
        ptsToU64 (pbPtr + 0x48#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
        ptsToU64 (pbPtr + 0x50#64) .full u.epoch ∗
        PolynomialDecoderPBOwn m.Block (pbPtr + 0x58#64) .full d ∗
        ptsToUninit (pbPtr + 0x80#64) 96 ∗
        (if capHdr = 0 then emp else ptsTo ptrHdr .full u.hdr ∗
          ptsToUninit (ptrHdr + BitVec.ofNat 64 u.hdr.length) (capHdr - u.hdr.length) ∗ m.Block ptrHdr capHdr) ∗
        (if capRk = 0 then emp else ptsTo ptrRk .full a.rootKey ∗
          ptsToUninit (ptrRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block ptrRk capRk) ∗
        (if capMk = 0 then emp else ptsTo ptrMk .full a.macKey ∗
          ptsToUninit (ptrMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block ptrMk capMk) ∗
        m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only [PolynomialDecoderPBOwn, ProtoPolyDecoderOwn, SpqrNestedByteVecOwn]
  set sp0 := rb0.sp - 0x980#64
  have hpb_al := hb.hpb_al; have hpb_bnd := hb.hpb_bnd
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    have hsp := hr.hsp; have hx19 := hr.hx19; have hx28 := hr.hx28; have hx29 := hr.hx29
    cases rb; dsimp only [sp0] at hsp hx19 hx28 hx29 ⊢; subst hsp hx19 hx28; rw [hx29]
  conv in regsOwn _ => rw [hrb]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, ↓reduceIte]
  refine Reaches.exists_left fun pad7 => Reaches.exists_left fun capPts => Reaches.exists_left fun bufPts => ?_
  set dpb := pbToProtoPolyDecoder d
  refine Reaches.mono_pre (show _ ⊢ ⌜((pbPtr + 0x58#64).toNat + 0x28 ≤ 2 ^ 64 ∧ pad7.length = 7) ∧
    (pbPtr + 0x58#64).toNat + 24 ≤ 2 ^ 64 ∧ dpb.pts.length ≤ capPts ∧ capPts * 24 < 2 ^ 63 ∧
    bufPts ≠ 0#64 ∧ bufPts.toNat % 8 = 0 ∧ bufPts.toNat + capPts * 24 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
    (Reaches.pure_left fun ⟨⟨_, hpad7⟩, _, hle, hcap24, hbuf_ne, hbuf_al, hbuf_bnd⟩ => ?_)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  obtain ⟨hu8_eq, _⟩ := u64_u8_pad7_eq (pbPtr + 0x78#64) (if dpb.isComplete then 1#8 else 0#8) pad7 hpad7
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hu8_eq
  refine reaches_rw_in (Entails.of_eq (u64_pair32_eq (pbPtr + 0x70#64) dpb.ptsNeeded dpb.polys))
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_rw_in (Entails.of_eq hu8_eq) (by sep_frame; exact Entails.rfl) ?_
  set w70 := word64OfBytesLE (leBytes32 dpb.ptsNeeded ++ leBytes32 dpb.polys) 0
  set w78 := word64OfBytesLE ((if dpb.isComplete then 1#8 else 0#8) :: pad7) 0
  sym_steps to 0x05bc; sym_branch hbr_none
  · exact False.elim (ofNat64_ne_nicheMinus1 (by omega) ((cmn_minus1_beq_iff _).mp hbr_none))
  · refine reaches_rw_in (Entails.of_eq (u64_pair32_eq (pbPtr + 0x70#64) dpb.ptsNeeded dpb.polys).symm)
      (by sep_frame; exact Entails.rfl) ?_
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sym_steps to 0x05c8
    refine reaches_rw_in (Entails.of_eq (u64_pair32_eq (pbPtr + 0x70#64) dpb.ptsNeeded dpb.polys))
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine forget_pb15 pbPtr (BitVec.ofNat 64 capHdr) ptrHdr (BitVec.ofNat 64 u.hdr.length)
      (BitVec.ofNat 64 capRk) ptrRk (BitVec.ofNat 64 a.rootKey.length)
      (BitVec.ofNat 64 capMk) ptrMk (BitVec.ofNat 64 a.macKey.length) u.epoch
      (BitVec.ofNat 64 capPts) bufPts (BitVec.ofNat 64 dpb.pts.length) w70 w78 (by sep_frame; exact Entails.rfl) ?_
    sym_branch hbr_pts
    · have hptsN : d.ptsNeeded = 0x240#32 := ptsNeeded_240_eq hbr_pts
      simp only [hrek, optDecPhys, optDecSlots] at hphys hslots
      have hsome_drop := pack_recvEkDrop_some m d capPts bufPts hle hcap24 hbuf_ne hbuf_al hbuf_bnd
      have herr_bad_hdr : u.hdr.length ≠ 64 →
          States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
        intro hne; have hbf : (u.hdr.length == HEADER_SIZE) = false := beq_false_of_ne hne
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
          hrek, hptsN, ENCAPSULATION_KEY_SIZE, huc,
          CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb, hbf,
          Bind.bind, Except.bind, Functor.map, Except.map]
      exact jump_join (arm6_at_0e90_auth_some deps rb0 _ pbPtr sretPtr ptrHdr ptrRk ptrMk
        (BitVec.ofNat 64 capPts) bufPts (BitVec.ofNat 64 dpb.pts.length) w78 w70 pb u a (some d)
        capHdr capRk capMk physAvail slotsAvail
        (if capPts = 0 then emp else SpqrByteVecSliceOwn m.Block bufPts .full dpb.pts ∗
          ptsToUninit (bufPts + BitVec.ofNat 64 (dpb.pts.length * 24)) ((capPts - dpb.pts.length) * 24) ∗
          m.Block bufPts (capPts * 24))
        hpl hcode hb hrk_max hmk_max hhdr_le hchdr63 hphdr_ne hphdr_bnd
        hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd herr_bad_hdr hsome_drop
        (csStatesFrame_step hr.csF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]) (by omega) (by omega)
        fun hhdr64 => arm6_post_2580_some deps rb0 pbPtr sretPtr ptrHdr bufPts w78 w70 pb v u a d
          capHdr capPts pad7 physAvail slotsAvail hpl hcode hb hhdr_le hchdr63 hphdr_ne hphdr_bnd
          hpb huc hhdr64 hauth hrek hptsN hpad7 rfl rfl hle hcap24 hbuf_ne hbuf_al hbuf_bnd
          (by omega) (by omega))
        (by dsimp only [sp0]; sep_perm)
    · have hptsNe : d.ptsNeeded ≠ 0x240#32 := ptsNeeded_240_ne hbr_pts
      exact jump_join (arm6_err_05cc_auth deps rb0 _ pbPtr sretPtr ptrHdr ptrRk ptrMk bufPts
        u.hdr a capHdr capRk capMk capPts dpb.pts pb physAvail slotsAvail
        hpl hcode hb (herr_md_all d hrek hptsNe) hhdr_le hchdr63 hphdr_ne hphdr_bnd
        hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
        hle hcap24 hbuf_ne hbuf_al hbuf_bnd (csStatesFrame_step hr.csF _)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
        (by dsimp only [sp0]; sep_perm)

end Arm6

/-! ## 2. Top-Level Jump-Table Arm `6` (`HeaderReceived`, `0x0594`) -/

theorem exec_arm6_headerReceived {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.HeaderReceived)
    (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hr : ArmEntryRegs rb0 rb pbPtr sretPtr)
    (hpb : pb.innerState = some (.headerReceived v)) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0594#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        ptsToUninit pbPtr 8 ∗
        ChunkedHeaderReceivedPBOwn m.Block (pbPtr + 8#64) .full v ∗
        ptsToUninit (pbPtr + 0x80#64) 96 ∗
        m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only [ChunkedHeaderReceivedPBOwn, OptUnchunkedHeaderReceivedPBOwn]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine Reaches.mono_pre (show _ ⊢ ⌜(pbPtr + 8#64).toNat + 0x78 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
    (Reaches.pure_left fun _ => ?_)
  have herr_md_all : ∀ d, v.receivingEk = some d → d.ptsNeeded ≠ 0x240#32 →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode) := by
    intro d hd hne
    have hne_nat : d.ptsNeeded.toNat ≠ ENCAPSULATION_KEY_SIZE / 2 := by
      intro h; apply hne; apply BitVec.eq_of_toNat_eq; exact h
    have hbne : (d.ptsNeeded.toNat != ENCAPSULATION_KEY_SIZE / 2) = true := bne_iff_ne.mpr hne_nat
    simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
      hd, hbne, Bind.bind, Except.bind, Functor.map, Except.map]
  rcases huc : v.uc with _ | u
  · simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun tail72 => Reaches.mono_pre
      (show _ ⊢ ⌜(pbPtr + 8#64).toNat + 0x50 ≤ 2 ^ 64 ∧ tail72.length = 72⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨_, ht72⟩ => ?_)
    refine open_9u64_in (pbPtr + 0x10#64) tail72 ht72 (by sep_frame; exact Entails.rfl)
      fun w10 w18 w20 w28 w30 w38 w40 w48 w50 => ?_
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine jump_join (arm6_uc_none_0594 deps rb0 rb pbPtr sretPtr w10 w18 w20 w28 w30 w38 w40 w48 w50
      pb v physAvail slotsAvail hpl hcode hb hr (fun hok => ?_) herr_md_all) (by sep_perm)
    rcases hd : v.receivingEk with _ | d
    · simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
        hd, huc, Bind.bind, Except.bind, Functor.map, Except.map]
    · simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
        hd, hok d hd, ENCAPSULATION_KEY_SIZE, huc, Bind.bind, Except.bind, Functor.map, Except.map]
  · dsimp only [UnchunkedHeaderReceivedPBOwn, OptProtoAuthenticatorOwn]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine Reaches.mono_pre (show _ ⊢ ⌜(pbPtr + 8#64).toNat + 0x50 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun _ => ?_)
    refine open_byteVec_in m (pbPtr + 8#64) u.hdr (by sep_frame; exact Entails.rfl)
      fun capHdr ptrHdr _ hhdr_le hchdr63 hphdr_ne hphdr_bnd => ?_
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rcases hauth : u.auth with _ | a
    · simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun tail40 => Reaches.mono_pre
        (show _ ⊢ ⌜(pbPtr + 0x20#64).toNat + 0x30 ≤ 2 ^ 64 ∧ tail40.length = 40⌝ ∗ _ by sep_frame; exact Entails.rfl)
        (Reaches.pure_left fun ⟨_, ht40⟩ => ?_)
      refine open_5u64_in (pbPtr + 0x28#64) tail40 ht40 (by sep_frame; exact Entails.rfl)
        fun w28 w30 w38 w40 w48 => ?_
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      refine jump_join (arm6_auth_none_0594 deps rb0 rb pbPtr sretPtr ptrHdr w28 w30 w38 w40 w48
        pb v u capHdr physAvail slotsAvail hpl hcode hb hr hhdr_le hchdr63 hphdr_ne hphdr_bnd
        (fun hok => ?_) herr_md_all) (by sep_perm)
      rcases hd : v.receivingEk with _ | d
      · by_cases hh : u.hdr.length = HEADER_SIZE <;>
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
            hd, huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb, hh, hauth,
            Bind.bind, Except.bind, Functor.map, Except.map]
      · by_cases hh : u.hdr.length = HEADER_SIZE <;>
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
            hd, hok d hd, ENCAPSULATION_KEY_SIZE, huc,
            CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb, hh, hauth,
            Bind.bind, Except.bind, Functor.map, Except.map]
    · have hmax := hb.hmax; simp only [V1StateAuthMaxOk, hpb, huc, OptAuthMaxOk, hauth] at hmax
      rcases hmax with ⟨hrk_max, hmk_max⟩
      have hphys := hb.hphys; have hslots := hb.hslots
      simp only [statesFromPbPhysNeed, statesFromPbSlotsNeed, hpb, optInlineAuthPhys, optInlineAuthSlots,
        huc, hauth] at hphys hslots
      dsimp only [ProtoAuthenticatorOwn]
      refine Reaches.mono_pre (show _ ⊢ ⌜(pbPtr + 0x20#64).toNat + 48 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
        (Reaches.pure_left fun _ => ?_)
      refine open_byteVec_in m (pbPtr + 0x20#64) a.rootKey (by sep_frame; exact Entails.rfl)
        fun capRk ptrRk _ hrk_le hcrk63 hprk_ne hprk_bnd => ?_
      refine open_byteVec_in m ((pbPtr + 0x20#64) + 24#64) a.macKey
        (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl)
        fun capMk ptrMk _ hmk_le hcmk63 hpmk_ne hpmk_bnd => ?_
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      set sp0 := rb0.sp - 0x980#64
      have hpb_al := hb.hpb_al; have hpb_bnd := hb.hpb_bnd
      have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
        have hsp := hr.hsp; have hx19 := hr.hx19; have hx28 := hr.hx28; have hx29 := hr.hx29
        cases rb; dsimp only [sp0] at hsp hx19 hx28 hx29 ⊢; subst hsp hx19 hx28; rw [hx29]
      conv in regsOwn _ => rw [hrb]
      rcases hrek : v.receivingEk with _ | d
      · dsimp only [OptPolyDecoderPBOwn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        refine Reaches.exists_left fun tail32 => Reaches.mono_pre
          (show _ ⊢ ⌜(pbPtr + 0x58#64).toNat + 0x28 ≤ 2 ^ 64 ∧ tail32.length = 32⌝ ∗ _ by sep_frame; exact Entails.rfl)
          (Reaches.pure_left fun ⟨_, ht32⟩ => ?_)
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        refine open_4u64_in (pbPtr + 0x60#64) tail32 ht32 (by sep_frame; exact Entails.rfl) fun w60 w68 w70 w78 => ?_
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        sym_steps to 0x05bc; sym_branch hbr_none
        refine forget_pb15 pbPtr (BitVec.ofNat 64 capHdr) ptrHdr (BitVec.ofNat 64 u.hdr.length)
          (BitVec.ofNat 64 capRk) ptrRk (BitVec.ofNat 64 a.rootKey.length)
          (BitVec.ofNat 64 capMk) ptrMk (BitVec.ofNat 64 a.macKey.length) u.epoch
          vecNoneNicheWord w60 w68 w70 w78 (by sep_frame; exact Entails.rfl) ?_
        simp only [hrek, optDecPhys, optDecSlots, Nat.add_zero] at hphys hslots
        have hnone_drop : emp ⊢ RecvEkDropOwn m none vecNoneNicheWord w60 w68 := Carbon.pure_intro rfl
        have herr_bad_hdr : u.hdr.length ≠ 64 →
            States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
          intro hne; have hbf : (u.hdr.length == HEADER_SIZE) = false := beq_false_of_ne hne
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
            hrek, huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb, hbf,
            Bind.bind, Except.bind, Functor.map, Except.map]
        refine jump_join (arm6_at_0e90_auth_some deps rb0 _ pbPtr sretPtr ptrHdr ptrRk ptrMk
          vecNoneNicheWord w60 w68 w78 w70 pb u a none capHdr capRk capMk physAvail slotsAvail emp
          hpl hcode hb hrk_max hmk_max hhdr_le hchdr63 hphdr_ne hphdr_bnd
          hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd herr_bad_hdr hnone_drop
          (csStatesFrame_step hr.csF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]) hphys hslots
          fun hhdr64 dstRk dstMk rbE hcsE hspE hx1E _ hx19E _ hx22E _ hx24E hx27E hx28E _ _ => ?_)
          (by sep_rw [← emp_sepConj (ptsToUninit pbPtr 0xe0)]; dsimp only [sp0]; sep_perm)
        have hrbE : rbE =
            { rbE with
              sp := sp0, x1 := BitVec.ofNat 64 a.rootKey.length, x19 := sretPtr,
              x22 := BitVec.zeroExtend 64 (dstRk.truncate 32), x24 := dstRk >>> 8,
              x27 := vecNoneNicheWord, x28 := BitVec.ofNat 64 a.macKey.length } := by
          cases rbE; dsimp only [sp0] at hspE hx1E hx19E hx22E hx24E hx27E hx28E ⊢
          subst hspE hx1E hx19E hx22E hx24E hx27E hx28E; rfl
        conv in regsOwn _ => rw [hrbE]
        sym_steps to 0x2588; sym_branch hbr_2894
        dsimp only [Arm6AuthStack]
        refine reaches_bupd_in (forget_u64 (sp0 + 0x80#64) u.epoch) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in (forget_u64 (sp0 + 0x88#64) (BitVec.ofNat 64 u.hdr.length)) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in (forget_u64 (sp0 + 0x918#64) dstRk) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_in sp0 0x80 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_in sp0 0x88 8 (by decide) (by simp only [Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_in sp0 0x90 8 (by decide) (by simp only [Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
            hrek, huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb, hhdr64, HEADER_SIZE,
            hauth, decoderFromPbStateDecode, Bind.bind, Except.bind, Functor.map, Except.map]
        have hpa_f : physAvail - statesFromPbPhysNeed deps pb ≤ physAvail - inlineAuthPhysCost a := by
          simp [statesFromPbPhysNeed, hpb, optInlineAuthPhys, huc, hauth, optDecPhys, hrek]
        have hsa_f : slotsAvail - statesFromPbSlotsNeed deps pb ≤ slotsAvail - inlineAuthSlotsCost a := by
          simp [statesFromPbSlotsNeed, hpb, optInlineAuthSlots, huc, hauth, optDecSlots, hrek]
        exact jump_join (arm6_err_2894 deps rb0 _ pbPtr sretPtr ptrHdr dstRk dstMk a u.hdr capHdr pb
          physAvail slotsAvail (physAvail - inlineAuthPhysCost a) (slotsAvail - inlineAuthSlotsCost a)
          hpl hcode hb herr hhdr_le hchdr63 hphdr_ne hphdr_bnd (csStatesFrame_step hcsE _)
          rfl rfl rfl (bfi_lsr8_reconstruct dstRk) rfl hpa_f hsa_f)
          (by dsimp only [Arm6PostCloneErrStack]; simp only [Nat.reduceAdd, sp0]; sep_perm)
      · dsimp only [OptPolyDecoderPBOwn]
        conv in regsOwn _ => rw [← hrb]
        exact jump_join (arm6_auth_some_some_0594 deps rb0 rb pbPtr sretPtr ptrHdr ptrRk ptrMk
          pb v u a d capHdr capRk capMk physAvail slotsAvail hpl hcode hb hr hrk_max hmk_max
          hhdr_le hchdr63 hphdr_ne hphdr_bnd hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
          hpb huc hauth hrek hphys hslots herr_md_all) (by dsimp only [sp0]; sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm6
