/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm5a
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm5b
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm5c
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 5: `NoHeaderReceived` (`StatesFromPbArm5`)

Proves jump-table Arm `5` (`0x0520`, `Some(InnerState::NoHeaderReceived(v))`, 206 arm-local insns)
in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm5

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs emp ptsTo ptsToU64 ptsToUninit regsOwn
  StackBelow Reaches sepExists_sepConj_left sepExists_sepConj_right ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator PolynomialDecoder V1State States
  spqrPolyApi spqrAuthApi pbToProtoPolyDecoder HEADER_SIZE AUTHENTICATOR_MACSIZE decoderFromPbStateDecode)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecSliceOwn
  SpqrNestedByteVecOwn ProtoAuthenticatorOwn ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word OptProtoAuthenticatorOwn
  OptPolyDecoderPBOwn PolynomialDecoderPBOwn UnchunkedNoHeaderReceivedPBOwn
  OptUnchunkedNoHeaderReceivedPBOwn ChunkedNoHeaderReceivedPBOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbPlacement
  SpqrStatesFromPbDeps inlineAuthPhysCost inlineAuthSlotsCost OptAuthMaxOk V1StateAuthMaxOk
  add_ofNat_bound ofNat64_ne_nicheMinus1)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (reaches_bupd_in reaches_rw_in
  reaches_merge_uninit_in open_byteVec_in forget_u64 cmn_minus1_beq_iff jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (optInlineAuthPhys optInlineAuthSlots
  optDecPhys optDecSlots statesFromPbPhysNeed statesFromPbSlotsNeed statesSubStackNeed
  CsStatesFrame StatesCalleeSavedSlots StatesPostGoal csStatesFrame_step
  spqrErrWitness_stateDecode spqrErrWitness_msgDecode)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ArmEntryRegs ArmEntryBounds)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm5a (u64_pair32_eq u64_u8_pad7_eq
  arm5_err_18e0 arm5_err_1fd4)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm5b (open_4u64_in open_5u64_in open_6u64_in
  forget_pb12 forget_e0_918 arm5_drop_rhdr_1898 arm5_free_uc_0564 arm5_call_dec_174c)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm5c (arm5_auth_1080)

private theorem cmn3_not_ls_false {n : Nat} (hn : n < 2 ^ 63)
    (h : ConditionHolds .LS (Carbon.addPState (BitVec.ofNat 64 n) 3#64) = false) : False := by
  have hc : (Carbon.addPState (BitVec.ofNat 64 n) 3#64).c = false := by
    change ConditionHolds .CS (Carbon.addPState (BitVec.ofNat 64 n) 3#64) = false
    rw [Carbon.conditionHolds_CS_addPState, decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    change ¬ 2 ^ 64 ≤ n + 3; omega
  simp [ConditionHolds, hc] at h

private theorem cmn2_lo_true_false {n : Nat} (hn : n < 2 ^ 63)
    (h : decide (BitVec.ofNat 64 n + 2#64 < 2#64) = true) : False := by
  have hlt : BitVec.ofNat 64 n + 2#64 < 2#64 := of_decide_eq_true h
  bv_omega

private theorem eq_of_cmp32_30 {x : BitVec 32}
    (h : ConditionHolds .EQ (AddWithCarry32 x 4294967247#32 true).2 = true) : x = 0x30#32 :=
  eq_of_beq ((Carbon.conditionHolds_EQ_sub32 x 0x30#32).symm.trans h)

private theorem ne_of_cmp32_30 {x : BitVec 32}
    (h : ConditionHolds .EQ (AddWithCarry32 x 4294967247#32 true).2 = false) : x ≠ 0x30#32 := by
  rintro rfl; exact absurd h (by decide)

section Arm5
variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}

/-! ## 1. `0x0554` & `0x0520` Entry Dispatchers -/

private theorem arm5_no_auth_0554 (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (rb0 rb : MachineRegs)
    (pbPtr sretPtr bufPts w30 : BitVec 64) (pb : V1State) (v : V1State.Chunked.NoHeaderReceived)
    (rhdr : PolynomialDecoder) (capPts physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail) (hrhdr : v.receivingHdr = some rhdr)
    (hw30 : w30 = nicheMinus2Word ∨ w30 = vecNoneNicheWord)
    (herr_sd : (∀ r, v.receivingHdr = some r → r.ptsNeeded = 0x30#32) →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (herr_md : ∀ r, v.receivingHdr = some r → r.ptsNeeded ≠ 0x30#32 →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode))
    (hle : (pbToProtoPolyDecoder rhdr).pts.length ≤ capPts) (hcap24 : capPts * 24 < 2 ^ 63)
    (hbuf_ne : bufPts ≠ 0#64) (hbuf_al : bufPts.toNat % 8 = 0) (hbuf_bnd : bufPts.toNat + capPts * 24 ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = bufPts) (hx23 : rb.x23 = BitVec.ofNat 64 capPts) (hx24 : rb.x24 = w30)
    (hx27 : rb.x27 = BitVec.ofNat 64 (pbToProtoPolyDecoder rhdr).pts.length)
    (hpst : rb.pstate = (Arm64.AddWithCarry32 (pbToProtoPolyDecoder rhdr).ptsNeeded (~~~0x30#32) true).2) :
    let sp0 := rb0.sp - 0x980#64; let dpb := pbToProtoPolyDecoder rhdr
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0554#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x910 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        (if capPts = 0 then emp else SpqrByteVecSliceOwn m.Block bufPts .full dpb.pts ∗
          ptsToUninit (bufPts + BitVec.ofNat 64 (dpb.pts.length * 24)) ((capPts - dpb.pts.length) * 24) ∗
          m.Block bufPts (capPts * 24)) ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only; set sp0 := rb0.sp - 0x980#64; set dpb := pbToProtoPolyDecoder rhdr
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x20 := bufPts, x23 := BitVec.ofNat 64 capPts, x24 := w30,
        x27 := BitVec.ofNat 64 dpb.pts.length,
        pstate := (Arm64.AddWithCarry32 dpb.ptsNeeded (~~~0x30#32) true).2 } := by
    cases rb; dsimp only [sp0, dpb] at hsp hx19 hx20 hx23 hx24 hx27 hpst ⊢
    subst hsp hx19 hx20 hx23 hx24 hx27 hpst; rfl
  conv in regsOwn _ => rw [hrb]
  sym_branch hbr_pts
  · have hptsN : rhdr.ptsNeeded = 0x30#32 := eq_of_cmp32_30 hbr_pts
    sym_steps to 0x0e84; sym_branch hbr_ls
    · rcases hw30 with rfl | rfl <;> exact absurd hbr_ls (by decide)
    · sym_steps to 0x1894; sym_branch hbr_94
      · exact False.elim (ofNat64_ne_nicheMinus1 (by omega) ((cmn_minus1_beq_iff _).mp hbr_94))
      · exact jump_join (arm5_drop_rhdr_1898 deps rb0 _ pbPtr sretPtr bufPts capPts dpb.pts pb .stateDecode
          physAvail slotsAvail physAvail slotsAvail hpl hcode hb
          (herr_sd fun _ h => Option.some.inj (hrhdr.symm.trans h) ▸ hptsN)
          (fun w25 => spqrErrWitness_stateDecode _ w25) hle hcap24 hbuf_ne hbuf_al hbuf_bnd
          (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl (by omega) (by omega)) (by dsimp only [sp0]; sep_perm)
  · have hptsNe : rhdr.ptsNeeded ≠ 0x30#32 := ne_of_cmp32_30 hbr_pts
    sym_steps to 0x0560; sym_branch hbr_lo
    · sym_steps to 0x1898
      exact jump_join (arm5_drop_rhdr_1898 deps rb0 _ pbPtr sretPtr bufPts capPts dpb.pts pb .msgDecode
        physAvail slotsAvail physAvail slotsAvail hpl hcode hb (herr_md rhdr hrhdr hptsNe)
        (fun w25 => spqrErrWitness_msgDecode _ w25) hle hcap24 hbuf_ne hbuf_al hbuf_bnd
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl (by omega) (by omega)) (by dsimp only [sp0]; sep_perm)
    · rcases hw30 with rfl | rfl <;> exact absurd hbr_lo (by decide)

private theorem arm5_no_auth_0520 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr w30 w38 w40 w48 w50 w58 w60 : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.NoHeaderReceived) (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hr : ArmEntryRegs rb0 rb pbPtr sretPtr) (hw30 : w30 = nicheMinus2Word ∨ w30 = vecNoneNicheWord)
    (herr_sd : (∀ rhdr, v.receivingHdr = some rhdr → rhdr.ptsNeeded = 0x30#32) →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (herr_md : ∀ rhdr, v.receivingHdr = some rhdr → rhdr.ptsNeeded ≠ 0x30#32 →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode)) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0520#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x910 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        ptsToUninit pbPtr 8 ∗ OptPolyDecoderPBOwn m.Block (pbPtr + 8#64) .full v.receivingHdr ∗
        ptsToU64 (pbPtr + 0x30#64) .full w30 ∗ ptsToU64 (pbPtr + 0x38#64) .full w38 ∗
        ptsToU64 (pbPtr + 0x40#64) .full w40 ∗ ptsToU64 (pbPtr + 0x48#64) .full w48 ∗
        ptsToU64 (pbPtr + 0x50#64) .full w50 ∗ ptsToU64 (pbPtr + 0x58#64) .full w58 ∗
        ptsToU64 (pbPtr + 0x60#64) .full w60 ∗ ptsToUninit (pbPtr + 0x68#64) 120 ∗
        m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have hsp0_16 : sp0.toNat % 16 = 0 := hb.sp0_align16; have hsp0_bnd : sp0.toNat + 0x980 ≤ 2 ^ 64 := hb.sp0_bound
  have hpb_al := hb.hpb_al; have hpb_bnd := hb.hpb_bnd
  have he0_bnd : (sp0 + 0xe0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h918_bnd : (sp0 + 0x918#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h920_sub : (sp0 + 0x920#64) - 8#64 = sp0 + 0x918#64 := by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  rw [ptsToUninit_add (addr := sp0) (m := 0xe0) (n := 0x830) (by decide),
    ptsToUninit_add (addr := sp0 + 0xe0#64) (m := 8) (n := 0x828) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    have hsp := hr.hsp; have hx19 := hr.hx19; have hx28 := hr.hx28; have hx29 := hr.hx29
    cases rb; dsimp only [sp0] at hsp hx19 hx28 hx29 ⊢; subst hsp hx19 hx28; rw [hx29]
  conv in regsOwn _ => rw [hrb]
  rcases hrhdr : v.receivingHdr with _ | rhdr
  · dsimp only [OptPolyDecoderPBOwn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun tail32 => Reaches.mono_pre
      (show _ ⊢ ⌜(pbPtr + 8#64).toNat + 0x28 ≤ 2 ^ 64 ∧ tail32.length = 32⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨_, ht32⟩ => ?_)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine open_4u64_in (pbPtr + 0x10#64) tail32 ht32 (by sep_frame; exact Entails.rfl) fun w10 w18 w20 w28 => ?_
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sym_steps to 0x0548; sym_branch hbr_none; sym_steps to 0x0e84; sym_branch hbr_ls
    · rcases hw30 with rfl | rfl <;> exact absurd hbr_ls (by decide)
    · sym_steps to 0x1894; sym_branch hbr_94
      refine forget_pb12 pbPtr vecNoneNicheWord w10 w18 w20 w28 w30 w38 w40 w48 w50 w58 w60
        (by sep_frame; exact Entails.rfl) (forget_e0_918 sp0 w60 w28 (by sep_frame; exact Entails.rfl) ?_)
      exact jump_join (arm5_err_18e0 (deps := deps) rb0 _ pbPtr sretPtr pb .stateDecode physAvail slotsAvail
        physAvail slotsAvail hcode hb (herr_sd fun _ h => nomatch (hrhdr.symm.trans h))
        (spqrErrWitness_stateDecode _ _) (csStatesFrame_step hr.csF _) rfl rfl (by omega) (by omega))
        (by dsimp only [sp0]; sep_perm)
  · dsimp only [OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, ProtoPolyDecoderOwn, SpqrNestedByteVecOwn]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun pad7 => Reaches.exists_left fun capPts => Reaches.exists_left fun bufPts => ?_
    set dpb := pbToProtoPolyDecoder rhdr
    refine Reaches.mono_pre (show _ ⊢ ⌜((pbPtr + 8#64).toNat + 0x28 ≤ 2 ^ 64 ∧ pad7.length = 7) ∧
      (pbPtr + 8#64).toNat + 24 ≤ 2 ^ 64 ∧ dpb.pts.length ≤ capPts ∧ capPts * 24 < 2 ^ 63 ∧
      bufPts ≠ 0#64 ∧ bufPts.toNat % 8 = 0 ∧ bufPts.toNat + capPts * 24 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨⟨_, hpad7⟩, _, hle, hcap24, hbuf_ne, hbuf_al, hbuf_bnd⟩ => ?_)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    obtain ⟨hu8_eq, _⟩ := u64_u8_pad7_eq (pbPtr + 0x28#64) (if dpb.isComplete then 1#8 else 0#8) pad7 hpad7
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hu8_eq
    refine reaches_rw_in (Entails.of_eq (u64_pair32_eq (pbPtr + 0x20#64) dpb.ptsNeeded dpb.polys))
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (Entails.of_eq hu8_eq) (by sep_frame; exact Entails.rfl) ?_
    set w20 := word64OfBytesLE (leBytes32 dpb.ptsNeeded ++ leBytes32 dpb.polys) 0
    set w28 := word64OfBytesLE ((if dpb.isComplete then 1#8 else 0#8) :: pad7) 0
    sym_steps to 0x0548; sym_branch hbr_none
    · exact False.elim (ofNat64_ne_nicheMinus1 (by omega) ((cmn_minus1_beq_iff _).mp hbr_none))
    · refine reaches_rw_in (Entails.of_eq (u64_pair32_eq (pbPtr + 0x20#64) dpb.ptsNeeded dpb.polys).symm)
        (by sep_frame; exact Entails.rfl) ?_
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sym_steps to 0x0554
      refine reaches_rw_in (Entails.of_eq (u64_pair32_eq (pbPtr + 0x20#64) dpb.ptsNeeded dpb.polys))
        (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine forget_pb12 pbPtr (BitVec.ofNat 64 capPts) bufPts (BitVec.ofNat 64 dpb.pts.length)
        w20 w28 w30 w38 w40 w48 w50 w58 w60 (by sep_frame; exact Entails.rfl) ?_
      refine forget_e0_918 sp0 w60 w28 (by sep_frame; exact Entails.rfl) ?_
      exact jump_join (arm5_no_auth_0554 deps rb0 _ pbPtr sretPtr bufPts w30 pb v rhdr capPts
        physAvail slotsAvail hpl hcode hb hrhdr hw30 herr_sd herr_md hle hcap24 hbuf_ne hbuf_al hbuf_bnd
        (csStatesFrame_step hr.csF _) rfl rfl rfl rfl rfl rfl rfl) (by dsimp only [sp0]; sep_perm)

private theorem arm5_auth_rhdr_0554 (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (rb0 rb : MachineRegs)
    (pbPtr sretPtr bufPts ptrRk ptrMk w20 w28 : BitVec 64) (pb : V1State) (v : V1State.Chunked.NoHeaderReceived)
    (u : V1State.Unchunked.NoHeaderReceived) (a : ProtoAuthenticator) (rhdr : PolynomialDecoder)
    (capPts capRk capMk : Nat) (pad7 : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hpb : pb.innerState = some (.noHeaderReceived v)) (huc : v.uc = some u) (hauth : u.auth = some a)
    (hrhdr : v.receivingHdr = some rhdr) (hpad7 : pad7.length = 7)
    (hw20 : w20 = word64OfBytesLE (leBytes32 (pbToProtoPolyDecoder rhdr).ptsNeeded ++ leBytes32 (pbToProtoPolyDecoder rhdr).polys) 0)
    (hw28 : w28 = word64OfBytesLE ((if (pbToProtoPolyDecoder rhdr).isComplete then 1#8 else 0#8) :: pad7) 0)
    (hrk_max : a.rootKey.length ≤ MAX_MALLOC_REQ) (hmk_max : a.macKey.length ≤ MAX_MALLOC_REQ)
    (hphys : inlineAuthPhysCost a + optDecPhys deps v.receivingHdr ≤ physAvail)
    (hslots : inlineAuthSlotsCost a + optDecSlots deps v.receivingHdr ≤ slotsAvail)
    (herr_md_all : ∀ r, v.receivingHdr = some r → r.ptsNeeded ≠ 0x30#32 →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode))
    (hle : (pbToProtoPolyDecoder rhdr).pts.length ≤ capPts) (hcap24 : capPts * 24 < 2 ^ 63)
    (hbuf_ne : bufPts ≠ 0#64) (hbuf_al : bufPts.toNat % 8 = 0) (hbuf_bnd : bufPts.toNat + capPts * 24 ≤ 2 ^ 64)
    (hrk_le : a.rootKey.length ≤ capRk) (hcrk63 : capRk < 2 ^ 63) (hprk_ne : ptrRk ≠ 0#64) (hprk_bnd : ptrRk.toNat + capRk ≤ 2 ^ 64)
    (hmk_le : a.macKey.length ≤ capMk) (hcmk63 : capMk < 2 ^ 63) (hpmk_ne : ptrMk ≠ 0#64) (hpmk_bnd : ptrMk.toNat + capMk ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx1 : rb.x1 = BitVec.ofNat 64 a.rootKey.length) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = bufPts)
    (hx21 : rb.x21 = BitVec.ofNat 64 capMk) (hx22 : rb.x22 = ptrMk) (hx23 : rb.x23 = BitVec.ofNat 64 capPts)
    (hx24 : rb.x24 = BitVec.ofNat 64 capRk) (hx25 : rb.x25 = BitVec.ofNat 64 a.macKey.length)
    (hx26 : rb.x26 = ptrRk) (hx27 : rb.x27 = BitVec.ofNat 64 (pbToProtoPolyDecoder rhdr).pts.length)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64) (hd8 : rb.simd.v8.truncate 64 = w20)
    (hpst : rb.pstate = (Arm64.AddWithCarry32 (pbToProtoPolyDecoder rhdr).ptsNeeded (~~~0x30#32) true).2) :
    let sp0 := rb0.sp - 0x980#64; let dpb := pbToProtoPolyDecoder rhdr
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0554#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0xe0 ∗ ptsToU64 (sp0 + 0xe0#64) .full u.epoch ∗
        ptsToUninit (sp0 + 0xe8#64) 0x828 ∗ ptsToU64 (sp0 + 0x918#64) .full w28 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        (if capRk = 0 then emp else ptsTo ptrRk .full a.rootKey ∗
          ptsToUninit (ptrRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block ptrRk capRk) ∗
        (if capMk = 0 then emp else ptsTo ptrMk .full a.macKey ∗
          ptsToUninit (ptrMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block ptrMk capMk) ∗
        (if capPts = 0 then emp else SpqrByteVecSliceOwn m.Block bufPts .full dpb.pts ∗
          ptsToUninit (bufPts + BitVec.ofNat 64 (dpb.pts.length * 24)) ((capPts - dpb.pts.length) * 24) ∗
          m.Block bufPts (capPts * 24)) ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only; set sp0 := rb0.sp - 0x980#64; set dpb := pbToProtoPolyDecoder rhdr
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound
  have hrb : rb =
      { rb with
        sp := sp0, x1 := BitVec.ofNat 64 a.rootKey.length, x19 := sretPtr, x20 := bufPts,
        x21 := BitVec.ofNat 64 capMk, x22 := ptrMk, x23 := BitVec.ofNat 64 capPts,
        x24 := BitVec.ofNat 64 capRk, x25 := BitVec.ofNat 64 a.macKey.length, x26 := ptrRk,
        x27 := BitVec.ofNat 64 dpb.pts.length, x29 := sp0 + 0x920#64,
        pstate := (Arm64.AddWithCarry32 dpb.ptsNeeded (~~~0x30#32) true).2 } := by
    cases rb; dsimp only [sp0, dpb] at hsp hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx29 hpst ⊢
    subst hsp hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hpst; rw [hx29]
  conv in regsOwn _ => rw [hrb]
  sym_branch hbr_pts
  · have hptsN : rhdr.ptsNeeded = 0x30#32 := eq_of_cmp32_30 hbr_pts
    sym_steps to 0x0e84; sym_branch hbr_ls
    · simp only [hrhdr, optDecPhys, optDecSlots] at hphys hslots
      refine jump_join (arm5_auth_1080 deps rb0 _ pbPtr sretPtr ptrRk ptrMk bufPts
        (BitVec.ofNat 64 capPts) (BitVec.ofNat 64 dpb.pts.length) w28 w20
        u a capRk capMk physAvail slotsAvail
        (if capPts = 0 then emp else SpqrByteVecSliceOwn m.Block bufPts .full dpb.pts ∗
          ptsToUninit (bufPts + BitVec.ofNat 64 (dpb.pts.length * 24)) ((capPts - dpb.pts.length) * 24) ∗
          m.Block bufPts (capPts * 24))
        hpl hcode hsp0_16 hsp0_bnd hrk_max hmk_max hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63
        hpmk_ne hpmk_bnd (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hd8 (by omega) (by omega)
        fun dstRk dstMk rbE hcsE hspE hx1E hx19E hx20E hx23E hx25E hx26E hx27E hx29E hd8E => ?_)
        (by dsimp only [sp0]; sep_perm)
      have hrbE : rbE =
          { rbE with
            sp := sp0, x19 := sretPtr, x20 := bufPts, x23 := BitVec.ofNat 64 capPts,
            x25 := BitVec.ofNat 64 a.macKey.length, x26 := dstRk,
            x27 := BitVec.ofNat 64 dpb.pts.length, x29 := sp0 + 0x920#64 } := by
        cases rbE; dsimp only [sp0] at hspE hx19E hx20E hx23E hx25E hx26E hx27E hx29E ⊢
        subst hspE hx19E hx20E hx23E hx25E hx26E hx27E; rw [hx29E]
      conv in regsOwn _ => rw [hrbE]
      sym_steps to 0x1748; sym_branch hbr_1fd4
      · exact False.elim (ofNat64_ne_nicheMinus1 (by omega) ((cmn_minus1_beq_iff _).mp hbr_1fd4))
      · have hpa_f : physAvail - statesFromPbPhysNeed deps pb ≤
            physAvail - inlineAuthPhysCost a - deps.decPhysNeed dpb := by
          simp [statesFromPbPhysNeed, hpb, optInlineAuthPhys, huc, hauth, optDecPhys, hrhdr, dpb]; omega
        have hsa_f : slotsAvail - statesFromPbSlotsNeed deps pb ≤
            slotsAvail - inlineAuthSlotsCost a - deps.decSlotsNeed dpb := by
          simp [statesFromPbSlotsNeed, hpb, optInlineAuthSlots, huc, hauth, optDecSlots, hrhdr, dpb]; omega
        exact jump_join (arm5_call_dec_174c deps rb0 _ pbPtr sretPtr dstRk dstMk bufPts w28
          pb v u a rhdr capPts pad7 physAvail slotsAvail
          (physAvail - inlineAuthPhysCost a) (slotsAvail - inlineAuthSlotsCost a)
          hpl hcode hb hpb huc hauth hrhdr hptsN hpad7 hw28 hle hcap24 hbuf_ne hbuf_al hbuf_bnd
          (csStatesFrame_step hcsE _) rfl rfl rfl rfl rfl rfl rfl rfl (hd8E.trans hw20)
          (by omega) (by omega) hpa_f hsa_f) (by sep_perm)
    · exact False.elim (cmn3_not_ls_false hcrk63 hbr_ls)
  · have hptsNe : rhdr.ptsNeeded ≠ 0x30#32 := ne_of_cmp32_30 hbr_pts
    refine forget_e0_918 sp0 u.epoch w28 (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x0560; sym_branch hbr_lo
    · exact False.elim (cmn2_lo_true_false hcrk63 hbr_lo)
    · exact jump_join (arm5_free_uc_0564 deps rb0 _ pbPtr sretPtr bufPts ptrRk ptrMk
        capPts capRk capMk a dpb.pts pb physAvail slotsAvail hpl hcode hb
        (herr_md_all rhdr hrhdr hptsNe) hle hcap24 hbuf_ne hbuf_al hbuf_bnd
        hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl)
        (by dsimp only [sp0]; sep_perm)

end Arm5

/-- Jump-table Arm `5` (`0x0520`, `Some(InnerState::NoHeaderReceived(v))`, 206 insns). -/
theorem exec_arm5_noHeaderReceived {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.NoHeaderReceived)
    (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hr : ArmEntryRegs rb0 rb pbPtr sretPtr)
    (hpb : pb.innerState = some (.noHeaderReceived v)) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0520#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        ptsToUninit pbPtr 8 ∗
        ChunkedNoHeaderReceivedPBOwn m.Block (pbPtr + 8#64) .full v ∗
        ptsToUninit (pbPtr + 0x68#64) 120 ∗
        m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only [ChunkedNoHeaderReceivedPBOwn, OptUnchunkedNoHeaderReceivedPBOwn]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine Reaches.mono_pre (show _ ⊢ ⌜(pbPtr + 8#64).toNat + 0x60 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
    (Reaches.pure_left fun _ => ?_)
  have herr_md_all : ∀ rhdr, v.receivingHdr = some rhdr → rhdr.ptsNeeded ≠ 0x30#32 →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode) := by
    intro rhdr hrhdr hne; have hbne : (rhdr.ptsNeeded != 0x30#32) = true := bne_iff_ne.mpr hne
    simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
      hrhdr, HEADER_SIZE, AUTHENTICATOR_MACSIZE, hbne, Bind.bind, Except.bind, Functor.map, Except.map]
  rcases huc : v.uc with _ | u
  · simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun tail48 => Reaches.mono_pre
      (show _ ⊢ ⌜(pbPtr + 0x30#64).toNat + 0x38 ≤ 2 ^ 64 ∧ tail48.length = 48⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨_, ht48⟩ => ?_)
    refine open_6u64_in (pbPtr + 0x38#64) tail48 ht48 (by sep_frame; exact Entails.rfl) fun w38 w40 w48 w50 w58 w60 => ?_
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine jump_join (arm5_no_auth_0520 deps rb0 rb pbPtr sretPtr nicheMinus2Word w38 w40 w48 w50 w58 w60
      pb v physAvail slotsAvail hpl hcode hb hr (Or.inl rfl) (fun hok => ?_) herr_md_all) (by sep_perm)
    rcases hrh : v.receivingHdr with _ | rhdr
    · simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
        hrh, huc, Bind.bind, Except.bind, Functor.map, Except.map]
    · simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
        hrh, hok rhdr hrh, HEADER_SIZE, AUTHENTICATOR_MACSIZE, huc, Bind.bind, Except.bind, Functor.map, Except.map]
  · dsimp only [UnchunkedNoHeaderReceivedPBOwn, OptProtoAuthenticatorOwn]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine Reaches.mono_pre (show _ ⊢ ⌜(pbPtr + 0x30#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun _ => ?_)
    rcases hauth : u.auth with _ | a
    · simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun tail40 => Reaches.mono_pre
        (show _ ⊢ ⌜(pbPtr + 0x30#64).toNat + 0x30 ≤ 2 ^ 64 ∧ tail40.length = 40⌝ ∗ _ by sep_frame; exact Entails.rfl)
        (Reaches.pure_left fun ⟨_, ht40⟩ => ?_)
      refine open_5u64_in (pbPtr + 0x38#64) tail40 ht40 (by sep_frame; exact Entails.rfl) fun w38 w40 w48 w50 w58 => ?_
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      refine jump_join (arm5_no_auth_0520 deps rb0 rb pbPtr sretPtr vecNoneNicheWord w38 w40 w48 w50 w58 u.epoch
        pb v physAvail slotsAvail hpl hcode hb hr (Or.inr rfl) (fun hok => ?_) herr_md_all) (by sep_perm)
      rcases hrh : v.receivingHdr with _ | rhdr
      · simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
          hrh, huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.from_pb, hauth,
          Bind.bind, Except.bind, Functor.map, Except.map]
      · simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
          hrh, hok rhdr hrh, HEADER_SIZE, AUTHENTICATOR_MACSIZE, huc,
          CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.from_pb, hauth,
          Bind.bind, Except.bind, Functor.map, Except.map]
    · have hmax := hb.hmax; simp only [V1StateAuthMaxOk, hpb, huc, OptAuthMaxOk, hauth] at hmax
      rcases hmax with ⟨hrk_max, hmk_max⟩
      have hphys := hb.hphys; have hslots := hb.hslots
      simp only [statesFromPbPhysNeed, statesFromPbSlotsNeed, hpb, optInlineAuthPhys, optInlineAuthSlots,
        huc, hauth] at hphys hslots
      dsimp only [ProtoAuthenticatorOwn]
      refine Reaches.mono_pre (show _ ⊢ ⌜(pbPtr + 0x30#64).toNat + 48 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
        (Reaches.pure_left fun _ => ?_)
      refine open_byteVec_in m (pbPtr + 0x30#64) a.rootKey (by sep_frame; exact Entails.rfl)
        fun capRk ptrRk _ hrk_le hcrk63 hprk_ne hprk_bnd => ?_
      refine open_byteVec_in m ((pbPtr + 0x30#64) + 24#64) a.macKey
        (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl)
        fun capMk ptrMk _ hmk_le hcmk63 hpmk_ne hpmk_bnd => ?_
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      set sp0 := rb0.sp - 0x980#64
      have hsp0_16 : sp0.toNat % 16 = 0 := hb.sp0_align16; have hsp0_bnd : sp0.toNat + 0x980 ≤ 2 ^ 64 := hb.sp0_bound
      have hpb_al := hb.hpb_al; have hpb_bnd := hb.hpb_bnd
      have he0_bnd : (sp0 + 0xe0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
      have h918_bnd : (sp0 + 0x918#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
      have h920_sub : (sp0 + 0x920#64) - 8#64 = sp0 + 0x918#64 := by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
      rw [ptsToUninit_add (addr := sp0) (m := 0xe0) (n := 0x830) (by decide),
        ptsToUninit_add (addr := sp0 + 0xe0#64) (m := 8) (n := 0x828) (by decide)]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
        have hsp := hr.hsp; have hx19 := hr.hx19; have hx28 := hr.hx28; have hx29 := hr.hx29
        cases rb; dsimp only [sp0] at hsp hx19 hx28 hx29 ⊢; subst hsp hx19 hx28; rw [hx29]
      conv in regsOwn _ => rw [hrb]
      rcases hrhdr : v.receivingHdr with _ | rhdr
      · dsimp only [OptPolyDecoderPBOwn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        refine Reaches.exists_left fun tail32 => Reaches.mono_pre
          (show _ ⊢ ⌜(pbPtr + 8#64).toNat + 0x28 ≤ 2 ^ 64 ∧ tail32.length = 32⌝ ∗ _ by sep_frame; exact Entails.rfl)
          (Reaches.pure_left fun ⟨_, ht32⟩ => ?_)
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        refine open_4u64_in (pbPtr + 0x10#64) tail32 ht32 (by sep_frame; exact Entails.rfl) fun w10 w18 w20 w28 => ?_
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        sym_steps to 0x0548; sym_branch hbr_none; sym_steps to 0x0e84; sym_branch hbr_ls
        · refine forget_pb12 pbPtr vecNoneNicheWord w10 w18 w20 w28 (BitVec.ofNat 64 capRk) ptrRk
            (BitVec.ofNat 64 a.rootKey.length) (BitVec.ofNat 64 capMk) ptrMk (BitVec.ofNat 64 a.macKey.length) u.epoch
            (by sep_frame; exact Entails.rfl) ?_
          simp only [hrhdr, optDecPhys, optDecSlots, Nat.add_zero] at hphys hslots
          refine jump_join (arm5_auth_1080 deps rb0 _ pbPtr sretPtr ptrRk ptrMk w10 vecNoneNicheWord w18 w28 w20
            u a capRk capMk physAvail slotsAvail emp hpl hcode hsp0_16 hsp0_bnd hrk_max hmk_max
            hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd (csStatesFrame_step hr.csF _)
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by bv_omega) hphys hslots
            fun dstRk dstMk rbE hcsE hspE hx1E hx19E _ hx23E hx25E hx26E _ _ _ => ?_) (by dsimp only [sp0]; sep_perm)
          have hrbE : rbE =
              { rbE with
                sp := sp0, x1 := BitVec.ofNat 64 a.rootKey.length, x19 := sretPtr,
                x23 := vecNoneNicheWord, x25 := BitVec.ofNat 64 a.macKey.length, x26 := dstRk } := by
            cases rbE; dsimp only [sp0] at hspE hx1E hx19E hx23E hx25E hx26E ⊢
            subst hspE hx1E hx19E hx23E hx25E hx26E; rfl
          conv in regsOwn _ => rw [hrbE]
          sym_steps to 0x1748; sym_branch hbr_1fd4
          refine reaches_bupd_in (forget_u64 (sp0 + 0xe0#64) u.epoch) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (forget_u64 (sp0 + 0xf8#64) (BitVec.ofNat 64 a.rootKey.length)) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (forget_u64 (sp0 + 0x918#64) w28) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in (sp0 + 0xb8#64) 0x28 8 (by decide)
            (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in (sp0 + 0xb8#64) 0x30 0x10 (by decide)
            (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in (sp0 + 0xb8#64) 0x40 8 (by decide)
            (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in (sp0 + 0xb8#64) 0x48 0x810 (by decide)
            (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
            simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
              hrhdr, huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.from_pb, hauth,
              decoderFromPbStateDecode, Bind.bind, Except.bind, Functor.map, Except.map]
          have hpa_f : physAvail - statesFromPbPhysNeed deps pb ≤ physAvail - inlineAuthPhysCost a := by
            simp [statesFromPbPhysNeed, hpb, optInlineAuthPhys, huc, hauth, optDecPhys, hrhdr]
          have hsa_f : slotsAvail - statesFromPbSlotsNeed deps pb ≤ slotsAvail - inlineAuthSlotsCost a := by
            simp [statesFromPbSlotsNeed, hpb, optInlineAuthSlots, huc, hauth, optDecSlots, hrhdr]
          exact jump_join (arm5_err_1fd4 deps rb0 _ pbPtr sretPtr dstRk dstMk a pb physAvail slotsAvail
            (physAvail - inlineAuthPhysCost a) (slotsAvail - inlineAuthSlotsCost a)
            hpl hcode hb herr (csStatesFrame_step hcsE _) rfl rfl rfl rfl rfl hpa_f hsa_f)
            (by dsimp only [sp0]; sep_perm)
        · exact False.elim (cmn3_not_ls_false hcrk63 hbr_ls)
      · dsimp only [OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, ProtoPolyDecoderOwn, SpqrNestedByteVecOwn]
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        refine Reaches.exists_left fun pad7 => Reaches.exists_left fun capPts => Reaches.exists_left fun bufPts => ?_
        set dpb := pbToProtoPolyDecoder rhdr
        refine Reaches.mono_pre (show _ ⊢ ⌜((pbPtr + 8#64).toNat + 0x28 ≤ 2 ^ 64 ∧ pad7.length = 7) ∧
          (pbPtr + 8#64).toNat + 24 ≤ 2 ^ 64 ∧ dpb.pts.length ≤ capPts ∧ capPts * 24 < 2 ^ 63 ∧
          bufPts ≠ 0#64 ∧ bufPts.toNat % 8 = 0 ∧ bufPts.toNat + capPts * 24 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
          (Reaches.pure_left fun ⟨⟨_, hpad7⟩, _, hle, hcap24, hbuf_ne, hbuf_al, hbuf_bnd⟩ => ?_)
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        obtain ⟨hu8_eq, _⟩ := u64_u8_pad7_eq (pbPtr + 0x28#64) (if dpb.isComplete then 1#8 else 0#8) pad7 hpad7
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hu8_eq
        refine reaches_rw_in (Entails.of_eq (u64_pair32_eq (pbPtr + 0x20#64) dpb.ptsNeeded dpb.polys))
          (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_rw_in (Entails.of_eq hu8_eq) (by sep_frame; exact Entails.rfl) ?_
        set w20 := word64OfBytesLE (leBytes32 dpb.ptsNeeded ++ leBytes32 dpb.polys) 0
        set w28 := word64OfBytesLE ((if dpb.isComplete then 1#8 else 0#8) :: pad7) 0
        sym_steps to 0x0548; sym_branch hbr_none
        · exact False.elim (ofNat64_ne_nicheMinus1 (by omega) ((cmn_minus1_beq_iff _).mp hbr_none))
        · refine reaches_rw_in (Entails.of_eq (u64_pair32_eq (pbPtr + 0x20#64) dpb.ptsNeeded dpb.polys).symm)
            (by sep_frame; exact Entails.rfl) ?_
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sym_steps to 0x0554
          refine reaches_rw_in (Entails.of_eq (u64_pair32_eq (pbPtr + 0x20#64) dpb.ptsNeeded dpb.polys))
            (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine forget_pb12 pbPtr (BitVec.ofNat 64 capPts) bufPts (BitVec.ofNat 64 dpb.pts.length)
            w20 w28 (BitVec.ofNat 64 capRk) ptrRk (BitVec.ofNat 64 a.rootKey.length)
            (BitVec.ofNat 64 capMk) ptrMk (BitVec.ofNat 64 a.macKey.length) u.epoch (by sep_frame; exact Entails.rfl) ?_
          exact jump_join (arm5_auth_rhdr_0554 deps rb0 _ pbPtr sretPtr bufPts ptrRk ptrMk w20 w28
            pb v u a rhdr capPts capRk capMk pad7 physAvail slotsAvail hpl hcode hb hpb huc hauth hrhdr hpad7
            rfl rfl hrk_max hmk_max hphys hslots herr_md_all hle hcap24 hbuf_ne hbuf_al hbuf_bnd
            hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd (csStatesFrame_step hr.csF _)
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by bv_omega) rfl) (by dsimp only [sp0]; sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm5
