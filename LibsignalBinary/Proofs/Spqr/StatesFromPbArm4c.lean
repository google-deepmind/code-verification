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
public import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunked -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbArm4a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm4b
import GeneratedLean.SpqrAtoms
import VerifiedLibraries.RustStd

/-!
# SPQR v1.6.0 `States::from_pb` Arm 4 Bad-`ptsNeeded` & `0x08c8..0x0964` (`StatesFromPbArm4c`)
Proves `arm4EntryAtom`, `states_from_pb_arm4_valid`, `pack_dec_flat40`, `exec_arm4_bad_ptsNeeded`, and
`exec_arm4_post_uc_08c8` for Arm 4 in `LibsignalBinary`.
-/
set_option autoImplicit false
set_option maxHeartbeats 400000
public section
namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm4c

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU8 ptsToU32
  ptsToU64 ptsToUninit regsOwn StackBelow Reaches emp_sepConj sepConj_assoc sepExists_intro
  sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_intro_left sepConj_mono_left
  bupd_intro ptsTo_append ptsTo_uninit_of_full)
open Carbon.Pure (readSlice)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Authenticator PolyDecoder PolynomialError V1State States
  PolynomialDecoder CIPHERTEXT2_SIZE AUTHENTICATOR_MACSIZE decoderFromPbStateDecode
  StatesResult.ofPanic pbToProtoPolyDecoder spqrPolyApi spqrAuthApi)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (EkSentCt1Received)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecSliceOwn SpqrNestedByteVecOwn ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn UnchunkedEkSentCt1ReceivedPBOwn
  OptUnchunkedEkSentCt1ReceivedPBOwn PolynomialDecoderPBOwn polyDecoderFromPb_isOk)
open LibsignalBinary.Proofs.Spqr.StatesDefs (UnchunkedEkSentCt1ReceivedOwn EkSentCt1ReceivedResultOwn
  polyDecoderFromPbCallSpec_frameX16 polyDecoderFromPbCallSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbPlacement
  SpqrStatesFromPbDeps freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok
  ofNat64_ne_nicheMinus1 add_ofNat_bound leBytes64_length ptsTo_leBytes64_pair)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (jump_join cbz_zero_of_lt cbz_ne_zero cmn_minus1_beq_iff
  pure_sepConj_eq_exists reaches_bupd_in reaches_rw_in open_byteVec_in open_optProtoAuth_none_in
  open_protoAuth_in open_auth_in forget_u64 reclaim_ite_buf)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (shiftStatesAt shiftStatesAt_addr
  flatMap_leBytes32_len statesCodeAtomLoaded_subslice)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (optCallAuthPhys optCallAuthSlots optDecPhys
  optDecSlots statesFromPbPhysNeed statesFromPbSlotsNeed statesSubStackNeed CsStatesFrame
  StatesCalleeSavedSlots StatesPostGoal csStatesFrame_step csStatesFrame_after_call
  spqrErrWitness_msgDecode open_spqrErr_3u64_in)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ArmEntryRegs ArmEntryBounds)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunked (ekSentCt1RecvFromPbPhysNeed ekSentCt1RecvFromPbSlotsNeed)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm4a (arm4PrepDecAtom codeAtomLoaded_arm4PrepDec
  bupd_join_zero word64_readSlice_at ptsNeeded_beq_iff split_ptsToU64_1_4_2_1
  UcParts exec_drop_pts_10e8 OptDecState exec_drop_optDec_10dc)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm4b (split_uninit_off bupd_join_off u0 f8
  exec_drop_uc_1a08 Arm4SpillOwn exec_arm4_after_polyDec_0968)

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  polyDecoderFromPbCallSpec_frameX16 polyDecoderFromPbCallSpec_frameX30

private def arm4EntryWords : List (BitVec 32) :=
  [0xa947239b#32, 0x3cc18380#32, 0xa940df95#32, 0xf9401796#32, 0x3dc00f82#32, 0xf9402380#32, 0x3cc48381#32,
   0xb100077f#32, 0xf9402f98#32, 0xf9404394#32, 0xfd404788#32, 0xf9404b99#32, 0xf81f83a8#32, 0x54003b80#32,
   0xb9408b88#32, 0x7101411f#32, 0x54003b20#32, 0xb10006bf#32, 0x54000300#32, 0xf9401f81#32, 0xf9401399#32,
   0xb100043f#32, 0x54000140#32, 0xf9402b9a#32, 0xb4000061#32, 0x52800022#32]
def arm4EntryAtom : CodeAtom :=
  { id := { unit := "_spqr_arm4Entry", idx := 0 }, align := 4,
    bytes := arm4EntryWords.flatMap leBytes32, relocs := [] }
set_option maxRecDepth 65536 in
theorem codeAtomLoaded_arm4Entry {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded arm4EntryAtom (shiftStatesAt pl 0xe8#64) :=
  statesCodeAtomLoaded_subslice (off := 0xe8) (nw := 26) (by omega) rfl rfl
    (flatMap_leBytes32_len arm4EntryWords) (by decide) (by omega) (by decide)

theorem states_from_pb_arm4_valid (F : ShaCompress) (pb : V1State)
    (v : V1State.Chunked.EkSentCt1Received) (hpb : pb.innerState = some (.ekSentCt1Received v))
    (hpts : ∀ d, v.receivingCt2 = some d → d.ptsNeeded.toNat = (CIPHERTEXT2_SIZE + AUTHENTICATOR_MACSIZE) / 2) :
    States.from_pb spqrPolyApi (spqrAuthApi F) pb =
      match v.uc with
      | none => .error (.err .stateDecode)
      | some u =>
        match EkSentCt1Received.from_pb (spqrAuthApi F) u with
        | .error e => .error e
        | .ok uc =>
          match v.receivingCt2 with
          | none => .error (.err .stateDecode)
          | some d =>
            match CryptoVerification.LibsignalSpqrV1.PolyDecoder.fromPb (pbToProtoPolyDecoder d) with
            | .error p => .error (.panic (.spqr p.toSpqrPanic))
            | .ok (.error _) => .error (.err .stateDecode)
            | .ok (.ok dec) => .ok (.ekSentCt1Received { uc := uc, receiving_ct2 := dec }) := by
  unfold States.from_pb CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.from_pb
    decoderFromPbStateDecode StatesResult.ofPanic spqrPolyApi
  rw [hpb]
  cases hd : v.receivingCt2 <;> cases huc : v.uc
  · simp [hd, huc, Functor.map, Except.map, Bind.bind, Except.bind]
  · rename_i u; cases hek : EkSentCt1Received.from_pb (spqrAuthApi F) u <;>
      simp [hd, huc, hek, Functor.map, Except.map, Bind.bind, Except.bind]
  · rename_i d; simp [hd, huc, hpts d hd, Functor.map, Except.map, Bind.bind, Except.bind]
  · rename_i d u
    cases hek : EkSentCt1Received.from_pb (spqrAuthApi F) u
    · simp [hd, huc, hek, hpts d hd, Functor.map, Except.map, Bind.bind, Except.bind]
    · cases hdec : CryptoVerification.LibsignalSpqrV1.PolyDecoder.fromPb (pbToProtoPolyDecoder d) with
      | error _ =>
        simp [hd, huc, hek, hdec, hpts d hd, Functor.map, Except.map, Bind.bind, Except.bind,
          Except.mapError, CryptoVerification.LibsignalSpqrV1.ToStatesPanic.toStatesPanic]
      | ok res =>
        cases res <;>
          simp [hd, huc, hek, hdec, hpts d hd, Functor.map, Except.map, Bind.bind, Except.bind, Except.mapError]

theorem pack_dec_flat40 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (d : PolynomialDecoder) :
    PolynomialDecoderPBOwn m.Block ptr .full d ⊢
      ∃ₛ cap0 : Nat, ∃ₛ buf0 : BitVec 64, ∃ₛ pad7 : List (BitVec 8),
        ⌜(pbToProtoPolyDecoder d).pts.length ≤ cap0 ∧ cap0 * 24 < 2 ^ 63 ∧ buf0 ≠ 0#64 ∧
          buf0.toNat % 8 = 0 ∧ buf0.toNat + cap0 * 24 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
        ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap0) ++ leBytes64 buf0 ++
          leBytes64 (BitVec.ofNat 64 (pbToProtoPolyDecoder d).pts.length) ++
          (leBytes32 (pbToProtoPolyDecoder d).ptsNeeded ++ leBytes32 (pbToProtoPolyDecoder d).polys) ++
          ([if (pbToProtoPolyDecoder d).isComplete then 1#8 else 0#8] ++ pad7)) ∗
        (if cap0 = 0 then emp else SpqrByteVecSliceOwn m.Block buf0 .full (pbToProtoPolyDecoder d).pts ∗
          ptsToUninit (buf0 + BitVec.ofNat 64 ((pbToProtoPolyDecoder d).pts.length * 24))
            ((cap0 - (pbToProtoPolyDecoder d).pts.length) * 24) ∗ m.Block buf0 (cap0 * 24)) := by
  set dpb := pbToProtoPolyDecoder d
  unfold PolynomialDecoderPBOwn ProtoPolyDecoderOwn SpqrNestedByteVecOwn
  apply Carbon.sepExists_elim; intro pad7
  apply Carbon.pure_sepConj_elim_left; rintro ⟨_, hpad7⟩
  rw [sepExists_sepConj_left]; apply Carbon.sepExists_elim; intro cap0
  rw [sepExists_sepConj_left]; apply Carbon.sepExists_elim; intro buf0
  simp only [sepConj_assoc]
  apply Carbon.pure_sepConj_elim_left
  rintro ⟨_, hle0, hc0_24, hne0, hal0, hb0⟩; simp only [↓reduceIte]
  set flat := leBytes64 (BitVec.ofNat 64 cap0) ++ leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length) ++
    (leBytes32 dpb.ptsNeeded ++ leBytes32 dpb.polys) ++ ([if dpb.isComplete then 1#8 else 0#8] ++ pad7)
  have hflat : (ptsToU64 ptr .full (BitVec.ofNat 64 cap0) ∗ ptsToU64 (ptr + 8#64) .full buf0 ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 dpb.pts.length) ∗ ptsToU32 (ptr + 0x18#64) .full dpb.ptsNeeded ∗
      ptsToU32 (ptr + 0x1c#64) .full dpb.polys ∗ ptsToU8 (ptr + 0x20#64) .full (if dpb.isComplete then 1#8 else 0#8) ∗
      ptsTo (ptr + 0x21#64) .full pad7) = ptsTo ptr .full flat := by
    symm; dsimp only [flat]; unfold ptsToU64 ptsToU32 ptsToU8; simp only [List.append_assoc]
    rw [ptsTo_append (by simp [hpad7]), leBytes64_length, ptsTo_append (by simp [hpad7]), leBytes64_length,
      ptsTo_append (by simp [hpad7]), leBytes64_length, ptsTo_append (by simp [hpad7]),
      show (leBytes32 dpb.ptsNeeded).length = 4 from rfl, ptsTo_append (by simp [hpad7]),
      show (leBytes32 dpb.polys).length = 4 from rfl, ptsTo_append (by simp [hpad7]), List.length_singleton]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine Entails.trans ?_ (sepExists_intro _ cap0); refine Entails.trans ?_ (sepExists_intro _ buf0)
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine pure_sepConj_intro_left ⟨hle0, hc0_24, hne0, hal0, hb0, hpad7⟩ ?_; rw [← hflat]; sep_perm

/-! ## 1. Bad-`ptsNeeded` Path (`0x00e8..0x0198 -> 0x10e8`) -/

private theorem exec_arm4_bad_0168 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (rb0 rb1 : MachineRegs)
    (pbPtr sretPtr buf0 bufDk bufCt1 : BitVec 64) (cap0 capDk capCt1 : Nat) (pb : V1State)
    (d : PolynomialDecoder) (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode))
    (hle0 : (pbToProtoPolyDecoder d).pts.length ≤ cap0) (hc0_24 : cap0 * 24 < 2 ^ 63)
    (hne0 : buf0 ≠ 0#64) (hal0 : buf0.toNat % 8 = 0) (hb0 : buf0.toNat + cap0 * 24 ≤ 2 ^ 64)
    (hdk63 : capDk < 2 ^ 63) (hdk_ne : bufDk ≠ 0#64) (hct63 : capCt1 < 2 ^ 63) (hct_ne : bufCt1 ≠ 0#64)
    (hcs1 : CsStatesFrame rb0 rb1) (hsp1 : rb1.sp = rb0.sp - 0x980#64) (hx19_1 : rb1.x19 = sretPtr)
    (hx20_1 : rb1.x20 = BitVec.ofNat 64 (pbToProtoPolyDecoder d).pts.length)
    (hx21_1 : rb1.x21 = BitVec.ofNat 64 capDk) (hx22_1 : rb1.x22 = bufCt1) (hx23_1 : rb1.x23 = bufDk)
    (hx25_1 : rb1.x25 = BitVec.ofNat 64 capCt1) (hx27_1 : rb1.x27 = BitVec.ofNat 64 cap0)
    (hx29_1 : rb1.x29 = (rb0.sp - 0x980#64) + 0x920#64) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0168#64)
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0x918#64) .full buf0 ∗ StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        (if capDk = 0 then emp else ptsToUninit bufDk capDk ∗ m.Block bufDk capDk) ∗
        (if capCt1 = 0 then emp else ptsToUninit bufCt1 capCt1 ∗ m.Block bufCt1 capCt1) ∗
        (if cap0 = 0 then emp else SpqrByteVecSliceOwn m.Block buf0 .full (pbToProtoPolyDecoder d).pts ∗
          ptsToUninit (buf0 + BitVec.ofNat 64 ((pbToProtoPolyDecoder d).pts.length * 24))
            ((cap0 - (pbToProtoPolyDecoder d).pts.length) * 24) ∗ m.Block buf0 (cap0 * 24)) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  have _hv78 := hpl.ven_states_from_pb 0x0178 (by decide); have _hv8c := hpl.ven_states_from_pb 0x018c (by decide)
  have hsub_d : deps.deallocSN ≤ statesSubStackNeed deps := by dsimp only [statesSubStackNeed]; omega
  have hsp0_16 := hb.sp0_align16; set dpb := pbToProtoPolyDecoder d
  suffices h017c : ∀ rb2 : MachineRegs, CsStatesFrame rb0 rb2 → rb2.sp = rb0.sp - 0x980#64 →
      rb2.x19 = sretPtr → rb2.x20 = BitVec.ofNat 64 dpb.pts.length → rb2.x22 = bufCt1 →
      rb2.x25 = BitVec.ofNat 64 capCt1 → rb2.x27 = BitVec.ofNat 64 cap0 → rb2.x29 = (rb0.sp - 0x980#64) + 0x920#64 →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x017c#64)
        (ctx ∗ regsOwn rb2 ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
          ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
          ptsToU64 ((rb0.sp - 0x980#64) + 0x918#64) .full buf0 ∗ StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
          (if capCt1 = 0 then emp else ptsToUninit bufCt1 capCt1 ∗ m.Block bufCt1 capCt1) ∗
          (if cap0 = 0 then emp else SpqrByteVecSliceOwn m.Block buf0 .full dpb.pts ∗
            ptsToUninit (buf0 + BitVec.ofNat 64 (dpb.pts.length * 24)) ((cap0 - dpb.pts.length) * 24) ∗ m.Block buf0 (cap0 * 24)) ∗
          ptsToUninit pbPtr 0xe0 ∗ m.Heap physAvail slotsAvail)
        (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
          (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) by
    have hrb1 : rb1 =
        { rb1 with sp := rb0.sp - 0x980#64, x19 := sretPtr, x20 := BitVec.ofNat 64 dpb.pts.length,
                   x21 := BitVec.ofNat 64 capDk, x22 := bufCt1, x23 := bufDk,
                   x25 := BitVec.ofNat 64 capCt1, x27 := BitVec.ofNat 64 cap0, x29 := (rb0.sp - 0x980#64) + 0x920#64 } := by
      cases rb1; subst hsp1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx25_1 hx27_1 hx29_1; rfl
    conv in regsOwn _ => rw [hrb1]
    sym_steps to 0x0168; sym_branch hcbzDk
    · have h0 := cbz_zero_of_lt hdk63 hcbzDk; simp only [h0, ↓reduceIte, emp_sepConj]
      refine jump_join (h017c _ ?_ rfl rfl rfl rfl rfl rfl rfl) (by sep_perm); exact csStatesFrame_step hcs1 _
    · have hne := cbz_ne_zero hcbzDk; simp only [hne, ↓reduceIte]
      sym_steps to 0x0178; sym_call (dealloc_no_refund_ok deps bufDk capDk physAvail slotsAvail)
      exact jump_join (h017c _ (csStatesFrame_after_call hcs1 ‹CalleeSavedPreserved _ _›) rfl rfl rfl rfl rfl rfl rfl) (by sep_perm)
  intro rb2 hcs2 hsp2 hx19_2 hx20_2 hx22_2 hx25_2 hx27_2 hx29_2
  suffices h0190 : ∀ rb3 : MachineRegs, CsStatesFrame rb0 rb3 → rb3.sp = rb0.sp - 0x980#64 →
      rb3.x19 = sretPtr → rb3.x20 = BitVec.ofNat 64 dpb.pts.length →
      rb3.x27 = BitVec.ofNat 64 cap0 → rb3.x29 = (rb0.sp - 0x980#64) + 0x920#64 →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0190#64)
        (ctx ∗ regsOwn rb3 ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
          ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
          ptsToU64 ((rb0.sp - 0x980#64) + 0x918#64) .full buf0 ∗ StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
          (if cap0 = 0 then emp else SpqrByteVecSliceOwn m.Block buf0 .full dpb.pts ∗
            ptsToUninit (buf0 + BitVec.ofNat 64 (dpb.pts.length * 24)) ((cap0 - dpb.pts.length) * 24) ∗ m.Block buf0 (cap0 * 24)) ∗
          ptsToUninit pbPtr 0xe0 ∗ m.Heap physAvail slotsAvail)
        (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
          (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) by
    have hrb2 : rb2 =
        { rb2 with sp := rb0.sp - 0x980#64, x19 := sretPtr, x20 := BitVec.ofNat 64 dpb.pts.length,
                   x22 := bufCt1, x25 := BitVec.ofNat 64 capCt1, x27 := BitVec.ofNat 64 cap0, x29 := (rb0.sp - 0x980#64) + 0x920#64 } := by
      cases rb2; subst hsp2 hx19_2 hx20_2 hx22_2 hx25_2 hx27_2 hx29_2; rfl
    conv in regsOwn _ => rw [hrb2]
    sym_steps to 0x017c; sym_branch hcbzCt
    · have h0 := cbz_zero_of_lt hct63 hcbzCt; simp only [h0, ↓reduceIte, emp_sepConj]
      refine jump_join (h0190 _ ?_ rfl rfl rfl rfl rfl) (by sep_perm); exact csStatesFrame_step hcs2 _
    · have hne := cbz_ne_zero hcbzCt; simp only [hne, ↓reduceIte]
      sym_steps to 0x018c; sym_call (dealloc_no_refund_ok deps bufCt1 capCt1 physAvail slotsAvail)
      exact jump_join (h0190 _ (csStatesFrame_after_call hcs2 ‹CalleeSavedPreserved _ _›) rfl rfl rfl rfl rfl) (by sep_perm)
  intro rb3 hcs3 hsp3 hx19_3 hx20_3 hx27_3 hx29_3
  have hrb3 : rb3 =
      { rb3 with sp := rb0.sp - 0x980#64, x19 := sretPtr, x20 := BitVec.ofNat 64 dpb.pts.length,
                 x27 := BitVec.ofNat 64 cap0, x29 := (rb0.sp - 0x980#64) + 0x920#64 } := by
    cases rb3; subst hsp3 hx19_3 hx20_3 hx27_3 hx29_3; rfl
  conv in regsOwn _ => rw [hrb3]
  sym_steps to 0x10e8
  refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x918#64) buf0) (by sep_frame; exact Entails.rfl) ?_
  refine jump_join (exec_drop_pts_10e8 deps rb0 _ pbPtr sretPtr buf0 cap0 dpb.pts pb .msgDecode
    physAvail slotsAvail (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)
    physAvail slotsAvail hpl hcode hb.hsp0 hb.hsp980 hb.hsret_bnd hsub_d herr
    hle0 hc0_24 hne0 hal0 hb0 ?_ rfl rfl rfl rfl rfl (by omega) (by omega))
    (by dsimp only []; sep_rw [← emp_sepConj (ptsToUninit pbPtr 0xe0)]; sep_rw [spqrErrWitness_msgDecode rb3.x22 rb3.x24]; sep_perm)
  exact csStatesFrame_step hcs3 _

private theorem word64_append_0 (xs ys : List (BitVec 8)) (h : xs.length = 8) :
    word64OfBytesLE (xs ++ ys) 0 = word64OfBytesLE xs 0 := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> try simp at h
  rfl
private theorem word64_append_8 (xs ys : List (BitVec 8)) (h : xs.length = 8) :
    word64OfBytesLE (xs ++ ys) 8 = word64OfBytesLE ys 0 := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> try simp at h
  rfl
private theorem word64_readSlice16_0 (a b : BitVec 64) (rest : List (BitVec 8)) :
    word64OfBytesLE (readSlice (leBytes64 a ++ (leBytes64 b ++ rest)) 0 16) 0 = a := by
  unfold readSlice; rw [List.drop_zero, ← List.append_assoc, List.take_append_of_le_length (by simp),
    List.take_of_length_le (by simp), word64_append_0 (leBytes64 a) (leBytes64 b) (by simp)]
  exact Carbon.Pure.word64OfBytesLE_leBytes64 a
private theorem word64_readSlice16_8 (a b : BitVec 64) (rest : List (BitVec 8)) :
    word64OfBytesLE (readSlice (leBytes64 a ++ (leBytes64 b ++ rest)) 0 16) 8 = b := by
  unfold readSlice; rw [List.drop_zero, ← List.append_assoc, List.take_append_of_le_length (by simp),
    List.take_of_length_le (by simp), word64_append_8 (leBytes64 a) (leBytes64 b) (by simp)]
  exact Carbon.Pure.word64OfBytesLE_leBytes64 b
private theorem word64_rs8 (bs : List (BitVec 8)) (off : Nat) (w : BitVec 64)
    (h : (bs.drop off).take 8 = leBytes64 w) : word64OfBytesLE (readSlice bs off 8) 0 = w := by
  unfold readSlice; rw [h]; exact Carbon.Pure.word64OfBytesLE_leBytes64 w

attribute [local irreducible] word64OfBytesLE word128OfBytesLE

private theorem with_cur_rb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : ∀ rbCur : MachineRegs, rb = rbCur → Reaches onExit pc (ctx ∗ regsOwn rbCur ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post := hk rb rfl

set_option maxHeartbeats 800000 in
theorem exec_arm4_bad_ptsNeeded {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.EkSentCt1Received) (d : PolynomialDecoder) (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail) (hr : ArmEntryRegs rb0 rb pbPtr sretPtr)
    (hpb : pb.innerState = some (.ekSentCt1Received v)) (hd : v.receivingCt2 = some d)
    (hbad : d.ptsNeeded.toNat ≠ (CIPHERTEXT2_SIZE + AUTHENTICATOR_MACSIZE) / 2) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x00e8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        ptsToUninit pbPtr 8 ∗ OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (pbPtr + 8#64) .full v.uc ∗
        PolynomialDecoderPBOwn m.Block (pbPtr + 0x70#64) .full d ∗
        ptsToUninit (pbPtr + 0x98#64) 72 ∗ m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode) := by
    unfold States.from_pb CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.from_pb
    simp [hpb, hd, hbad, Bind.bind, Except.bind, Functor.map, Except.map]
  have hsub_d : deps.deallocSN ≤ statesSubStackNeed deps := by dsimp only [statesSubStackNeed]; omega
  have hsp0_16 := hb.sp0_align16; have _hpb_al := hb.hpb_al; set dpb := pbToProtoPolyDecoder d
  refine reaches_rw_in (pack_dec_flat40 m (pbPtr + 0x70#64) d) (by sep_frame; exact Entails.rfl) ?_
  conv in (_ ∗ _) => simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun cap0 => Reaches.exists_left fun buf0 => Reaches.exists_left fun pad7 =>
    Reaches.exists_left fun ⟨hle0, hc0_24, hne0, hal0, hb0, hpad7⟩ => ?_
  set dec40 := leBytes64 (BitVec.ofNat 64 cap0) ++ leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length) ++
    (leBytes32 dpb.ptsNeeded ++ leBytes32 dpb.polys) ++ ([if dpb.isComplete then 1#8 else 0#8] ++ pad7)
  have hdec40_len : dec40.length = 40 := by simp [dec40, hpad7]
  have hd_cap : word64OfBytesLE (readSlice dec40 0 16) 0 = BitVec.ofNat 64 cap0 := by
    dsimp only [dec40]; simp only [List.append_assoc]; exact word64_readSlice16_0 _ _ _
  have hd_buf : word64OfBytesLE (readSlice dec40 0 16) 8 = buf0 := by
    dsimp only [dec40]; simp only [List.append_assoc]; exact word64_readSlice16_8 _ _ _
  have hd_len : word64OfBytesLE (readSlice dec40 16 8) 0 = BitVec.ofNat 64 dpb.pts.length :=
    word64_readSlice_at (leBytes64 _ ++ leBytes64 _) _ _ 16 (by simp)
  have hd_ptsN : word32OfBytesLE (readSlice dec40 24 4) 0 = dpb.ptsNeeded := by
    dsimp only [dec40]; unfold readSlice
    have h24 : (leBytes64 (BitVec.ofNat 64 cap0) ++ leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length)).length = 24 := by simp
    rw [List.append_assoc (leBytes64 (BitVec.ofNat 64 cap0) ++ leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length)),
      ← h24, List.drop_left, List.append_assoc (leBytes32 dpb.ptsNeeded),
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
      Carbon.Pure.word32OfBytesLE_leBytes32]
  have hrec_dec : (ptsTo (pbPtr + 0x70#64) .full dec40 ∗ ptsToUninit (pbPtr + 0x98#64) 72) ⊢
      |==> ptsToUninit (pbPtr + 0x70#64) 112 :=
    bupd_join_off pbPtr 0x70 40 72 0x98 112 (by rw [← hdec40_len]; exact ptsTo_uninit_of_full _ _) (u0 pbPtr 0x98 72)
  have hrb_e : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr, x28 := pbPtr, x29 := (rb0.sp - 0x980#64) + 0x920#64 } := by
    rcases hr with ⟨_, hsp, _, hx19, _, _, _, hx28, hx29⟩; cases rb; subst hsp hx19 hx28 hx29; rfl
  conv in regsOwn _ => rw [hrb_e]
  cases huc : v.uc with
  | none =>
    dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]
    conv in (_ ∗ _) => simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun tail96 => Reaches.exists_left fun ⟨_, htail96⟩ => ?_
    have hm_uc : (ptsToU64 (pbPtr + 8#64) .full vecNoneNicheWord ∗ ptsTo ((pbPtr + 8#64) + 8#64) .full tail96) =
        ptsTo (pbPtr + 8#64) .full (leBytes64 vecNoneNicheWord ++ tail96) := by
      unfold ptsToU64; symm
      rw [ptsTo_append (by rw [leBytes64_length, htail96]; decide), leBytes64_length]
    refine reaches_rw_in (Entails.of_eq hm_uc) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x011c; rw [hd_cap, hd_buf, hd_len]; sym_branch hbr1
    · exfalso; exact ofNat64_ne_nicheMinus1 (by omega) ((cmn_minus1_beq_iff _).mp hbr1)
    · sym_steps to 0x0128; rw [hd_ptsN]; sym_branch hbr2
      · exfalso; exact hbad ((ptsNeeded_beq_iff dpb.ptsNeeded).mp hbr2)
      · sym_steps to 0x0130; sym_branch _hbr3; sym_steps to 0x10e8
        refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x918#64) _) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in hrec_dec (by sep_frame; exact Entails.rfl) ?_
        have hrec_pb : (ptsToUninit pbPtr 8 ∗ ptsTo (pbPtr + 8#64) .full (leBytes64 vecNoneNicheWord ++ tail96) ∗
            ptsToUninit (pbPtr + 0x70#64) 112) ⊢ |==> ptsToUninit pbPtr 0xe0 := by
          have hl : (leBytes64 vecNoneNicheWord ++ tail96).length = 104 := by simp [htail96]
          exact bupd_join_zero pbPtr 8 216 0xe0 (bupd_intro _)
            (bupd_join_off pbPtr 8 104 112 0x70 216 (by rw [← hl]; exact ptsTo_uninit_of_full _ _) (u0 pbPtr 0x70 112))
        refine reaches_bupd_in hrec_pb (by sep_frame; exact Entails.rfl) ?_
        refine jump_join (exec_drop_pts_10e8 deps rb0 _ pbPtr sretPtr buf0 cap0 dpb.pts pb .msgDecode
          physAvail slotsAvail (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)
          physAvail slotsAvail hpl hcode hb.hsp0 hb.hsp980 hb.hsret_bnd hsub_d herr
          hle0 hc0_24 hne0 hal0 hb0 ?_ rfl rfl rfl rfl rfl (by omega) (by omega))
          (by dsimp only []; sep_rw [← emp_sepConj (ptsToUninit pbPtr 0xe0)]; sep_rw [spqrErrWitness_msgDecode (word64OfBytesLE (readSlice tail96 24 8) 0) (word64OfBytesLE (readSlice tail96 72 8) 0)]; sep_perm)
        exact csStatesFrame_step hr.csF _
  | some u =>
    have _hv50 := hpl.ven_states_from_pb 0x0150 (by decide); have _hv64 := hpl.ven_states_from_pb 0x0164 (by decide)
    dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn]
    conv in (_ ∗ _) => simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun _ => ?_
    refine open_byteVec_in m (pbPtr + 8#64) u.dk (by sep_frame; exact Entails.rfl) fun capDk bufDk _ hdk_le hdk63 hdk_ne _ => ?_
    refine open_byteVec_in m ((pbPtr + 8#64) + 0x18#64) u.ct1 (by sep_frame; exact Entails.rfl) fun capCt1 bufCt1 _ hct_le hct63 hct_ne _ => ?_
    refine reaches_bupd_in (reclaim_ite_buf m bufDk u.dk capDk hdk_le (by omega)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (reclaim_ite_buf m bufCt1 u.ct1 capCt1 hct_le (by omega)) (by sep_frame; exact Entails.rfl) ?_
    have hm_dk : (ptsToU64 (pbPtr + 8#64) .full (BitVec.ofNat 64 capDk) ∗ ptsToU64 ((pbPtr + 8#64) + 8#64) .full bufDk) =
        ptsTo (pbPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 capDk) ++ leBytes64 bufDk) :=
      (ptsTo_leBytes64_pair (pbPtr + 8#64) .full _ _).symm
    refine reaches_rw_in (Entails.of_eq hm_dk) (by sep_frame; exact Entails.rfl) ?_
    have hrec_pb88 : ∀ (r88 : List (BitVec 8)), r88.length = 88 →
        (ptsToUninit pbPtr 8 ∗ ptsTo (pbPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 capDk) ++ leBytes64 bufDk) ∗
          ptsTo (pbPtr + 24#64) .full r88 ∗ ptsToUninit (pbPtr + 0x70#64) 112) ⊢ |==> ptsToUninit pbPtr 0xe0 := fun r88 h88 => by
      have h16 : (leBytes64 (BitVec.ofNat 64 capDk) ++ leBytes64 bufDk).length = 16 := by simp
      exact bupd_join_zero pbPtr 8 216 0xe0 (bupd_intro _) (bupd_join_off pbPtr 8 16 200 24 216
        (by rw [← h16]; exact ptsTo_uninit_of_full _ _) (bupd_join_off pbPtr 24 88 112 0x70 200 (by rw [← h88]; exact ptsTo_uninit_of_full _ _) (u0 pbPtr 0x70 112)))
    have hgo0168 := fun (rb1 : MachineRegs) (hcs1 : CsStatesFrame rb0 rb1) (hsp1 : rb1.sp = rb0.sp - 0x980#64)
        (hx19_1 : rb1.x19 = sretPtr) (hx20_1 : rb1.x20 = BitVec.ofNat 64 dpb.pts.length) (hx21_1 : rb1.x21 = BitVec.ofNat 64 capDk)
        (hx22_1 : rb1.x22 = bufCt1) (hx23_1 : rb1.x23 = bufDk) (hx25_1 : rb1.x25 = BitVec.ofNat 64 capCt1)
        (hx27_1 : rb1.x27 = BitVec.ofNat 64 cap0) (hx29_1 : rb1.x29 = (rb0.sp - 0x980#64) + 0x920#64) =>
      exec_arm4_bad_0168 deps rb0 rb1 pbPtr sretPtr buf0 bufDk bufCt1 cap0 capDk capCt1 pb d physAvail slotsAvail
        hpl hcode hb herr hle0 hc0_24 hne0 hal0 hb0 hdk63 hdk_ne hct63 hct_ne hcs1 hsp1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx25_1 hx27_1 hx29_1
    cases hauth : u.auth with
    | none =>
      refine open_optProtoAuth_none_in m.Block ((pbPtr + 8#64) + 0x30#64) (by sep_frame; exact Entails.rfl) fun tail40 _ htail40 => ?_
      set rest88 := leBytes64 (BitVec.ofNat 64 u.dk.length) ++ leBytes64 (BitVec.ofNat 64 capCt1) ++
        leBytes64 bufCt1 ++ leBytes64 (BitVec.ofNat 64 u.ct1.length) ++ leBytes64 vecNoneNicheWord ++ tail40 ++ leBytes64 u.epoch
      have _hrest88_len : rest88.length = 88 := by simp [rest88, htail40]
      have hr_pts : (ptsToU64 ((pbPtr + 8#64) + 16#64) .full (BitVec.ofNat 64 u.dk.length) ∗
          ptsToU64 ((pbPtr + 8#64) + 0x18#64) .full (BitVec.ofNat 64 capCt1) ∗ ptsToU64 (((pbPtr + 8#64) + 0x18#64) + 8#64) .full bufCt1 ∗
          ptsToU64 (((pbPtr + 8#64) + 0x18#64) + 16#64) .full (BitVec.ofNat 64 u.ct1.length) ∗
          ptsToU64 ((pbPtr + 8#64) + 0x30#64) .full vecNoneNicheWord ∗ ptsTo (((pbPtr + 8#64) + 0x30#64) + 8#64) .full tail40 ∗
          ptsToU64 ((pbPtr + 8#64) + 0x60#64) .full u.epoch) = ptsTo (pbPtr + 24#64) .full rest88 := by
        symm; dsimp only [rest88]; simp only [List.append_assoc]
        rw [ptsTo_append (by simp [htail40]), leBytes64_length, ptsTo_append (by simp [htail40]), leBytes64_length,
          ptsTo_append (by simp [htail40]), leBytes64_length, ptsTo_append (by simp [htail40]), leBytes64_length,
          ptsTo_append (by simp [htail40]), leBytes64_length, ptsTo_append (by simp [htail40]), htail40]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
      refine reaches_rw_in (Entails.of_eq hr_pts) (by sep_frame; exact Entails.rfl) ?_
      have hent_code : ctx ⊢ CodeAtomLoaded arm4EntryAtom (shiftStatesAt pl 0xe8#64) := Entails.trans hcode codeAtomLoaded_arm4Entry
      clear hcode; rw [← shiftStatesAt_addr pl (id := arm4EntryAtom.id) 0xe8#64 0#64 0xe8#64]
      sym_steps to 0x34; rw [hd_cap, hd_buf, hd_len]; sym_branch h1
      · exfalso; exact ofNat64_ne_nicheMinus1 (by omega) ((cmn_minus1_beq_iff _).mp h1)
      · sym_steps to 0x40; rw [hd_ptsN]; sym_branch h2
        · exfalso; exact hbad ((ptsNeeded_beq_iff dpb.ptsNeeded).mp h2)
        · sym_steps to 0x48; sym_branch h3
          · exfalso; exact ofNat64_ne_nicheMinus1 hdk63 ((cmn_minus1_beq_iff _).mp h3)
          · sym_steps to 0x58
            have hw1 : word64OfBytesLE (readSlice rest88 32 8) 0 = vecNoneNicheWord := word64_rs8 rest88 32 _ rfl
            have hw22 : word64OfBytesLE (readSlice rest88 16 8) 0 = bufCt1 := word64_rs8 rest88 16 _ rfl
            have hw25 : word64OfBytesLE (readSlice rest88 8 8) 0 = BitVec.ofNat 64 capCt1 := word64_rs8 rest88 8 _ rfl
            rw [hw1]; sym_branch _h4; rw [shiftStatesAt_addr pl (id := arm4EntryAtom.id) 0xe8#64 0x80#64 0x0168#64]
            refine reaches_bupd_in hrec_dec (by sep_frame; exact Entails.rfl) ?_
            refine reaches_bupd_in (hrec_pb88 rest88 (by simp [rest88, htail40])) (by sep_frame; exact Entails.rfl) ?_
            refine jump_join (hgo0168 _ ?_ rfl rfl rfl rfl hw22 rfl hw25 rfl rfl) (by sep_perm); exact csStatesFrame_step hr.csF _
    | some a =>
      dsimp only [OptProtoAuthenticatorOwn]
      refine open_protoAuth_in m.Block ((pbPtr + 8#64) + 0x30#64) a (by sep_frame; exact Entails.rfl) fun _ => ?_
      refine open_byteVec_in m ((pbPtr + 8#64) + 0x30#64) a.rootKey (by sep_frame; exact Entails.rfl) fun capRk bufRk _ hrk_le hrk63 hrk_ne _ => ?_
      refine open_byteVec_in m (((pbPtr + 8#64) + 0x30#64) + 24#64) a.macKey (by sep_frame; exact Entails.rfl) fun capMk bufMk _ hmk_le hmk63 hmk_ne _ => ?_
      refine reaches_bupd_in (reclaim_ite_buf m bufRk a.rootKey capRk hrk_le (by omega)) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_bupd_in (reclaim_ite_buf m bufMk a.macKey capMk hmk_le (by omega)) (by sep_frame; exact Entails.rfl) ?_
      set rest88 := leBytes64 (BitVec.ofNat 64 u.dk.length) ++ leBytes64 (BitVec.ofNat 64 capCt1) ++ leBytes64 bufCt1 ++
        leBytes64 (BitVec.ofNat 64 u.ct1.length) ++ leBytes64 (BitVec.ofNat 64 capRk) ++ leBytes64 bufRk ++
        leBytes64 (BitVec.ofNat 64 a.rootKey.length) ++ leBytes64 (BitVec.ofNat 64 capMk) ++ leBytes64 bufMk ++
        leBytes64 (BitVec.ofNat 64 a.macKey.length) ++ leBytes64 u.epoch
      have _hrest88_len : rest88.length = 88 := by simp [rest88]
      have hr_pts : (ptsToU64 ((pbPtr + 8#64) + 16#64) .full (BitVec.ofNat 64 u.dk.length) ∗
          ptsToU64 ((pbPtr + 8#64) + 0x18#64) .full (BitVec.ofNat 64 capCt1) ∗ ptsToU64 (((pbPtr + 8#64) + 0x18#64) + 8#64) .full bufCt1 ∗
          ptsToU64 (((pbPtr + 8#64) + 0x18#64) + 16#64) .full (BitVec.ofNat 64 u.ct1.length) ∗
          ptsToU64 ((pbPtr + 8#64) + 0x30#64) .full (BitVec.ofNat 64 capRk) ∗ ptsToU64 (((pbPtr + 8#64) + 0x30#64) + 8#64) .full bufRk ∗
          ptsToU64 (((pbPtr + 8#64) + 0x30#64) + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
          ptsToU64 (((pbPtr + 8#64) + 0x30#64) + 24#64) .full (BitVec.ofNat 64 capMk) ∗
          ptsToU64 ((((pbPtr + 8#64) + 0x30#64) + 24#64) + 8#64) .full bufMk ∗
          ptsToU64 ((((pbPtr + 8#64) + 0x30#64) + 24#64) + 16#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
          ptsToU64 ((pbPtr + 8#64) + 0x60#64) .full u.epoch) = ptsTo (pbPtr + 24#64) .full rest88 := by
        symm; dsimp only [rest88]; simp only [List.append_assoc]; iterate 10 rw [ptsTo_append (by simp), leBytes64_length]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
      refine reaches_rw_in (Entails.of_eq hr_pts) (by sep_frame; exact Entails.rfl) ?_
      have hent_code : ctx ⊢ CodeAtomLoaded arm4EntryAtom (shiftStatesAt pl 0xe8#64) := Entails.trans hcode codeAtomLoaded_arm4Entry
      have hcode_keep := hcode; clear hcode; rw [← shiftStatesAt_addr pl (id := arm4EntryAtom.id) 0xe8#64 0#64 0xe8#64]
      sym_steps to 0x34; rw [hd_cap, hd_buf, hd_len]; sym_branch h1
      · exfalso; exact ofNat64_ne_nicheMinus1 (by omega) ((cmn_minus1_beq_iff _).mp h1)
      · sym_steps to 0x40; rw [hd_ptsN]; sym_branch h2
        · exfalso; exact hbad ((ptsNeeded_beq_iff dpb.ptsNeeded).mp h2)
        · sym_steps to 0x48; sym_branch h3
          · exfalso; exact ofNat64_ne_nicheMinus1 hdk63 ((cmn_minus1_beq_iff _).mp h3)
          · sym_steps to 0x58
            have hw1 : word64OfBytesLE (readSlice rest88 32 8) 0 = BitVec.ofNat 64 capRk := word64_rs8 rest88 32 _ rfl
            have hw0 : word64OfBytesLE (readSlice rest88 40 8) 0 = bufRk := word64_rs8 rest88 40 _ rfl
            have hw22 : word64OfBytesLE (readSlice rest88 16 8) 0 = bufCt1 := word64_rs8 rest88 16 _ rfl
            have hw24 : word64OfBytesLE (readSlice rest88 64 8) 0 = bufMk := word64_rs8 rest88 64 _ rfl
            have hw25 : word64OfBytesLE (readSlice rest88 8 8) 0 = BitVec.ofNat 64 capCt1 := word64_rs8 rest88 8 _ rfl
            have hw26 : word64OfBytesLE (readSlice rest88 56 8) 0 = BitVec.ofNat 64 capMk := word64_rs8 rest88 56 _ rfl
            rw [hw1]; sym_branch h4
            · exfalso; exact ofNat64_ne_nicheMinus1 hrk63 ((cmn_minus1_beq_iff _).mp h4)
            · sym_steps to 0x60; rw [shiftStatesAt_addr pl (id := arm4EntryAtom.id) 0xe8#64 0x60#64 0x0148#64, hw0, hw22, hw24, hw25, hw26]
              clear hent_code; have hcode := hcode_keep
              refine reaches_bupd_in hrec_dec (by sep_frame; exact Entails.rfl) ?_
              refine reaches_bupd_in (hrec_pb88 rest88 (by simp [rest88])) (by sep_frame; exact Entails.rfl) ?_
              suffices h0154 : ∀ rbRk : MachineRegs, CsStatesFrame rb0 rbRk → rbRk.sp = rb0.sp - 0x980#64 →
                  rbRk.x19 = sretPtr → rbRk.x20 = BitVec.ofNat 64 dpb.pts.length →
                  rbRk.x21 = BitVec.ofNat 64 capDk → rbRk.x22 = bufCt1 → rbRk.x23 = bufDk →
                  rbRk.x24 = bufMk → rbRk.x25 = BitVec.ofNat 64 capCt1 →
                  rbRk.x26 = BitVec.ofNat 64 capMk → rbRk.x27 = BitVec.ofNat 64 cap0 → rbRk.x29 = (rb0.sp - 0x980#64) + 0x920#64 →
                  Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0154#64)
                    (ctx ∗ regsOwn rbRk ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
                      ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
                      ptsToU64 ((rb0.sp - 0x980#64) + 0x918#64) .full buf0 ∗ StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
                      (if capMk = 0 then emp else ptsToUninit bufMk capMk ∗ m.Block bufMk capMk) ∗
                      (if capDk = 0 then emp else ptsToUninit bufDk capDk ∗ m.Block bufDk capDk) ∗
                      (if capCt1 = 0 then emp else ptsToUninit bufCt1 capCt1 ∗ m.Block bufCt1 capCt1) ∗
                      (if cap0 = 0 then emp else SpqrByteVecSliceOwn m.Block buf0 .full dpb.pts ∗
                        ptsToUninit (buf0 + BitVec.ofNat 64 (dpb.pts.length * 24)) ((cap0 - dpb.pts.length) * 24) ∗ m.Block buf0 (cap0 * 24)) ∗
                      ptsToUninit pbPtr 0xe0 ∗ m.Heap physAvail slotsAvail)
                    (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
                      (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) by
                sym_branch hcbzRk
                · have h0 := cbz_zero_of_lt hrk63 hcbzRk; simp only [h0, ↓reduceIte, emp_sepConj]
                  refine jump_join (h0154 _ ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) (by sep_perm); exact csStatesFrame_step hr.csF _
                · have hne := cbz_ne_zero hcbzRk; simp only [hne, ↓reduceIte]
                  sym_steps to 0x0150; sym_call (dealloc_no_refund_ok deps bufRk capRk physAvail slotsAvail)
                  exact jump_join (h0154 _ (csStatesFrame_after_call (csStatesFrame_step hr.csF _) ‹CalleeSavedPreserved _ _›)
                    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) (by sep_perm)
              intro rbRk hcsRk hspRk hx19Rk hx20Rk hx21Rk hx22Rk hx23Rk hx24Rk hx25Rk hx26Rk hx27Rk hx29Rk
              have hrbRk : rbRk =
                  { rbRk with sp := rb0.sp - 0x980#64, x19 := sretPtr, x20 := BitVec.ofNat 64 dpb.pts.length,
                              x21 := BitVec.ofNat 64 capDk, x22 := bufCt1, x23 := bufDk, x24 := bufMk,
                              x25 := BitVec.ofNat 64 capCt1, x26 := BitVec.ofNat 64 capMk,
                              x27 := BitVec.ofNat 64 cap0, x29 := (rb0.sp - 0x980#64) + 0x920#64 } := by
                cases rbRk; subst hspRk hx19Rk hx20Rk hx21Rk hx22Rk hx23Rk hx24Rk hx25Rk hx26Rk hx27Rk hx29Rk; rfl
              conv in regsOwn _ => rw [hrbRk]
              sym_steps to 0x0154; sym_branch hcbzMk
              · have h0 := cbz_zero_of_lt hmk63 hcbzMk; simp only [h0, ↓reduceIte, emp_sepConj]
                refine jump_join (hgo0168 _ ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl) (by sep_perm); exact csStatesFrame_step hcsRk _
              · have hne := cbz_ne_zero hcbzMk; simp only [hne, ↓reduceIte]
                sym_steps to 0x0164; sym_call (dealloc_no_refund_ok deps bufMk capMk physAvail slotsAvail)
                exact jump_join (hgo0168 _ (csStatesFrame_after_call hcsRk ‹CalleeSavedPreserved _ _›)
                  rfl rfl rfl rfl rfl rfl rfl rfl rfl) (by sep_perm)

/-! ## 2. Post-`EkSentCt1Received::from_pb` (`0x08c8..0x0964`) -/

private theorem reclaim_770_13u64 (sp0 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 : BitVec 64)
    (n tot : Nat) (hn : 104 + n = tot := by decide) (h64 : tot ≤ 2 ^ 64 := by decide) :
    (ptsToU64 (sp0 + 1904#64) .full w0 ∗ ptsToU64 (sp0 + 1912#64) .full w1 ∗ ptsToU64 (sp0 + 1920#64) .full w2 ∗
      ptsToU64 (sp0 + 1928#64) .full w3 ∗ ptsToU64 (sp0 + 1936#64) .full w4 ∗ ptsToU64 (sp0 + 1944#64) .full w5 ∗
      ptsToU64 (sp0 + 1952#64) .full w6 ∗ ptsToU64 (sp0 + 1960#64) .full w7 ∗ ptsToU64 (sp0 + 1968#64) .full w8 ∗
      ptsToU64 (sp0 + 1976#64) .full w9 ∗ ptsToU64 (sp0 + 1984#64) .full w10 ∗ ptsToU64 (sp0 + 1992#64) .full w11 ∗
      ptsToU64 (sp0 + 2000#64) .full w12 ∗ ptsToUninit (sp0 + 2008#64) n) ⊢ |==> ptsToUninit (sp0 + 0x770#64) tot := by
  subst hn; have h104 :=
    bupd_join_off sp0 0x770 8 96 0x778 104 (f8 sp0 0x770 w0) (bupd_join_off sp0 0x778 8 88 0x780 96 (f8 sp0 0x778 w1)
      (bupd_join_off sp0 0x780 8 80 0x788 88 (f8 sp0 0x780 w2) (bupd_join_off sp0 0x788 8 72 0x790 80 (f8 sp0 0x788 w3)
        (bupd_join_off sp0 0x790 8 64 0x798 72 (f8 sp0 0x790 w4) (bupd_join_off sp0 0x798 8 56 0x7a0 64 (f8 sp0 0x798 w5)
          (bupd_join_off sp0 0x7a0 8 48 0x7a8 56 (f8 sp0 0x7a0 w6) (bupd_join_off sp0 0x7a8 8 40 0x7b0 48 (f8 sp0 0x7a8 w7)
            (bupd_join_off sp0 0x7b0 8 32 0x7b8 40 (f8 sp0 0x7b0 w8) (bupd_join_off sp0 0x7b8 8 24 0x7c0 32 (f8 sp0 0x7b8 w9)
              (bupd_join_off sp0 0x7c0 8 16 0x7c8 24 (f8 sp0 0x7c0 w10)
                (bupd_join_off sp0 0x7c8 8 8 0x7d0 16 (f8 sp0 0x7c8 w11) (f8 sp0 0x7d0 w12))))))))))))
  refine Entails.trans (by sep_perm) (bupd_join_off sp0 0x770 104 n 0x7d8 (104 + n) h104 (u0 sp0 0x7d8 n) rfl rfl h64)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
private theorem exec_arm4_post_uc_some_08c8 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (rb0 rb : MachineRegs) (pbPtr sretPtr w918 : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.EkSentCt1Received) (u : V1State.Unchunked.EkSentCt1Received)
    (uc : EkSentCt1Received (spqrAuthApi F)) (up : UcParts m uc) (d : PolynomialDecoder)
    (physAvail slotsAvail pa1 sa1 : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hpb : pb.innerState = some (.ekSentCt1Received v)) (huc : v.uc = some u) (hdec_opt : v.receivingCt2 = some d)
    (hpts : ∀ d', v.receivingCt2 = some d' → d'.ptsNeeded.toNat = (CIPHERTEXT2_SIZE + AUTHENTICATOR_MACSIZE) / 2)
    (hres_u : EkSentCt1Received.from_pb (spqrAuthApi F) u = .ok uc)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa1 : physAvail - ekSentCt1RecvFromPbPhysNeed deps u ≤ pa1)
    (hsa1 : slotsAvail - ekSentCt1RecvFromPbSlotsNeed deps u ≤ sa1) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x08c8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x770 ∗
        ptsToU64 (sp0 + 0x770#64) .full (BitVec.ofNat 64 up.capOrk) ∗ ptsToU64 (sp0 + 0x778#64) .full up.bufOrk ∗
        ptsToU64 (sp0 + 0x780#64) .full (BitVec.ofNat 64 uc.auth.rootKey.length) ∗
        ptsToU64 (sp0 + 0x788#64) .full (BitVec.ofNat 64 up.capOmk) ∗ ptsToU64 (sp0 + 0x790#64) .full up.bufOmk ∗
        ptsToU64 (sp0 + 0x798#64) .full (BitVec.ofNat 64 uc.auth.macKey.length) ∗
        ptsToU64 (sp0 + 0x7a0#64) .full (BitVec.ofNat 64 up.capDk) ∗ ptsToU64 (sp0 + 0x7a8#64) .full up.bufDk ∗
        ptsToU64 (sp0 + 0x7b0#64) .full (BitVec.ofNat 64 uc.dk.length) ∗
        ptsToU64 (sp0 + 0x7b8#64) .full (BitVec.ofNat 64 up.capCt1) ∗ ptsToU64 (sp0 + 0x7c0#64) .full up.bufCt1 ∗
        ptsToU64 (sp0 + 0x7c8#64) .full (BitVec.ofNat 64 uc.ct1.length) ∗ ptsToU64 (sp0 + 0x7d0#64) .full uc.epoch ∗
        ptsToUninit (sp0 + 0x7d8#64) 0x138 ∗ ptsToU64 (sp0 + 0x918#64) .full w918 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        up.liveHeaps ∗ OptDecState m (some d) rb.x27 w918 rb.x20 (rb.simd.v8.truncate 64) rb.x25 ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa1 sa1)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound
  have hsub_d : deps.deallocSN ≤ statesSubStackNeed deps := by dsimp only [statesSubStackNeed]; omega
  have hsub_dec : deps.decStackNeed ≤ statesSubStackNeed deps := by dsimp only [statesSubStackNeed]; omega
  have hphys_eq : statesFromPbPhysNeed deps pb = ekSentCt1RecvFromPbPhysNeed deps u + optDecPhys deps v.receivingCt2 := by
    unfold statesFromPbPhysNeed ekSentCt1RecvFromPbPhysNeed optCallAuthPhys
    simp [hpb, huc]; cases u.auth <;> rfl
  have hslots_eq : statesFromPbSlotsNeed deps pb = ekSentCt1RecvFromPbSlotsNeed deps u + optDecSlots deps v.receivingCt2 := by
    unfold statesFromPbSlotsNeed ekSentCt1RecvFromPbSlotsNeed optCallAuthSlots
    simp [hpb, huc]; cases u.auth <;> rfl
  have hf_valid := states_from_pb_arm4_valid F pb v hpb hpts
  have _hv964 := hpl.ven_states_from_pb 0x0964 (by decide)
  set dpb := pbToProtoPolyDecoder d; obtain ⟨decRes, hdecRes⟩ := polyDecoderFromPb_isOk dpb
  have hfst_err : ∀ e, decRes = .error e →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
    intro e he; rw [hf_valid]; simp [huc, hres_u, hdec_opt, dpb, hdecRes, he]
  have hfst_ok : ∀ dec, decRes = .ok dec →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok (.ekSentCt1Received { uc := uc, receiving_ct2 := dec }) := by
    intro dec hd; rw [hf_valid]; simp [huc, hres_u, hdec_opt, dpb, hdecRes, hd]
  dsimp only [OptDecState]
  conv in (_ ∗ _) => simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun cap0 => Reaches.exists_left fun pad7 =>
    Reaches.exists_left fun ⟨_, hle0, hc0_24, hw_ne, hw_al, hw_bnd, hpad7, hx27, hx20, hwd8, hx25⟩ => ?_
  set wCt := BitVec.ofNat 64 uc.ct1.length
  refine reaches_rw_in (Entails.of_eq (split_ptsToU64_1_4_2_1 (sp0 + 0x7c8#64) wCt)) (by sep_frame; exact Entails.rfl) ?_
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [show ptsToUninit sp0 0x770 = ptsToUninit (sp0 + 0#64) 0x770 by rw [BitVec.add_zero],
    split_uninit_off sp0 0 0x30 0x740 0x770, split_uninit_off sp0 0x30 0x10 0x730 0x740,
    split_uninit_off sp0 0x40 8 0x728 0x730, split_uninit_off sp0 0x48 8 0x720 0x728,
    split_uninit_off sp0 0x50 0x10 0x710 0x720, split_uninit_off sp0 0x60 8 0x708 0x710,
    split_uninit_off sp0 0x68 8 0x700 0x708, split_uninit_off sp0 0x70 0x10 0x6f0 0x700,
    split_uninit_off sp0 0x80 0x10 0x6e0 0x6f0, split_uninit_off sp0 0x90 8 0x6d8 0x6e0,
    split_uninit_off sp0 0x98 8 0x6d0 0x6d8, split_uninit_off sp0 0xa0 0x10 0x6c0 0x6d0,
    split_uninit_off sp0 0xb0 8 0x6b8 0x6c0, split_uninit_off sp0 0xb8 0x28 0x690 0x6b8,
    split_uninit_off sp0 0xe0 8 0x688 0x690, split_uninit_off sp0 0xe8 0x10 0x678 0x688,
    split_uninit_off sp0 0xf8 8 0x670 0x678, split_uninit_off sp0 0x100 0x290 0x3e0 0x670,
    split_uninit_off sp0 0x390 8 0x3d8 0x3e0, split_uninit_off sp0 0x398 8 0x3d0 0x3d8,
    split_uninit_off sp0 0x3a0 8 0x3c8 0x3d0, split_uninit_off sp0 0x3a8 8 0x3c0 0x3c8,
    split_uninit_off sp0 0x3b0 8 0x3b8 0x3c0, split_uninit_off sp0 0x7d8 0x128 0x10 0x138,
    show sp0 + 0#64 = sp0 by rw [BitVec.add_zero]]
  have hcode_box : True ∧ (ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) := ⟨trivial, hcode⟩
  have hgo0968 := fun (rbP : MachineRegs) (pa2 sa2 : Nat)
      (hcsP : CsStatesFrame rb0 rbP) (hspP : rbP.sp = rb0.sp - 0x980#64) (hx19P : rbP.x19 = sretPtr)
      (hx20P : rbP.x20 = BitVec.zeroExtend 64 ((wCt >>> 8).truncate 32))
      (hx21P : rbP.x21 = BitVec.zeroExtend 64 ((wCt >>> 56).truncate 8))
      (hx22P : rbP.x22 = BitVec.zeroExtend 64 ((wCt >>> 40).truncate 16))
      (hx23P : rbP.x23 = (rb0.sp - 0x980#64) + 0x770#64) (hx24P : rbP.x24 = BitVec.ofNat 64 up.capOmk)
      (hx26P : rbP.x26 = up.bufOrk) (hx27P : rbP.x27 = (rb0.sp - 0x980#64) + 0x710#64)
      (hx29P : rbP.x29 = (rb0.sp - 0x980#64) + 0x920#64)
      (hpa2 : pa1 - deps.decPhysNeed dpb ≤ pa2) (hsa2 : sa1 - deps.decSlotsNeed dpb ≤ sa2) =>
    exec_arm4_after_polyDec_0968 deps rb0 rbP pbPtr sretPtr pb uc up (BitVec.zeroExtend 128 uc.epoch) decRes
      physAvail slotsAvail (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)
      pa2 sa2 hpl hcode_box.2 hb.hsp0 hb.hsp980 hb.hsret_al hb.hsret_bnd hsub_d
      (by bv_omega)
      (by cases h : decRes with | error e => exact hfst_err e h | ok dec => exact hfst_ok dec h)
      hcsP hspP hx19P hx20P hx21P hx22P hx23P hx24P hx26P hx27P hx29P
      (by have := hb.hphys; rw [hphys_eq] at this ⊢; simp only [optDecPhys, hdec_opt] at this ⊢; dsimp only [dpb] at hpa2; omega)
      (by have := hb.hslots; rw [hslots_eq] at this ⊢; simp only [optDecSlots, hdec_opt] at this ⊢; dsimp only [dpb] at hsa2; omega)
  have hprep_code : ctx ⊢ CodeAtomLoaded arm4PrepDecAtom (shiftStatesAt pl 0x8c8#64) :=
    Entails.trans hcode codeAtomLoaded_arm4PrepDec
  clear hcode
  have hrb : rb =
      { rb with sp := sp0, x19 := sretPtr, x20 := BitVec.ofNat 64 dpb.pts.length,
                x27 := BitVec.ofNat 64 cap0, x29 := sp0 + 0x920#64 } := by
    dsimp only [sp0] at *; cases rb; subst hsp hx19 hx20 hx27 hx29; rfl
  conv in regsOwn _ => rw [hrb]
  rw [← shiftStatesAt_addr pl (id := arm4PrepDecAtom.id) 0x8c8#64 0#64 0x8c8#64]
  sym_steps to 0x14; sym_branch hbr_err
  · exfalso; exact ofNat64_ne_nicheMinus1 up.ork63 ((cmn_minus1_beq_iff _).mp hbr_err)
  · sym_steps to 0x30; sym_branch hbr_none
    · exfalso; exact ofNat64_ne_nicheMinus1 (by omega) ((cmn_minus1_beq_iff _).mp hbr_none)
    · sym_steps to 0x9c
      rw [shiftStatesAt_addr pl (id := arm4PrepDecAtom.id) 0x8c8#64 0x9c#64 0x0964#64]
      have hpack_dec : (ptsToU64 (sp0 + 912#64) .full (BitVec.ofNat 64 cap0) ∗
          ptsToU64 (sp0 + 920#64) .full w918 ∗ ptsToU64 (sp0 + 928#64) .full (BitVec.ofNat 64 dpb.pts.length) ∗
          ptsToU64 (sp0 + 936#64) .full (rb.simd.v8.truncate 64) ∗ ptsToU64 (sp0 + 944#64) .full rb.x25 ∗
          (if cap0 = 0 then emp else SpqrByteVecSliceOwn m.Block w918 .full dpb.pts ∗
            ptsToUninit (w918 + BitVec.ofNat 64 (dpb.pts.length * 24)) ((cap0 - dpb.pts.length) * 24) ∗
            m.Block w918 (cap0 * 24))) ⊢ ProtoPolyDecoderOwn m.Block (sp0 + 0x390#64) .full dpb := by
        have hd8_sp : ptsToU64 (sp0 + 936#64) .full (rb.simd.v8.truncate 64) =
            (ptsToU32 (sp0 + 936#64) .full dpb.ptsNeeded ∗ ptsToU32 (sp0 + 940#64) .full dpb.polys) := by
          unfold ptsToU64 ptsToU32; rw [hwd8, ptsTo_append (by simp), BitVec.add_assoc]; rfl
        have hx25_sp : ptsToU64 (sp0 + 944#64) .full rb.x25 =
            (ptsToU8 (sp0 + 944#64) .full (if dpb.isComplete then 1#8 else 0#8) ∗ ptsTo (sp0 + 945#64) .full pad7) := by
          unfold ptsToU64 ptsToU8; rw [hx25, ptsTo_append (by simp [hpad7])]; simp only [List.length_singleton, BitVec.add_assoc]; rfl
        rw [hd8_sp, hx25_sp]; unfold ProtoPolyDecoderOwn SpqrNestedByteVecOwn
        simp only [↓reduceIte, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        have h390_bnd : (sp0 + 912#64).toNat + 0x28 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
        refine Entails.trans ?_ (sepExists_intro _ pad7); refine pure_sepConj_intro_left ⟨h390_bnd, hpad7⟩ ?_
        refine Entails.trans (show _ ⊢
          (ptsToU64 (sp0 + 912#64) .full (BitVec.ofNat 64 cap0) ∗ ptsToU64 (sp0 + 920#64) .full w918 ∗
            ptsToU64 (sp0 + 928#64) .full (BitVec.ofNat 64 dpb.pts.length) ∗
            (if cap0 = 0 then emp else SpqrByteVecSliceOwn m.Block w918 .full dpb.pts ∗
              ptsToUninit (w918 + BitVec.ofNat 64 (dpb.pts.length * 24)) ((cap0 - dpb.pts.length) * 24) ∗
              m.Block w918 (cap0 * 24))) ∗
          (ptsToU32 (sp0 + 936#64) .full dpb.ptsNeeded ∗ ptsToU32 (sp0 + 940#64) .full dpb.polys ∗
            ptsToU8 (sp0 + 944#64) .full (if dpb.isComplete then 1#8 else 0#8) ∗ ptsTo (sp0 + 945#64) .full pad7) by sep_perm) ?_
        refine sepConj_mono_left _ (Entails.trans ?_ (sepExists_intro _ cap0))
        refine Entails.trans ?_ (sepExists_intro _ w918)
        exact pure_sepConj_intro_left ⟨by omega, hle0, hc0_24, hw_ne, hw_al, hw_bnd⟩ Entails.rfl
      refine reaches_rw_in hpack_dec (by unfold ptsToU64; sep_frame; exact Entails.rfl) ?_
      refine reaches_bupd_in (forget_u64 (sp0 + 2328#64) w918) (by sep_frame; exact Entails.rfl) ?_
      have hrec770 : (ptsToU64 (sp0 + 1904#64) .full (BitVec.ofNat 64 up.capOrk) ∗
          ptsToU64 (sp0 + 1912#64) .full up.bufOrk ∗ ptsToU64 (sp0 + 1920#64) .full (BitVec.ofNat 64 uc.auth.rootKey.length) ∗
          ptsToU64 (sp0 + 1928#64) .full (BitVec.ofNat 64 up.capOmk) ∗ ptsToU64 (sp0 + 1936#64) .full up.bufOmk ∗
          ptsToU64 (sp0 + 1944#64) .full (BitVec.ofNat 64 uc.auth.macKey.length) ∗
          ptsToU64 (sp0 + 1952#64) .full (BitVec.ofNat 64 up.capDk) ∗ ptsToU64 (sp0 + 1960#64) .full up.bufDk ∗
          ptsToU64 (sp0 + 1968#64) .full (BitVec.ofNat 64 uc.dk.length) ∗
          ptsToU64 (sp0 + 1976#64) .full (BitVec.ofNat 64 up.capCt1) ∗ ptsToU64 (sp0 + 1984#64) .full up.bufCt1 ∗
          ptsToU8 (sp0 + 1992#64) .full (wCt.truncate 8) ∗ ptsTo (sp0 + 1993#64) .full (leBytes32 ((wCt >>> 8).truncate 32)) ∗
          ptsTo (sp0 + 1997#64) .full (leBytes16 ((wCt >>> 40).truncate 16)) ∗ ptsToU8 (sp0 + 1999#64) .full ((wCt >>> 56).truncate 8) ∗
          ptsToU64 (sp0 + 2000#64) .full uc.epoch ∗ ptsToUninit (sp0 + 2008#64) 0x128) ⊢
          |==> ptsToUninit (sp0 + 0x770#64) 0x190 := by
        have hwCt_back : (ptsToU8 (sp0 + 1992#64) .full (wCt.truncate 8) ∗
            ptsTo (sp0 + 1993#64) .full (leBytes32 ((wCt >>> 8).truncate 32)) ∗
            ptsTo (sp0 + 1997#64) .full (leBytes16 ((wCt >>> 40).truncate 16)) ∗
            ptsToU8 (sp0 + 1999#64) .full ((wCt >>> 56).truncate 8)) = ptsToU64 (sp0 + 1992#64) .full wCt := by
          have hs := (split_ptsToU64_1_4_2_1 (sp0 + 1992#64) wCt).symm
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hs; exact hs
        exact Entails.trans (by sep_rw [Entails.of_eq hwCt_back]; sep_perm)
          (reclaim_770_13u64 sp0 (BitVec.ofNat 64 up.capOrk) up.bufOrk
            (BitVec.ofNat 64 uc.auth.rootKey.length) (BitVec.ofNat 64 up.capOmk) up.bufOmk
            (BitVec.ofNat 64 uc.auth.macKey.length) (BitVec.ofNat 64 up.capDk) up.bufDk
            (BitVec.ofNat 64 uc.dk.length) (BitVec.ofNat 64 up.capCt1) up.bufCt1 wCt uc.epoch 0x128 0x190)
      refine reaches_bupd_in hrec770 (by sep_frame; exact Entails.rfl) ?_
      have h770_bnd : (sp0 + 0x770#64).toNat + 0x190 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
      have h390_bnd : (sp0 + 0x390#64).toNat + 0x28 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
      have hpa_dec : deps.decPhysNeed dpb ≤ pa1 := by
        have := hb.hphys; rw [hphys_eq] at this; simp only [optDecPhys, hdec_opt] at this; dsimp only [dpb]; omega
      have hsa_dec : deps.decSlotsNeed dpb ≤ sa1 := by
        have := hb.hslots; rw [hslots_eq] at this; simp only [optDecSlots, hdec_opt] at this; dsimp only [dpb]; omega
      clear hprep_code; have hcode := hcode_box.2
      sym_call (deps.poly_dec_from_pb_ok (sp0 + 0x770#64) (sp0 + 0x390#64) dpb decRes pa1 sa1)
      have hcs_pd := ‹CalleeSavedPreserved _ _›
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun pa2 => Reaches.exists_left fun sa2 => Reaches.mono_pre
        (show _ ⊢ ⌜pa1 - deps.decPhysNeed dpb ≤ pa2 ∧ sa1 - deps.decSlotsNeed dpb ≤ sa2⌝ ∗ _
          by sep_frame; exact Entails.rfl) (Reaches.pure_left fun ⟨hpa2, hsa2⟩ => ?_)
      have hm390 : (ptsToUninit (sp0 + 0x390#64) 0x28 ∗ ptsToUninit (sp0 + 952#64) 0x3b8) =
          ptsToUninit (sp0 + 0x390#64) 0x3e0 :=
        (split_uninit_off sp0 0x390 0x28 0x3b8 0x3e0).symm
      refine reaches_rw_in (Entails.of_eq hm390) (by sep_frame; exact Entails.rfl) ?_
      refine with_cur_rb fun rbAfter hrbAfter => ?_
      refine jump_join (hgo0968 rbAfter pa2 sa2
        (by subst hrbAfter; exact csStatesFrame_after_call (csStatesFrame_step hcsF _) hcs_pd)
        (by subst hrbAfter; rfl) (by subst hrbAfter; rfl)
        (by subst hrbAfter; ext i hi; simp) (by subst hrbAfter; ext i hi; simp)
        (by subst hrbAfter; ext i hi; simp) (by subst hrbAfter; rfl)
        (by subst hrbAfter; rfl) (by subst hrbAfter; rfl)
        (by subst hrbAfter; rfl) (by subst hrbAfter; rfl) hpa2 hsa2) ?_
      subst hrbAfter; dsimp only [Arm4SpillOwn, sp0]; unfold ptsToU64
      simp only [Nat.reduceAdd]; sep_perm

set_option maxHeartbeats 800000 in
theorem exec_arm4_post_uc_08c8 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (rb0 rb : MachineRegs) (pbPtr sretPtr w918 : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.EkSentCt1Received) (u : V1State.Unchunked.EkSentCt1Received)
    (physAvail slotsAvail pa1 sa1 : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hpb : pb.innerState = some (.ekSentCt1Received v)) (huc : v.uc = some u)
    (hpts : ∀ d, v.receivingCt2 = some d → d.ptsNeeded.toNat = (CIPHERTEXT2_SIZE + AUTHENTICATOR_MACSIZE) / 2)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa1 : physAvail - ekSentCt1RecvFromPbPhysNeed deps u ≤ pa1)
    (hsa1 : slotsAvail - ekSentCt1RecvFromPbSlotsNeed deps u ≤ sa1) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x08c8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x770 ∗ EkSentCt1ReceivedResultOwn m.Block (sp0 + 0x770#64) .full
          (EkSentCt1Received.from_pb (spqrAuthApi F) u) ∗
        ptsToUninit (sp0 + 0x7d8#64) 0x138 ∗ ptsToU64 (sp0 + 0x918#64) .full w918 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        OptDecState m v.receivingCt2 rb.x27 w918 rb.x20 (rb.simd.v8.truncate 64) rb.x25 ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa1 sa1)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have hsp0_16 := hb.sp0_align16
  have hsub_d : deps.deallocSN ≤ statesSubStackNeed deps := by dsimp only [statesSubStackNeed]; omega
  have hphys_eq : statesFromPbPhysNeed deps pb = ekSentCt1RecvFromPbPhysNeed deps u + optDecPhys deps v.receivingCt2 := by
    unfold statesFromPbPhysNeed ekSentCt1RecvFromPbPhysNeed optCallAuthPhys
    simp [hpb, huc]; cases u.auth <;> rfl
  have hslots_eq : statesFromPbSlotsNeed deps pb = ekSentCt1RecvFromPbSlotsNeed deps u + optDecSlots deps v.receivingCt2 := by
    unfold statesFromPbSlotsNeed ekSentCt1RecvFromPbSlotsNeed optCallAuthSlots
    simp [hpb, huc]; cases u.auth <;> rfl
  have hf_valid := states_from_pb_arm4_valid F pb v hpb hpts
  cases hres_u : EkSentCt1Received.from_pb (spqrAuthApi F) u with
  | error se =>
    cases se with
    | panic _ =>
      dsimp only [EkSentCt1ReceivedResultOwn]
      conv in (_ ∗ _) => simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
      exact Reaches.exists_left fun h => False.elim h
    | err e =>
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err e) := by rw [hf_valid]; simp [huc, hres_u]
      dsimp only [EkSentCt1ReceivedResultOwn]
      conv in (_ ∗ _) => simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun tail72 => Reaches.exists_left fun ⟨_, htail72⟩ => ?_
      refine open_spqrErr_3u64_in ((sp0 + 0x770#64) + 8#64) e (by sep_frame; exact Entails.rfl) fun w0 w1 w2 => ?_
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x29 := sp0 + 0x920#64 } := by
        dsimp only [sp0] at *; cases rb; subst hsp hx19 hx29; rfl
      conv in regsOwn _ => rw [hrb]
      sym_steps to 0x08dc; sym_branch _hbr
      have hrec910 : (ptsToUninit sp0 0x770 ∗ ptsToU64 (sp0 + 1904#64) .full vecNoneNicheWord ∗
          ptsToU64 (sp0 + 1912#64) .full w0 ∗ ptsToU64 (sp0 + 1920#64) .full w1 ∗
          ptsToU64 (sp0 + 1928#64) .full w2 ∗ ptsTo (sp0 + 1936#64) .full tail72 ∗
          ptsToUninit (sp0 + 2008#64) 0x138) ⊢ |==> ptsToUninit sp0 0x910 := by
        have ht72 : ptsTo (sp0 + 0x790#64) .full tail72 ⊢ |==> ptsToUninit (sp0 + 0x790#64) 72 := by
          rw [← htail72]; exact ptsTo_uninit_of_full _ _
        exact bupd_join_zero sp0 0x770 416 0x910 (bupd_intro _)
          (bupd_join_off sp0 0x770 8 408 0x778 416 (f8 sp0 0x770 vecNoneNicheWord)
            (bupd_join_off sp0 0x778 8 400 0x780 408 (f8 sp0 0x778 w0)
              (bupd_join_off sp0 0x780 8 392 0x788 400 (f8 sp0 0x780 w1)
                (bupd_join_off sp0 0x788 8 384 0x790 392 (f8 sp0 0x788 w2)
                  (bupd_join_off sp0 0x790 72 0x138 0x7d8 384 ht72 (u0 sp0 0x7d8 0x138))))))
      refine reaches_bupd_in hrec910 (by sep_frame; exact Entails.rfl) ?_
      refine jump_join (exec_drop_optDec_10dc deps rb0 _ pbPtr sretPtr w918 v.receivingCt2 pb e
        physAvail slotsAvail (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)
        pa1 sa1 hpl hcode hb.hsp0 hb.hsp980 hb.hsret_bnd hsub_d herr_pb
        ?_ rfl rfl rfl (by omega) (by omega)) (by dsimp only [sp0]; sep_perm); exact csStatesFrame_step hcsF _
  | ok uc =>
    dsimp only [EkSentCt1ReceivedResultOwn, UnchunkedEkSentCt1ReceivedOwn]
    conv in (_ ∗ _) => simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun _ => ?_
    refine open_auth_in m.Block (sp0 + 0x770#64) (uc.auth : Authenticator) (by sep_frame; exact Entails.rfl) fun _ => ?_
    refine open_byteVec_in m (sp0 + 0x770#64) (uc.auth : Authenticator).rootKey (by sep_frame; exact Entails.rfl)
      fun capOrk bufOrk _ hork_le hork63 hork_ne hork_bnd => ?_
    refine open_byteVec_in m ((sp0 + 0x770#64) + 24#64) (uc.auth : Authenticator).macKey (by sep_frame; exact Entails.rfl)
      fun capOmk bufOmk _ homk_le homk63 homk_ne homk_bnd => ?_
    refine open_byteVec_in m ((sp0 + 0x770#64) + 0x30#64) uc.dk (by sep_frame; exact Entails.rfl)
      fun capDk bufDk _ hdk_le hdk63 hdk_ne hdk_bnd => ?_
    refine open_byteVec_in m ((sp0 + 0x770#64) + 0x48#64) uc.ct1 (by sep_frame; exact Entails.rfl)
      fun capCt1 bufCt1 _ hct_le hct63 hct_ne hct_bnd => ?_
    let up : UcParts m uc :=
      { capOrk, bufOrk, capOmk, bufOmk, capDk, bufDk, capCt1, bufCt1, ork_le := hork_le, ork63 := hork63,
        ork_ne := hork_ne, ork_bnd := hork_bnd, omk_le := homk_le, omk63 := homk63, omk_ne := homk_ne, omk_bnd := homk_bnd,
        dk_le := hdk_le, dk63 := hdk63, dk_ne := hdk_ne, dk_bnd := hdk_bnd, ct_le := hct_le, ct63 := hct63, ct_ne := hct_ne, ct_bnd := hct_bnd }
    cases hdec_opt : v.receivingCt2 with
    | none =>
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
        rw [hf_valid]; simp [huc, hres_u, hdec_opt]
      dsimp only [OptDecState]
      conv in (_ ∗ _) => simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun hx27 => ?_
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x27 := vecNoneNicheWord, x29 := sp0 + 0x920#64 } := by
        dsimp only [sp0] at *; cases rb; subst hsp hx19 hx27 hx29; rfl
      conv in regsOwn _ => rw [hrb]
      sym_steps to 0x08dc; sym_branch hbr_err
      · exfalso; exact ofNat64_ne_nicheMinus1 hork63 ((cmn_minus1_beq_iff _).mp hbr_err)
      · sym_steps to 0x08f8; sym_branch _hbr_none
        refine reaches_bupd_in (forget_u64 (sp0 + 0x918#64) w918) (by sep_frame; exact Entails.rfl) ?_
        have hrec910 : (ptsToUninit sp0 0x770 ∗ (ptsToU64 (sp0 + 1904#64) .full (BitVec.ofNat 64 capOrk) ∗
            ptsToU64 (sp0 + 1912#64) .full bufOrk ∗ ptsToU64 (sp0 + 1920#64) .full (BitVec.ofNat 64 uc.auth.rootKey.length) ∗
            ptsToU64 (sp0 + 1928#64) .full (BitVec.ofNat 64 capOmk) ∗ ptsToU64 (sp0 + 1936#64) .full bufOmk ∗
            ptsToU64 (sp0 + 1944#64) .full (BitVec.ofNat 64 uc.auth.macKey.length) ∗
            ptsToU64 (sp0 + 1952#64) .full (BitVec.ofNat 64 capDk) ∗ ptsToU64 (sp0 + 1960#64) .full bufDk ∗
            ptsToU64 (sp0 + 1968#64) .full (BitVec.ofNat 64 uc.dk.length) ∗
            ptsToU64 (sp0 + 1976#64) .full (BitVec.ofNat 64 capCt1) ∗ ptsToU64 (sp0 + 1984#64) .full bufCt1 ∗
            ptsToU64 (sp0 + 1992#64) .full (BitVec.ofNat 64 uc.ct1.length) ∗ ptsToU64 (sp0 + 2000#64) .full uc.epoch ∗
            ptsToUninit (sp0 + 2008#64) 0x138)) ⊢ |==> ptsToUninit sp0 0x910 :=
          bupd_join_zero sp0 0x770 0x1a0 0x910 (bupd_intro _) (reclaim_770_13u64 sp0 _ _ _ _ _ _ _ _ _ _ _ _ _ 0x138 0x1a0)
        refine reaches_bupd_in hrec910 (by sep_frame; exact Entails.rfl) ?_
        refine jump_join (exec_drop_uc_1a08 deps rb0 _ pbPtr sretPtr uc up pb physAvail slotsAvail
          (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps) pa1 sa1
          hpl hcode hb.hsp0 hb.hsp980 hb.hsret_bnd hsub_d herr_pb ?_
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega) (by omega))
          (by dsimp only [UcParts.liveHeaps, up, sp0]; sep_perm); exact csStatesFrame_step hcsF _
    | some d =>
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      exact jump_join (exec_arm4_post_uc_some_08c8 deps rb0 rb pbPtr sretPtr w918 pb v u uc up d
        physAvail slotsAvail pa1 sa1 hpl hcode hb hpb huc hdec_opt hpts hres_u hcsF hsp hx19 hx29 hpa1 hsa1)
        (by dsimp only [UcParts.liveHeaps, up, sp0]; sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm4c
