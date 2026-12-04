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
import LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunkedCt
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm9a
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm7b
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm7g
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm7h

/-!
# SPQR v1.6.0 `States::from_pb` Arm 7: `Ct1Sampled` (`StatesFromPbArm7`)

Proves Jump-Table Arm `7` (`0x0404`, `Some(InnerState::Ct1Sampled(v))`) of `States::from_pb`
for [SPQR](.):
1. `0x0404..0x0430`: inspects `v.receivingEk` (`ptsNeeded == 576 = 0x240`), dropping `v.uc` via
   `drop_glue<unchunked::Ct1SentEkReceived>` (`0x0428`) and exiting via `arm7_drop_enc_11d8` on
   `ptsNeeded ≠ 576` (`Error.msgDecode`), or branching to `0x0d78`.
2. `0x0d78..0x0dc0`: checks `v.uc` (`none -> arm7_err_11d4`), copies the `128`-byte `Ct1Sent` PB to
   `sp0 + 0x100..0x180`, calls `Ct1Sent::from_pb` (`0x0dc0`), and joins `arm7_after_ct1_0dc4`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm7

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  emp_sepConj sepConj_assoc sepConj_mono_right
  sepExists_intro sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left ptsTo_append ptsToUninit_add
)
open Carbon.Pure (readSlice writeSlice readSlice_length)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  PolynomialDecoder V1State States spqrPolyApi spqrAuthApi pbToProtoPolyEncoder pbToProtoPolyDecoder
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecSliceOwn SpqrNestedByteVecOwn ProtoPolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptPolyEncoderPBOwn OptPolyDecoderPBOwn PolynomialDecoderPBOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  statesFromPbAtom ct1SentFromPbAtom SpqrStatesFromPbPlacement SpqrStatesFromPbDeps
  OptAuthMaxOk V1StateAuthMaxOk add_ofNat_bound ofNat64_ne_nicheMinus1 leBytes64_length
  unchunkedCt1SentPB_eq_ct1SentEkRecvPB
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (
  reaches_bupd_in reaches_rw_in jump_join forget_u64 cmn_minus1_beq_iff
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  CsStatesFrame StatesCalleeSavedSlots StatesPostGoal
  optCallAuthPhys optCallAuthSlots optEncPhys optEncSlots optDecPhys optDecSlots
  statesFromPbPhysNeed statesFromPbSlotsNeed statesSubStackNeed
  csStatesFrame_step csStatesFrame_call
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (NestedVecHeap ProtoPolyDecHeap)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (
  shiftStatesAt shiftStatesAt_addr flatMap_leBytes32_len statesCodeAtomLoaded_subslice
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (readSlice_adj_append)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunkedCt (
  ct1SentFromPbPhysNeed ct1SentFromPbSlotsNeed ct1SentFromPbStackNeed
  ct1SentFromPbSpec_frameX16 ct1SentFromPbSpec_frameX30 ct1_sent_from_pb_atom_ok
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (
  ArmEntryRegs ArmEntryBounds materialize_bytes_in
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm9a (repack_unchunkedCt1SentPB)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm7a (
  Arm7UcTailOwn Arm7DecOpenOwn arm7ErrWitness_msgDecode bupd_uninit_pts bupd_uninit_pair
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm7b (arm7_drop_enc_11d8 arm7_err_11d4)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm7g (copy24_from_src u_split)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm7h (arm7_after_ct1_0dc4)

attribute [local simp]
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
  ct1SentFromPbSpec_frameX16 ct1SentFromPbSpec_frameX30

/-! ## 1. Subslice `CodeAtom`s & `120`-Byte `Ct1Sent` Stack Merge -/

private def arm7EntryPreWords : List (BitVec 32) :=
  [0xf9405f96#32, 0xb10006df#32, 0x54004b60#32, 0xb940d388#32, 0x7109011f#32,
   0x54004b00#32, 0xb100053f#32, 0x54000060#32, 0xaa1c03e0#32]

private def arm7EntryPreAtom : CodeAtom :=
  { id := { unit := "_spqr_arm7Pre", idx := 0 }, align := 4,
    bytes := arm7EntryPreWords.flatMap leBytes32, relocs := [] }

set_option maxRecDepth 65536 in
private theorem codeAtomLoaded_arm7EntryPre {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded arm7EntryPreAtom (shiftStatesAt pl 0x0404#64) :=
  statesCodeAtomLoaded_subslice (off := 0x0404) (nw := 9) (by omega) rfl rfl
    (flatMap_leBytes32_len arm7EntryPreWords) (by decide) (by omega) (by decide)

private def arm7EntryPostWords : List (BitVec 32) :=
  [0x52800055#32, 0x1400036a#32]

private def arm7EntryPostAtom : CodeAtom :=
  { id := { unit := "_spqr_arm7Post", idx := 0 }, align := 4,
    bytes := arm7EntryPostWords.flatMap leBytes32, relocs := [] }

set_option maxRecDepth 65536 in
private theorem codeAtomLoaded_arm7EntryPost {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded arm7EntryPostAtom (shiftStatesAt pl 0x042c#64) :=
  statesCodeAtomLoaded_subslice (off := 0x042c) (nw := 2) (by omega) rfl rfl
    (flatMap_leBytes32_len arm7EntryPostWords) (by decide) (by omega) (by decide)

private def arm7StageCt1Words : List (BitVec 32) :=
  [0xb100053f#32, 0x540022c0#32, 0xad420780#32, 0x911dc3e0#32, 0x39402388#32, 0xf90083e9#32,
   0x91002be9#32, 0x910403e1#32, 0xad0a07e0#32, 0xad430b80#32, 0x390423e8#32, 0xf9400f88#32,
   0xad0b0be0#32, 0xad410381#32, 0xad0903e1#32, 0x3cc09380#32, 0x3c8ff120#32, 0xf9008fe8#32]

private def arm7StageCt1Atom : CodeAtom :=
  { id := { unit := "_spqr_arm7StageCt1", idx := 0 }, align := 4,
    bytes := arm7StageCt1Words.flatMap leBytes32, relocs := [] }

set_option maxRecDepth 65536 in
private theorem codeAtomLoaded_arm7StageCt1 {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded arm7StageCt1Atom (shiftStatesAt pl 0x0d78#64) :=
  statesCodeAtomLoaded_subslice (off := 0x0d78) (nw := 18) (by omega) rfl rfl
    (flatMap_leBytes32_len arm7StageCt1Words) (by decide) (by omega) (by decide)

private theorem leBytes128_pair_rs32 (bs : List (BitVec 8)) (off : Nat) (h : off + 32 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (readSlice bs off 32) 0) ++
      leBytes128 (word128OfBytesLE (readSlice bs off 32) 16) =
    readSlice bs off 32 := by
  have hlen : (readSlice bs off 32).length = 32 := readSlice_length h
  have hdrop : List.take 16 (List.drop 16 (readSlice bs off 32)) =
      List.drop 16 (readSlice bs off 32) := List.take_of_length_le (by simp [hlen])
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
    Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
    List.drop_zero, hdrop, List.take_append_drop]

private theorem arm7_merge_108_180 (sp0 : BitVec 64) (b108_0 mid120 : List (BitVec 8))
    (hb : b108_0.length = 24) (hmid : mid120.length = 120) :
    (ptsTo (sp0 + 264#64) .full
      (writeSlice
        (writeSlice
          (writeSlice b108_0 0 [(BitVec.zeroExtend 64 ((readSlice mid120 0 1).getD 0 0#8)).truncate 8])
          1 (leBytes128 (word128OfBytesLE (readSlice mid120 1 16) 0)))
        16 (leBytes64 (word64OfBytesLE (readSlice mid120 16 8) 0))) ∗
      ptsTo (sp0 + 288#64) .full
        (leBytes128 (word128OfBytesLE (readSlice mid120 24 32) 0) ++
          leBytes128 (word128OfBytesLE (readSlice mid120 24 32) 16)) ∗
      ptsTo (sp0 + 320#64) .full
        (leBytes128 (word128OfBytesLE (readSlice mid120 56 32) 0) ++
          leBytes128 (word128OfBytesLE (readSlice mid120 56 32) 16)) ∗
      ptsTo (sp0 + 352#64) .full
        (leBytes128 (word128OfBytesLE (readSlice mid120 88 32) 0) ++
          leBytes128 (word128OfBytesLE (readSlice mid120 88 32) 16))) =
      ptsTo (sp0 + 0x108#64) .full mid120 := by
  rw [copy24_from_src b108_0 mid120 hb (by omega),
    show mid120.take 24 = readSlice mid120 0 24 by unfold readSlice; rw [List.drop_zero],
    leBytes128_pair_rs32 mid120 24 (by omega),
    leBytes128_pair_rs32 mid120 56 (by omega),
    leBytes128_pair_rs32 mid120 88 (by omega)]
  have hlen : ∀ o n, o + n ≤ 120 → (readSlice mid120 o n).length = n := fun o n h =>
    readSlice_length (by omega)
  have mstep : ∀ (o1 o2 a1 a2 n1 n2 : Nat) (_ : o1 + n1 = o2) (_ : a1 + n1 = a2) (_ : a2 + n2 ≤ 120),
      (ptsTo (sp0 + BitVec.ofNat 64 o1) .full (readSlice mid120 a1 n1) ∗
        ptsTo (sp0 + BitVec.ofNat 64 o2) .full (readSlice mid120 a2 n2)) =
        ptsTo (sp0 + BitVec.ofNat 64 o1) .full (readSlice mid120 a1 (n1 + n2)) := by
    intro o1 o2 a1 a2 n1 n2 ho ha _
    subst ha
    have hp := ptsTo_append (addr := sp0 + BitVec.ofNat 64 o1) (dq := .full)
      (bs1 := readSlice mid120 a1 n1) (bs2 := readSlice mid120 (a1 + n1) n2)
      (by rw [hlen a1 n1 (by omega), hlen (a1 + n1) n2 (by omega)]; omega)
    rw [hlen a1 n1 (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, ho,
      readSlice_adj_append mid120 a1 n1 n2 (by omega)] at hp
    exact hp.symm
  rw [mstep 320 352 56 88 32 32 rfl rfl (by decide),
    mstep 288 320 24 56 32 64 rfl rfl (by decide),
    mstep 264 288 0 24 24 96 rfl rfl (by decide),
    show readSlice mid120 0 120 = mid120 by
      unfold readSlice; rw [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hmid)]]

private theorem pack_arm7DecOpen_some (block : BitVec 64 → Nat → SepProp)
    (pbPtr : BitVec 64) (decPb : PolynomialDecoder) (capDec : Nat) (bufDec : BitVec 64)
    (pad7 : List (BitVec 8))
    (hbnd : (pbPtr + 0xb8#64).toNat + 0x28 ≤ 2 ^ 64) (hpad7 : pad7.length = 7)
    (hle : (pbToProtoPolyDecoder decPb).pts.length ≤ capDec)
    (hc24 : capDec * 24 < 2 ^ 63) (hne : bufDec ≠ 0#64)
    (hal : bufDec.toNat % 8 = 0) (hbuf : bufDec.toNat + capDec * 24 ≤ 2 ^ 64) :
    (ptsToU64 (pbPtr + 0xb8#64) .full (BitVec.ofNat 64 capDec) ∗
      ptsToU64 (pbPtr + 0xc0#64) .full bufDec ∗
      ptsToU64 (pbPtr + 0xc8#64) .full (BitVec.ofNat 64 (pbToProtoPolyDecoder decPb).pts.length) ∗
      ptsToU32 (pbPtr + 0xd0#64) .full (pbToProtoPolyDecoder decPb).ptsNeeded ∗
      ptsToU32 (pbPtr + 0xd4#64) .full (pbToProtoPolyDecoder decPb).polys ∗
      ptsToU8 (pbPtr + 0xd8#64) .full (if (pbToProtoPolyDecoder decPb).isComplete then 1#8 else 0#8) ∗
      ptsTo (pbPtr + 0xd9#64) .full pad7 ∗
      (if capDec = 0 then emp
       else SpqrByteVecSliceOwn block bufDec .full (pbToProtoPolyDecoder decPb).pts ∗
         ptsToUninit (bufDec + BitVec.ofNat 64 ((pbToProtoPolyDecoder decPb).pts.length * 24))
           ((capDec - (pbToProtoPolyDecoder decPb).pts.length) * 24) ∗
         block bufDec (capDec * 24))) ⊢
      Arm7DecOpenOwn block pbPtr (some decPb) (BitVec.ofNat 64 capDec) := by
  have hc63 : capDec < 2 ^ 63 := by omega
  let dpb := pbToProtoPolyDecoder decPb
  set mid25 := leBytes64 bufDec ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length) ++
    leBytes32 dpb.ptsNeeded ++ leBytes32 dpb.polys ++ [if dpb.isComplete then 1#8 else 0#8]
  have hmid : ptsTo (pbPtr + 0xc0#64) .full mid25 =
      (ptsToU64 (pbPtr + 0xc0#64) .full bufDec ∗
        ptsToU64 (pbPtr + 0xc8#64) .full (BitVec.ofNat 64 dpb.pts.length) ∗
        ptsToU32 (pbPtr + 0xd0#64) .full dpb.ptsNeeded ∗
        ptsToU32 (pbPtr + 0xd4#64) .full dpb.polys ∗
        ptsToU8 (pbPtr + 0xd8#64) .full (if dpb.isComplete then 1#8 else 0#8)) := by
    dsimp only [mid25]; simp only [List.append_assoc]
    rw [ptsTo_append (by simp), leBytes64_length,
      ptsTo_append (by simp), leBytes64_length,
      ptsTo_append (by simp), show (leBytes32 dpb.ptsNeeded).length = 4 from rfl,
      ptsTo_append (by simp), show (leBytes32 dpb.polys).length = 4 from rfl]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
  dsimp only [Arm7DecOpenOwn, ProtoPolyDecHeap, NestedVecHeap]
  refine Entails.trans ?_ (sepExists_intro _ capDec)
  refine Entails.trans ?_ (sepExists_intro _ mid25)
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine pure_sepConj_intro_left ⟨hbnd, hc63, by simp [mid25], hpad7, rfl⟩ ?_
  rw [hmid]
  refine Entails.trans (show _ ⊢ ptsToU64 (pbPtr + 0xb8#64) .full (BitVec.ofNat 64 capDec) ∗
    (ptsToU64 (pbPtr + 0xc0#64) .full bufDec ∗
      ptsToU64 (pbPtr + 0xc8#64) .full (BitVec.ofNat 64 dpb.pts.length) ∗
      ptsToU32 (pbPtr + 0xd0#64) .full dpb.ptsNeeded ∗
      ptsToU32 (pbPtr + 0xd4#64) .full dpb.polys ∗
      ptsToU8 (pbPtr + 0xd8#64) .full (if dpb.isComplete then 1#8 else 0#8)) ∗
    ptsTo (pbPtr + 0xd9#64) .full pad7 ∗ _ by sep_frame; exact Entails.rfl) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine Entails.trans ?_ (sepExists_intro _ bufDec)
  exact pure_sepConj_intro_left ⟨hc63, rfl⟩
    (pure_sepConj_intro_left ⟨hle, hc24, hne, hal, hbuf⟩ Entails.rfl)

private theorem ct1Sampled_after_pts_ok {F : ShaCompress} (pb : V1State)
    (v : V1State.Chunked.Ct1Sampled) (u : V1State.Unchunked.Ct1Sent)
    (hpb : pb.innerState = some (.ct1Sampled v)) (huc : v.uc = some u)
    (hpts : ∀ d, v.receivingEk = some d → d.ptsNeeded.toNat = 576) :
    States.from_pb spqrPolyApi (spqrAuthApi F) pb =
      (.ct1Sampled <$> do
        let uc ← Ct1Sent.from_pb (spqrAuthApi F) u
        let sendingCt1 ← CryptoVerification.LibsignalSpqrV1.encoderFromPbStateDecode spqrPolyApi v.sendingCt1
        let receivingEk ← CryptoVerification.LibsignalSpqrV1.decoderFromPbStateDecode spqrPolyApi v.receivingEk
        .ok { uc := uc, sending_ct1 := sendingCt1, receiving_ek := receivingEk }) := by
  rcases hdec : v.receivingEk with _ | d
  · simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
      hdec, huc, Bind.bind, Except.bind]
  · have hp := hpts d hdec
    simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
      CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE, hdec, hp, huc,
      Bind.bind, Except.bind]

/-! ## 2. `0x0d78..0x0dc0 -> arm7_after_ct1_0dc4` (`arm7_stage_ct1_0d78`) -/

attribute [local irreducible] word64OfBytesLE word128OfBytesLE

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 16384 in
private theorem arm7_stage_ct1_0d78 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr w0 w22 : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.Ct1Sampled)
    (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hcode_ct1 : ctx ⊢ CodeAtomLoaded ct1SentFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hpb : pb.innerState = some (.ct1Sampled v))
    (hpts : ∀ d, v.receivingEk = some d → d.ptsNeeded.toNat = 576)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx9 : rb.x9 = w0) (hx19 : rb.x19 = sretPtr)
    (hx21 : rb.x21 = (rb0.sp - 0x980#64) + 0x580#64) (hx22 : rb.x22 = w22)
    (hx23 : rb.x23 = (rb0.sp - 0x980#64) + 0x360#64) (hx28 : rb.x28 = pbPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0d78#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x910 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        ptsToU64 pbPtr .full w0 ∗
        Arm7UcTailOwn m.Block pbPtr v.uc w0 ∗
        OptPolyEncoderPBOwn m.Block (pbPtr + 0x80#64) .full v.sendingCt1 ∗
        Arm7DecOpenOwn m.Block pbPtr v.receivingEk w22 ∗
        m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only []
  let sp0 := rb0.sp - 0x980#64
  have _hsp0_16 := hb.sp0_align16
  have hsp0_bnd := hb.sp0_bound
  have hsub_d : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hsub_pe : deps.dropProtoEncSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hstg_code : ctx ⊢ CodeAtomLoaded arm7StageCt1Atom (shiftStatesAt pl 0x0d78#64) :=
    hcode.trans codeAtomLoaded_arm7StageCt1
  have hrb : rb =
      { rb with
        sp := sp0, x9 := w0, x19 := sretPtr, x21 := sp0 + 0x580#64, x22 := w22,
        x23 := sp0 + 0x360#64, x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx9 hx19 hx21 hx22 hx23 hx28 hx29 ⊢
    rw [hsp, hx9, hx19, hx21, hx22, hx23, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  rcases huc : v.uc with _ | u
  · have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      rcases hdec : v.receivingEk with _ | d
      · simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
          hdec, huc, Bind.bind, Except.bind, Functor.map, Except.map]
      · have hp := hpts d hdec
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
          CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE, hdec, hp, huc,
          Bind.bind, Except.bind, Functor.map, Except.map]
    dsimp only [Arm7UcTailOwn]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun tail120 => Reaches.mono_pre
      (show _ ⊢ ⌜pbPtr.toNat + 0x80 ≤ 2 ^ 64 ∧ tail120.length = 120 ∧ w0 = vecNoneNicheWord⌝ ∗ _
        by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨_, htail120, hw0⟩ => ?_)
    subst hw0
    rw [← shiftStatesAt_addr pl (id := arm7StageCt1Atom.id) 0x0d78#64 0x0000#64 0x0d78#64]
    sym_steps to 0x0004; sym_branch _hbr
    rw [shiftStatesAt_addr pl (id := arm7StageCt1Atom.id) 0x0d78#64 0x045c#64 0x11d4#64]
    clear hstg_code
    have hr_pb80 :
        (ptsToU64 pbPtr .full vecNoneNicheWord ∗ ptsTo (pbPtr + 8#64) .full tail120) ⊢
        |==> ptsToUninit pbPtr 0x80 :=
      bupd_uninit_pair pbPtr 8 120 0x80 (forget_u64 _ vecNoneNicheWord)
        (bupd_uninit_pts _ tail120 120 htail120)
    refine reaches_bupd_in hr_pb80 (by sep_frame; exact Entails.rfl) ?_
    exact jump_join
      (arm7_err_11d4 deps rb0 _ pbPtr sretPtr v.sendingCt1 v.receivingEk pb
        physAvail slotsAvail (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
        (statesSubStackNeed deps) physAvail slotsAvail hpl hcode hb.hsp0 hb.hsp980 hb.hsret_bnd
        hsub_d hsub_pe herr (csStatesFrame_step hcsF _) rfl rfl rfl (by omega) (by omega))
      (by sep_perm)
  · dsimp only [Arm7UcTailOwn]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun capHdrU => Reaches.exists_left fun mid120 => Reaches.mono_pre
      (show _ ⊢ ⌜pbPtr.toNat + 0x80 ≤ 2 ^ 64 ∧ capHdrU < 2 ^ 63 ∧ mid120.length = 120 ∧
        w0 = BitVec.ofNat 64 capHdrU⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨_, hcU63, hmid120, hw0⟩ => ?_)
    subst hw0
    have hcu_ne : (BitVec.ofNat 64 capHdrU == vecNoneNicheWord) = false :=
      beq_false_of_ne (ofNat64_ne_nicheMinus1 hcU63)
    rw [ptsToUninit_add (addr := rb0.sp - 0x980#64) (m := 0x100) (n := 0x810) (by decide),
      u_split (rb0.sp - 0x980#64) 0x100 8 0x808 0x810,
      u_split (rb0.sp - 0x980#64) 0x108 24 0x7f0 0x808,
      u_split (rb0.sp - 0x980#64) 0x120 32 0x7d0 0x7f0,
      u_split (rb0.sp - 0x980#64) 0x140 32 0x7b0 0x7d0,
      u_split (rb0.sp - 0x980#64) 0x160 32 0x790 0x7b0,
      u_split (rb0.sp - 0x980#64) 0x180 0x5f0 0x1a0 0x790,
      u_split (rb0.sp - 0x980#64) 0x770 0x80 0x120 0x1a0]
    refine materialize_bytes_in ((rb0.sp - 0x980#64) + 264#64) 24 (by sep_frame; exact Entails.rfl)
      fun b108_0 hb108_0 => ?_
    have _hpb8_bnd : (pbPtr + 8#64).toNat + 120 ≤ 2 ^ 64 := add_ofNat_bound hb.hpb_bnd (by decide)
    have _h120_bnd : ((rb0.sp - 0x980#64) + 288#64).toNat + 32 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
    have _h140_bnd : ((rb0.sp - 0x980#64) + 320#64).toNat + 32 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
    have _h160_bnd : ((rb0.sp - 0x980#64) + 352#64).toNat + 32 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
    rw [← shiftStatesAt_addr pl (id := arm7StageCt1Atom.id) 0x0d78#64 0x0000#64 0x0d78#64]
    sym_steps to 0x0004; sym_branch hbr_uc
    · exfalso; rw [cmn_minus1_beq_iff] at hbr_uc; rw [hbr_uc] at hcu_ne; simp at hcu_ne
    · sym_steps to 0x002c
      set ws108_1 := writeSlice b108_0 0
        [(BitVec.zeroExtend 64 ((readSlice mid120 0 1).getD 0 0#8)).truncate 8]
      have _hws108_1 : ws108_1.length = 24 := by
        rw [Carbon.Pure.writeSlice_length (by simp [hb108_0]), hb108_0]
      sym_steps to 0x0044
      set ws108_2 := writeSlice ws108_1 1 (leBytes128 (word128OfBytesLE (readSlice mid120 1 16) 0))
      have _hws108_2 : ws108_2.length = 24 := by
        rw [Carbon.Pure.writeSlice_length (by simp [_hws108_1]), _hws108_1]
      sym_steps to 0x0048
      rw [shiftStatesAt_addr pl (id := arm7StageCt1Atom.id) 0x0d78#64 0x0048#64 0x0dc0#64]
      clear hstg_code
      dsimp only [ws108_2, ws108_1]
      refine reaches_rw_in (Entails.of_eq (arm7_merge_108_180 (rb0.sp - 0x980#64) b108_0 mid120 hb108_0 hmid120))
        (by sep_frame; exact Entails.rfl) ?_
      have h100_bnd : ((rb0.sp - 0x980#64) + 0x100#64).toNat + 0x80 ≤ 2 ^ 64 :=
        add_ofNat_bound hsp0_bnd (by decide)
      have _h770_bnd : ((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x80 ≤ 2 ^ 64 :=
        add_ofNat_bound hsp0_bnd (by decide)
      have hrepack := repack_unchunkedCt1SentPB m.Block ((rb0.sp - 0x980#64) + 0x100#64)
        u capHdrU mid120 h100_bnd
      refine reaches_rw_in hrepack
        (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      have hr_pb80 :
          (ptsToU64 pbPtr .full (BitVec.ofNat 64 capHdrU) ∗ ptsTo (pbPtr + 8#64) .full mid120) ⊢
          |==> ptsToUninit pbPtr 0x80 :=
        bupd_uninit_pair pbPtr 8 120 0x80 (forget_u64 _ (BitVec.ofNat 64 capHdrU))
          (bupd_uninit_pts _ mid120 120 hmid120)
      refine reaches_bupd_in hr_pb80 (by sep_frame; exact Entails.rfl) ?_
      have hmax_u : OptAuthMaxOk u.auth := by
        have hm := hb.hmax; unfold V1StateAuthMaxOk at hm; simp only [hpb, huc] at hm; exact hm
      have hct1_phys_eq : ct1SentFromPbPhysNeed deps u = optCallAuthPhys deps u.auth := by
        unfold ct1SentFromPbPhysNeed; cases u.auth <;> rfl
      have hct1_slots_eq : ct1SentFromPbSlotsNeed deps u = optCallAuthSlots deps u.auth := by
        unfold ct1SentFromPbSlotsNeed; cases u.auth <;> rfl
      have hphys_pb := hb.hphys; have hslots_pb := hb.hslots
      unfold statesFromPbPhysNeed at hphys_pb
      unfold statesFromPbSlotsNeed at hslots_pb
      simp only [hpb, huc] at hphys_pb hslots_pb
      have _hpa_ct1 : ct1SentFromPbPhysNeed deps u ≤ physAvail := by
        rw [hct1_phys_eq]; omega
      have _hsa_ct1 : ct1SentFromPbSlotsNeed deps u ≤ slotsAvail := by
        rw [hct1_slots_eq]; omega
      have _hsn_ct1 : ct1SentFromPbStackNeed deps ≤ statesSubStackNeed deps := by
        unfold ct1SentFromPbStackNeed statesSubStackNeed; omega
      have _hven_dc0 := hpl.ven_states_from_pb 0x0dc0 (by decide)
      sym_call (ct1_sent_from_pb_atom_ok m deps ((rb0.sp - 0x980#64) + 0x770#64)
        ((rb0.sp - 0x980#64) + 0x100#64) u physAvail slotsAvail
        (ct1SentFromPbPhysNeed deps u) (ct1SentFromPbSlotsNeed deps u) (ct1SentFromPbStackNeed deps)
        hpl hcode_ct1 (Or.inl hmax_u))
      have hcs1 := csStatesFrame_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun pa1 => Reaches.exists_left fun sa1 =>
        Reaches.mono_pre
          (show _ ⊢ ⌜physAvail - ct1SentFromPbPhysNeed deps u ≤ pa1 ∧
            slotsAvail - ct1SentFromPbSlotsNeed deps u ≤ sa1⌝ ∗ _ by sep_frame; exact Entails.rfl)
          (Reaches.pure_left fun ⟨hpa1, hsa1⟩ => ?_)
      have hm_770 :
          (ptsToUninit (rb0.sp - 0x980#64) 0x100 ∗
            ptsToUninit ((rb0.sp - 0x980#64) + 0x100#64) 0x80 ∗
            ptsToUninit ((rb0.sp - 0x980#64) + 384#64) 0x5f0) =
          ptsToUninit (rb0.sp - 0x980#64) 0x770 := by
        have h1 := (ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0x100#64) (m := 0x80) (n := 0x5f0) (by decide)).symm
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h1
        rw [h1, ← ptsToUninit_add (addr := rb0.sp - 0x980#64) (m := 0x100) (n := 0x670) (by decide)]
      refine reaches_rw_in (Entails.of_eq hm_770) (by sep_frame; exact Entails.rfl) ?_
      have hform := ct1Sampled_after_pts_ok (F := F) pb v u hpb huc hpts
      rw [hct1_phys_eq] at hpa1
      rw [hct1_slots_eq] at hsa1
      have hpa_ed : optEncPhys deps v.sendingCt1 + optDecPhys deps v.receivingEk ≤ pa1 := by omega
      have hsa_ed : optEncSlots deps v.sendingCt1 + optDecSlots deps v.receivingEk ≤ sa1 := by omega
      have hpa_fin : physAvail - statesFromPbPhysNeed deps pb ≤
          pa1 - optEncPhys deps v.sendingCt1 - optDecPhys deps v.receivingEk := by
        unfold statesFromPbPhysNeed; simp only [hpb, huc]; omega
      have hsa_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤
          sa1 - optEncSlots deps v.sendingCt1 - optDecSlots deps v.receivingEk := by
        unfold statesFromPbSlotsNeed; simp only [hpb, huc]; omega
      exact jump_join
        (arm7_after_ct1_0dc4 deps rb0 _ pbPtr sretPtr w22
          (Ct1Sent.from_pb (spqrAuthApi F) u) v.sendingCt1 v.receivingEk
          pb physAvail slotsAvail pa1 sa1 hpl hcode hb
          (fun err he => by simp [hform, he, Bind.bind, Except.bind, Functor.map, Except.map])
          (fun uc hct he => by
            simp [hform, hct, he, CryptoVerification.LibsignalSpqrV1.encoderFromPbStateDecode,
              Bind.bind, Except.bind, Functor.map, Except.map])
          (fun uc epb e hct he hePb => by
            rw [hform]
            simp [hct, he, CryptoVerification.LibsignalSpqrV1.encoderFromPbStateDecode,
              spqrPolyApi, hePb, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
              Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map])
          (fun uc epb enc hct he hePb hd => by
            rw [hform]
            simp [hct, he, hd, CryptoVerification.LibsignalSpqrV1.encoderFromPbStateDecode,
              CryptoVerification.LibsignalSpqrV1.decoderFromPbStateDecode,
              spqrPolyApi, hePb, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
              Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map])
          (fun uc epb enc decPb e hct he hePb hd hdPb => by
            rw [hform]
            simp [hct, he, hd, CryptoVerification.LibsignalSpqrV1.encoderFromPbStateDecode,
              CryptoVerification.LibsignalSpqrV1.decoderFromPbStateDecode,
              spqrPolyApi, hePb, hdPb, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
              Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map])
          (fun uc epb enc decPb dec hct he hePb hd hdPb => by
            rw [hform]
            simp [hct, he, hd, CryptoVerification.LibsignalSpqrV1.encoderFromPbStateDecode,
              CryptoVerification.LibsignalSpqrV1.decoderFromPbStateDecode,
              spqrPolyApi, hePb, hdPb, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
              Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map])
          hcs1 rfl rfl rfl rfl rfl rfl rfl hpa_ed hsa_ed hpa_fin hsa_fin)
        (by sep_perm)

/-! ## 3. Main Arm 7 Deliverable (`exec_arm7_ct1Sampled`, `0x0404`) -/

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 16384 in
/-- Jump-table Arm `7` (`0x0404`, `Some(InnerState::Ct1Sampled(v))`, untagged `pbPtr + 0x00` in `x9`). -/
theorem exec_arm7_ct1Sampled {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr w0 : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.Ct1Sampled)
    (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hcode_ct1 : ctx ⊢ CodeAtomLoaded ct1SentFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hr : ArmEntryRegs rb0 rb pbPtr sretPtr)
    (hx9 : rb.x9 = w0)
    (hpb : pb.innerState = some (.ct1Sampled v)) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0404#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        ptsToU64 pbPtr .full w0 ∗
        Arm7UcTailOwn m.Block pbPtr v.uc w0 ∗
        OptPolyEncoderPBOwn m.Block (pbPtr + 0x80#64) .full v.sendingCt1 ∗
        OptPolyDecoderPBOwn m.Block (pbPtr + 0xb8#64) .full v.receivingEk ∗
        m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  let sp0 := rb0.sp - 0x980#64
  have hsub_d : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hsub_pe : deps.dropProtoEncSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hpre_code : ctx ⊢ CodeAtomLoaded arm7EntryPreAtom (shiftStatesAt pl 0x0404#64) :=
    hcode.trans codeAtomLoaded_arm7EntryPre
  have hrb : rb =
      { rb with
        sp := sp0, x9 := w0, x19 := sretPtr, x21 := sp0 + 0x580#64,
        x23 := sp0 + 0x360#64, x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    have hsp := hr.hsp; have hx19 := hr.hx19; have hx21 := hr.hx21
    have hx23 := hr.hx23; have hx28 := hr.hx28; have hx29 := hr.hx29
    cases rb; dsimp only [sp0] at hsp hx9 hx19 hx21 hx23 hx28 hx29 ⊢
    rw [hsp, hx9, hx19, hx21, hx23, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  rcases hdec : v.receivingEk with _ | decPb
  · dsimp only [OptPolyDecoderPBOwn]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun decTail32 => Reaches.mono_pre
      (show _ ⊢ ⌜(pbPtr + 0xb8#64).toNat + 0x28 ≤ 2 ^ 64 ∧ decTail32.length = 32⌝ ∗ _
        by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨_, hdt32⟩ => ?_)
    rw [← shiftStatesAt_addr pl (id := arm7EntryPreAtom.id) 0x0404#64 0x0000#64 0x0404#64]
    sym_steps to 0x0008; sym_branch _hbr
    rw [shiftStatesAt_addr pl (id := arm7EntryPreAtom.id) 0x0404#64 0x0974#64 0x0d78#64]
    clear hpre_code
    have hr_dec :
        (ptsToU64 (pbPtr + 0xb8#64) .full vecNoneNicheWord ∗
          ptsTo ((pbPtr + 0xb8#64) + 8#64) .full decTail32) ⊢
        |==> Arm7DecOpenOwn m.Block pbPtr none vecNoneNicheWord := by
      dsimp only [Arm7DecOpenOwn]
      refine Entails.trans (bupd_uninit_pair (pbPtr + 0xb8#64) 8 32 0x28
        (forget_u64 _ vecNoneNicheWord) (bupd_uninit_pts _ decTail32 32 hdt32)) ?_
      exact Carbon.bupd_mono (pure_sepConj_intro_left rfl Entails.rfl)
    refine reaches_bupd_in hr_dec (by sep_frame; exact Entails.rfl) ?_
    exact jump_join
      (arm7_stage_ct1_0d78 deps rb0 _ pbPtr sretPtr w0 vecNoneNicheWord pb v physAvail slotsAvail
        hpl hcode hcode_ct1 hb hpb (fun d hd => by rw [hdec] at hd; cases hd)
        (csStatesFrame_step hr.csF _) rfl rfl rfl rfl rfl rfl rfl rfl)
      (by rw [hdec]; sep_perm)
  · dsimp only [OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, ProtoPolyDecoderOwn, SpqrNestedByteVecOwn]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun pad7 => Reaches.exists_left fun capDec =>
      Reaches.exists_left fun bufDec => Reaches.mono_pre
        (show _ ⊢ ⌜((pbPtr + 0xb8#64).toNat + 0x28 ≤ 2 ^ 64 ∧ pad7.length = 7) ∧
          (pbPtr + 0xb8#64).toNat + 24 ≤ 2 ^ 64 ∧
          (pbToProtoPolyDecoder decPb).pts.length ≤ capDec ∧
          capDec * 24 < 2 ^ 63 ∧ bufDec ≠ 0#64 ∧ bufDec.toNat % 8 = 0 ∧
          bufDec.toNat + capDec * 24 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
        (Reaches.pure_left fun ⟨⟨hpb_b8, hpad7⟩, _, hdec_le, hdec_c24, hdec_ne, hdec_al, hdec_bnd⟩ => ?_)
    have hcDec63 : capDec < 2 ^ 63 := by omega
    have hcDec_ne : (BitVec.ofNat 64 capDec == vecNoneNicheWord) = false :=
      beq_false_of_ne (ofNat64_ne_nicheMinus1 hcDec63)
    have hpack_dec :
        (ptsToU64 (pbPtr + 0xb8#64) .full (BitVec.ofNat 64 capDec) ∗
          ptsToU64 ((pbPtr + 0xb8#64) + 8#64) .full bufDec ∗
          ptsToU64 ((pbPtr + 0xb8#64) + 16#64) .full (BitVec.ofNat 64 (pbToProtoPolyDecoder decPb).pts.length) ∗
          ptsToU32 ((pbPtr + 0xb8#64) + 0x18#64) .full (pbToProtoPolyDecoder decPb).ptsNeeded ∗
          ptsToU32 ((pbPtr + 0xb8#64) + 0x1c#64) .full (pbToProtoPolyDecoder decPb).polys ∗
          ptsToU8 ((pbPtr + 0xb8#64) + 0x20#64) .full (if (pbToProtoPolyDecoder decPb).isComplete then 1#8 else 0#8) ∗
          ptsTo ((pbPtr + 0xb8#64) + 0x21#64) .full pad7 ∗
          (if capDec = 0 then emp
           else SpqrByteVecSliceOwn m.Block bufDec .full (pbToProtoPolyDecoder decPb).pts ∗
             ptsToUninit (bufDec + BitVec.ofNat 64 ((pbToProtoPolyDecoder decPb).pts.length * 24))
               ((capDec - (pbToProtoPolyDecoder decPb).pts.length) * 24) ∗
             m.Block bufDec (capDec * 24))) ⊢
        Arm7DecOpenOwn m.Block pbPtr (some decPb) (BitVec.ofNat 64 capDec) := by
      simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
        pack_arm7DecOpen_some m.Block pbPtr decPb capDec bufDec pad7 hpb_b8 hpad7
          hdec_le hdec_c24 hdec_ne hdec_al hdec_bnd
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hpack_dec ⊢
    rw [← shiftStatesAt_addr pl (id := arm7EntryPreAtom.id) 0x0404#64 0x0000#64 0x0404#64]
    sym_steps to 0x0008; sym_branch hbr_dec
    · exfalso; rw [cmn_minus1_beq_iff] at hbr_dec; rw [hbr_dec] at hcDec_ne; simp at hcDec_ne
    · sym_steps to 0x0014; sym_branch hbr_pts
      · have hpts576 : decPb.ptsNeeded.toNat = 576 := by
          have hp32 : (pbToProtoPolyDecoder decPb).ptsNeeded = BitVec.truncate 32 576#64 :=
            beq_iff_eq.mp hbr_pts
          dsimp only [pbToProtoPolyDecoder] at hp32
          rw [hp32]; decide
        rw [shiftStatesAt_addr pl (id := arm7EntryPreAtom.id) 0x0404#64 0x0974#64 0x0d78#64]
        clear hpre_code
        refine reaches_rw_in hpack_dec (by sep_frame; exact Entails.rfl) ?_
        exact jump_join
          (arm7_stage_ct1_0d78 deps rb0 _ pbPtr sretPtr w0 (BitVec.ofNat 64 capDec) pb v
            physAvail slotsAvail hpl hcode hcode_ct1 hb hpb
            (fun d hd => by rw [hdec] at hd; injection hd with hd'; subst hd'; exact hpts576)
            (csStatesFrame_step hr.csF _) rfl rfl rfl rfl rfl rfl rfl rfl)
          (by rw [hdec]; sep_perm)
      · have hpts_ne : decPb.ptsNeeded.toNat ≠ 576 := by
          intro h576
          have hp32 : (pbToProtoPolyDecoder decPb).ptsNeeded = BitVec.truncate 32 576#64 :=
            BitVec.eq_of_toNat_eq h576
          exact Bool.noConfusion (hbr_pts.symm.trans (beq_iff_eq.mpr hp32))
        have herr_msg : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode) := by
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
            CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE, hdec, hpts_ne,
            Bind.bind, Except.bind, Functor.map, Except.map]
        refine reaches_rw_in hpack_dec (by sep_frame; exact Entails.rfl) ?_
        rcases huc : v.uc with _ | u
        · dsimp only [Arm7UcTailOwn]
          simp only [sepExists_sepConj_left, sepExists_sepConj_right]
          refine Reaches.exists_left fun tail120 => Reaches.mono_pre
            (show _ ⊢ ⌜pbPtr.toNat + 0x80 ≤ 2 ^ 64 ∧ tail120.length = 120 ∧ w0 = vecNoneNicheWord⌝ ∗ _
              by sep_frame; exact Entails.rfl)
            (Reaches.pure_left fun ⟨_, htail120, hw0⟩ => ?_)
          subst hw0
          sym_steps to 0x001c; sym_branch _hbr_uc
          rw [shiftStatesAt_addr pl (id := arm7EntryPreAtom.id) 0x0404#64 0x0028#64 0x042c#64]
          clear hpre_code
          have hpost_code : ctx ⊢ CodeAtomLoaded arm7EntryPostAtom (shiftStatesAt pl 0x042c#64) :=
            hcode.trans codeAtomLoaded_arm7EntryPost
          rw [← shiftStatesAt_addr pl (id := arm7EntryPostAtom.id) 0x042c#64 0x0000#64 0x042c#64]
          sym_steps to 0x0dac
          rw [shiftStatesAt_addr pl (id := arm7EntryPostAtom.id) 0x042c#64 0x0dac#64 0x11d8#64]
          clear hpost_code
          have hr_pb80 :
              (ptsToU64 pbPtr .full vecNoneNicheWord ∗ ptsTo (pbPtr + 8#64) .full tail120) ⊢
              |==> ptsToUninit pbPtr 0x80 :=
            bupd_uninit_pair pbPtr 8 120 0x80 (forget_u64 _ vecNoneNicheWord)
              (bupd_uninit_pts _ tail120 120 htail120)
          refine reaches_bupd_in hr_pb80 (by sep_frame; exact Entails.rfl) ?_
          refine reaches_rw_in
            (arm7ErrWitness_msgDecode 2#64 ((rb0.sp - 0x980#64) + 0x360#64) rb.x26 rb.x24 rfl)
            (by rw [← emp_sepConj (ptsToUninit pbPtr 0x80)]; sep_frame; exact Entails.rfl) ?_
          exact jump_join
            (arm7_drop_enc_11d8 deps rb0 _ pbPtr sretPtr v.sendingCt1 v.receivingEk pb .msgDecode
              physAvail slotsAvail (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
              (statesSubStackNeed deps) physAvail slotsAvail hpl hcode hb.hsp0 hb.hsp980 hb.hsret_bnd
              hsub_d hsub_pe herr_msg (csStatesFrame_step hr.csF _) rfl rfl rfl (by omega) (by omega))
            (by rw [hdec]; sep_perm)
        · dsimp only [Arm7UcTailOwn]
          simp only [sepExists_sepConj_left, sepExists_sepConj_right]
          refine Reaches.exists_left fun capHdrU => Reaches.exists_left fun mid120 => Reaches.mono_pre
            (show _ ⊢ ⌜pbPtr.toNat + 0x80 ≤ 2 ^ 64 ∧ capHdrU < 2 ^ 63 ∧ mid120.length = 120 ∧
              w0 = BitVec.ofNat 64 capHdrU⌝ ∗ _ by sep_frame; exact Entails.rfl)
            (Reaches.pure_left fun ⟨hpb80, hcU63, _, hw0⟩ => ?_)
          subst hw0
          have hcu_ne : (BitVec.ofNat 64 capHdrU == vecNoneNicheWord) = false :=
            beq_false_of_ne (ofNat64_ne_nicheMinus1 hcU63)
          sym_steps to 0x001c; sym_branch hbr_uc
          · exfalso; rw [cmn_minus1_beq_iff] at hbr_uc; rw [hbr_uc] at hcu_ne; simp at hcu_ne
          · sym_steps to 0x0024
            rw [shiftStatesAt_addr pl (id := arm7EntryPreAtom.id) 0x0404#64 0x0024#64 0x0428#64]
            clear hpre_code
            have hrepack := repack_unchunkedCt1SentPB m.Block pbPtr u capHdrU mid120 hpb80
            rw [unchunkedCt1SentPB_eq_ct1SentEkRecvPB] at hrepack
            refine reaches_rw_in hrepack (by sep_frame; exact Entails.rfl) ?_
            have _hsn_drop : deps.dropPbCt1EkSN ≤ statesSubStackNeed deps := by
              unfold statesSubStackNeed; omega
            have _hven_428 := hpl.ven_states_from_pb 0x0428 (by decide)
            sym_call (deps.drop_pb_ct1_ek_ok pbPtr
              { epoch := u.epoch, auth := u.auth, es := u.hdr, ek := u.es, ct1 := u.ct1 }
              physAvail slotsAvail)
            have hcs1 := csStatesFrame_call (csStatesFrame_step hr.csF _) ‹CalleeSavedPreserved _ _›
            simp only [sepExists_sepConj_left, sepExists_sepConj_right]
            refine Reaches.exists_left fun pa1 => Reaches.mono_pre
              (show _ ⊢ ⌜physAvail ≤ pa1⌝ ∗ _ by sep_frame; exact Entails.rfl)
              (Reaches.pure_left fun hpa1 => ?_)
            have hpost_code : ctx ⊢ CodeAtomLoaded arm7EntryPostAtom (shiftStatesAt pl 0x042c#64) :=
              hcode.trans codeAtomLoaded_arm7EntryPost
            rw [← shiftStatesAt_addr pl (id := arm7EntryPostAtom.id) 0x042c#64 0x0000#64 0x042c#64]
            sym_steps to 0x0dac
            rw [shiftStatesAt_addr pl (id := arm7EntryPostAtom.id) 0x042c#64 0x0dac#64 0x11d8#64]
            clear hpost_code
            refine reaches_rw_in
              (arm7ErrWitness_msgDecode 2#64 ((rb0.sp - 0x980#64) + 0x360#64) rb.x26 rb.x24 rfl)
              (by rw [← emp_sepConj (ptsToUninit pbPtr 0x80)]; sep_frame; exact Entails.rfl) ?_
            exact jump_join
              (arm7_drop_enc_11d8 deps rb0 _ pbPtr sretPtr v.sendingCt1 v.receivingEk pb .msgDecode
                physAvail slotsAvail (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
                (statesSubStackNeed deps) pa1 slotsAvail hpl hcode hb.hsp0 hb.hsp980 hb.hsret_bnd
                hsub_d hsub_pe herr_msg (csStatesFrame_step hcs1 _) rfl rfl rfl (by omega) (by omega))
              (by rw [hdec]; sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm7
