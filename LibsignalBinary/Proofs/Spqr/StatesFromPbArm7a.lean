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
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbArm9a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 7 Untagged ABI & `0x1bb4..0x1c08` Drops (`StatesFromPbArm7a`)

Untagged niche ABI unpacker (`Arm7UcTailOwn`, `Arm7UcOpenOwn`, `unpack_chunkedCt1Sampled_w0`),
`Arm7DecOpenOwn`, and Arm `7` (`Ct1Sampled`) error exit / `receivingEk` nested-`Vec` drop
(`0x1c08` and `0x1bb4..0x1c08`) in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm7a

open Arm64 (BitfieldOp leBytes64 leBytes32 word64OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  emp_sepConj sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_uninit_of_full ptsToUninit_add
)
open Carbon.Pure (readSlice)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error V1State States PolynomialDecoder pbToProtoPolyDecoder spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecSliceOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word OptUnchunkedCt1SentPBOwn OptPolyEncoderPBOwn OptPolyDecoderPBOwn
  ChunkedCt1SampledPBOwn
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  statesFromPbAtom SpqrStatesFromPbPlacement SpqrStatesFromPbDeps
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok
  ptsTo_leBytes64_pair forget_vec_hdr24 add_ofNat_bound
  ofNat64_eq_iff_of_lt ofNat64_ne_nicheMinus1
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (
  ProtoPolyDecHeap NestedVecHeap
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (
  reaches_bupd_in reaches_rw_in open_dropVecSlot_in forget_u64
  cbz_zero_of_lt cbz_ne_zero cmn_minus1_beq_iff jump_join
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  CsStatesFrame StatesCalleeSavedSlots StatesPostGoal SpqrErrWitness
  csStatesFrame_step csStatesFrame_call csStatesFrame_after_call
  spqrErrWitness_of_tag_stateDecode spqrErrWitness_of_tag_msgDecode
  pack_spqrErr_3u64 exec_err_286c
  mul24_shift_eq byteVecSlice_cons_to_dropSlot
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm9a (
  Ct1SentPBHeap unpack_unchunkedCt1SentPB
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

private theorem pure_sep_eq (φ : Prop) (Q : SepProp) : (⌜φ⌝ ∗ Q) = (∃ₛ _ : φ, Q) :=
  Entails.antisymm
    (pure_sepConj_elim_left fun h => sepExists_intro (fun _ : φ => Q) h)
    (sepExists_elim fun h => pure_sepConj_intro_left h Entails.rfl)

@[local simp]
private theorem bfm_beq_ubfm : (BitfieldOp.BFM == BitfieldOp.UBFM) = false := rfl

@[local simp]
private theorem bfm_beq_sbfm : (BitfieldOp.BFM == BitfieldOp.SBFM) = false := rfl

@[local simp]
private theorem ubfm_beq_self : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl

theorem sp0_align16_of (rb0 : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp980 : 0x980 ≤ rb0.sp.toNat) : (rb0.sp - 0x980#64).toNat % 16 = 0 := by
  have hbv : (0x980#64 : BitVec 64) ≤ rb0.sp := by rw [BitVec.le_def]; exact hsp980
  rw [BitVec.toNat_sub_of_le hbv]; change (rb0.sp.toNat - 0x980) % 16 = 0; omega

/-! ## 1. Untagged Arm 7 `uc` ABI Contract & `unpack_chunkedCt1Sampled_w0` -/

/-- Tail (`+0x08..+0x80` + heap) of `OptUnchunkedCt1SentPBOwn` at `pbPtr` paired with its first
64-bit word `w0` at `pbPtr + 0x00` (`rb.x9` loaded at `0x2c`). -/
@[expose] def Arm7UcTailOwn (block : BitVec 64 → Nat → SepProp)
    (pbPtr : BitVec 64) (uc : Option V1State.Unchunked.Ct1Sent) (w0 : BitVec 64) : SepProp :=
  match uc with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜pbPtr.toNat + 0x80 ≤ 2 ^ 64 ∧ tail.length = 120 ∧ w0 = vecNoneNicheWord⌝ ∗
      ptsTo (pbPtr + 8#64) .full tail
  | some u =>
    ∃ₛ (capHdrU : Nat) (mid120 : List (BitVec 8)),
      ⌜pbPtr.toNat + 0x80 ≤ 2 ^ 64 ∧ capHdrU < 2 ^ 63 ∧ mid120.length = 120 ∧
        w0 = BitVec.ofNat 64 capHdrU⌝ ∗
      ptsTo (pbPtr + 8#64) .full mid120 ∗
      Ct1SentPBHeap block u capHdrU mid120

/-- Open form of `OptUnchunkedCt1SentPBOwn` at `pbPtr` keeping `ptsToU64 pbPtr .full w0` exposed
for the untagged `States::from_pb` prologue (`0x2c..0x7c`) and Arm `7` (`0x0404`). -/
@[expose] def Arm7UcOpenOwn (block : BitVec 64 → Nat → SepProp)
    (pbPtr : BitVec 64) (uc : Option V1State.Unchunked.Ct1Sent) (w0 : BitVec 64) : SepProp :=
  ptsToU64 pbPtr .full w0 ∗ Arm7UcTailOwn block pbPtr uc w0

theorem cmn_minus2_iff (w : BitVec 64) :
    w + 2#64 = 0#64 ↔ w = nicheMinus2Word := by
  constructor
  · intro h
    calc w = (w + 2#64) - 2#64 := (BitVec.add_sub_cancel w 2#64).symm
      _ = 0#64 - 2#64 := by rw [h]
      _ = nicheMinus2Word := rfl
  · rintro rfl; rfl

theorem ofNat64_ne_nicheMinus2 {n : Nat} (hn : n < 2 ^ 63) :
    BitVec.ofNat 64 n ≠ nicheMinus2Word := by
  intro h
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
  unfold nicheMinus2Word at h1
  change n = 0xfffffffffffffffe at h1
  omega

theorem ofNat64_xor_msb_ge_11 {n : Nat} (hn : n < 2 ^ 63) :
    11 ≤ (BitVec.ofNat 64 n ^^^ 0x8000000000000000#64).toNat := by
  set x := BitVec.ofNat 64 n ^^^ 0x8000000000000000#64
  suffices h63 : 2 ^ 63 ≤ x.toNat by omega
  by_contra hlt
  have hlt' : x.toNat < 2 ^ 63 := Nat.lt_of_not_le hlt
  have htb : x.getLsbD 63 = false := by
    change x.toNat.testBit 63 = false
    exact Nat.testBit_lt_two_pow hlt'
  have hx : x.getLsbD 63 = true := by
    dsimp only [x]
    rw [BitVec.getLsbD_xor]
    have ha : (BitVec.ofNat 64 n).getLsbD 63 = false := by
      change (BitVec.ofNat 64 n).toNat.testBit 63 = false
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact Nat.testBit_lt_two_pow hn
    have hb : (0x8000000000000000#64).getLsbD 63 = true := by decide
    rw [ha, hb]; rfl
  rw [hx] at htb
  exact Bool.noConfusion htb

/-- Unpacks `ChunkedCt1SampledPBOwn` (`0xe0` B at `pbPtr`) exposing `ptsToU64 pbPtr .full w0`
together with `w0 ≠ nicheMinus2Word` (`cmn x9, #2` is false) and
`11 ≤ (w0 ^^^ 0x8000000000000000#64).toNat` (`csel` selects jump-table index `7`). -/
theorem unpack_chunkedCt1Sampled_w0 (block : BitVec 64 → Nat → SepProp)
    (pbPtr : BitVec 64) (v : V1State.Chunked.Ct1Sampled) :
    ChunkedCt1SampledPBOwn block pbPtr .full v ⊢
      ∃ₛ w0 : BitVec 64,
        ⌜pbPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ w0 ≠ nicheMinus2Word ∧
          11 ≤ (w0 ^^^ 0x8000000000000000#64).toNat⌝ ∗
        ptsToU64 pbPtr .full w0 ∗
        Arm7UcTailOwn block pbPtr v.uc w0 ∗
        OptPolyEncoderPBOwn block (pbPtr + 0x80#64) .full v.sendingCt1 ∗
        OptPolyDecoderPBOwn block (pbPtr + 0xb8#64) .full v.receivingEk := by
  unfold ChunkedCt1SampledPBOwn
  apply pure_sepConj_elim_left; intro hpb
  rcases huc : v.uc with _ | u
  · dsimp only [OptUnchunkedCt1SentPBOwn, Arm7UcTailOwn]
    conv_lhs => simp only [pure_sep_eq, sepExists_sepConj_left]
    apply sepExists_elim; intro tail
    apply sepExists_elim; intro ⟨h80, htl⟩
    refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord)
    refine pure_sepConj_intro_left ⟨hpb, by decide, by decide⟩ ?_
    refine Entails.trans (show _ ⊢ ptsToU64 pbPtr .full vecNoneNicheWord ∗
      ptsTo (pbPtr + 8#64) .full tail ∗
      OptPolyEncoderPBOwn block (pbPtr + 0x80#64) .full v.sendingCt1 ∗
      OptPolyDecoderPBOwn block (pbPtr + 0xb8#64) .full v.receivingEk by sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ tail)
    exact pure_sepConj_intro_left ⟨h80, htl, rfl⟩ Entails.rfl
  · dsimp only [OptUnchunkedCt1SentPBOwn, Arm7UcTailOwn]
    sep_rw [unpack_unchunkedCt1SentPB block pbPtr u]
    conv_lhs => simp only [pure_sep_eq, sepExists_sepConj_left]
    apply sepExists_elim; intro capHdrU
    apply sepExists_elim; intro mid120
    apply sepExists_elim; intro ⟨h80, hc63, hm120⟩
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 capHdrU))
    refine pure_sepConj_intro_left
      ⟨hpb, ofNat64_ne_nicheMinus2 hc63, ofNat64_xor_msb_ge_11 hc63⟩ ?_
    refine Entails.trans (show _ ⊢ ptsToU64 pbPtr .full (BitVec.ofNat 64 capHdrU) ∗
      (ptsTo (pbPtr + 8#64) .full mid120 ∗ Ct1SentPBHeap block u capHdrU mid120) ∗
      OptPolyEncoderPBOwn block (pbPtr + 0x80#64) .full v.sendingCt1 ∗
      OptPolyDecoderPBOwn block (pbPtr + 0xb8#64) .full v.receivingEk by sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ capHdrU)
    refine Entails.trans ?_ (sepExists_intro _ mid120)
    exact pure_sepConj_intro_left ⟨h80, hc63, hm120, rfl⟩ Entails.rfl

/-- Open form of `OptPolyDecoderPBOwn` at `pbPtr + 0xb8` after reading `w22 = [pbPtr + 0xb8]` at
`0x0404` (`none` already forgotten to `ptsToUninit (pbPtr + 0xb8) 0x28`). -/
@[expose] def Arm7DecOpenOwn (block : BitVec 64 → Nat → SepProp)
    (pbPtr : BitVec 64) (dec? : Option PolynomialDecoder) (w22 : BitVec 64) : SepProp :=
  match dec? with
  | none =>
    ⌜w22 = vecNoneNicheWord⌝ ∗
    ptsToUninit (pbPtr + 0xb8#64) 0x28
  | some decPb =>
    ∃ₛ (capDec : Nat) (mid25 decPad7 : List (BitVec 8)),
      ⌜(pbPtr + 0xb8#64).toNat + 0x28 ≤ 2 ^ 64 ∧ capDec < 2 ^ 63 ∧
        mid25.length = 25 ∧ decPad7.length = 7 ∧ w22 = BitVec.ofNat 64 capDec⌝ ∗
      ptsToU64 (pbPtr + 0xb8#64) .full w22 ∗
      ptsTo (pbPtr + 0xc0#64) .full mid25 ∗
      ptsTo (pbPtr + 0xd9#64) .full decPad7 ∗
      ProtoPolyDecHeap block (pbToProtoPolyDecoder decPb) capDec mid25

/-! ## 2. Bitfield Reconstruction (`0x1c08: bfi x21, x23, #8, #56`) & Shared Error Exit -/

@[expose] def arm7BfiWord (x21 x23 : BitVec 64) : BitVec 64 :=
  (x21 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) <<< 8)) |||
    ((x23 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1)) <<< 8)

theorem arm7BfiWord_truncate8 (x21 x23 : BitVec 64) :
    (arm7BfiWord x21 x23).truncate 8 = x21.truncate 8 := by
  unfold arm7BfiWord
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp

theorem arm7BfiWord_reconstruct (w0 : BitVec 64) :
    arm7BfiWord (BitVec.zeroExtend 64 (w0.truncate 32)) (w0 >>> 8) = w0 := by
  unfold arm7BfiWord
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h8 : i < 8
  · interval_cases i <;> simp
  · have hge8 : 8 ≤ i := Nat.le_of_not_lt h8
    have hlt56 : i - 8 < 56 := by omega
    have hlow : (255#64 : BitVec 64).getLsbD i = false := by
      change (255 : Nat).testBit i = false
      exact Nat.testBit_lt_two_pow (calc 255 < 2 ^ 8 := by decide
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge8)
    have hmask : (72057594037927935#64 : BitVec 64).getLsbD (i - 8) = true := by
      change (2 ^ 56 - 1 : Nat).testBit (i - 8) = true
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hlt56
    change (((BitVec.zeroExtend 64 (w0.truncate 32) &&& 255#64) |||
        (((w0 >>> 8) &&& 72057594037927935#64) <<< 8)).getLsbD i) = w0.getLsbD i
    rw [BitVec.getLsbD_or, BitVec.getLsbD_and, hlow, Bool.and_false, Bool.false_or,
      BitVec.getLsbD_shiftLeft, decide_eq_true hi, Bool.true_and, decide_eq_false h8,
      Bool.not_false, Bool.true_and, BitVec.getLsbD_and, hmask, Bool.and_true,
      BitVec.getLsbD_ushiftRight, show 8 + (i - 8) = i by omega]

theorem bupd_uninit_pts (addr : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (h : bs.length = n) : ptsTo addr .full bs ⊢ |==> ptsToUninit addr n := by
  subst h; exact ptsTo_uninit_of_full addr bs

theorem bupd_uninit_pair (base : BitVec 64) {P Q : SepProp} (n1 n2 n : Nat)
    (hp : P ⊢ |==> ptsToUninit base n1)
    (hq : Q ⊢ |==> ptsToUninit (base + BitVec.ofNat 64 n1) n2)
    (hn : n1 + n2 = n := by decide) (h64 : n ≤ 2 ^ 64 := by decide) :
    (P ∗ Q) ⊢ |==> ptsToUninit base n := by
  subst hn
  refine Entails.trans (Carbon.sepConj_mono hp hq) ?_
  refine Entails.trans (Carbon.bupd_frame_r (ptsToUninit base n1) _) ?_
  refine Entails.trans (Carbon.bupd_mono (Carbon.bupd_frame_l (ptsToUninit base n1) _)) ?_
  rw [ptsToUninit_add h64]; exact Entails.of_eq (Carbon.bupd_trans _)

/-- Shared Arm `7` error epilogue `0x1c08..0x1c18 -> 0x286c`: reconstructs error word `0` via
`bfi x21, x23, #8, #56`, writes `[w0', x26, x24]` to `sretPtr + 8`, sets `x8 = -1`, and jumps to
`exec_err_286c`. -/
theorem arm7_err_1c08 {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64) (pb : V1State) (err : Error)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hcs : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1c08#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x980#64) subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        SpqrErrWitness (arm7BfiWord rb.x21 rb.x23) rb.x26 rb.x24 err ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr } := by
    cases rb; subst hsp hx19; rfl
  conv in regsOwn _ => rw [hrb]
  rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 0x398) (by decide),
    ptsToUninit_add (addr := sretPtr + 8#64) (m := 8) (n := 0x390) (by decide),
    ptsToUninit_add (addr := (sretPtr + 8#64) + 8#64) (m := 16) (n := 0x380) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine Reaches.mono_pre (show _ ⊢ ctx ∗ regsOwn _ ∗ _ by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x286c
  have hm16 : ptsTo (sretPtr + 16#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x24) =
      (ptsToU64 (sretPtr + 16#64) .full rb.x26 ∗ ptsToU64 (sretPtr + 24#64) .full rb.x24) := by
    rw [ptsTo_leBytes64_pair, BitVec.add_assoc]; rfl
  refine reaches_rw_in (Entails.of_eq hm16) (by sep_frame; exact Entails.rfl) ?_
  have herr_bnd : (sretPtr + 8#64).toNat + 0x18 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hp_err := pack_spqrErr_3u64 (sretPtr + 8#64) (arm7BfiWord rb.x21 rb.x23) rb.x26 rb.x24 err herr_bnd
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hp_err
  refine reaches_rw_in hp_err (by dsimp only [arm7BfiWord, ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine jump_join
    (exec_err_286c m rb0 _ pbPtr sretPtr pb err physAvail slotsAvail physNeed slotsNeed subSN pa sa
      hcode hsp0 hsp980 hsret herr ?_ rfl rfl rfl hpa hsa)
    (by sep_perm)
  exact csStatesFrame_step hcs _

theorem arm7ErrWitness_stateDecode (x21 x23 x26 x24 : BitVec 64) (h0 : x21.truncate 8 = 0#8) :
    emp ⊢ SpqrErrWitness (arm7BfiWord x21 x23) x26 x24 .stateDecode :=
  spqrErrWitness_of_tag_stateDecode _ x26 x24 ((arm7BfiWord_truncate8 x21 x23).trans h0)

theorem arm7ErrWitness_msgDecode (x21 x23 x26 x24 : BitVec 64) (h0 : x21.truncate 8 = 2#8) :
    emp ⊢ SpqrErrWitness (arm7BfiWord x21 x23) x26 x24 .msgDecode :=
  spqrErrWitness_of_tag_msgDecode _ x26 x24 ((arm7BfiWord_truncate8 x21 x23).trans h0)

/-! ## 3. Arm 7 Nested-`Vec` `receivingEk` Error Drop (`0x1bb4..0x1c08`) -/

private theorem exec_drop_nested_body_1bd8 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 : MachineRegs) (subSN pa sa : Nat) {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hven : pl.veneerAt statesFromPbAtom.id 0x1be8 = none)
    (hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0)
    (hsub : deps.deallocSN ≤ subSN)
    (v : List (BitVec 8)) (vs : List (List (BitVec 8)))
    (curPtr : BitVec 64) (rb : MachineRegs) (R_loop : SepProp)
    (_hcur_al : curPtr.toNat % 8 = 0)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx27 : rb.x27 = curPtr + 8#64) (hx25 : rb.x25 = BitVec.ofNat 64 (v :: vs).length)
    (h1bcc : ∀ rb1 : MachineRegs,
      CsStatesFrame rb0 rb1 → rb1.sp = rb0.sp - 0x980#64 →
      rb1.x19 = rb.x19 → rb1.x20 = rb.x20 → rb1.x21 = rb.x21 →
      rb1.x22 = rb.x22 → rb1.x23 = rb.x23 → rb1.x24 = rb.x24 →
      rb1.x25 = BitVec.ofNat 64 (v :: vs).length →
      rb1.x26 = rb.x26 → rb1.x27 = curPtr + 8#64 →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1bcc#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
          ptsToUninit curPtr 24 ∗ SpqrByteVecSliceOwn m.Block (curPtr + 24#64) .full vs ∗
          m.Heap pa sa ∗ R_loop) post) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1bd8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
        SpqrByteVecSliceOwn m.Block curPtr .full (v :: vs) ∗ m.Heap pa sa ∗ R_loop) post := by
  refine reaches_bupd_in (byteVecSlice_cons_to_dropSlot m curPtr v vs)
    (by sep_frame; exact Entails.rfl) ?_
  refine open_dropVecSlot_in m curPtr (by sep_frame; exact Entails.rfl)
    fun ic ibuf ilen hcur24 hic63 hibuf_ne _ => ?_
  have hcur_sub : (curPtr + 8#64) - 8#64 = curPtr := BitVec.add_sub_cancel _ _
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x25 := BitVec.ofNat 64 (v :: vs).length,
        x27 := curPtr + 8#64 } := by
    cases rb; subst hsp hx25 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x1bdc
  sym_branch hbr_ic
  · have hic0 : ic = 0 := cbz_zero_of_lt hic63 hbr_ic
    subst hic0; simp only [↓reduceIte, emp_sepConj]
    refine reaches_bupd_in (forget_vec_hdr24 curPtr 0#64 ibuf ilen hcur24)
      (by sep_frame; exact Entails.rfl) ?_
    refine jump_join (h1bcc _ ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) (by sep_perm)
    exact csStatesFrame_step hcsF _
  · have hic_ne : ic ≠ 0 := cbz_ne_zero hbr_ic
    simp only [hic_ne, ↓reduceIte]
    sym_steps to 0x1be8
    sym_call (dealloc_no_refund_ok deps ibuf ic pa sa)
    have hcs_d := ‹CalleeSavedPreserved _ _›
    sym_steps to 0x1bcc
    refine reaches_bupd_in (forget_vec_hdr24 curPtr (BitVec.ofNat 64 ic) ibuf ilen hcur24)
      (by sep_frame; exact Entails.rfl) ?_
    refine jump_join (h1bcc _ ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) (by sep_perm)
    exact csStatesFrame_after_call hcsF hcs_d

private theorem exec_drop_nested_loop_1bd8 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 : MachineRegs) (subSN pa sa : Nat) {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hven : pl.veneerAt statesFromPbAtom.id 0x1be8 = none)
    (hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0)
    (hsub : deps.deallocSN ≤ subSN)
    (v : List (BitVec 8)) (vs : List (List (BitVec 8)))
    (curPtr : BitVec 64) (rb : MachineRegs) (R_loop : SepProp)
    (hcur_al : curPtr.toNat % 8 = 0)
    (hcur_bnd : curPtr.toNat + (v :: vs).length * 24 ≤ 2 ^ 64)
    (hlen24 : (v :: vs).length * 24 < 2 ^ 63)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx27 : rb.x27 = curPtr + 8#64) (hx25 : rb.x25 = BitVec.ofNat 64 (v :: vs).length)
    (hk : ∀ rbEnd : MachineRegs,
      CsStatesFrame rb0 rbEnd → rbEnd.sp = rb0.sp - 0x980#64 →
      rbEnd.x19 = rb.x19 → rbEnd.x20 = rb.x20 → rbEnd.x21 = rb.x21 →
      rbEnd.x22 = rb.x22 → rbEnd.x23 = rb.x23 → rbEnd.x24 = rb.x24 →
      rbEnd.x26 = rb.x26 →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1bf0#64)
        (ctx ∗ regsOwn rbEnd ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
          ptsToUninit curPtr ((v :: vs).length * 24) ∗ m.Heap pa sa ∗ R_loop) post) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1bd8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
        SpqrByteVecSliceOwn m.Block curPtr .full (v :: vs) ∗ m.Heap pa sa ∗ R_loop) post := by
  induction vs generalizing v curPtr rb R_loop with
  | nil =>
    refine exec_drop_nested_body_1bd8 deps rb0 subSN pa sa hcode hven hsp0_16 hsub
      v [] curPtr rb R_loop hcur_al hcsF hsp hx27 hx25 ?_
    intro rb1 hcs1 hsp1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 hx25_1 hx26_1 hx27_1
    have hrb1 : rb1 = { rb1 with sp := rb0.sp - 0x980#64, x25 := 1#64, x27 := curPtr + 8#64 } := by
      change rb1.x25 = 1#64 at hx25_1; cases rb1; subst hsp1 hx25_1 hx27_1; rfl
    conv in regsOwn _ => rw [hrb1]
    sym_steps to 0x1bd4
    sym_branch _hbr_eq
    dsimp only [SpqrByteVecSliceOwn]
    refine jump_join (hk _ ?_ rfl hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 hx26_1)
      (by simp only [List.length_singleton, Nat.one_mul, emp_sepConj]; sep_perm)
    exact csStatesFrame_step hcs1 _
  | cons v2 vs2 ih =>
    have hlen_c : (v :: v2 :: vs2).length = (v2 :: vs2).length + 1 := rfl
    have hc2 : (v2 :: vs2).length = vs2.length + 1 := rfl
    refine exec_drop_nested_body_1bd8 deps rb0 subSN pa sa hcode hven hsp0_16 hsub
      v (v2 :: vs2) curPtr rb R_loop hcur_al hcsF hsp hx27 hx25 ?_
    intro rb1 hcs1 hsp1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 hx25_1 hx26_1 hx27_1
    have hrb1 : rb1 =
        { rb1 with
          sp := rb0.sp - 0x980#64, x25 := BitVec.ofNat 64 ((v2 :: vs2).length + 1),
          x27 := curPtr + 8#64 } := by
      cases rb1; rw [hlen_c] at hx25_1; subst hsp1 hx25_1 hx27_1; rfl
    conv in regsOwn _ => rw [hrb1]
    have hsub1 : BitVec.ofNat 64 ((v2 :: vs2).length + 1) - 1#64 = BitVec.ofNat 64 (v2 :: vs2).length := by
      rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ 1#64
    sym_steps to 0x1bd4
    rw [hlen_c] at hlen24 hcur_bnd
    sym_branch hbr_eq
    · exfalso
      rw [hc2] at hlen24
      have heq1 : vs2.length + 1 + 1 = 1 :=
        (ofNat64_eq_iff_of_lt (by omega) (by decide)).mp (beq_iff_eq.mp hbr_eq)
      omega
    · have hnext_al : (curPtr + 24#64).toNat % 8 = 0 := by
        rw [BitVec.toNat_add_of_lt (by rw [hc2] at hcur_bnd; change curPtr.toNat + 24 < 2 ^ 64; omega)]
        change (curPtr.toNat + 24) % 8 = 0; omega
      have hnext_bnd : (curPtr + 24#64).toNat + (v2 :: vs2).length * 24 ≤ 2 ^ 64 := by
        rw [hc2] at hcur_bnd ⊢
        rw [BitVec.toNat_add_of_lt (by change curPtr.toNat + 24 < 2 ^ 64; omega)]
        change curPtr.toNat + 24 + (vs2.length + 1) * 24 ≤ 2 ^ 64; omega
      have hx27_next : curPtr + BitVec.ofNat 64 (8 + 24) = (curPtr + 24#64) + 8#64 := by
        simp only [BitVec.add_assoc]; rfl
      refine jump_join
        (ih v2 (curPtr + 24#64) _ (ptsToUninit curPtr 24 ∗ R_loop)
          hnext_al hnext_bnd (by omega) ?_ rfl hx27_next hsub1
          fun rbEnd hcsE hspE hx19E hx20E hx21E hx22E hx23E hx24E hx26E => ?_)
        (by sep_perm)
      · exact csStatesFrame_step hcs1 _
      · have hm24 : (ptsToUninit curPtr 24 ∗ ptsToUninit (curPtr + 24#64) ((v2 :: vs2).length * 24)) =
            ptsToUninit curPtr ((v :: v2 :: vs2).length * 24) := by
          rw [← ptsToUninit_add (by rw [hc2] at hlen24 ⊢; omega)]
          congr 1; rw [hc2, hlen_c]; omega
        refine reaches_rw_in (Entails.of_eq hm24) (by sep_frame; exact Entails.rfl) ?_
        exact jump_join
          (hk rbEnd hcsE hspE (hx19E.trans hx19_1) (hx20E.trans hx20_1) (hx21E.trans hx21_1)
            (hx22E.trans hx22_1) (hx23E.trans hx23_1) (hx24E.trans hx24_1) (hx26E.trans hx26_1))
          (by sep_perm)

private theorem word64_append_0 (xs ys : List (BitVec 8)) (h : xs.length = 8) :
    word64OfBytesLE (xs ++ ys) 0 = word64OfBytesLE xs 0 := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try simp at h
  rfl

private theorem word64_append_8 (xs ys : List (BitVec 8)) (h : xs.length = 8) :
    word64OfBytesLE (xs ++ ys) 8 = word64OfBytesLE ys 0 := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try simp at h
  rfl

private theorem word64_readSlice16_0 (a b : BitVec 64) (rest : List (BitVec 8)) :
    word64OfBytesLE (readSlice (leBytes64 a ++ (leBytes64 b ++ rest)) 0 16) 0 = a := by
  unfold readSlice
  rw [List.drop_zero, ← List.append_assoc,
    List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
    word64_append_0 (leBytes64 a) (leBytes64 b) (by simp)]
  exact Carbon.Pure.word64OfBytesLE_leBytes64 a

private theorem word64_readSlice16_8 (a b : BitVec 64) (rest : List (BitVec 8)) :
    word64OfBytesLE (readSlice (leBytes64 a ++ (leBytes64 b ++ rest)) 0 16) 8 = b := by
  unfold readSlice
  rw [List.drop_zero, ← List.append_assoc,
    List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
    word64_append_8 (leBytes64 a) (leBytes64 b) (by simp)]
  exact Carbon.Pure.word64OfBytesLE_leBytes64 b

private theorem arm7_dealloc_1bf0 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rbM : MachineRegs) (pbPtr sretPtr bufDec w21 w23 w24 w26 : BitVec 64)
    (capDec : Nat) (pb : V1State) (err : Error)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsub : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hcDec63 : capDec < 2 ^ 63) (hcap24 : capDec * 24 < 2 ^ 63)
    (hbuf_ne : bufDec ≠ 0#64) (hbuf_al : bufDec.toNat % 8 = 0)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa)
    (hcsM : CsStatesFrame rb0 rbM) (hspM : rbM.sp = rb0.sp - 0x980#64)
    (hx19M : rbM.x19 = sretPtr) (hx20M : rbM.x20 = bufDec) (hx21M : rbM.x21 = w21)
    (hx22M : rbM.x22 = BitVec.ofNat 64 capDec) (hx23M : rbM.x23 = w23)
    (hx24M : rbM.x24 = w24) (hx26M : rbM.x26 = w26) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1bf0#64)
      (ctx ∗ regsOwn rbM ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        SpqrErrWitness (arm7BfiWord w21 w23) w26 w24 err ∗
        (if capDec = 0 then emp else ptsToUninit bufDec (capDec * 24) ∗ m.Block bufDec (capDec * 24)) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  have _hsp0_16 := sp0_align16_of rb0 hsp0 hsp980
  have _hven_c04 := hpl.ven_states_from_pb 0x1c04 (by decide)
  have _ := hbuf_ne; have _ := hbuf_al
  have hrbM : rbM =
      { rbM with
        sp := rb0.sp - 0x980#64, x19 := sretPtr, x20 := bufDec, x21 := w21,
        x22 := BitVec.ofNat 64 capDec, x23 := w23, x24 := w24, x26 := w26 } := by
    cases rbM; subst hspM hx19M hx20M hx21M hx22M hx23M hx24M hx26M; rfl
  conv in regsOwn _ => rw [hrbM]
  sym_steps to 0x1bf0
  sym_branch hbr_cap
  · have hc0 : capDec = 0 := cbz_zero_of_lt hcDec63 hbr_cap
    subst hc0; simp only [↓reduceIte, emp_sepConj]
    refine jump_join
      (arm7_err_1c08 m rb0 _ pbPtr sretPtr pb err physAvail slotsAvail
        physNeed slotsNeed subSN pa sa hcode hsp0 hsp980 hsret herr ?_ rfl rfl hpa hsa)
      (by sep_perm)
    exact csStatesFrame_step hcsM _
  · have hc_ne : capDec ≠ 0 := cbz_ne_zero hbr_cap
    simp only [hc_ne, ↓reduceIte]
    sym_steps to 0x1c04
    rw [mul24_shift_eq hcap24]
    sym_call (dealloc_no_refund_ok deps bufDec (capDec * 24) pa sa)
    have hcs_d := ‹CalleeSavedPreserved _ _›
    refine jump_join
      (arm7_err_1c08 m rb0 _ pbPtr sretPtr pb err physAvail slotsAvail
        physNeed slotsNeed subSN pa sa hcode hsp0 hsp980 hsret herr ?_
        rfl rfl hpa hsa)
      (by dsimp only []; sep_perm)
    exact csStatesFrame_step (csStatesFrame_call hcsM hcs_d) _

/-- `0x1bb4..0x1c08`: drops `Arm7DecOpenOwn` (`v.receivingEk`, keyed by `rb.x22`) and exits via
`arm7_err_1c08`. -/
theorem arm7_drop_dec_1bb4 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64)
    (dec? : Option PolynomialDecoder) (pb : V1State) (err : Error)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsub : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx28 : rb.x28 = pbPtr)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1bb4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        SpqrErrWitness (arm7BfiWord rb.x21 rb.x23) rb.x26 rb.x24 err ∗
        ptsToUninit pbPtr 0xb8 ∗
        Arm7DecOpenOwn m.Block pbPtr dec? rb.x22 ∗
        m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  have hsp0_16 := sp0_align16_of rb0 hsp0 hsp980
  have hven_be8 := hpl.ven_states_from_pb 0x1be8 (by decide)
  have _hven_c04 := hpl.ven_states_from_pb 0x1c04 (by decide)
  rcases dec? with _ | decPb
  · dsimp only [Arm7DecOpenOwn]
    refine Reaches.mono_pre
      (show _ ⊢ ⌜rb.x22 = vecNoneNicheWord⌝ ∗ _ by sep_frame; try exact Entails.rfl)
      (Reaches.pure_left fun hx22 => ?_)
    have hm_pb : (ptsToUninit pbPtr 0xb8 ∗ ptsToUninit (pbPtr + 0xb8#64) 0x28) =
        ptsToUninit pbPtr 0xe0 := (ptsToUninit_add (addr := pbPtr) (m := 0xb8) (n := 0x28) (by decide)).symm
    refine reaches_rw_in (Entails.of_eq hm_pb) (by sep_frame; exact Entails.rfl) ?_
    have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr, x22 := vecNoneNicheWord } := by
      cases rb; subst hsp hx19 hx22; rfl
    conv in regsOwn _ => rw [hrb]
    refine Reaches.mono_pre (show _ ⊢ ctx ∗ regsOwn _ ∗ _ by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x1c08
    refine jump_join
      (arm7_err_1c08 m rb0 _ pbPtr sretPtr pb err physAvail slotsAvail physNeed slotsNeed subSN pa sa
        hcode hsp0 hsp980 hsret herr ?_ rfl rfl hpa hsa)
      (by sep_perm)
    exact csStatesFrame_step hcsF _
  · dsimp only [Arm7DecOpenOwn]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun capDec =>
      Reaches.exists_left fun mid25 =>
      Reaches.exists_left fun decPad7 => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ⌜(pbPtr + 0xb8#64).toNat + 0x28 ≤ 2 ^ 64 ∧ capDec < 2 ^ 63 ∧
          mid25.length = 25 ∧ decPad7.length = 7 ∧ rb.x22 = BitVec.ofNat 64 capDec⌝ ∗ _ by
        sep_frame; try exact Entails.rfl)
      (Reaches.pure_left fun ⟨_, hcDec63, hmid25, hpad7, hx22⟩ => ?_)
    dsimp only [ProtoPolyDecHeap]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun bufDec => ?_
    set dpb := pbToProtoPolyDecoder decPb
    refine Reaches.mono_pre
      (show _ ⊢ ⌜capDec < 2 ^ 63 ∧
          mid25 = leBytes64 bufDec ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length) ++
            leBytes32 dpb.ptsNeeded ++ leBytes32 dpb.polys ++
            [if dpb.isComplete then 1#8 else 0#8]⌝ ∗ _ by
        sep_frame; try exact Entails.rfl)
      (Reaches.pure_left fun ⟨_, hmid_eq⟩ => ?_)
    dsimp only [NestedVecHeap]
    refine Reaches.mono_pre
      (show _ ⊢ ⌜dpb.pts.length ≤ capDec ∧ capDec * 24 < 2 ^ 63 ∧ bufDec ≠ 0#64 ∧
          bufDec.toNat % 8 = 0 ∧ bufDec.toNat + capDec * 24 ≤ 2 ^ 64⌝ ∗ _ by
        sep_frame; try exact Entails.rfl)
      (Reaches.pure_left fun ⟨hle, hcap24, hbuf_ne, hbuf_al, hbuf_bnd⟩ => ?_)
    have hrb : rb =
        { rb with
          sp := rb0.sp - 0x980#64, x19 := sretPtr,
          x22 := BitVec.ofNat 64 capDec, x28 := pbPtr } := by
      cases rb; subst hsp hx19 hx22 hx28; rfl
    conv in regsOwn _ => rw [hrb]
    refine Reaches.mono_pre (show _ ⊢ ctx ∗ regsOwn _ ∗ _ by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x1bb8
    sym_branch hbr_niche
    · exact False.elim (ofNat64_ne_nicheMinus1 hcDec63 ((cmn_minus1_beq_iff _).mp hbr_niche))
    · sym_steps to 0x1bc0
      have hpb_e0 : (ptsToUninit pbPtr 0xb8 ∗
          ptsToU64 (pbPtr + 0xb8#64) .full rb.x22 ∗
          ptsTo (pbPtr + 0xc0#64) .full mid25 ∗
          ptsTo (pbPtr + 0xd9#64) .full decPad7) ⊢ |==> ptsToUninit pbPtr 0xe0 := by
        have p_c0 := bupd_uninit_pair (pbPtr + 0xc0#64) 25 7 32
          (bupd_uninit_pts _ mid25 25 hmid25)
          (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
            bupd_uninit_pts (pbPtr + 0xd9#64) decPad7 7 hpad7)
        have p_b8 := bupd_uninit_pair (pbPtr + 0xb8#64) 8 32 0x28
          (forget_u64 _ rb.x22)
          (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p_c0)
        exact bupd_uninit_pair pbPtr 0xb8 0x28 0xe0 (Carbon.bupd_intro _) p_b8
      refine reaches_bupd_in hpb_e0 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      have hx20_eq : word64OfBytesLE (readSlice mid25 0 16) 0 = bufDec := by
        rw [hmid_eq]; simp only [List.append_assoc]
        exact word64_readSlice16_0 bufDec (BitVec.ofNat 64 dpb.pts.length) _
      have hx25_eq : word64OfBytesLE (readSlice mid25 0 16) 8 = BitVec.ofNat 64 dpb.pts.length := by
        rw [hmid_eq]; simp only [List.append_assoc]
        exact word64_readSlice16_8 bufDec (BitVec.ofNat 64 dpb.pts.length) _
      rw [hx20_eq, hx25_eq]
      have h1bf0 := fun rbM => arm7_dealloc_1bf0 deps rb0 rbM pbPtr sretPtr bufDec
        rb.x21 rb.x23 rb.x24 rb.x26 capDec pb err physAvail slotsAvail physNeed slotsNeed
        subSN pa sa hpl hcode hsp0 hsp980 hsret hsub herr hcDec63 hcap24 hbuf_ne hbuf_al hpa hsa
      sym_branch hbr_len
      · have hv0 : dpb.pts.length = 0 := cbz_zero_of_lt (by omega) hbr_len
        have hvnil : dpb.pts = [] := List.eq_nil_of_length_eq_zero hv0
        rw [hvnil]; simp only [List.length_nil, Nat.zero_mul, Nat.sub_zero, BitVec.add_zero]
        by_cases hc0 : capDec = 0
        · subst hc0
          refine jump_join (h1bf0 _ ?_ rfl rfl rfl rfl rfl rfl rfl rfl)
            (by simp only [↓reduceIte]; sep_perm)
          exact csStatesFrame_step hcsF _
        · simp only [hc0, ↓reduceIte, SpqrByteVecSliceOwn, emp_sepConj]
          refine jump_join (h1bf0 _ ?_ rfl rfl rfl rfl rfl rfl rfl rfl)
            (by simp only [hc0, ↓reduceIte]; sep_perm)
          exact csStatesFrame_step hcsF _
      · have hv_ne : dpb.pts.length ≠ 0 := cbz_ne_zero hbr_len
        have hc_ne : capDec ≠ 0 := by omega
        cases hpts : dpb.pts with
        | nil => exact absurd (by simp [hpts]) hv_ne
        | cons v0 vs =>
          simp only [hc_ne, ↓reduceIte]
          sym_steps to 0x1bd8
          refine jump_join
            (exec_drop_nested_loop_1bd8 deps rb0 subSN pa sa hcode hven_be8 hsp0_16 hsub
              v0 vs bufDec _
              (ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
                ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
                StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
                SpqrErrWitness (arm7BfiWord rb.x21 rb.x23) rb.x26 rb.x24 err ∗
                ptsToUninit (bufDec + BitVec.ofNat 64 ((v0 :: vs).length * 24))
                  ((capDec - (v0 :: vs).length) * 24) ∗
                m.Block bufDec (capDec * 24) ∗ ptsToUninit pbPtr 0xe0)
              hbuf_al (by rw [← hpts]; omega) (by rw [← hpts]; omega) ?_ rfl rfl rfl
              fun rbE hcsE hspE hx19E hx20E hx21E hx22E hx23E hx24E hx26E => ?_)
            (by sep_perm)
          · exact csStatesFrame_step hcsF _
          · have hm : (ptsToUninit bufDec ((v0 :: vs).length * 24) ∗
                ptsToUninit (bufDec + BitVec.ofNat 64 ((v0 :: vs).length * 24))
                  ((capDec - (v0 :: vs).length) * 24)) =
                ptsToUninit bufDec (capDec * 24) := by
              rw [← ptsToUninit_add (by rw [← hpts]; omega)]
              congr 1; rw [← hpts]; omega
            refine reaches_rw_in (Entails.of_eq hm) (by sep_frame; exact Entails.rfl) ?_
            exact jump_join
              (h1bf0 rbE hcsE hspE hx19E hx20E hx21E hx22E hx23E hx24E hx26E)
              (by simp only [hc_ne, ↓reduceIte]; sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm7a
