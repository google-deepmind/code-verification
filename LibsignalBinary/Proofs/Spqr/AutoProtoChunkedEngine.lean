/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Prost -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoProtoEngine -- proof-setup: allow-public-import

/-!
# Parametric AtomSep Engine for `prost::encoding::message::merge` (`AutoProtoChunkedEngine`)

Consolidates all 13 `Chunked`/`Unchunked` call-offset tables, shared low-level niche/stack-frame
helpers, entry/loop budget-reduction lemmas, and post-call AtomSep separation-logic combinators
(`prost_skip_after_call_u`, `prost_opt_submsg_after_call_u`, `prost_err_push_after_u`) across all
`ProtoMergeChunked*` and `ProtoMergeUnchunked*` proofs in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.AutoProtoChunkedEngine

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_comm sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  bupd_frame_r ptsTo_append ptsTo_uninit_of_full ptsToUninit_add length_leBytes64)
open AtomSep.ObjLink (CodeAtom LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr RECURSION_LIMIT
  checkWireType decodeVarint decodeKey skipField mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (ProtoPrefixStep mergeLoopBin mergeMessageBin)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn ProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (ProstSubCursorOwn
  prostErrStepPhys prostErrStepSlots prostDecodeErrOwn_mono
  skipField_suffix mergeMessage_suffix mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (mergeMessage_of_bin_none subSkipFieldSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (subs_hs_iff_le err_ptr_ne_zero)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (spFrame_errOff)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSBase (sub_msg_err_rem)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU LoopBudgetU
  loopU_err_of_dk loopU_err_of_field loopU_ok_of_field
  prostMessageMergeUnifiedSpec subMessageMergeUnifiedSpec SpqrProtoCodecDepsU)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (
  entry_err_wt_is_linear entry_err_dv_is_linear entry_err_len_is_linear)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit (sub_msg_ok_loopU)
open LibsignalBinary.Proofs.Spqr.AutoProtoEngine (reaches_sep_replace)

/-! ## 1. All 13 `Chunked` / `Unchunked` Call-Site Offset Tables -/

/-- Call-site offsets inside `mergeUnchunkedEkSentCt1ReceivedAtom`. -/
@[expose] def unchunkedEkSentCt1ReceivedCallOffs : List Nat :=
  [0x30, 0x70, 0xa8, 0x104, 0x12c, 0x144, 0x15c, 0x17c, 0x220, 0x290]

/-- Call-site offsets inside `mergeUnchunkedCt1SentAtom`. -/
@[expose] def unchunkedCt1SentCallOffs : List Nat :=
  [0x30, 0x70, 0xa8, 0xf4, 0x134, 0x14c, 0x164, 0x17c, 0x19c, 0x21c, 0x2c8]

/-- Call-site offsets inside `mergeChunkedKeysUnsampledAtom`. -/
@[expose] def chunkedKeysUnsampledCallOffs : List Nat :=
  [0x34, 0x7c, 0xb4, 0xcc, 0x120, 0x14c, 0x168, 0x1bc, 0x1d0, 0x260, 0x288, 0x2e8, 0x334]

/-- Call-site offsets inside `mergeChunkedKeysSampledAtom`. -/
@[expose] def chunkedKeysSampledCallOffs : List Nat :=
  [0x34, 0x7c, 0xc0, 0x124, 0x164, 0x184, 0x1a8, 0x1c8, 0x224, 0x248, 0x25c, 0x270, 0x30c, 0x334, 0x410, 0x438]

/-- Call-site offsets inside `mergeChunkedHeaderSentAtom`. -/
@[expose] def chunkedHeaderSentCallOffs : List Nat :=
  [0x34, 0x74, 0xc0, 0x11c, 0x150, 0x188, 0x1a4, 0x1cc, 0x1ec, 0x230, 0x25c, 0x270, 0x31c, 0x344, 0x414, 0x43c]

/-- Call-site offsets inside `mergeChunkedCt1ReceivedAtom`. -/
@[expose] def chunkedCt1ReceivedCallOffs : List Nat :=
  [0x30, 0x70, 0xb4, 0xd0, 0x128, 0x164, 0x200]

/-- Call-site offsets inside `mergeChunkedEkSentCt1ReceivedAtom`. -/
@[expose] def chunkedEkSentCt1ReceivedCallOffs : List Nat :=
  [0x30, 0x70, 0xb4, 0xd0, 0x124, 0x160, 0x1fc]

/-- Call-site offsets inside `mergeChunkedNoHeaderReceivedAtom`. -/
@[expose] def chunkedNoHeaderReceivedCallOffs : List Nat :=
  [0x34, 0x7c, 0xb8, 0x118, 0x148, 0x168, 0x18c, 0x1a8, 0x1fc, 0x210, 0x2b0, 0x2d8, 0x34c, 0x398]

/-- Call-site offsets inside `mergeChunkedHeaderReceivedAtom`. -/
@[expose] def chunkedHeaderReceivedCallOffs : List Nat :=
  [0x34, 0x7c, 0xc0, 0x120, 0x158, 0x178, 0x19c, 0x1bc, 0x200, 0x22c, 0x240, 0x2dc, 0x304, 0x3c0, 0x3e8]

/-- Call-site offsets inside `mergeChunkedCt1SampledAtom`. -/
@[expose] def chunkedCt1SampledCallOffs : List Nat :=
  [0x30, 0x70, 0xb4, 0xd0, 0x12c, 0x160, 0x1a0, 0x260]

/-- Call-site offsets inside `mergeChunkedEkRecvCt1SampledAtom`. -/
@[expose] def chunkedEkRecvCt1SampledCallOffs : List Nat :=
  [0x34, 0x7c, 0xc0, 0x124, 0x168, 0x188, 0x1b0, 0x1fc, 0x238, 0x24c, 0x260, 0x274, 0x298, 0x32c, 0x354, 0x430, 0x47c]

/-- Call-site offsets inside `mergeChunkedCt1AcknowledgedAtom`. -/
@[expose] def chunkedCt1AcknowledgedCallOffs : List Nat :=
  [0x30, 0x70, 0xb4, 0xd0, 0x124, 0x164, 0x200]

/-- Call-site offsets inside `mergeChunkedCt2SampledAtom`. -/
@[expose] def chunkedCt2SampledCallOffs : List Nat :=
  [0x34, 0x7c, 0xb8, 0x11c, 0x14c, 0x16c, 0x190, 0x1ac, 0x200, 0x214, 0x2b4, 0x2dc, 0x350, 0x39c]

/-! ## 2. Shared Low-Level Frame, BitVec, & `ProtoAuthenticator` Helpers -/

theorem cap_add_two_ne_zero {cap : Nat} (hcap : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap + 2#64 ≠ 0#64 := by
  intro heq; have h := congrArg BitVec.toNat heq
  have h2 : (2#64 : BitVec 64).toNat = 2 := rfl; have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, h2, h0,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem w0_from_x8_tr8 (x8 : BitVec 64) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 x8)).truncate 8 = x8.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi, Nat.lt_trans hi (by decide : 8 < 64)]

theorem w0_orr_from_x8_tr8 (x8 : BitVec 64) :
    (BitVec.zeroExtend 64 (0#32 ||| BitVec.truncate 32 x8)).truncate 8 = x8.truncate 8 := by
  simp

theorem spFrame144_bounds {sp : BitVec 64} (hsp0 : sp.toNat % 16 = 0) (hsp : 144 ≤ sp.toNat) :
    (sp - 144#64).toNat % 16 = 0 ∧ (sp - 144#64).toNat + 144 ≤ 2 ^ 64 ∧
      (sp - 144#64).toNat + 16 ≤ 2 ^ 64 ∧ ((sp - 144#64) + 16#64).toNat % 16 = 0 ∧
      ((sp - 144#64) + 16#64).toNat + 48 ≤ 2 ^ 64 ∧ ((sp - 144#64) + 16#64).toNat + 16 ≤ 2 ^ 64 ∧
      ((sp - 144#64) + 16#64).toNat + 10 ≤ 2 ^ 64 ∧ ((sp - 144#64) + 64#64).toNat + 16 ≤ 2 ^ 64 := by
  have hlt := sp.isLt
  have hsub : (sp - 144#64).toNat = sp.toNat - 144 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp)]; rfl
  have herr := spFrame_errOff 144 16 hsp0 hsp
  have h64 : ((sp - 144#64) + 64#64).toNat = (sp - 144#64).toNat + 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega, by omega, herr.1, herr.2.1, herr.2.2.1, herr.2.2.2, by omega⟩

theorem spFrame112_bounds {sp : BitVec 64} (hsp0 : sp.toNat % 16 = 0) (hsp : 112 ≤ sp.toNat) :
    (sp - 112#64).toNat % 16 = 0 ∧ (sp - 112#64).toNat + 112 ≤ 2 ^ 64 ∧
      (sp - 112#64).toNat + 48 ≤ 2 ^ 64 ∧ (sp - 112#64).toNat + 16 ≤ 2 ^ 64 ∧
      (sp - 112#64).toNat + 10 ≤ 2 ^ 64 := by
  have hlt := sp.isLt
  have hsub : (sp - 112#64).toNat = sp.toNat - 112 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp)]; rfl
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem sp144_err_offs (sp : BitVec 64) :
    ((sp - 144#64) + 16#64) + 8#64 = (sp - 144#64) + 24#64 ∧
    ((sp - 144#64) + 16#64) + 9#64 = (sp - 144#64) + 25#64 ∧
    ((sp - 144#64) + 16#64) + 10#64 = (sp - 144#64) + 26#64 ∧
    ((sp - 144#64) + 16#64) + 16#64 = (sp - 144#64) + 32#64 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [BitVec.add_assoc]; rfl)

theorem errOff_uninit_tail (spFrame : BitVec 64) (errOff n : Nat) :
    ptsToUninit ((spFrame + BitVec.ofNat 64 errOff) + BitVec.ofNat 64 n) (48 - n) =
      ptsToUninit (spFrame + BitVec.ofNat 64 (errOff + n)) (48 - n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem errOff_box_to_uninit (errPtr boxPtr : BitVec 64) :
    (ptsToU64 errPtr .full boxPtr ∗ ptsToUninit (errPtr + 8#64) 40) ⊢
      |==> ptsToUninit errPtr 48 := by
  have hu8 := ptsTo_uninit_of_full errPtr (leBytes64 boxPtr)
  rw [length_leBytes64] at hu8
  rw [ptsToUninit_add (addr := errPtr) (m := 8) (n := 40) (by decide)]
  exact Entails.trans (sepConj_mono_left _ hu8) (bupd_frame_r _ _)

theorem reaches_forget_err_u64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (errPtr w : BitVec 64)
    (hsplit : P ⊢ (ptsToU64 errPtr .full w ∗ ptsToUninit (errPtr + 8#64) 40) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit errPtr 48 ∗ R) post) : Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hsplit
    (Entails.trans (sepConj_mono_left _ (errOff_box_to_uninit errPtr w)) (bupd_frame_r _ _))) hk

theorem reaches_optAuth_to_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (ptr : BitVec 64) {tail : List (BitVec 8)}
    (htail : tail.length = 40)
    (hsplit : P ⊢ (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit ptr 48 ∗ R) post) : Reaches onExit pc P post := by
  have hjoin := (ptsTo_append (addr := ptr) (dq := .full) (bs1 := leBytes64 vecNoneNicheWord) (bs2 := tail)
    (by rw [length_leBytes64, htail]; decide)).symm
  have h8 : (8#64 : BitVec 64) = BitVec.ofNat 64 (leBytes64 vecNoneNicheWord).length := by rw [length_leBytes64]
  have hlen : (leBytes64 vecNoneNicheWord ++ tail).length = 48 := by
    rw [List.length_append, length_leBytes64, htail]
  have hf : (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail) ⊢
      |==> ptsToUninit ptr 48 := by
    rw [h8, hjoin, ← hlen]; exact ptsTo_uninit_of_full ptr _
  exact Reaches.bupd_left (Entails.trans hsplit (Entails.trans (sepConj_mono_left _ hf) (bupd_frame_r _ _))) hk

theorem split_uc_none_tail (ptr : BitVec 64) (tail : List (BitVec 8)) (htail : tail.length = 48) :
    ptsTo (ptr + 8#64) .full tail ⊢
      ptsTo (ptr + 8#64) .full (tail.take 40) ∗ ptsTo (ptr + 0x30#64) .full (tail.drop 40) := by
  have htake : (tail.take 40).length = 40 := by simp [htail]
  have hdrop : (tail.drop 40).length = 8 := by simp [htail]
  have hsplit := ptsTo_append (addr := ptr + 8#64) (dq := .full)
    (bs1 := tail.take 40) (bs2 := tail.drop 40) (by rw [htake, hdrop]; decide)
  rw [List.take_append_drop, htake,
      show (ptr + 8#64) + 40#64 = ptr + 0x30#64 by rw [BitVec.add_assoc]; rfl] at hsplit
  exact Entails.of_eq hsplit

@[expose] def ProtoAuthTail (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (a : ProtoAuthenticator) (cap : Nat) : SepProp :=
  ∃ₛ bufPtr : BitVec 64,
    ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ ptr.toNat + 24 ≤ 2 ^ 64 ∧ a.rootKey.length ≤ cap ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 (ptr + 8#64) .full bufPtr ∗ ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
    (if cap = 0 then emp else ptsTo bufPtr .full a.rootKey ∗
      (if (Dfrac.full : Dfrac) = .full then
        ptsToUninit (bufPtr + BitVec.ofNat 64 a.rootKey.length) (cap - a.rootKey.length) ∗ block bufPtr cap
       else emp)) ∗
    SpqrByteVecOwn block (ptr + 24#64) .full a.macKey

theorem protoAuth_open (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (a : ProtoAuthenticator) :
    ProtoAuthenticatorOwn block ptr .full a ⊢
      ∃ₛ cap : Nat, ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ProtoAuthTail block ptr a cap := by
  unfold ProtoAuthenticatorOwn
  apply pure_sepConj_elim_left; intro hb48
  conv in SpqrByteVecOwn block ptr .full a.rootKey => unfold SpqrByteVecOwn
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
  rw [AtomSep.sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hb24, hle, hcap, hbnz, hbc⟩
  refine Entails.trans ?_ (sepExists_intro _ cap); refine pure_sepConj_intro_left hcap ?_
  rw [AtomSep.sepConj_assoc]; refine sepConj_mono_right _ ?_
  unfold ProtoAuthTail; refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left ⟨hb48, hb24, hle, hbnz, hbc⟩ (by sep_perm)

theorem protoAuth_close (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (a : ProtoAuthenticator)
    (cap : Nat) (hcap : cap < 2 ^ 63) :
    (ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ ProtoAuthTail block ptr a cap) ⊢
      ProtoAuthenticatorOwn block ptr .full a := by
  unfold ProtoAuthTail ProtoAuthenticatorOwn
  rw [AtomSep.sepExists_sepConj_right]; apply sepExists_elim; intro bufPtr
  rw [AtomSep.sepConj_comm]; simp only [AtomSep.sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨hb48, hb24, hle, hbnz, hbc⟩
  refine pure_sepConj_intro_left hb48 ?_
  conv in SpqrByteVecOwn block ptr .full a.rootKey => unfold SpqrByteVecOwn
  rw [AtomSep.sepExists_sepConj_left]; refine Entails.trans ?_ (sepExists_intro _ cap)
  rw [AtomSep.sepExists_sepConj_left]; refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [AtomSep.sepConj_assoc]
  exact pure_sepConj_intro_left ⟨hb24, hle, hcap, hbnz, hbc⟩ (by sep_perm)

/-! ## 3. Universal Entry / Loop Budget Reduction Lemmas -/

theorem entry_wt_ne2_u {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : Unit → M → BitVec 32 → WireType → List (BitVec 8) → Option (Unit × Nat × Nat)}
    {mode : BudgetMode} {stepP errP stepS errS maxStack d physAvail slotsAvail : Nat}
    {wt : WireType} {msg : M} {bs : List (BitVec 8)}
    (hep_b : prostErrStepPhys ≤ errP) (hes_b : prostErrStepSlots ≤ errS)
    (hwt_ne : wt ≠ .lengthDelimited)
    (hcan : mode = .canon → (mergeMsgCanon mf sc wt () msg bs (d + 1)).isSome = true)
    (hphys : msgPhysNeedU mode mf sc stepP errP maxStack wt () msg bs (d + 1) ≤ physAvail)
    (hslots : msgSlotsNeedU mode mf sc stepS errS maxStack wt () msg bs (d + 1) ≤ slotsAvail) :
    mode = .linear ∧
      mergeMessage mf wt msg bs (d + 1) = .error (.unexpectedWireType .lengthDelimited wt) ∧
      prostErrStepPhys ≤ physAvail ∧ prostErrStepSlots ≤ slotsAvail ∧
      physAvail - msgPhysNeedU mode mf sc stepP errP maxStack wt () msg bs (d + 1) ≤ physAvail - prostErrStepPhys ∧
      slotsAvail - msgSlotsNeedU mode mf sc stepS errS maxStack wt () msg bs (d + 1) ≤ slotsAvail - prostErrStepSlots := by
  have hlin := entry_err_wt_is_linear hwt_ne hcan
  subst hlin
  have hmm : mergeMessage mf wt msg bs (d + 1) = .error (.unexpectedWireType .lengthDelimited wt) := by
    simp [mergeMessage, checkWireType, Bind.bind, Except.bind, Ne.symm hwt_ne]
  dsimp only [msgPhysNeedU, msgSlotsNeedU] at hphys hslots ⊢
  unfold mergePhysNeed at hphys ⊢; rw [hmm] at hphys; dsimp only at hphys
  unfold mergeSlotsNeed mergePhysNeed at hslots ⊢; rw [hmm] at hslots; dsimp only at hslots
  have hp1 : prostErrStepPhys ≤ (maxStack + 1) * errP := by
    have : 1 * errP ≤ (maxStack + 1) * errP := Nat.mul_le_mul_right errP (by omega)
    omega
  have hs1 : prostErrStepSlots ≤ (maxStack + 1) * errS := by
    have : 1 * errS ≤ (maxStack + 1) * errS := Nat.mul_le_mul_right errS (by omega)
    omega
  refine ⟨rfl, hmm, by omega, by omega, ?_, ?_⟩
  · rw [hmm]; dsimp only at hphys ⊢; omega
  · rw [hmm]; dsimp only at hslots ⊢; omega

theorem entry_dv_err_u {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : Unit → M → BitVec 32 → WireType → List (BitVec 8) → Option (Unit × Nat × Nat)}
    {mode : BudgetMode} {stepP errP stepS errS maxStack d physAvail slotsAvail pa' sa' : Nat}
    {msg : M} {bs : List (BitVec 8)} {edv : DecodeErr}
    (hdv0 : decodeVarint bs = .error edv)
    (hcan : mode = .canon → (mergeMsgCanon mf sc .lengthDelimited () msg bs (d + 1)).isSome = true)
    (hphys : msgPhysNeedU mode mf sc stepP errP maxStack .lengthDelimited () msg bs (d + 1) ≤ physAvail)
    (hslots : msgSlotsNeedU mode mf sc stepS errS maxStack .lengthDelimited () msg bs (d + 1) ≤ slotsAvail)
    (hpa_sub : physAvail - errP ≤ pa') (hsa_sub : slotsAvail - errS ≤ sa') :
    mode = .linear ∧
      mergeMessage mf .lengthDelimited msg bs (d + 1) = .error edv ∧
      physAvail - msgPhysNeedU mode mf sc stepP errP maxStack .lengthDelimited () msg bs (d + 1) ≤ pa' ∧
      slotsAvail - msgSlotsNeedU mode mf sc stepS errS maxStack .lengthDelimited () msg bs (d + 1) ≤ sa' := by
  have hlin := entry_err_dv_is_linear hdv0 hcan
  subst hlin
  have hmm : mergeMessage mf .lengthDelimited msg bs (d + 1) = .error edv := by
    simp [mergeMessage, checkWireType, Bind.bind, Except.bind, hdv0]
  dsimp only [msgPhysNeedU, msgSlotsNeedU] at hphys hslots ⊢
  unfold mergePhysNeed at hphys ⊢; rw [hmm] at hphys; dsimp only at hphys
  unfold mergeSlotsNeed mergePhysNeed at hslots ⊢; rw [hmm] at hslots; dsimp only at hslots
  have hp1 : errP ≤ (maxStack + 1) * errP := by
    have : 1 * errP ≤ (maxStack + 1) * errP := Nat.mul_le_mul_right errP (by omega)
    omega
  have hs1 : errS ≤ (maxStack + 1) * errS := by
    have : 1 * errS ≤ (maxStack + 1) * errS := Nat.mul_le_mul_right errS (by omega)
    omega
  refine ⟨rfl, hmm, ?_, ?_⟩
  · rw [hmm]; dsimp only at hphys ⊢; omega
  · rw [hmm]; dsimp only at hslots ⊢; omega

theorem entry_len_gt_u {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : Unit → M → BitVec 32 → WireType → List (BitVec 8) → Option (Unit × Nat × Nat)}
    {mode : BudgetMode} {stepP errP stepS errS maxStack d physAvail slotsAvail : Nat}
    {msg : M} {bs rest0 : List (BitVec 8)} {len : BitVec 64}
    (hprefix : ∀ m t wt d', ProtoPrefixStep (mf m t wt · d'))
    (hep_b : prostErrStepPhys ≤ errP) (hes_b : prostErrStepSlots ≤ errS)
    (hdv0 : decodeVarint bs = .ok (len, rest0))
    (hr0_lt64 : rest0.length < 2 ^ 64)
    (hlt_len : rest0.length < len.toNat)
    (hcan : mode = .canon → (mergeMsgCanon mf sc .lengthDelimited () msg bs (d + 1)).isSome = true)
    (hphys : msgPhysNeedU mode mf sc stepP errP maxStack .lengthDelimited () msg bs (d + 1) ≤ physAvail)
    (hslots : msgSlotsNeedU mode mf sc stepS errS maxStack .lengthDelimited () msg bs (d + 1) ≤ slotsAvail) :
    mode = .linear ∧
      ∃ e, mergeMessage mf .lengthDelimited msg bs (d + 1) = .error e ∧
      prostErrStepPhys ≤ physAvail ∧ prostErrStepSlots ≤ slotsAvail ∧
      physAvail - msgPhysNeedU mode mf sc stepP errP maxStack .lengthDelimited () msg bs (d + 1) ≤ physAvail - prostErrStepPhys ∧
      slotsAvail - msgSlotsNeedU mode mf sc stepS errS maxStack .lengthDelimited () msg bs (d + 1) ≤ slotsAvail - prostErrStepSlots := by
  have _ := hr0_lt64
  have hlin := entry_err_len_is_linear hdv0 hlt_len hcan
  subst hlin
  obtain ⟨e, hmm⟩ := mergeMessage_of_bin_none hprefix
    (show mergeMessageBin mf .lengthDelimited msg bs d = none by
      unfold mergeMessageBin; simp [hdv0, Except.toOption, hlt_len])
  dsimp only [msgPhysNeedU, msgSlotsNeedU] at hphys hslots ⊢
  unfold mergePhysNeed at hphys ⊢; rw [hmm] at hphys; dsimp only at hphys
  unfold mergeSlotsNeed mergePhysNeed at hslots ⊢; rw [hmm] at hslots; dsimp only at hslots
  have hp1 : prostErrStepPhys ≤ (maxStack + 1) * errP := by
    have : 1 * errP ≤ (maxStack + 1) * errP := Nat.mul_le_mul_right errP (by omega)
    omega
  have hs1 : prostErrStepSlots ≤ (maxStack + 1) * errS := by
    have : 1 * errS ≤ (maxStack + 1) * errS := Nat.mul_le_mul_right errS (by omega)
    omega
  refine ⟨rfl, e, hmm, by omega, by omega, ?_, ?_⟩
  · rw [hmm]; dsimp only at hphys ⊢; omega
  · rw [hmm]; dsimp only at hslots ⊢; omega

theorem loop_dv_ok_or_lin_u {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : Unit → M → BitVec 32 → WireType → List (BitVec 8) → Option (Unit × Nat × Nat)}
    {mode : BudgetMode} {stepP errP stepS errS maxStack physAvail slotsAvail d curPhys curSlots : Nat}
    {msg curM : M} {bs rest0 cur : List (BitVec 8)} {len : BitVec 64}
    (hprefix : ∀ m t wt d', ProtoPrefixStep (mf m t wt · d'))
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hgt : rest0.length - len.toNat < cur.length)
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) d =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) d)
    (hb : LoopBudgetU mode mf sc stepP errP stepS errS
      maxStack physAvail slotsAvail () msg bs (d + 1) () curM cur (rest0.length - len.toNat) d curPhys curSlots) :
    mode = .linear ∨ ∃ v r, decodeVarint cur = .ok (v, r) := by
  cases mode
  · exact Or.inl rfl
  · rcases hdv_c : decodeVarint cur with edv | ⟨kv, r⟩
    · exfalso
      exact nomatch (loopU_err_of_dk hprefix hdv0 hlen_le hgt
        (by simp [decodeKey, hdv_c, Bind.bind, Except.bind, Except.toOption]) hloop_eq hb).1
    · exact Or.inr ⟨kv, r, rfl⟩

/-! ## 4. Universal `MergePost` & Post-Call Separation-Logic Combinators -/

section ParametricMerge

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}

/-- Universal postcondition for any `prostMessageMergeUnifiedSpec` proof. -/
abbrev MergePost {M : Type}
    (Own : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp)
    (mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (sc : Unit → M → BitVec 32 → WireType → List (BitVec 8) → Option (Unit × Nat × Nat))
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (depth maxStack lvl canonStack : Nat)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (wt : WireType) (rb0 : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
    StackBelow rb0.sp (deps.stackNeedU lvl canonStack) ∗
    (prostMessageMergeUnifiedSpec Own Own mf heap block wt depth maxStack
      msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      (msgPhysNeedU mode mf sc deps.stepPhys deps.errPhys maxStack wt () msg bs depth)
      (msgSlotsNeedU mode mf sc deps.stepSlots deps.errSlots maxStack wt () msg bs depth)
      (deps.stackNeedU lvl canonStack)).post rb0 rb'

omit [SepPersistent ctx] in
/-- Universal post-call finish combinator for `skipField`: handles BOTH `.error` (mono to `maxStack` +
    `err_ptr_ne_zero` + `loopU_err_of_field`) and `.ok` (`loopU_ok_of_field` + `skipField_suffix`). -/
theorem prost_skip_after_call_u {M : Type}
    {Own : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : Unit → M → BitVec 32 → WireType → List (BitVec 8) → Option (Unit × Nat × Nat)}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    {atom : CodeAtom} {frameSz d maxStack lvl canonStack : Nat}
    {skipRetOff : BitVec 64}
    {msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64} {dq : Dfrac}
    {msg curM : M} {bs rest0 cur rest : List (BitVec 8)}
    {len : BitVec 64} {tag : BitVec 32} {wt_f : WireType}
    {physAvail slotsAvail curPhys curSlots fuel : Nat}
    {rb0 rCall : MachineRegs} {errX0 : BitVec 64} {LoopRest : SepProp}
    (hlin : mode = .linear)
    (hprefix : ∀ m t wt d', ProtoPrefixStep (mf m t wt · d'))
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1)
    (hcur_le : cur.length ≤ rest0.length)
    (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
    (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hmf_skip : mf curM tag wt_f rest d =
      (skipField wt_f tag rest d >>= fun rest' => .ok (curM, rest')))
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) d =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) d)
    (hb : LoopBudgetU mode mf sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
      maxStack physAvail slotsAvail () msg bs (d + 1) () curM cur (rest0.length - len.toNat) d curPhys curSlots)
    (herr_cont : ∀ (pa' sa' : Nat) (e : DecodeErr),
      mergeMessage mf .lengthDelimited msg bs (d + 1) = .error e →
      errX0 ≠ 0#64 →
      physAvail - msgPhysNeedU mode mf sc deps.stepPhys deps.errPhys maxStack .lengthDelimited () msg bs (d + 1) ≤ pa' →
      slotsAvail - msgSlotsNeedU mode mf sc deps.stepSlots deps.errSlots maxStack .lengthDelimited () msg bs (d + 1) ≤ sa' →
      Reaches onExit (pl.atomAddr atom.id + skipRetOff)
        (ctx ∗ regsOwn rCall ∗ StackBelow (rb0.sp - BitVec.ofNat 64 frameSz) (deps.stackNeedU lvl canonStack - frameSz) ∗
          Own block msgPtr .full curM ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
          ProstDecodeErrOwn block errX0 maxStack ∗ heap pa' sa' ∗ LoopRest)
        (MergePost Own mf sc deps (d + 1) maxStack lvl canonStack msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0))
    (hok_cont : ∀ (rest' : List (BitVec 8)),
      rest'.length - (rest0.length - len.toNat) ≤ fuel → rest'.length ≤ rest0.length →
      rest'.length ≤ rest.length →
      errX0 = 0#64 →
      mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) d =
        mergeLoopBin mf (rest'.length - (rest0.length - len.toNat)) curM rest' (rest0.length - len.toNat) d →
      LoopBudgetU mode mf sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
        maxStack physAvail slotsAvail () msg bs (d + 1) () curM rest' (rest0.length - len.toNat) d curPhys curSlots →
      Reaches onExit (pl.atomAddr atom.id + skipRetOff)
        (ctx ∗ regsOwn rCall ∗ StackBelow (rb0.sp - BitVec.ofNat 64 frameSz) (deps.stackNeedU lvl canonStack - frameSz) ∗
          Own block msgPtr .full curM ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots ∗ LoopRest)
        (MergePost Own mf sc deps (d + 1) maxStack lvl canonStack msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0)) :
    Reaches onExit (pl.atomAddr atom.id + skipRetOff)
      (ctx ∗ regsOwn rCall ∗
        (match skipField wt_f tag rest d with
        | .ok cur' => ⌜errX0 = 0#64⌝ ∗ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur' ∗
            ptsTo dataPtr dq bs ∗ heap curPhys curSlots
        | .error _ => ∃ₛ pa', ∃ₛ sa',
            ⌜curPhys - deps.skipPhys ≤ pa' ∧ curSlots - deps.skipSlots ≤ sa'⌝ ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
            ProstDecodeErrOwn block errX0 0 ∗ heap pa' sa') ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 frameSz) (deps.stackNeedU lvl canonStack - frameSz) ∗
        Own block msgPtr .full curM ∗ LoopRest)
      (MergePost Own mf sc deps (d + 1) maxStack lvl canonStack msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  subst hlin
  rcases hsk : skipField wt_f tag rest d with esk | rest'
  · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
    have hmf : mf curM tag wt_f rest d = .error esk := by rw [hmf_skip, hsk]; rfl
    have hst := deps.stepPhys_bounds; have hss := deps.stepSlots_bounds
    have hep := deps.errPhys_bounds; have hes := deps.errSlots_bounds
    obtain ⟨_, e, hmm, hpa_rem, hsa_rem⟩ :=
      loopU_err_of_field hprefix hdv0 hlen_le hgt hdk hmf hloop_eq hb
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := errX0) (k := 0)]
    sym_open_inv as ⟨hx0_ne⟩
    sep_rw [prostDecodeErrOwn_mono block errX0 (Nat.zero_le maxStack)]
    exact Reaches.mono_pre (by sep_perm)
      (herr_cont pa' sa' e hmm hx0_ne
        (by dsimp only [msgPhysNeedU] at hpa_rem ⊢; omega)
        (by dsimp only [msgSlotsNeedU] at hsa_rem ⊢; omega))
  · dsimp only; sym_open_inv as ⟨hx0_sk⟩
    have ⟨hle_sk, _⟩ := skipField_suffix hsk
    have hmf : mf curM tag wt_f rest d = .ok (curM, rest') := by rw [hmf_skip, hsk]; rfl
    obtain ⟨hloop', hb'⟩ :=
      loopU_ok_of_field (mode := .linear) hprefix hgt hdk hmf
        (costP := 0) (costS := 0) (nextF := ()) (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
        (fun h => nomatch h) (Nat.sub_le _ _) (Nat.sub_le _ _) hloop_eq hb
    exact Reaches.mono_pre (by sep_perm)
      (hok_cont rest' (by omega) (by omega) hle_sk hx0_sk hloop' hb')

omit [SepPersistent ctx] in
/-- Universal post-call finish combinator for any `Option<Sub>` sub-message merge call:
    handles BOTH `.error` (re-pack + `sub_msg_err_rem` + `err_ptr_ne_zero` + `herr_cont`) and `.ok`
    (re-pack + `sub_msg_ok_loopU` + `hok_cont`). -/
theorem prost_opt_submsg_after_call_u {M SubM SubF : Type}
    {Own : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp}
    {SubOutOwn : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → SubM → SepProp}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : Unit → M → BitVec 32 → WireType → List (BitVec 8) → Option (Unit × Nat × Nat)}
    {subMf : SubM → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (SubM × List (BitVec 8))}
    {subSc : SubF → SubM → BitVec 32 → WireType → List (BitVec 8) → Option (SubF × Nat × Nat)}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    {atom : CodeAtom} {frameSz d maxStack k_sub lvl canonStack : Nat}
    {subRetOff : BitVec 64}
    {msgPtr fieldPtr bufPtrPtr slicePtr dataPtr : BitVec 64} {dq : Dfrac}
    {msg curM : M} {subF0 : SubF} {subInit : SubM} {bs rest0 cur rest : List (BitVec 8)}
    {len : BitVec 64} {tag : BitVec 32} {wt_f : WireType}
    {physAvail slotsAvail curPhys curSlots fuel : Nat}
    {rb0 rCall : MachineRegs} {errX0 : BitVec 64} {FieldRest LoopRest : SepProp}
    {setField : M → SubM → M}
    (hprefix : ∀ m t wt d', ProtoPrefixStep (mf m t wt · d')) (hk_lt : k_sub < maxStack)
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1)
    (hcur_le : cur.length ≤ rest0.length)
    (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
    (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (herr_imp : ∀ e, mergeMessage subMf wt_f subInit rest d = .error e →
      mf curM tag wt_f rest d = .error e)
    (hok_imp : ∀ s' rest', mergeMessage subMf wt_f subInit rest d = .ok (s', rest') →
      mf curM tag wt_f rest d = .ok (setField curM s', rest'))
    (hcan_eq : mode = .canon →
      sc () curM tag wt_f rest =
        some ((),
          msgPhysNeedU mode subMf subSc deps.stepPhys deps.errPhys k_sub wt_f subF0 subInit rest d,
          msgSlotsNeedU mode subMf subSc deps.stepSlots deps.errSlots k_sub wt_f subF0 subInit rest d))
    (hpack : ∀ s' : SubM, (SubOutOwn block fieldPtr .full s' ∗ FieldRest) ⊢ Own block msgPtr .full (setField curM s'))
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) d =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) d)
    (hb : LoopBudgetU mode mf sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
      maxStack physAvail slotsAvail () msg bs (d + 1) () curM cur (rest0.length - len.toNat) d curPhys curSlots)
    (herr_cont : ∀ (sErr : SubM) (pa' sa' : Nat) (e : DecodeErr),
      mode = .linear →
      mergeMessage mf .lengthDelimited msg bs (d + 1) = .error e →
      errX0 ≠ 0#64 →
      prostErrStepPhys ≤ pa' → prostErrStepSlots ≤ sa' →
      physAvail - msgPhysNeedU mode mf sc deps.stepPhys deps.errPhys maxStack .lengthDelimited () msg bs (d + 1) ≤ pa' - prostErrStepPhys →
      slotsAvail - msgSlotsNeedU mode mf sc deps.stepSlots deps.errSlots maxStack .lengthDelimited () msg bs (d + 1) ≤ sa' - prostErrStepSlots →
      Reaches onExit (pl.atomAddr atom.id + subRetOff)
        (ctx ∗ regsOwn rCall ∗ StackBelow (rb0.sp - BitVec.ofNat 64 frameSz) (deps.stackNeedU lvl canonStack - frameSz) ∗
          Own block msgPtr .full (setField curM sErr) ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
          ProstDecodeErrOwn block errX0 k_sub ∗ heap pa' sa' ∗ LoopRest)
        (MergePost Own mf sc deps (d + 1) maxStack lvl canonStack msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0))
    (hok_cont : ∀ (s' : SubM) (rest' : List (BitVec 8)) (pa' sa' : Nat),
      mergeMessage subMf wt_f subInit rest d = .ok (s', rest') →
      rest'.length - (rest0.length - len.toNat) ≤ fuel → rest'.length ≤ rest0.length →
      rest'.length < rest.length → errX0 = 0#64 →
      mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) d =
        mergeLoopBin mf (rest'.length - (rest0.length - len.toNat)) (setField curM s') rest' (rest0.length - len.toNat) d →
      LoopBudgetU mode mf sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
        maxStack physAvail slotsAvail () msg bs (d + 1) () (setField curM s') rest' (rest0.length - len.toNat) d pa' sa' →
      Reaches onExit (pl.atomAddr atom.id + subRetOff)
        (ctx ∗ regsOwn rCall ∗ StackBelow (rb0.sp - BitVec.ofNat 64 frameSz) (deps.stackNeedU lvl canonStack - frameSz) ∗
          Own block msgPtr .full (setField curM s') ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗ heap pa' sa' ∗ LoopRest)
        (MergePost Own mf sc deps (d + 1) maxStack lvl canonStack msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0)) :
    Reaches onExit (pl.atomAddr atom.id + subRetOff)
      (ctx ∗ regsOwn rCall ∗
        (match mergeMessage subMf wt_f subInit rest d with
        | .ok (msg', cur') => ∃ₛ pa', ∃ₛ sa',
            ⌜errX0 = 0#64 ∧
              curPhys - msgPhysNeedU mode subMf subSc deps.stepPhys deps.errPhys k_sub wt_f subF0 subInit rest d ≤ pa' ∧
              curSlots - msgSlotsNeedU mode subMf subSc deps.stepSlots deps.errSlots k_sub wt_f subF0 subInit rest d ≤ sa'⌝ ∗
            SubOutOwn block fieldPtr .full msg' ∗ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur' ∗
            ptsTo dataPtr dq bs ∗ heap pa' sa'
        | .error _ => ∃ₛ mErr, ∃ₛ pa', ∃ₛ sa',
            ⌜curPhys - msgPhysNeedU mode subMf subSc deps.stepPhys deps.errPhys k_sub wt_f subF0 subInit rest d ≤ pa' ∧
              curSlots - msgSlotsNeedU mode subMf subSc deps.stepSlots deps.errSlots k_sub wt_f subF0 subInit rest d ≤ sa'⌝ ∗
            SubOutOwn block fieldPtr .full mErr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
            ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block errX0 k_sub ∗ heap pa' sa') ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 frameSz) (deps.stackNeedU lvl canonStack - frameSz) ∗
        FieldRest ∗ LoopRest)
      (MergePost Own mf sc deps (d + 1) maxStack lvl canonStack msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  rcases hsub : mergeMessage subMf wt_f subInit rest d with esub | ⟨s', rest'⟩
  · dsimp only; sym_open_inv as ⟨sErr, pa', sa', hpa_sub, hsa_sub⟩
    obtain ⟨hlin, e, hmm, _, _⟩ :=
      loopU_err_of_field hprefix hdv0 hlen_le hgt hdk (herr_imp esub hsub) hloop_eq hb
    subst hlin
    have hep := deps.errPhys_bounds; have hes := deps.errSlots_bounds
    dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed] at hpa_sub hsa_sub
    have ⟨hp_step, hpa_rem⟩ := sub_msg_err_rem hk_lt hgt hdk hsub (herr_imp esub hsub) hpa_sub hb.1
    have ⟨hs_step, hsa_rem⟩ := sub_msg_err_rem hk_lt hgt hdk hsub (herr_imp esub hsub) hsa_sub hb.2
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := errX0) (k := k_sub)]
    sym_open_inv as ⟨hx0_ne⟩
    apply reaches_sep_replace (hpack sErr) (by sep_frame; exact Entails.rfl)
    exact Reaches.mono_pre (by sep_perm)
      (herr_cont sErr pa' sa' e rfl hmm hx0_ne (by omega) (by omega)
        (by dsimp only [msgPhysNeedU] at hpa_rem ⊢; omega)
        (by dsimp only [msgSlotsNeedU, mergeSlotsNeed] at hsa_rem ⊢; omega))
  · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩
    have ⟨hlt_s, _⟩ := mergeMessage_suffix hsub
    obtain ⟨hloop', hb'⟩ :=
      sub_msg_ok_loopU hprefix hgt hlt_dv hdk hsub (hok_imp s' rest' hsub) hcan_eq hpa_sub hsa_sub hloop_eq hb
    apply reaches_sep_replace (hpack s') (by sep_frame; exact Entails.rfl)
    exact Reaches.mono_pre (by sep_perm)
      (hok_cont s' rest' pa' sa' hsub (by omega) (by omega) hlt_s hx0_ok hloop' hb')

end ParametricMerge

end LibsignalBinary.Proofs.Spqr.AutoProtoChunkedEngine
